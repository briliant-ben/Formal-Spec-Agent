import TypedIR
import TypedMachine
import BatchMachine
import BatchTotality
import TVRuntime

/- Generic c99-lib-v1 scalar EFSM execution semantics and IR refinement framework.
   Models actual Clang-parsed C statements including signed-64 overflow, `*_cert`
   UB when bounds fail in fast mode, bucket lookup, conflict checks, and rollback. -/
namespace FormalSpecAgent.TVCore

open FormalSpecAgent.TVRuntime
open FormalSpecAgent.TypedIR
open FormalSpecAgent.TypedMachine
open FormalSpecAgent.BatchMachine

inductive CExpr where
  | litInt (v : Int)
  | stateVar (slot : Nat)
  | notE (a : CExpr)
  | negE (a : CExpr)
  | addE (a b : CExpr)
  | subE (a b : CExpr)
  | eqE (a b : CExpr)
  | neE (a b : CExpr)
  | ltE (a b : CExpr)
  | leE (a b : CExpr)
  | gtE (a b : CExpr)
  | geE (a b : CExpr)
  | andE (a b : CExpr)
  | orE (a b : CExpr)
  | iteE (c t e : CExpr)
  | rtAdd (a b : CExpr)
  | rtSub (a b : CExpr)
  | rtAddCert (a b : CExpr)
  | rtSubCert (a b : CExpr)
  deriving Repr

structure CAssign where
  slot : Nat
  rhs : CExpr
  deriving Repr

structure CRuntimeCfg where
  strictArith : Bool
  checkConflicts : Bool
  atomicRollback : Bool
  checkInvariants : Bool
  deriving DecidableEq, Repr

structure CModule where
  numStates : Nat
  numVars : Nat
  numEvents : Nat
  numRules : Nat
  eventOrigin : List Int
  eventNfields : List Int
  initAssigns : List CAssign
  invariants : List CExpr
  guards : List CExpr
  actions : List (List CAssign)
  ruleGidx : List Nat
  ruleAidx : List Nat
  ruleToState : List Nat
  bktRules : List Nat
  bktOff : List Nat
  bktLen : List Nat
  seBkt : List (List Int)
  deriving Repr

structure CMachine where
  state : Nat
  nowMs : Int
  vars : Nat → Int

def setCVar (m : CMachine) (slot : Nat) (val : Int) : CMachine :=
  { m with vars := fun i => if i = slot then val else m.vars i }

def zeroCMachine : CMachine :=
  { state := 0, nowMs := 0, vars := fun _ => 0 }

/-- Evaluate a C expression returning `none` on UB (e.g. unguarded `*_cert` overflow). -/
def evalExpr (cfg : CRuntimeCfg) (m : CMachine) (err : Int) : CExpr → Option (Int × Int)
  | .litInt v => some (v, err)
  | .stateVar slot => some (m.vars slot, err)
  | .notE a => do
      let (va, e1) ← evalExpr cfg m err a
      some (if va == 0 then 1 else 0, e1)
  | .negE a => do
      let (va, e1) ← evalExpr cfg m err a
      if inI64 (-va) then some (-va, e1) else none
  | .addE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      if inI64 va ∧ inI64 vb ∧ inI64 (va + vb) then some (va + vb, e2) else none
  | .subE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      if inI64 va ∧ inI64 vb ∧ inI64 (va - vb) then some (va - vb, e2) else none
  | .eqE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (if va == vb then 1 else 0, e2)
  | .neE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (if va != vb then 1 else 0, e2)
  | .ltE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (if va < vb then 1 else 0, e2)
  | .leE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (if va ≤ vb then 1 else 0, e2)
  | .gtE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (if va > vb then 1 else 0, e2)
  | .geE a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (if va ≥ vb then 1 else 0, e2)
  | .andE a b => do
      let (va, e1) ← evalExpr cfg m err a
      if va == 0 then some (0, e1)
      else
        let (vb, e2) ← evalExpr cfg m e1 b
        some (if vb != 0 then 1 else 0, e2)
  | .orE a b => do
      let (va, e1) ← evalExpr cfg m err a
      if va != 0 then some (1, e1)
      else
        let (vb, e2) ← evalExpr cfg m e1 b
        some (if vb != 0 then 1 else 0, e2)
  | .iteE c t e => do
      let (vc, e1) ← evalExpr cfg m err c
      if vc != 0 then evalExpr cfg m e1 t else evalExpr cfg m e1 e
  | .rtAdd a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (fsaAdd va vb e2)
  | .rtSub a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      some (fsaSub va vb e2)
  | .rtAddCert a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      if cfg.strictArith then
        some (fsaAdd va vb e2)
      else
        fsaAddCertFast va vb e2
  | .rtSubCert a b => do
      let (va, e1) ← evalExpr cfg m err a
      let (vb, e2) ← evalExpr cfg m e1 b
      if cfg.strictArith then
        some (fsaSub va vb e2)
      else
        fsaSubCertFast va vb e2

def evalAssigns (cfg : CRuntimeCfg) (m : CMachine) (err : Int) : List CAssign → Option (CMachine × Int)
  | [] => some (m, err)
  | a :: rest => do
      let (v, e1) ← evalExpr cfg m err a.rhs
      evalAssigns cfg (setCVar m a.slot v) e1 rest

def evalInvList (cfg : CRuntimeCfg) (m : CMachine) (err : Int) : List CExpr → Option (Bool × Int)
  | [] => some (err == FSA_OK, err)
  | inv :: rest => do
      let (v, e1) ← evalExpr cfg m err inv
      if v == 0 then
        some (false, if e1 == FSA_OK then FSA_ERR_INVARIANT else e1)
      else if e1 != FSA_OK then
        some (false, e1)
      else
        evalInvList cfg m e1 rest

def evalInit (cfg : CRuntimeCfg) (cm : CModule) : Option (Int × CMachine) := do
  let (m1, e1) ← evalAssigns cfg zeroCMachine FSA_OK cm.initAssigns
  if e1 != FSA_OK then
    some (-e1, m1)
  else if cfg.checkInvariants then
    let (ok, e2) ← evalInvList cfg m1 FSA_OK cm.invariants
    if ok then some (FSA_OK, m1)
    else some (-(if e2 != FSA_OK then e2 else FSA_ERR_INVARIANT), m1)
  else
    some (FSA_OK, m1)

def evalGuard (cfg : CRuntimeCfg) (cm : CModule) (m : CMachine) (err : Int) (gidx : Nat) : Option (Bool × Int) :=
  match cm.guards[gidx]? with
  | none => some (false, err)
  | some g => do
      let (v, e1) ← evalExpr cfg m err g
      some (v != 0, e1)

def evalRunAction (cfg : CRuntimeCfg) (cm : CModule) (m : CMachine) (err : Int)
    (aidx nextSt : Nat) : Option (Bool × CMachine × Int) :=
  match cm.actions[aidx]? with
  | none => some (false, m, FSA_ERR_INVALID_ARG)
  | some stmts => do
      let (m1, e1) ← evalAssigns cfg m err stmts
      if e1 != FSA_OK then
        some (false, m1, e1)
      else
        let m2 := { m1 with state := nextSt }
        if cfg.checkInvariants then
          let (ok, e2) ← evalInvList cfg m2 e1 cm.invariants
          some (ok, m2, e2)
        else
          some (e1 == FSA_OK, m2, e1)

def evalBucketAux (cfg : CRuntimeCfg) (cm : CModule) (m : CMachine) (err : Int)
    (rlist : List Nat) (matchIdx : Int) (count : Nat) : Option (Int × Nat × Int) :=
  match rlist with
  | [] => some (matchIdx, count, err)
  | r :: rest =>
      let gidx := cm.ruleGidx.getD r 999999
      do
        let (ok, e1) ← evalGuard cfg cm m err gidx
        if ok then
          if cfg.checkConflicts then
            evalBucketAux cfg cm m e1 rest (Int.ofNat r) (count + 1)
          else
            some (Int.ofNat r, count + 1, e1)
        else
          evalBucketAux cfg cm m e1 rest matchIdx count

def lookupBucketId (cm : CModule) (st ev : Int) : Option Nat :=
  if 0 ≤ st ∧ st < Int.ofNat cm.numStates ∧ 0 ≤ ev ∧ ev < Int.ofNat cm.numEvents then
    let row := cm.seBkt.getD st.toNat []
    let bid := row.getD ev.toNat (-1)
    if bid ≥ 0 then some bid.toNat else none
  else none

def bucketSlice (cm : CModule) (bid : Nat) : List Nat :=
  let off := cm.bktOff.getD bid 0
  let len := cm.bktLen.getD bid 0
  (cm.bktRules.drop off).take len

def evalFire (cfg : CRuntimeCfg) (cm : CModule) (m : CMachine) (err : Int)
    (ev : Int) : Option (Bool × CMachine × Int × Int) := do
  let (matchIdx, count, e1) ←
    match lookupBucketId cm (Int.ofNat m.state) ev with
    | none => some (-1, 0, err)
    | some bid => evalBucketAux cfg cm m err (bucketSlice cm bid) (-1) 0
  if e1 != FSA_OK then
    some (false, m, -1, e1)
  else if cfg.checkConflicts then
    if count != 1 then
      some (false, m, -1, if count != 0 then FSA_ERR_CONFLICT else FSA_ERR_UNCOVERED)
    else
      let r := matchIdx.toNat
      let aidx := cm.ruleAidx.getD r 999999
      let toSt := cm.ruleToState.getD r 0
      let (ok, m', e2) ← evalRunAction cfg cm m e1 aidx toSt
      some (ok, m', matchIdx, e2)
  else
    if matchIdx < 0 then
      some (false, m, -1, FSA_ERR_UNCOVERED)
    else
      let r := matchIdx.toNat
      let aidx := cm.ruleAidx.getD r 999999
      let toSt := cm.ruleToState.getD r 0
      let (ok, m', e2) ← evalRunAction cfg cm m e1 aidx toSt
      some (ok, m', matchIdx, e2)

def evalNextDueMs (_cm : CModule) (_m : CMachine) : Int := -1

def evalAdvanceOne (m : CMachine) (err : Int) (atMs : Int) : Int × CMachine × Int :=
  if atMs < m.nowMs then
    (-1, m, FSA_ERR_NONMONOTONIC)
  else
    (0, { m with nowMs := atMs }, err)

def evalStepWs (cfg : CRuntimeCfg) (cm : CModule) (m : CMachine)
    (nowMs : Int) (ev : Int) (nargs : Int) : Option (Int × CMachine × Int) :=
  let normErr := fsaNormEventArgsZero ev (Int.ofNat cm.numEvents) cm.eventOrigin cm.eventNfields nargs
  if normErr != FSA_OK then
    some (-normErr, m, -1)
  else
    let saved := m
    let (advRc, m1, e1) := evalAdvanceOne m FSA_OK nowMs
    if advRc < 0 then
      let mFail := if cfg.atomicRollback then saved else m1
      some (-(if e1 != FSA_OK then e1 else FSA_ERR_INVALID_ARG), mFail, -1)
    else if ev ≥ 0 then
      do
        let (ok, m2, lastRule, e2) ← evalFire cfg cm m1 e1 ev
        if ok then
          some (FSA_OK, m2, lastRule)
        else
          let mFail := if cfg.atomicRollback then saved else m2
          some (-(if e2 != FSA_OK then e2 else FSA_ERR_INVALID_ARG), mFail, lastRule)
    else if cfg.checkInvariants then
      do
        let (ok, e2) ← evalInvList cfg m1 e1 cm.invariants
        if ok then some (FSA_OK, m1, -1)
        else
          let mFail := if cfg.atomicRollback then saved else m1
          some (-(if e2 != FSA_OK then e2 else FSA_ERR_INVALID_ARG), mFail, -1)
    else
      some (FSA_OK, m1, -1)

def evalTickOneWs (cfg : CRuntimeCfg) (_cm : CModule) (m : CMachine)
    (upToMs : Int) : Option (Int × CMachine × Int) :=
  let saved := m
  let (rc, m1, e1) := evalAdvanceOne m FSA_OK upToMs
  if rc < 0 then
    let mFail := if cfg.atomicRollback then saved else m1
    some (-(if e1 != FSA_OK then e1 else FSA_ERR_INVALID_ARG), mFail, -1)
  else
    some (rc, m1, -1)

/-- Generic state refinement relation for scalar timer-free modules. -/
def StateRel (numVars : Nat) (c : CMachine) (s : Snapshot) : Prop :=
  c.state = s.state ∧
  c.nowMs = s.now ∧
  s.timers = [] ∧
  inI64 c.nowMs ∧
  (∀ i, i < numVars → c.vars i = s.values.integers i ∧ inI64 (c.vars i))

/-- Finite sequence execution of C `step_ws`. -/
def evalTrace (cfg : CRuntimeCfg) (cm : CModule) :
    CMachine → List (Int × Int) → Option (List Int × CMachine)
  | m, [] => some ([], m)
  | m, (nowMs, ev) :: rest => do
      let (rc, m1, _) ← evalStepWs cfg cm m nowMs ev 0
      if rc != FSA_OK then
        some ([rc], m1)
      else
        let (rcs, mEnd) ← evalTrace cfg cm m1 rest
        some (rc :: rcs, mEnd)

/-- Finite sequence execution of IR `BatchMachine.dispatch`. -/
def irTrace (model : Model) :
    Snapshot → List (Int × Int) → Except Fault (List Batch × Snapshot)
  | s, [] => .ok ([], s)
  | s, (nowMs, ev) :: rest =>
      if ev < 0 then
        match BatchMachine.tick model s nowMs with
        | .error f => .error f
        | .ok b =>
          match irTrace model b.after rest with
          | .error f => .error f
          | .ok (bs, sEnd) => .ok (b :: bs, sEnd)
      else
        match BatchMachine.dispatch model s ev.toNat zeroValues nowMs with
        | .error f => .error f
        | .ok b =>
          match irTrace model b.after rest with
          | .error f => .error f
          | .ok (bs, sEnd) => .ok (b :: bs, sEnd)

theorem work_preserves_now :
    ∀ (actions : List Action) (snap : Snapshot) (fields : Values) (out : List Message)
      (snap' : Snapshot) (out' : List Message),
      TypedMachine.work actions snap fields out = .ok (snap', out') →
      snap'.now = snap.now := by
  intro actions
  induction actions with
  | nil =>
      intro snap fields out snap' out' h
      cases h
      rfl
  | cons a rest ih =>
      intro snap fields out snap' out' h
      cases a with
      | assign k slot expr =>
          simp only [TypedMachine.work] at h
          exact ih { snap with values := setValue k slot (TypedMachine.eval snap fields expr) snap.values } fields out snap' out' h
      | emit name fexprs =>
          simp only [TypedMachine.work] at h
          exact ih snap fields (out ++ _) snap' out' h
      | cancel timer =>
          simp only [TypedMachine.work, TypedMachine.cancelTimer] at h
          exact ih { snap with timers := List.filter (fun te => te.timer != timer) snap.timers } fields out snap' out' h
      | arm timer delayExpr =>
          simp only [TypedMachine.work, TypedMachine.armTimer] at h
          by_cases hdelay : TypedMachine.eval snap fields delayExpr ≤ 0
          · simp [hdelay] at h
          · simp [hdelay] at h
            exact ih
              { snap with timers := List.filter (fun te => te.timer != timer) snap.timers ++ [{ timer := timer, due := snap.now + TypedMachine.eval snap fields delayExpr }] }
              fields out snap' out' h

theorem advance_no_timers_eq (model : Model) (s : Snapshot) (limit : Int)
    (ht : s.timers = []) (hle : s.now ≤ limit) :
    BatchMachine.advance model s limit = .ok { after := { s with now := limit }, trace := [] } := by
  have hnotlt : ¬ limit < s.now := by omega
  have hnext : TypedMachine.nextTimer s = none := by
    simp [TypedMachine.nextTimer, ht]
  unfold BatchMachine.advance
  simp only [hnotlt, ↓reduceDIte]
  rw [dite_eq_left (by simp [TimerRank.WellTimed, ht])]
  unfold BatchMachine.advanceAux
  split <;> simp_all

theorem dispatch_no_timers_now (model : Model) (s : Snapshot) (ev : Int) (nowMs : Int)
    (ht : s.timers = []) (hle : s.now ≤ nowMs) (b : Batch)
    (h : if ev < 0 then BatchMachine.tick model s nowMs = .ok b
         else BatchMachine.dispatch model s ev.toNat zeroValues nowMs = .ok b) :
    b.after.now = nowMs := by
  have hadv := advance_no_timers_eq model s nowMs ht hle
  by_cases hneg : ev < 0
  · simp only [hneg, ↓reduceIte] at h
    unfold BatchMachine.tick at h
    rw [hadv] at h
    dsimp only at h
    split at h
    · cases h; rfl
    · contradiction
  · simp only [hneg, ↓reduceIte] at h
    unfold BatchMachine.dispatch at h
    split at h
    · contradiction
    · rw [hadv] at h
      dsimp only at h
      split at h
      · contradiction
      · rename_i tr htr
        cases h
        have hnext : TypedMachine.nextTimer { s with now := nowMs } = none := by
          simp [TypedMachine.nextTimer, ht]
        have hnotlt : ¬ nowMs < nowMs := by omega
        unfold TypedMachine.external at htr
        simp only [hnotlt, ↓reduceIte, hnext] at htr
        split at htr
        · contradiction
        · unfold TypedMachine.fire at htr
          cases h_en : TypedMachine.enabled model { s with now := nowMs } ev.toNat zeroValues with
          | nil => simp [h_en] at htr
          | cons r rest =>
              cases rest with
              | cons r2 rest2 => simp [h_en] at htr
              | nil =>
                  simp only [h_en] at htr
                  unfold TypedMachine.runRule at htr
                  cases hwk : TypedMachine.work r.actions (TypedMachine.withoutFiring { s with now := nowMs } none) zeroValues [] with
                  | error f => simp [hwk] at htr
                  | ok pair =>
                      simp only [hwk] at htr
                      by_cases hih :
                          TypedMachine.invariantsHold model
                            { pair.1 with state := r.target } = true
                      · simp only [hih, ↓reduceIte] at htr
                        cases htr
                        exact work_preserves_now _ _ _ _ _ _ hwk
                      · simp only [hih, ↓reduceIte] at htr
                        contradiction

/-- Generic finite-trace refinement by induction from single-step refinement. -/
theorem trace_refines_of_step
    (cfg : CRuntimeCfg) (cm : CModule) (model : Model)
    (declaredStates declaredTimers : List Nat) (numVars : Nat)
    (hstep : ∀ (c : CMachine) (s : Snapshot) (nowMs ev : Int),
      StateRel numVars c s →
      BatchTotality.Admitted model declaredStates declaredTimers s →
      inI64 nowMs →
      s.now ≤ nowMs →
      (ev = -1 ∨ (0 ≤ ev ∧ ev.toNat ∈ model.externalEvents)) →
      ∃ rc c' b,
        evalStepWs cfg cm c nowMs ev 0 =
          some (rc, c', (b.trace.getLast?.map (fun t => Int.ofNat t.rule)).getD (-1)) ∧
        (if ev < 0 then BatchMachine.tick model s nowMs = .ok b
         else BatchMachine.dispatch model s ev.toNat zeroValues nowMs = .ok b) ∧
        rc = FSA_OK ∧
        StateRel numVars c' b.after ∧
        BatchTotality.Admitted model declaredStates declaredTimers b.after) :
    ∀ (events : List (Int × Int)) (c : CMachine) (s : Snapshot),
      StateRel numVars c s →
      BatchTotality.Admitted model declaredStates declaredTimers s →
      (events.all (fun p =>
        decide (inI64 p.1) && decide (p.2 = -1 ∨ (0 ≤ p.2 ∧ p.2.toNat ∈ model.externalEvents)))) = true →
      List.Pairwise (fun a b => a ≤ b) (s.now :: events.map Prod.fst) →
      ∃ rcs c' bs s',
        evalTrace cfg cm c events = some (rcs, c') ∧
        irTrace model s events = .ok (bs, s') ∧
        rcs.all (fun r => r == FSA_OK) = true ∧
        StateRel numVars c' s' ∧
        BatchTotality.Admitted model declaredStates declaredTimers s' := by
  intro events
  induction events with
  | nil =>
      intro c s hrel hadm _ _
      exact ⟨[], c, [], s, rfl, rfl, rfl, hrel, hadm⟩
  | cons hd tl ih =>
      intro c s hrel hadm hok hpw
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [List.map_cons, List.pairwise_cons] at hpw
      have hle : s.now ≤ hd.1 := hpw.1 hd.1 (List.mem_cons_self ..)
      have ⟨rc, c1, b, hcev, hir, hrc, hrel1, hadm1⟩ :=
        hstep c s hd.1 hd.2 hrel hadm hok.1.1 hle hok.1.2
      have hbnow : b.after.now = hd.1 :=
        dispatch_no_timers_now model s hd.2 hd.1 hrel.2.2.1 hle b hir
      have hpw_tl : List.Pairwise (fun a b => a ≤ b) (b.after.now :: tl.map Prod.fst) := by
        rw [hbnow]
        exact List.pairwise_cons.mpr hpw.2
      have ⟨rcs, cEnd, bs, sEnd, hct, hirt, hrcs, hrelEnd, hadmEnd⟩ :=
        ih c1 b.after hrel1 hadm1 hok.2 hpw_tl
      refine ⟨rc :: rcs, cEnd, b :: bs, sEnd, ?_, ?_, ?_, hrelEnd, hadmEnd⟩
      · unfold evalTrace
        rw [hcev, hrc]
        simp [FSA_OK, hct]
      · by_cases hneg : hd.2 < 0
        · simp only [hneg, ↓reduceIte] at hir
          simp [irTrace, hneg, hir, hirt]
        · simp only [hneg, ↓reduceIte] at hir
          simp [irTrace, hneg, hir, hirt]
      · simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hrc, List.all_eq_true.mp hrcs |> fun hf => List.all_eq_true.mpr hf⟩

end FormalSpecAgent.TVCore
