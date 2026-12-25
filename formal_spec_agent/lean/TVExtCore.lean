import Foundation
import ValueOps
import TypedIR
import TypedMachine
import BatchMachine
import BatchTotality
import TVRuntime

/- Generic c99-lib-v1 extended EFSM semantics for modules with byte variables,
   event fields, emit buffers, commit-before-emit discipline, guard memoization,
   and shared pure helpers. No protocol-specific logic. -/
namespace FormalSpecAgent.TVExtCore

open FormalSpecAgent
open FormalSpecAgent.TVRuntime
open FormalSpecAgent.TypedIR
open FormalSpecAgent.TypedMachine
open FormalSpecAgent.BatchMachine

inductive CExtVal where
  | int (v : Int)
  | bytes (bs : Bytes)
  deriving DecidableEq, Repr

structure CEmit where
  msgId : Nat
  fields : List CExtVal
  deriving DecidableEq, Repr

structure CExtRuntimeCfg where
  strictArith : Bool
  checkConflicts : Bool
  atomicRollback : Bool
  checkInvariants : Bool
  deriving DecidableEq, Repr

structure CExtMachine where
  state : Nat
  nowMs : Int
  svars : Nat → Int
  bvars : Nat → Bytes
  active : Nat → Bool := fun _ => false
  due : Nat → Int := fun _ => 0

def setExtSVar (m : CExtMachine) (slot : Nat) (val : Int) : CExtMachine :=
  { m with svars := fun i => if i = slot then val else m.svars i }

def setExtBVar (m : CExtMachine) (slot : Nat) (bs : Bytes) : CExtMachine :=
  { m with bvars := fun i => if i = slot then bs else m.bvars i }

def setExtActive (m : CExtMachine) (ti : Nat) (flag : Bool) : CExtMachine :=
  { m with active := fun i => if i = ti then flag else m.active i }

def setExtTimer (m : CExtMachine) (ti : Nat) (flag : Bool) (dueMs : Int) : CExtMachine :=
  { m with
    active := fun i => if i = ti then flag else m.active i,
    due := fun i => if i = ti then dueMs else m.due i }

def zeroCExtMachine : CExtMachine :=
  { state := 0, nowMs := 0, svars := fun _ => 0, bvars := fun _ => [],
    active := fun _ => false, due := fun _ => 0 }

/-- Execution environment during one action / guard evaluation: event args + local temporaries. -/
structure CExtEnv where
  evInt : Nat → Int
  evBytes : Nat → Bytes
  locInt : Nat → Int
  locBytes : Nat → Bytes

def setLocInt (env : CExtEnv) (id : Nat) (v : Int) : CExtEnv :=
  { env with locInt := fun i => if i = id then v else env.locInt i }

def setLocBytes (env : CExtEnv) (id : Nat) (bs : Bytes) : CExtEnv :=
  { env with locBytes := fun i => if i = id then bs else env.locBytes i }

mutual
  inductive CExtIExpr where
    | litInt (v : Int)
    | stateVar (slot : Nat)
    | evInt (slot : Nat)
    | locInt (id : Nat)
    | bytesLen (b : CExtBExpr)
    | notE (a : CExtIExpr)
    | negE (a : CExtIExpr)
    | addE (a b : CExtIExpr)
    | subE (a b : CExtIExpr)
    | eqE (a b : CExtIExpr)
    | neE (a b : CExtIExpr)
    | ltE (a b : CExtIExpr)
    | leE (a b : CExtIExpr)
    | gtE (a b : CExtIExpr)
    | geE (a b : CExtIExpr)
    | andE (a b : CExtIExpr)
    | orE (a b : CExtIExpr)
    | iteE (c t e : CExtIExpr)
    | sliceEq (a b : CExtBExpr)
    | rtAdd (a b : CExtIExpr)
    | rtSub (a b : CExtIExpr)
    | rtAddCert (a b : CExtIExpr)
    | rtSubCert (a b : CExtIExpr)
    | rtLenCap (a : CExtIExpr)
    | rtCsumv (parts : List CExtBExpr)
    | memoI (slot : Nat) (body : CExtIExpr)
    deriving Repr

  inductive CExtBExpr where
    | litBytes (bs : Bytes)
    | bvar (slot : Nat)
    | evBytes (slot : Nat)
    | locBytes (id : Nat)
    | iteB (c : CExtIExpr) (t e : CExtBExpr)
    | rtSlice (a : CExtBExpr) (off cnt : CExtIExpr)
    | rtConcatv (parts : List CExtBExpr)
    | pack8 (a : CExtIExpr)
    | pack16 (a : CExtIExpr)
    | pack32 (a : CExtIExpr)
    | packParts (elems : List (CExtIExpr × Nat))
    deriving Repr
end

/-- Value-kind tag matching `enum fsa_kind` in `fsa_lib_runtime.h`. -/
def KIND_INT : Nat := 0
def KIND_BOOL : Nat := 1
def KIND_SEQ32 : Nat := 2
def KIND_BYTES : Nat := 3
def KIND_STRING : Nat := 4

inductive CExtFieldExpr where
  | iVal (e : CExtIExpr)
  | bVal (e : CExtBExpr)
  deriving Repr

inductive CExtStmt where
  | assignSVar (slot : Nat) (rhs : CExtIExpr)
  | assignBVar (slot : Nat) (rhs : CExtBExpr)
  | letInt (id : Nat) (rhs : CExtIExpr)
  | letBytes (id : Nat) (rhs : CExtBExpr)
  | pushEmit (msgId : Nat) (fields : List CExtFieldExpr)
  | armTimer (ti : Nat) (delay : CExtIExpr)
  | cancelTimer (ti : Nat)
  deriving Repr

structure CExtModule where
  numStates : Nat
  numSVars : Nat
  numBVars : Nat
  numEvents : Nat
  numMessages : Nat
  numRules : Nat
  byteCap : Nat
  bvarCaps : List Nat
  eventOrigin : List Nat
  eventNfields : List Nat
  eventKinds : List (List Nat)
  commitBeforeEmit : Bool
  invariants : List CExtIExpr
  guards : List CExtIExpr
  actions : List (List CExtStmt)
  ruleGidx : List Nat
  ruleAidx : List Nat
  ruleToState : List Nat
  bktRules : List Nat
  bktOff : List Nat
  bktLen : List Nat
  seBkt : List (List Int)
  numTimers : Nat := 0
  timerEvents : List Nat := []
  timerNames : List String := []
  dueGtStrict : Bool := true
  tieBreakLt : Bool := true
  maxTimerSteps : Nat := 4096
  expiringCancelsActive : Bool := true
  deriving Repr

/-- Guard memoization cache state (`valid` mask + cached `Int` values). -/
structure MemoState where
  valid : Nat → Bool
  vals : Nat → Int

def emptyMemo : MemoState := { valid := fun _ => false, vals := fun _ => 0 }

def setMemo (ms : MemoState) (slot : Nat) (v : Int) : MemoState :=
  { valid := fun i => if i = slot then true else ms.valid i,
    vals := fun i => if i = slot then v else ms.vals i }

def evalPackElems (evalI : CExtIExpr → Option (Int × Int)) :
    List (CExtIExpr × Nat) → Option (Bytes × Int)
  | [] => some ([], FSA_OK)
  | (e, shift) :: rest => do
      let (ve, _) ← evalI e
      if 0 ≤ ve then
        let (tl, _) ← evalPackElems evalI rest
        some (fsaByteExtract ve shift :: tl, FSA_OK)
      else
        none

mutual
  def evalExtI (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (e : CExtIExpr) : Option (Int × Int) :=
    match e with
    | .litInt v => some (v, err)
    | .stateVar slot => some (m.svars slot, err)
    | .evInt slot => some (env.evInt slot, err)
    | .locInt id => some (env.locInt id, err)
    | .bytesLen b => do
        let (bs, e1) ← evalExtB cfg byteCap m env err b
        some (Int.ofNat bs.length, e1)
    | .notE a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (if va == 0 then 1 else 0, e1)
    | .negE a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if inI64 (-va) then some (-va, e1) else none
    | .addE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if inI64 va ∧ inI64 vb ∧ inI64 (va + vb) then some (va + vb, e2) else none
    | .subE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if inI64 va ∧ inI64 vb ∧ inI64 (va - vb) then some (va - vb, e2) else none
    | .eqE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va == vb then 1 else 0, e2)
    | .neE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va != vb then 1 else 0, e2)
    | .ltE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va < vb then 1 else 0, e2)
    | .leE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va ≤ vb then 1 else 0, e2)
    | .gtE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va > vb then 1 else 0, e2)
    | .geE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va ≥ vb then 1 else 0, e2)
    | .andE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if va == 0 then some (0, e1)
        else
          let (vb, e2) ← evalExtI cfg byteCap m env e1 b
          some (if vb != 0 then 1 else 0, e2)
    | .orE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if va != 0 then some (1, e1)
        else
          let (vb, e2) ← evalExtI cfg byteCap m env e1 b
          some (if vb != 0 then 1 else 0, e2)
    | .iteE c t f => do
        let (vc, e1) ← evalExtI cfg byteCap m env err c
        if vc != 0 then evalExtI cfg byteCap m env e1 t else evalExtI cfg byteCap m env e1 f
    | .sliceEq a b => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        let (bb, e2) ← evalExtB cfg byteCap m env e1 b
        some (if fsaSliceEq ba bb then 1 else 0, e2)
    | .rtAdd a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaAdd va vb e2)
    | .rtSub a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaSub va vb e2)
    | .rtAddCert a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if cfg.strictArith then some (fsaAdd va vb e2) else fsaAddCertFast va vb e2
    | .rtSubCert a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if cfg.strictArith then some (fsaSub va vb e2) else fsaSubCertFast va vb e2
    | .rtLenCap a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaLenCap byteCap va e1)
    | .rtCsumv parts => do
        let (ps, e1) ← evalExtBList cfg byteCap m env err parts
        some (fsaChecksum16v byteCap ps e1)
    | .memoI _ body => evalExtI cfg byteCap m env err body

  def evalExtB (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (e : CExtBExpr) : Option (Bytes × Int) :=
    match e with
    | .litBytes bs => some (bs, err)
    | .bvar slot => some (m.bvars slot, err)
    | .evBytes slot => some (env.evBytes slot, err)
    | .locBytes id => some (env.locBytes id, err)
    | .iteB c t f => do
        let (vc, e1) ← evalExtI cfg byteCap m env err c
        if vc != 0 then evalExtB cfg byteCap m env e1 t else evalExtB cfg byteCap m env e1 f
    | .rtSlice a off cnt => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        let (vo, e2) ← evalExtI cfg byteCap m env e1 off
        let (vc, e3) ← evalExtI cfg byteCap m env e2 cnt
        some (fsaSliceSub byteCap ba vo vc e3)
    | .rtConcatv parts => do
        let (ps, e1) ← evalExtBList cfg byteCap m env err parts
        some (fsaConcatv byteCap ps e1)
    | .pack8 a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if 0 ≤ va then some (fsaPack8 va, e1) else none
    | .pack16 a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if 0 ≤ va then some (fsaPack16 va, e1) else none
    | .pack32 a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if 0 ≤ va then some (fsaPack32 va, e1) else none
    | .packParts elems =>
        evalExtPackList cfg byteCap m env err elems

  def evalExtPackList (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (elems : List (CExtIExpr × Nat)) : Option (Bytes × Int) :=
    match elems with
    | [] => some ([], err)
    | (ei, sh) :: rest => do
        let (ve, e1) ← evalExtI cfg byteCap m env err ei
        if 0 ≤ ve then
          let (tl, e2) ← evalExtPackList cfg byteCap m env e1 rest
          some (fsaByteExtract ve sh :: tl, e2)
        else
          none

  def evalExtBList (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (parts : List CExtBExpr) : Option (List Bytes × Int) :=
    match parts with
    | [] => some ([], err)
    | hd :: tl => do
        let (bh, e1) ← evalExtB cfg byteCap m env err hd
        let (bt, e2) ← evalExtBList cfg byteCap m env e1 tl
        some (bh :: bt, e2)
end

/-- Soundness of pure guard memoization: a valid cached entry equals fresh evaluation when `err = FSA_OK`. -/
theorem evalExtMemo_sound (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
    (ms : MemoState) (slot : Nat) (body : CExtIExpr)
    (hvalid : ms.valid slot = true → evalExtI cfg byteCap m env FSA_OK body = some (ms.vals slot, FSA_OK))
    (hmem : ms.valid slot = true) :
    evalExtI cfg byteCap m env FSA_OK (.memoI slot body) = some (ms.vals slot, FSA_OK) := by
  simpa [evalExtI] using hvalid hmem

def evalExtFields (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
    (err : Int) : List CExtFieldExpr → Option (List CExtVal × Int)
  | [] => some ([], err)
  | .iVal e :: rest => do
      let (v, e1) ← evalExtI cfg byteCap m env err e
      let (tl, e2) ← evalExtFields cfg byteCap m env e1 rest
      some (.int v :: tl, e2)
  | .bVal e :: rest => do
      let (bs, e1) ← evalExtB cfg byteCap m env err e
      let (tl, e2) ← evalExtFields cfg byteCap m env e1 rest
      some (.bytes bs :: tl, e2)

def evalExtStmts (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (emits : List CEmit) (err : Int) : List CExtStmt → Option (CExtMachine × List CEmit × Int)
  | [] => some (m, emits, err)
  | .assignSVar slot rhs :: rest => do
      let (v, e1) ← evalExtI cfg cm.byteCap m env err rhs
      evalExtStmts cfg cm (setExtSVar m slot v) env emits e1 rest
  | .assignBVar slot rhs :: rest => do
      let (bs, e1) ← evalExtB cfg cm.byteCap m env err rhs
      let cap := cm.bvarCaps.getD slot 0
      let (bs', e2) := fsaAssignBvar cap (m.bvars slot) bs e1
      evalExtStmts cfg cm (setExtBVar m slot bs') env emits e2 rest
  | .letInt id rhs :: rest => do
      let (v, e1) ← evalExtI cfg cm.byteCap m env err rhs
      evalExtStmts cfg cm m (setLocInt env id v) emits e1 rest
  | .letBytes id rhs :: rest => do
      let (bs, e1) ← evalExtB cfg cm.byteCap m env err rhs
      evalExtStmts cfg cm m (setLocBytes env id bs) emits e1 rest
  | .pushEmit msgId fields :: rest => do
      if err ≠ FSA_OK then
        evalExtStmts cfg cm m env emits err rest
      else
        let (fs, e1) ← evalExtFields cfg cm.byteCap m env err fields
        if e1 ≠ FSA_OK then
          evalExtStmts cfg cm m env emits e1 rest
        else
          evalExtStmts cfg cm m env (emits ++ [{ msgId := msgId, fields := fs }]) e1 rest
  | .armTimer ti delay :: rest => do
      let (vd, e1) ← evalExtI cfg cm.byteCap m env err delay
      let (act', due', e2) := fsaArmTimerVal m.nowMs vd e1 (m.active ti) (m.due ti)
      evalExtStmts cfg cm (setExtTimer m ti act' due') env emits e2 rest
  | .cancelTimer ti :: rest =>
      evalExtStmts cfg cm (setExtActive m ti false) env emits err rest

def evalExtInvs (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
    (err : Int) : List CExtIExpr → Option (Bool × Int)
  | [] => some (err == FSA_OK, err)
  | inv :: rest => do
      let (v, e1) ← evalExtI cfg byteCap m env err inv
      if v == 0 then
        some (false, if e1 == FSA_OK then FSA_ERR_INVARIANT else e1)
      else if e1 != FSA_OK then
        some (false, e1)
      else
        evalExtInvs cfg byteCap m env e1 rest

def evalExtGuard (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (err : Int) (gidx : Nat) : Option (Bool × Int) :=
  match cm.guards[gidx]? with
  | none => some (false, err)
  | some g => do
      let (v, e1) ← evalExtI cfg cm.byteCap m env err g
      some (v != 0, e1)

def emptyEnv : CExtEnv :=
  { evInt := fun _ => 0, evBytes := fun _ => [], locInt := fun _ => 0, locBytes := fun _ => [] }

/-- Mirrors `<pfx>_run_action` with explicit `commitBeforeEmit` discipline.
    When `commitBeforeEmit = true`, pending emits are flushed strictly after error and
    invariant checks succeed; on failure the emitted list is guaranteed `[]`. -/
def evalExtRunAction (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (err : Int) (aidx nextSt : Nat) : Option (Bool × CExtMachine × List CEmit × Int) :=
  match cm.actions[aidx]? with
  | none => some (false, m, [], FSA_ERR_INVALID_ARG)
  | some stmts => do
      let (m1, pending, e1) ← evalExtStmts cfg cm m env [] err stmts
      let flushedOnFail := if cm.commitBeforeEmit then [] else pending
      if e1 != FSA_OK then
        some (false, m1, flushedOnFail, e1)
      else
        let m2 := { m1 with state := nextSt }
        if cfg.checkInvariants then
          let (okInv, e2) ← evalExtInvs cfg cm.byteCap m2 emptyEnv e1 cm.invariants
          if !okInv then
            some (false, m2, flushedOnFail, e2)
          else
            some (true, m2, pending, e2)
        else
          some (true, m2, pending, e1)

/-- Generic structural commit-before-emit theorem:
    if `commitBeforeEmit = true`, any failing `evalExtRunAction` releases zero external emits. -/
theorem commit_before_emit_empty_on_err (cfg : CExtRuntimeCfg) (cm : CExtModule)
    (m m' : CExtMachine) (env : CExtEnv) (err err' : Int) (aidx nextSt : Nat) (emits : List CEmit)
    (hcbe : cm.commitBeforeEmit = true)
    (hrun : evalExtRunAction cfg cm m env err aidx nextSt = some (false, m', emits, err')) :
    emits = [] := by
  unfold evalExtRunAction at hrun
  cases hact : cm.actions[aidx]? with
  | none =>
      simp only [hact, Option.some.injEq, Prod.mk.injEq] at hrun
      exact hrun.2.2.1.symm
  | some stmts =>
      simp only [hact, hcbe, ↓reduceIte, bind, Option.bind] at hrun
      cases hst : evalExtStmts cfg cm m env [] err stmts with
      | none => simp [hst] at hrun
      | some res =>
          rcases res with ⟨m1, pending, e1⟩
          simp only [hst] at hrun
          split at hrun
          · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.2.1.symm
          · split at hrun
            · cases hinv : evalExtInvs cfg cm.byteCap { m1 with state := nextSt } emptyEnv e1 cm.invariants with
              | none => simp [hinv] at hrun
              | some ires =>
                  rcases ires with ⟨okInv, e2⟩
                  simp only [hinv] at hrun
                  split at hrun
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
                    exact hrun.2.2.1.symm
                  · simp at hrun
            · simp at hrun

def evalExtBucketAux (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (err : Int) (rlist : List Nat) (matchIdx count : Int) : Option (Int × Int × Int) :=
  match rlist with
  | [] => some (matchIdx, count, err)
  | r :: rest => do
      let gidx := cm.ruleGidx.getD r 0
      let (hit, e1) ← evalExtGuard cfg cm m env err gidx
      if hit then
        if cfg.checkConflicts then
          evalExtBucketAux cfg cm m env e1 rest (Int.ofNat r) (count + 1)
        else
          some (Int.ofNat r, count, e1)
      else
        evalExtBucketAux cfg cm m env e1 rest matchIdx count

def evalExtFire (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (event : Int) (err : Int) : Option (Bool × CExtMachine × List CEmit × Int × Int) :=
  if m.state < cm.numStates ∧ event ≥ 0 ∧ event < Int.ofNat cm.numEvents then
    let row := cm.seBkt.getD m.state []
    let bid := row.getD event.toNat (-1)
    if bid ≥ 0 then do
      let off := cm.bktOff.getD bid.toNat 0
      let len := cm.bktLen.getD bid.toNat 0
      let rlist := (cm.bktRules.drop off).take len
      let (matchIdx, count, e1) ← evalExtBucketAux cfg cm m env err rlist (-1) 0
      if e1 != FSA_OK then
        some (false, m, [], -1, e1)
      else if cfg.checkConflicts then
        if count != 1 then
          some (false, m, [], -1, if count != 0 then FSA_ERR_CONFLICT else FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
      else
        if matchIdx < 0 then
          some (false, m, [], -1, FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
    else if cfg.checkConflicts then
      some (false, m, [], -1, FSA_ERR_UNCOVERED)
    else
      some (false, m, [], -1, FSA_ERR_UNCOVERED)
  else
    some (false, m, [], -1, FSA_ERR_UNCOVERED)

/-- Mirrors `fsa_norm_event_args` for timer-free extended modules with `int`/`bytes` event fields. -/
def fsaNormExtEventArgs (cm : CExtModule) (event : Int) (args : List CExtVal) : Int :=
  if event ≥ 0 then
    if event ≥ Int.ofNat cm.numEvents ∨
       cm.eventOrigin.getD event.toNat 1 ≠ 0 ∨
       args.length ≠ cm.eventNfields.getD event.toNat (args.length + 1) then
      FSA_ERR_INVALID_ARG
    else
      let krow := cm.eventKinds.getD event.toNat []
      let rec chk : List Nat → List CExtVal → Int
        | [], [] => FSA_OK
        | k :: ks, v :: vs =>
            match k, v with
            | 0, .int _ => chk ks vs
            | 1, .int x => if x == 0 ∨ x == 1 then chk ks vs else FSA_ERR_INVALID_ARG
            | 2, .int x => if 0 ≤ x ∧ x < 4294967296 then chk ks vs else FSA_ERR_INVALID_ARG
            | 3, .bytes bs => if bs.length > cm.byteCap then FSA_ERR_BYTE_CAP else chk ks vs
            | _, _ => FSA_ERR_INVALID_ARG
        | _, _ => FSA_ERR_INVALID_ARG
      chk krow args
  else if args.length ≠ 0 then
    FSA_ERR_INVALID_ARG
  else
    FSA_OK

def argsToEnv (args : List CExtVal) : CExtEnv :=
  { evInt := fun i => match args[i]? with | some (.int v) => v | _ => 0,
    evBytes := fun i => match args[i]? with | some (.bytes bs) => bs | _ => [],
    locInt := fun _ => 0,
    locBytes := fun _ => [] }

/-- Mirrors `<pfx>_step_ws` for timer-free extended modules.
    Returns `(rc, c', emits, lastRule)`. -/
def evalExtStepWs (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (nowMs event : Int) (args : List CExtVal) : Option (Int × CExtMachine × List CEmit × Int) :=
  let nerr := fsaNormExtEventArgs cm event args
  if nerr != FSA_OK then
    some (-nerr, c, [], -1)
  else if nowMs < c.nowMs then
    some (-FSA_ERR_NONMONOTONIC, c, [], -1)
  else
    let c1 := { c with nowMs := nowMs }
    let env := argsToEnv args
    if event ≥ 0 then do
      let (okF, c2, emits, lastRule, errF) ← evalExtFire cfg cm c1 env event FSA_OK
      if okF then
        some (FSA_OK, c2, emits, lastRule)
      else
        let cOut := if cfg.atomicRollback then c else c2
        some (if errF != FSA_OK then -errF else -FSA_ERR_INVALID_ARG, cOut, emits, lastRule)
    else if cfg.checkInvariants then do
      let (okI, errI) ← evalExtInvs cfg cm.byteCap c1 emptyEnv FSA_OK cm.invariants
      if okI then
        some (FSA_OK, c1, [], -1)
      else
        let cOut := if cfg.atomicRollback then c else c1
        some (if errI != FSA_OK then -errI else -FSA_ERR_INVALID_ARG, cOut, [], -1)
    else
      some (FSA_OK, c1, [], -1)

def evalExtTickOneWs (cfg : CExtRuntimeCfg) (_cm : CExtModule) (c : CExtMachine)
    (upToMs : Int) : Option (Int × CExtMachine × Int) :=
  if upToMs < c.nowMs then
    let cOut := if cfg.atomicRollback then c else c
    some (-FSA_ERR_NONMONOTONIC, cOut, -1)
  else
    some (0, { c with nowMs := upToMs }, -1)

/-- State refinement relation covering state enum, clock, bounded scalar slots, and bounded byte slots. -/
def ExtStateRel (numSVars numBVars : Nat) (bvarCaps : List Nat) (c : CExtMachine) (s : Snapshot) : Prop :=
  c.state = s.state ∧
  c.nowMs = s.now ∧
  inI64 c.nowMs ∧
  s.timers = [] ∧
  (∀ i, i < numSVars → c.svars i = s.values.integers i ∧ inI64 (c.svars i)) ∧
  (∀ i, i < numBVars → c.bvars i = s.values.buffers i ∧ (c.bvars i).length ≤ bvarCaps.getD i 0)

/-- Compare a C emitted message against an IR `TypedMachine.Message`. -/
def fieldMatchesIR (ce : CExtVal) (fv : TypedMachine.FieldValue) : Prop :=
  match ce, fv with
  | .int v, ⟨_, .integer, iv⟩ => v = iv
  | .bytes bs, ⟨_, .octets, bv⟩ => bs = bv
  | _, _ => False

def emitMatchesIR (ce : CEmit) (ie : TypedMachine.Message) : Prop :=
  ce.msgId = ie.name ∧
  ce.fields.length = ie.fields.length ∧
  ∀ idx, idx < ce.fields.length →
    match ce.fields[idx]?, ie.fields[idx]? with
    | some cv, some fv => fieldMatchesIR cv fv
    | _, _ => False

/-! ### Timed extended EFSM semantics (`next_due_ms`, `fire` with expiring, `advance_one`, `advance`, `step_ws`, `tick_one_ws`) -/

def evalExtPickNextTimer (cm : CExtModule) (c : CExtMachine) (useTieBreak : Bool) : Int :=
  (List.range cm.numTimers).foldl (fun best i =>
    if c.active i then
      if best < 0 then
        Int.ofNat i
      else
        let b := best.toNat
        if c.due i < c.due b then
          Int.ofNat i
        else if useTieBreak && c.due i == c.due b then
          let ni := cm.timerNames.getD i ""
          let nb := cm.timerNames.getD b ""
          let wins := if cm.tieBreakLt then (ni < nb) else (ni > nb)
          if wins then Int.ofNat i else best
        else
          best
    else
      best) (-1)

def evalExtNextDueMs (cm : CExtModule) (c : CExtMachine) : Int :=
  let next := evalExtPickNextTimer cm c false
  if next ≥ 0 then c.due next.toNat else -1

def evalExtFireTimed (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (event expiring : Int) (err : Int) : Option (Bool × CExtMachine × List CEmit × Int × Int) :=
  if m.state < cm.numStates ∧ event ≥ 0 ∧ event < Int.ofNat cm.numEvents then
    let row := cm.seBkt.getD m.state []
    let bid := row.getD event.toNat (-1)
    if bid ≥ 0 then do
      let off := cm.bktOff.getD bid.toNat 0
      let len := cm.bktLen.getD bid.toNat 0
      let rlist := (cm.bktRules.drop off).take len
      let (matchIdx, count, e1) ← evalExtBucketAux cfg cm m env err rlist (-1) 0
      if e1 != FSA_OK then
        some (false, m, [], -1, e1)
      else if cfg.checkConflicts then
        if count != 1 then
          some (false, m, [], -1, if count != 0 then FSA_ERR_CONFLICT else FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let m0 := if expiring ≥ 0 && cm.expiringCancelsActive then setExtActive m expiring.toNat false else m
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m0 env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
      else
        if matchIdx < 0 then
          some (false, m, [], -1, FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let m0 := if expiring ≥ 0 && cm.expiringCancelsActive then setExtActive m expiring.toNat false else m
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m0 env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
    else
      some (false, m, [], -1, FSA_ERR_UNCOVERED)
  else
    some (false, m, [], -1, FSA_ERR_UNCOVERED)

/-- Mirrors `<pfx>_advance_one`. Returns `(rc, c', emits, lastRule, err)`.
    `rc = 1`: fired a timer; `rc = 0`: reached `atMs` with no due timer; `rc = -1`: error. -/
def evalExtAdvanceOne (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (atMs : Int) : Option (Int × CExtMachine × List CEmit × Int × Int) :=
  if atMs < c.nowMs then
    some (-1, c, [], -1, FSA_ERR_NONMONOTONIC)
  else
    let next := evalExtPickNextTimer cm c true
    let notDue := if cm.dueGtStrict then c.due next.toNat > atMs else c.due next.toNat ≥ atMs
    if next < 0 || notDue then
      some (0, { c with nowMs := atMs }, [], -1, FSA_OK)
    else do
      let c1 := { c with nowMs := c.due next.toNat }
      let evId := Int.ofNat (cm.timerEvents.getD next.toNat 0)
      let (okF, c2, emits, lastRule, errF) ← evalExtFireTimed cfg cm c1 emptyEnv evId next FSA_OK
      if okF then
        some (1, c2, emits, lastRule, FSA_OK)
      else
        some (-1, c2, emits, lastRule, if errF != FSA_OK then errF else FSA_ERR_INVALID_ARG)

/-- Mirrors `<pfx>_advance` bounded by `fuel` steps (matching `steps >= maxTimerSteps`). -/
def evalExtAdvanceAux (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (atMs : Int) (emitsAcc : List CEmit) : Nat → Option (Bool × CExtMachine × List CEmit × Int)
  | 0 =>
      let nd := evalExtNextDueMs cm c
      if nd ≥ 0 && nd ≤ atMs then
        some (false, c, emitsAcc, FSA_ERR_TIMER_STEPS)
      else
        match evalExtAdvanceOne cfg cm c atMs with
        | none => none
        | some (rc, c', ems, _, err) =>
            if rc < 0 then some (false, c', emitsAcc ++ ems, err)
            else if rc == 0 then some (true, c', emitsAcc ++ ems, FSA_OK)
            else some (false, c', emitsAcc ++ ems, FSA_ERR_TIMER_STEPS)
  | fuel + 1 =>
      match evalExtAdvanceOne cfg cm c atMs with
      | none => none
      | some (rc, c', ems, _, err) =>
          if rc < 0 then some (false, c', emitsAcc ++ ems, err)
          else if rc == 0 then some (true, c', emitsAcc ++ ems, FSA_OK)
          else evalExtAdvanceAux cfg cm c' atMs (emitsAcc ++ ems) fuel

def evalExtAdvance (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (atMs : Int) : Option (Bool × CExtMachine × List CEmit × Int) :=
  evalExtAdvanceAux cfg cm c atMs [] cm.maxTimerSteps

/-- Mirrors `<pfx>_step_ws` for timed extended modules.
    Returns `(rc, c', emits, lastRule)`. -/
def evalExtStepWsTimed (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (nowMs event : Int) (args : List CExtVal) : Option (Int × CExtMachine × List CEmit × Int) :=
  let nerr := fsaNormExtEventArgs cm event args
  if nerr != FSA_OK then
    some (-nerr, c, [], -1)
  else do
    let (advOk, c1, advEmits, advErr) ← evalExtAdvance cfg cm c nowMs
    if !advOk then
      let cOut := if cfg.atomicRollback then c else c1
      some (if advErr != FSA_OK then -advErr else -FSA_ERR_INVALID_ARG, cOut, advEmits, -1)
    else if event ≥ 0 then do
      let env := argsToEnv args
      let (okF, c2, evEmits, lastRule, errF) ← evalExtFireTimed cfg cm c1 env event (-1) FSA_OK
      if okF then
        some (FSA_OK, c2, advEmits ++ evEmits, lastRule)
      else
        let cOut := if cfg.atomicRollback then c else c2
        some (if errF != FSA_OK then -errF else -FSA_ERR_INVALID_ARG, cOut, advEmits ++ evEmits, lastRule)
    else if cfg.checkInvariants then do
      let (okI, errI) ← evalExtInvs cfg cm.byteCap c1 emptyEnv FSA_OK cm.invariants
      if okI then
        some (FSA_OK, c1, advEmits, -1)
      else
        let cOut := if cfg.atomicRollback then c else c1
        some (if errI != FSA_OK then -errI else -FSA_ERR_INVALID_ARG, cOut, advEmits, -1)
    else
      some (FSA_OK, c1, advEmits, -1)

/-- Mirrors `<pfx>_tick_one_ws` for timed extended modules.
    Returns `(rc, c', emits, lastRule)`. -/
def evalExtTickOneWsTimed (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (upToMs : Int) : Option (Int × CExtMachine × List CEmit × Int) := do
  let (rc, c', ems, lastRule, err) ← evalExtAdvanceOne cfg cm c upToMs
  if rc < 0 then
    let cOut := if cfg.atomicRollback then c else c'
    some (if err != FSA_OK then -err else -FSA_ERR_INVALID_ARG, cOut, ems, lastRule)
  else
    some (rc, c', ems, lastRule)

/-- Timed state refinement relation covering state enum, clock, bounded scalar slots,
    bounded byte slots, and active timer table bijection. -/
def ExtTimedStateRel (numSVars numBVars numTimers : Nat) (bvarCaps : List Nat)
    (c : CExtMachine) (s : Snapshot) : Prop :=
  c.state = s.state ∧
  c.nowMs = s.now ∧
  inI64 c.nowMs ∧
  (∀ i, i < numSVars → c.svars i = s.values.integers i ∧ inI64 (c.svars i)) ∧
  (∀ i, i < numBVars → c.bvars i = s.values.buffers i ∧ (c.bvars i).length ≤ bvarCaps.getD i 0) ∧
  (s.timers.map TimerEntry.timer).Nodup ∧
  (∀ te ∈ s.timers, te.timer < numTimers ∧ c.active te.timer = true ∧ c.due te.timer = te.due ∧ inI64 (c.due te.timer)) ∧
  (∀ i, i < numTimers → c.active i = true → ∃ te ∈ s.timers, te.timer = i ∧ te.due = c.due i ∧ inI64 (c.due i))

theorem evalExtStepWsTimed_rollback_on_adv_err (cfg : CExtRuntimeCfg) (cm : CExtModule)
    (c c' : CExtMachine) (nowMs event rc lastRule : Int) (args : List CExtVal) (emits : List CEmit)
    (har : cfg.atomicRollback = true)
    (hneg : rc < 0)
    (hrun : evalExtStepWsTimed cfg cm c nowMs event args = some (rc, c', emits, lastRule)) :
    c' = c := by
  unfold evalExtStepWsTimed at hrun
  by_cases hnerr : (fsaNormExtEventArgs cm event args != FSA_OK) = true
  · simp only [hnerr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
    exact hrun.2.1.symm
  · simp only [hnerr, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hrun
    cases hadv : evalExtAdvance cfg cm c nowMs with
    | none => simp [hadv] at hrun
    | some ares =>
        rcases ares with ⟨advOk, c1, advEmits, advErr⟩
        simp only [hadv] at hrun
        cases advOk with
        | false =>
            simp only [Bool.not_false, ↓reduceIte, har, Option.some.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.1.symm
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
            by_cases hev : event ≥ 0
            · simp only [hev, ↓reduceIte] at hrun
              cases hf : evalExtFireTimed cfg cm c1 (argsToEnv args) event (-1) FSA_OK with
              | none => simp [hf] at hrun
              | some fres =>
                  rcases fres with ⟨okF, c2, evEmits, lr, errF⟩
                  simp only [hf] at hrun
                  cases okF with
                  | true =>
                      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                      have : rc = FSA_OK := hrun.1.symm
                      unfold FSA_OK at this
                      omega
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, har, Option.some.injEq, Prod.mk.injEq] at hrun
                      exact hrun.2.1.symm
            · simp only [hev, ↓reduceIte] at hrun
              by_cases hci : cfg.checkInvariants = true
              · simp only [hci, ↓reduceIte] at hrun
                cases hi : evalExtInvs cfg cm.byteCap c1 emptyEnv FSA_OK cm.invariants with
                | none => simp [hi] at hrun
                | some ires =>
                    rcases ires with ⟨okI, errI⟩
                    simp only [hi] at hrun
                    cases okI with
                    | true =>
                        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                        have : rc = FSA_OK := hrun.1.symm
                        unfold FSA_OK at this
                        omega
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, har, Option.some.injEq, Prod.mk.injEq] at hrun
                        exact hrun.2.1.symm
              · simp only [hci, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                have : rc = FSA_OK := hrun.1.symm
                unfold FSA_OK at this
                omega

end FormalSpecAgent.TVExtCore
