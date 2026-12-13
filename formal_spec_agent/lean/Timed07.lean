import LocalActions
import BatchObserve

namespace FormalSpecAgent.Timed07
open TypedMachine TimerRank LocalActions
open TypedIR (Values)
open BatchMachine (Batch)

structure Program where
  schema : Model
  code : Nat → List Instruction

def execute (p : Program) (s : Snapshot) (event : Nat) (fields : Values)
    (firing : Option Nat) : Except Fault Transition :=
  match enabled p.schema s event fields with
  | [] => .error .uncovered
  | [r] =>
    match run (p.code r.id) (withoutFiring s firing) fields [] with
    | .error f => .error f
    | .ok (next, emitted) =>
      let after := { next with state := r.target }
      if invariantsHold p.schema after then
        .ok { after, rule := r.id, event, fields, emitted }
      else .error .invariant
  | _ => .error .conflict

def expire (p : Program) (s : Snapshot) (e : TimerEntry) : Except Fault Transition :=
  execute p { s with now := e.due } (p.schema.timerEvents e.timer) zeroValues (some e.timer)

theorem execute_invariant {p : Program} {s event fields firing t}
    (h : execute p s event fields firing = .ok t) :
    invariantsHold p.schema t.after = true := by
  unfold execute at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  assumption

private theorem run_summary (code : List Instruction) (s : Snapshot) (fields : Values)
    (out : List Message) (last : Snapshot) (msgs : List Message)
    (h : run code s fields out = .ok (last,msgs)) :
    last.now = s.now ∧ (WellTimed s → WellTimed last) ∧ dueCount last ≤ dueCount s := by
  induction code generalizing s fields out with
  | nil =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, id, Nat.le_refl _⟩
  | cons ins rest ih =>
    have step (a : Action) (hs : run (.step a :: rest) s fields out = .ok (last,msgs)) :
        last.now = s.now ∧ (WellTimed s → WellTimed last) ∧ dueCount last ≤ dueCount s := by
      rw [run] at hs
      split at hs
      · contradiction
      · rename_i mid emit hw
        have first := TimerEffects.work_summary [a] s fields out mid emit hw
        have tail := ih mid fields emit hs
        exact ⟨tail.1.trans first.1, fun ok => tail.2.1 (first.2.1 ok),
          Nat.le_trans tail.2.2 first.2.2⟩
    cases ins with
    | bind k i e => exact ih s (setValue k i (eval s fields e) fields) out h
    | step a => exact step a h
    | whenTrue test a =>
      rw [run] at h
      split at h
      · exact step a h
      · exact ih s fields out h

theorem progress (p : Program) (s : Snapshot) (limit : Int)
    (e : TimerEntry) (t : Transition) (hw : WellTimed s) (hn : nextTimer s = some e)
    (hd : e.due ≤ limit) (hs : expire p s e = .ok t) :
    WellTimed t.after ∧ t.after.now = e.due ∧
    Prod.Lex Nat.lt Nat.lt (rank limit t.after) (rank limit s) := by
  have info := TimerMinimum.next_info s e hn
  have ge := (wellTimed_iff _).mp hw e info.1
  let advanced := { s with now := e.due }
  have timed : WellTimed advanced := (wellTimed_iff _).mpr info.2
  have drop := TimerEffects.cancel_count_lt advanced e info.1 (by simp [advanced])
  have summary : t.after.now = e.due ∧ WellTimed t.after ∧ dueCount t.after < dueCount advanced := by
    unfold expire execute at hs
    split at hs <;> try contradiction
    split at hs <;> try contradiction
    rename_i next emitted hr
    dsimp only at hs
    split at hs <;> try contradiction
    cases hs
    have h := run_summary _ _ _ _ next emitted hr
    exact ⟨h.1, h.2.1 (TimerEffects.cancel_timed advanced e.timer timed),
      Nat.lt_of_le_of_lt h.2.2 drop⟩
  refine ⟨summary.2.1, summary.1, Prod.lex_def.mpr ?_⟩
  by_cases moved : s.now < e.due
  · left
    change (limit - t.after.now).toNat < (limit - s.now).toNat
    rw [summary.1]
    omega
  · have same : e.due = s.now := by omega
    right
    exact ⟨by simp [rank, summary.1, same], by simpa [rank, advanced, same] using summary.2.2⟩

def prepend (t : Transition) (suffix : Except Fault Batch) : Except Fault Batch :=
  match suffix with
  | .error f => .error f
  | .ok b => .ok { after := b.after, trace := t :: b.trace }

def drain (p : Program) (s : Snapshot) (limit : Int) (hw : WellTimed s) :
    Except Fault Batch :=
  match hn : nextTimer s with
  | none => .ok { after := { s with now := limit }, trace := [] }
  | some e =>
    if hd : e.due ≤ limit then
      match hs : expire p s e with
      | .error f => .error f
      | .ok t =>
        prepend t (drain p t.after limit (progress p s limit e t hw hn hd hs).1)
    else .ok { after := { s with now := limit }, trace := [] }
termination_by rank limit s
decreasing_by exact (progress p s limit e t hw hn hd hs).2.2

/-- Structural reduction for kernel proofs. None means that no answer was
    computed. It cannot be confused with a protocol error or partial success. -/
def probe (p : Program) (s : Snapshot) (limit : Int) : Nat → Option (Except Fault Batch)
  | 0 => none
  | n+1 =>
    match nextTimer s with
    | none => some (.ok { after := { s with now := limit }, trace := [] })
    | some e =>
      if e.due ≤ limit then
        match expire p s e with
        | .error f => some (.error f)
        | .ok t => (probe p t.after limit n).map (prepend t)
      else some (.ok { after := { s with now := limit }, trace := [] })

theorem probe_sound (p : Program) (s : Snapshot) (limit : Int) (hw : WellTimed s)
    (n : Nat) (result : Except Fault Batch) (h : probe p s limit n = some result) :
    drain p s limit hw = result := by
  induction n generalizing s result with
  | zero => contradiction
  | succ n ih =>
    rw [probe] at h
    rw [drain.eq_def]
    split
    · rename_i hn
      simp [hn] at h
      exact h
    · rename_i e hn
      simp only [hn] at h
      split
      · rename_i hd
        simp only [ite_eq_left hd] at h
        split
        · rename_i f hs
          simpa [hs] using h
        · rename_i t hs
          simp only [hs] at h
          cases ht : probe p t.after limit n with
          | none => simp [ht] at h
          | some rest =>
            simp [ht] at h
            rw [ih t.after (progress p s limit e t hw hn hd hs).1 rest ht]
            exact h
      · rename_i hd
        simpa [hd] using h

inductive Command where
  | dispatch (event : Nat) (fields : Values) (atMs : Int)
  | tick (atMs : Int)
  | timer (atMs : Int)

def singleton (r : Except Fault Transition) : Except Fault Batch :=
  match r with
  | .ok t => .ok { after := t.after, trace := [t] }
  | .error f => .error f

def finish (p : Program) (request : Option (Nat × Values)) (result : Except Fault Batch) :
    Except Fault Batch :=
  match result with
  | .error f => .error f
  | .ok batch =>
    match request with
    | none => if invariantsHold p.schema batch.after then .ok batch else .error .invariant
    | some (ev, fields) =>
      match execute p batch.after ev fields none with
      | .error f => .error f
      | .ok t => .ok { after := t.after, trace := batch.trace ++ [t] }

abbrev Result := Except Fault Batch

/-- All commands share validation, single expiry, and completion logic. -/
def command {α : Type} (p : Program) (s : Snapshot) (cmd : Command)
    (done : Result → α) (advance : (limit : Int) → WellTimed s → Option (Nat × Values) → α) : α :=
  let atTime := fun (limit : Int) (req : Option (Nat × Values)) =>
    if limit < s.now then done (.error .time)
    else if hw : WellTimed s then advance limit hw req else done (.error .time)
  match cmd with
  | .dispatch ev fields limit =>
    if ev ∈ p.schema.externalEvents then atTime limit (some (ev, fields))
    else done (.error .timerInjection)
  | .tick limit => atTime limit none
  | .timer time =>
    if time < s.now then done (.error .time)
    else match nextTimer s with
      | none => done (.error .noTimer)
      | some e => if e.due = time then done (singleton (expire p s e)) else done (.error .time)

def step (p : Program) (s : Snapshot) (cmd : Command) : Result :=
  command p s cmd id (fun limit hw req => finish p req (drain p s limit hw))

def attempt (p : Program) (s : Snapshot) (cmd : Command) (n : Nat) : Option Result :=
  command p s cmd some (fun limit _ req => (probe p s limit n).map (finish p req))

theorem attempt_sound (p : Program) (s : Snapshot) (cmd : Command) (n : Nat)
    (result : Result) (h : attempt p s cmd n = some result) : step p s cmd = result := by
  have aux (limit : Int) (hw : WellTimed s) (req : Option (Nat × Values))
      (hh : (probe p s limit n).map (finish p req) = some result) :
      finish p req (drain p s limit hw) = result := by
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hh
    rw [probe_sound p s limit hw n r hr, he]
  by_cases hw : WellTimed s <;> cases cmd <;> simp only [attempt, step, command, id_eq, hw, dite_false] at h ⊢
  all_goals
    repeat' first
      | exact Option.some.inj h
      | apply aux <;> assumption
      | split <;> simp_all only [ite_true, ite_false]

  all_goals
    rw [dite_eq_left hw] at h
    exact aux _ hw _ h

def commit (s : Snapshot) : Result → Batch
  | .ok b => b
  | .error _ => { after := s, trace := [] }

theorem rollback (s : Snapshot) (f : Fault) :
    commit s (.error f) = { after := s, trace := [] } := rfl


private theorem finish_valid (p : Program) (req : Option (Nat × Values)) (r : Result)
    (b : Batch) (h : finish p req r = .ok b) : invariantsHold p.schema b.after = true := by
  cases r with
  | error => contradiction
  | ok batch =>
    cases req with
    | none =>
      simp only [finish] at h
      split at h <;> try contradiction
      cases h
      assumption
    | some pair =>
      obtain ⟨ev, fields⟩ := pair
      simp only [finish] at h
      split at h <;> try contradiction
      rename_i t ht
      cases h
      exact execute_invariant ht

theorem step_valid (p : Program) (s : Snapshot) (cmd : Command) (b : Batch)
    (h : step p s cmd = .ok b) : invariantsHold p.schema b.after = true := by
  cases cmd <;> simp only [step, command, id_eq] at h
  all_goals
    repeat' first
      | contradiction
      | exact finish_valid _ _ _ _ h
      | split at h
  unfold singleton at h
  split at h <;> try contradiction
  rename_i t ht
  cases h
  exact execute_invariant ht

theorem committed_valid (p : Program) (s : Snapshot) (cmd : Command)
    (h : invariantsHold p.schema s = true) :
    invariantsHold p.schema (commit s (step p s cmd)).after = true := by
  cases he : step p s cmd with
  | ok b => exact step_valid _ _ _ _ he
  | error => exact h

def play (p : Program) (s : Snapshot) : List Command → List Result
  | [] => []
  | c :: cs =>
    let r := step p s c
    r :: play p (commit s r).after cs

def replay (p : Program) (s : Snapshot) (n : Nat) : List Command → Option (List Result)
  | [] => some []
  | c :: cs => do
    let r ← attempt p s c n
    let rest ← replay p (commit s r).after n cs
    return r :: rest

theorem replay_sound (p : Program) (s : Snapshot) (n : Nat) (cs : List Command)
    (rs : List Result) (h : replay p s n cs = some rs) : play p s cs = rs := by
  induction cs generalizing s rs with
  | nil => simpa [play, replay] using h
  | cons c cs ih =>
    cases ha : attempt p s c n with
    | none => simp [replay, ha] at h
    | some r =>
      cases ht : replay p (commit s r).after n cs with
      | none => simp [replay, ha, ht] at h
      | some rest =>
        simp [replay, ha, ht] at h
        subst rs
        rw [play, attempt_sound p s c n r ha]
        exact congrArg (List.cons r) (ih _ _ ht)

abbrev Schema := List (TypedIR.Kind × Nat)

def observations (v : Schema) (es : Nat → Schema) (s : Snapshot) :
    List Result → List BatchObserve.Outcome
  | [] => []
  | r :: rs => BatchObserve.outcome v es s r :: observations v es (commit s r).after rs

theorem checked (p : Program) (s : Snapshot) (n : Nat) (cs : List Command)
    (v : Schema) (es : Nat → Schema) (expected : List BatchObserve.Outcome)
    (h : (replay p s n cs).map (observations v es s) = some expected) :
    observations v es s (play p s cs) = expected := by
  obtain ⟨rs, hr, he⟩ := Option.map_eq_some_iff.mp h
  rw [replay_sound p s n cs rs hr, he]

end FormalSpecAgent.Timed07
