import TypedMachine

namespace FormalSpecAgent.LocalActions
open FormalSpecAgent.TypedIR FormalSpecAgent.TypedMachine

/-- Private slots follow the public event fields. The validated frontend
    assigns a fresh slot to each binding within one transition. -/
inductive Instruction where
  | bind (kind : Kind) (slot : Nat) (value : Expr kind)
  | step (action : Action)
  | whenTrue (test : Expr .boolean) (action : Action)

def run (code : List Instruction) (s : Snapshot) (frame : Values)
    (out : List Message) : Except Fault (Snapshot × List Message) :=
  match code with
  | [] => .ok (s, out)
  | .bind k i e :: tail =>
      run tail s (setValue k i (TypedMachine.eval s frame e) frame) out
  | .step a :: tail =>
      match work [a] s frame out with
      | .error f => .error f
      | .ok (next, msgs) => run tail next frame msgs
  | .whenTrue test a :: tail =>
      if TypedMachine.eval s frame test then
        match work [a] s frame out with
        | .error f => .error f
        | .ok (next, msgs) => run tail next frame msgs
      else run tail s frame out

theorem capture (k : Kind) (i : Nat) (e : Expr k) (s later : Snapshot) (f : Values) :
    TypedMachine.eval later (setValue k i (TypedMachine.eval s f e) f)
      (.field k i) = TypedMachine.eval s f e := by
  cases k <;> simp [TypedMachine.eval, TypedIR.eval, context, getValue, setValue]

theorem public_field (k t : Kind) (i j : Nat) (v : Value k) (f : Values) (h : j < i) :
    getValue t (setValue k i v f) j = getValue t f j := by
  cases k <;> cases t <;> simp [getValue, setValue, Nat.ne_of_lt h]

theorem discard (k : Kind) (i : Nat) (e : Expr k) (s : Snapshot) (f : Values)
    (out : List Message) :
    run [.bind k i e] s f out = .ok (s, out) := by
  rfl

theorem legacy (actions : List Action) (s : Snapshot) (f : Values) (out : List Message) :
    run (actions.map Instruction.step) s f out = work actions s f out := by
  induction actions generalizing s out with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | arm t d =>
      cases h : armTimer s t (TypedMachine.eval s f d) <;>
        simp [run, work, h, ih]
    | _ => simp [run, work, ih]

end FormalSpecAgent.LocalActions
