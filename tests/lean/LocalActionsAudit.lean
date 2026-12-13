open FormalSpecAgent.LocalActions FormalSpecAgent.TypedMachine
open FormalSpecAgent.TypedIR

def initial07 : Snapshot :=
  { values := { zeroValues with integers := fun _ => 3, buffers := fun _ => [7, 8] },
    now := 0, timers := [], state := 0 }

def input07 : Values := { zeroValues with integers := fun _ => 5 }

def observed07 : Bool :=
  match run Approved.code initial07 input07 [] with
  | .ok (s, [msg]) =>
    s.values.integers 0 == 8 && s.values.buffers 1 == [9] &&
      match msg.fields with
      | [⟨0, .integer, n⟩, ⟨1, .octets, data⟩] => n == 8 && data == [7, 8]
      | _ => false
  | _ => false

theorem snapshot_and_emit : observed07 = true := by decide
#print axioms snapshot_and_emit
#print axioms FormalSpecAgent.LocalActions.legacy
#print axioms FormalSpecAgent.LocalActions.capture
#print axioms FormalSpecAgent.LocalActions.public_field
#print axioms FormalSpecAgent.LocalActions.discard
