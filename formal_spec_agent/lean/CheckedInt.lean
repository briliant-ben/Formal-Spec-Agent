import TypedIR

namespace FormalSpecAgent.CheckedInt
open FormalSpecAgent.TypedIR

def fits (v : Int) : Bool :=
  decide (-9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807)

def representable (k : Kind) (v : Value k) : Bool :=
  match k with
  | .integer => fits v
  | _ => true

/-- Only operands demanded by the IR's short-circuit semantics are checked.
    This models the integer domain, not byte capacity or execution fuel. -/
def safe {k : Kind} (e : Expr k) (c : Context) : Bool :=
  match e with
  | .literal t v => representable t v
  | .variable t n => representable t (getValue t c.store n)
  | .field t n => representable t (getValue t c.fields n)
  | .stateIs _ | .timerActive _ => true
  | .choose _ b x y => safe b c && (if eval b c then safe x c else safe y c)
  | .boolAnd a b | .implies a b => safe a c && (!(eval a c) || safe b c)
  | .boolOr a b => safe a c && (eval a c || safe b c)
  | .add a b => safe a c && safe b c && fits (eval a c + eval b c)
  | .sub a b => safe a c && safe b c && fits (eval a c - eval b c)
  | .mul a b => safe a c && safe b c && fits (eval a c * eval b c)
  | .bytesLength a => safe a c && fits (Int.ofNat (eval a c).length)
  | .equal _ a b | .notEqual _ a b | .minimum a b | .intLe a b | .intGe a b
  | .seqAdd a b | .seqDistance a b | .seqComparable a b | .seqLt a b | .seqLe a b
  | .concat a b | .byteAt a b => safe a c && safe b c
  | .boolNot a | .pack8 a | .pack16 a | .pack32 a | .checksum a => safe a c
  | .slice a b d => safe a c && safe b c && safe d c

def checked {k : Kind} (e : Expr k) (c : Context) : Option (Value k) :=
  if safe e c then some (eval e c) else none

theorem success {k : Kind} (e : Expr k) (c : Context) (v : Value k)
    (h : checked e c = some v) : eval e c = v := by
  unfold checked at h
  split at h <;> simp_all

theorem add_range (x y : Expr .integer) (c : Context)
    (h : safe (.add x y) c = true) :
    -9223372036854775808 ≤ eval x c + eval y c ∧
    eval x c + eval y c ≤ 9223372036854775807 := by
  simp [safe, fits] at h
  exact h.2

theorem unselected_branch (x y : Expr .integer) (c : Context) :
    checked (.choose .integer (.literal .boolean true) x y) c = checked x c := by
  simp [checked, safe, representable, eval]

end FormalSpecAgent.CheckedInt
