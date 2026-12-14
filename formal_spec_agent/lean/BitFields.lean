import Std

namespace FormalSpecAgent.BitFields

-- Bit 0 is least significant. Out-of-range extraction is unrepresentable.
def field {n : Nat} (x : BitVec n) (lo width : Nat)
    (_ : 0 < width) (_ : lo + width ≤ n) : BitVec width :=
  x.extractLsb' lo width

def concat {m n : Nat} (high : BitVec m) (low : BitVec n) : BitVec (m+n) :=
  high ++ low

def band {n} (x y : BitVec n) := x &&& y
def bor {n} (x y : BitVec n) := x ||| y
def bxor {n} (x y : BitVec n) := x ^^^ y
def bnot {n} (x : BitVec n) := ~~~x
def shl {n} (x : BitVec n) (i : Nat) := x <<< i
def shr {n} (x : BitVec n) (i : Nat) := x >>> i

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem byte_halves : ∀ i : Fin 256,
    let x := BitVec.ofNat 8 i.val
    concat (field x 4 4 (by decide) (by decide)) (field x 0 4 (by decide) (by decide)) = x := by
  decide +kernel

theorem byte_laws (x y : BitVec 8) :
    bxor (bxor x y) y = x ∧ bor (band x y) (band x (bnot y)) = x ∧
    shr (shl x 4) 4 = band x 15 := by
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    simp [bxor]
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    simp [bor,band,bnot]
    cases x.getLsbD i <;> cases y.getLsbD i <;> simp_all
  · have h : ∀ i : Fin 256, let a := BitVec.ofNat 8 i.val;
                             shr (shl a 4) 4 = band a 15 := by decide +kernel
    simpa using h x.toFin
end FormalSpecAgent.BitFields
#print axioms FormalSpecAgent.BitFields.byte_laws
#print axioms FormalSpecAgent.BitFields.byte_halves
