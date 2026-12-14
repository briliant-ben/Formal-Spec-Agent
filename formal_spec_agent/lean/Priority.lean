
namespace FsaPriority
structure Rule where
  threshold : Fin 8
  required : Option (Fin 8)
  result : Fin 64

def run (rx : Fin 8) (mask : Fin 256) (otherwise : Fin 64) : List Rule → Nat
  | [] => otherwise.val
  | row :: tail =>
    if rx.val ≥ row.threshold.val && (row.required.map fun i => mask.val.testBit i.val).getD true
    then row.result.val else run rx mask otherwise tail
end FsaPriority

namespace FsaPriority
-- Each C guard returns immediately or visits its unique successor.
-- Fuel exhaustion means no defined return. All operands are uint32.
abbrev U := BitVec 32
inductive Body where
  | ret (value : U)
  | branch (strict : Bool) (lo : U) (bits : Option U) (value : U) (rest : Body)
structure CFunction where
  maxRx : U
  maxMask : U
  body : Body
def cEval (rx mask : U) : Nat → Body → Option Nat
  | 0,_ => none
  | _+1,.ret v => some v.toNat
  | fuel+1,.branch strict lo bits v more =>
    let cmp := if strict then decide (rx > lo) else decide (rx ≥ lo)
    let nz := match bits with
      | none => true
      | some k => decide ((mask &&& k) ≠ 0)
    if cmp && nz then some v.toNat else cEval rx mask fuel more
def cRun (fn : CFunction) (rx mask : U) : Option Nat :=
  if rx > fn.maxRx ∨ mask > fn.maxMask then some 0 else cEval rx mask 33 fn.body

-- Two-state, unsigned, single continuous assignment with sized constants.
inductive Net where
  | constant (value : BitVec 6)
  | mux (strict : Bool) (lo : BitVec 3) (tap : Option (Fin 8))
        (high : BitVec 6) (low : Net)
def settle (x : BitVec 3) (b : BitVec 8) : Net → BitVec 6
  | .constant v => v
  | .mux strict lo tap high low =>
    let en := match tap with
      | none => true
      | some k => b.getLsbD k.val
    let cmp := if strict then decide (lo < x) else decide (lo ≤ x)
    if cmp && en then high else settle x b low
end FsaPriority
