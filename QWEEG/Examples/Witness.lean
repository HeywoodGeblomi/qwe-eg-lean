module

public import QWEEG.EncodingSoundness

/-!
# QWEEG.Examples.Witness — toy-group smoke test of the encoding (Code412 style)

A small concrete cyclic group of prime order `5`, written multiplicatively as
`Multiplicative (ZMod 5)`. We exhibit a true discrete-log instance `x = g ^ 3`
(checked by `decide`), then use **T5** to certify that the structured vector
`w_3` lies in the relation lattice. This is an immediate smoke test that the
`relationLattice` / `wVec` encoding behaves as intended.
-/

@[expose] public section

namespace QWEEG.Witness

/-- The toy cyclic group `ℤ/5ℤ`, written multiplicatively. -/
abbrev G5 := Multiplicative (ZMod 5)

/-- Generator `g = ofAdd 1` (order 5). -/
def g5 : G5 := Multiplicative.ofAdd (1 : ZMod 5)

/-- Target `x = ofAdd 3`, so that `x = g ^ 3`. -/
def x5 : G5 := Multiplicative.ofAdd (3 : ZMod 5)

/-- No "small" generators in the toy instance (`n = 0`). -/
def a0 : Fin 0 → G5 := Fin.elim0

/-- The concrete discrete log, checked by `decide` (nat exponent), lifted to `ℤ`. -/
theorem x5_eq : x5 = g5 ^ (3 : ℤ) := by
  have h : x5 = g5 ^ (3 : ℕ) := by decide
  rw [h, ← zpow_natCast]
  norm_num

/-- Smoke test: the structured vector `w_3` lies in the relation lattice, via T5. -/
theorem wVec3_mem : (wVec 0 (3 : ℤ)) ∈ relationLattice a0 x5 g5 :=
  (T5_encoding_soundness a0 x5 g5 3).mpr x5_eq

end QWEEG.Witness
