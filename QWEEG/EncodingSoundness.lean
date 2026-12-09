module

public import QWEEG.Basic

/-!
# QWEEG.EncodingSoundness — T5, the de-risking lemma

**T5 (encoding soundness).** For the explicit DLP relation lattice `L`, the
structured vector `w_k = (0, …, 0, 1, -k)` lies in `L` **iff** `x = g ^ k`.

This is pure group theory + `ℤ`-module membership: no lattice reduction, no
probability. It pins the encoding that every downstream recovery theorem depends
on, and holds for ALL `k : ℤ` (with `k` determined only modulo `r = orderOf g`).
-/

@[expose] public section

namespace QWEEG

open scoped BigOperators

variable {G : Type*} [CommGroup G]

/-- Evaluating `w_k` against the base collapses to `x · g ^ (-k)`: the `a`-part
has exponent `0`, and the last two coordinates are `x ^ 1 · g ^ (-k)`. -/
theorem eval_wVec {n : ℕ} (a : Fin n → G) (x g : G) (k : ℤ) :
    eval (base a x g) (wVec n k) = x * g ^ (-k) := by
  unfold eval base wVec
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zpow_zero,
    Finset.prod_const_one, one_mul, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, zpow_one]

/-- **T5 (encoding soundness).** `w_k ∈ L ↔ x = g ^ k`, for all `k : ℤ`. -/
theorem T5_encoding_soundness {n : ℕ} (a : Fin n → G) (x g : G) (k : ℤ) :
    (wVec n k) ∈ relationLattice a x g ↔ x = g ^ k := by
  rw [relationLattice, Set.mem_ofPred_eq, eval_wVec, zpow_neg, mul_inv_eq_one]

end QWEEG
