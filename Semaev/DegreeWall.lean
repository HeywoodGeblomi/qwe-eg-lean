import Semaev.SummationPoly

/-!
# Barrier 2: Semaev Degree Wall for ECDLP Index Calculus

In Semaev's ECDLP index-calculus attack (Semaev 2004; Gaudry 2009; Diem 2011;
`/workspace/ecdlp-barriers/RESULTS.md` Barrier 2), decomposing a target point `R` as a sum
`R = P₁ + ⋯ + P_m` of `m ≥ 2` points from a factor base `ℱ` of size `B` reduces to solving
the polynomial system:

  `S_{m+1}(x_R, X₁, …, X_m) = 0`,   `∏_{a ∈ ℱ} (X_j - a) = 0`  (`1 ≤ j ≤ m`).

Because `S_{m+1}` has **exact** degree `2^(m - 1)` in each variable `X_j` (proved in
`Semaev.SummationPoly` over any integral domain `R`), the degree wall grows exponentially
in `m` (doubling with every added decomposition variable) and drives both the Bézout and
Macaulay regularity bounds for Gröbner-basis / XL solving.
-/

namespace Semaev

open MvPoly

section DegreeWall

variable {R : Type} [IsDomain R]

/-- **Per-variable degree of the `m`-point decomposition polynomial `S_{m+1}`**:
    for `m ≥ 2` and every variable `i < m + 1`, `deg_{X_i}(S_{m+1}) = 2^(m - 1)`. -/
theorem decomposition_var_deg_eq (A B : R) (m : Nat) (hm : 2 ≤ m) (i : Nat) (hi : i < m + 1) :
    degIn i (S A B (m + 1)) = 2 ^ (m - 1) := by
  have h := S_degIn_eq A B (m + 1) (by omega) i hi
  have hsub : m + 1 - 2 = m - 1 := by omega
  rw [hsub] at h
  exact h

/-- **Exact Degree Doubling Law**: adding one variable to Semaev's summation polynomial
    strictly doubles the per-variable degree: `deg_{X_i}(S_{n+1}) = 2 · deg_{X_i}(S_n)`. -/
theorem semaev_degree_doubling (A B : R) (n : Nat) (hn : 3 ≤ n) (i : Nat) (hi : i < n) :
    degIn i (S A B (n + 1)) = 2 * degIn i (S A B n) := by
  rw [S_degIn_eq A B (n + 1) (by omega) i (by omega), S_degIn_eq A B n hn i hi]
  have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
  rw [hsub, Nat.pow_succ, Nat.mul_comm]

/-- **Strict Exponential Growth**: `deg_{X_i}(S_n) < deg_{X_i}(S_{n+1})` for all `n ≥ 3`. -/
theorem semaev_degree_strict_mono (A B : R) (n : Nat) (hn : 3 ≤ n) (i : Nat) (hi : i < n) :
    degIn i (S A B n) < degIn i (S A B (n + 1)) := by
  rw [semaev_degree_doubling A B n hn i hi, S_degIn_eq A B n hn i hi]
  have hpos : 0 < 2 ^ (n - 2) := Nat.pow_pos (by omega)
  omega

/-- Generic Bézout bound for the `m`-variable Semaev–factor-base system:
    one equation of degree `dS` together with `m` univariate factor-base equations of degree `fbSize`. -/
def bezoutBound (dS m fbSize : Nat) : Nat :=
  dS * fbSize ^ m

/-- Generic Macaulay regularity bound for `m + 1` equations in `m` variables of degrees
    `(dS, fbSize, …, fbSize)`: `1 + (dS - 1) + m · (fbSize - 1)`. -/
def macaulayBound (dS m fbSize : Nat) : Nat :=
  1 + (dS - 1) + m * (fbSize - 1)

/-- **Bézout Degree-Wall Theorem**: for `m ≥ 2` and any factor-base size `fbSize`,
    the Bézout bound using the exact per-variable degree of `S_{m+1}` equals `2^(m - 1) · fbSize^m`. -/
theorem bezout_degree_wall (A B : R) (m fbSize : Nat) (hm : 2 ≤ m) :
    bezoutBound (degIn 1 (S A B (m + 1))) m fbSize = 2 ^ (m - 1) * fbSize ^ m := by
  unfold bezoutBound
  rw [decomposition_var_deg_eq A B m hm 1 (by omega)]

/-- **Macaulay Regularity Wall Theorem** (Barrier 2):
    for `m ≥ 2` and any factor-base size `fbSize ≥ 1`, the Macaulay regularity bound for the
    `m`-variable Semaev system equals `2^(m - 1) + m · (fbSize - 1)` — simultaneously
    exponential in the decomposition parameter `m` and linear in the factor-base size `fbSize`. -/
theorem macaulay_degree_wall (A B : R) (m fbSize : Nat) (hm : 2 ≤ m) :
    macaulayBound (degIn 1 (S A B (m + 1))) m fbSize = 2 ^ (m - 1) + m * (fbSize - 1) := by
  unfold macaulayBound
  rw [decomposition_var_deg_eq A B m hm 1 (by omega)]
  have hpos : 1 ≤ 2 ^ (m - 1) := Nat.pow_pos (by omega)
  omega

/-- Lower bound showing the Macaulay regularity degree exceeds BOTH the exponential Semaev wall
    `2^(m - 1)` AND the linear factor-base wall `m · (fbSize - 1)`. -/
theorem macaulay_wall_lower_bounds (A B : R) (m fbSize : Nat) (hm : 2 ≤ m) :
    2 ^ (m - 1) ≤ macaulayBound (degIn 1 (S A B (m + 1))) m fbSize ∧
    m * (fbSize - 1) ≤ macaulayBound (degIn 1 (S A B (m + 1))) m fbSize := by
  rw [macaulay_degree_wall A B m fbSize hm]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

end DegreeWall

end Semaev
