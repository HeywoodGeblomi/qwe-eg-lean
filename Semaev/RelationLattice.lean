import Semaev.DegreeWall

/-!
# Semaev S₄ Relation Lattice, Self-Isotropy, and Unimodular Rank-68 Certificate

Zero-dependency (bare Lean 4 core, no Mathlib, no native_decide) formalization of the
three exact algebraic certificates for the S₄ coefficient relation lattice on the
j-invariant-0 Weierstrass family y² = x³ + b (specializing to secp256k1's y² = x³ + 7):

1. Gap 1 — 18-term Q₄ identity (Q4_vanishes_on_S4, Q4_vanishes_on_S4_b7):
   On y² = x³ + b over any commutative ring R, the X₃-coefficients (a₀, …, a₄) of
   Semaev.S 0 b 4 satisfy the curve-completion identity
   S₄(x₁, x₂, x₃, z) + Π (z³ + b) = (v₂ z² + v₁ z + v₀)² with
   Π = 64 (x₁³ + b)(x₂³ + b)(x₃³ + b), and consequently satisfy ProjectDXAI's 18-term
   homogeneous quartic relation Q₄(b; a₀, a₁, a₂, a₃, a₄) = 0 identically in MvPoly R
   (and in ℤ[x₁, x₂, x₃] at b = 7).

2. Gap 3 — Exact integer self-isotropy & mod-3 weight grading (M_Bez_mul_w, Q4_dot_w,
   w_in_radical_of_ker_Q4):
   On the 70-dimensional degree-4 Veronese space Sym⁴(a₀, …, a₄), the symmetric integer
   Bézout resultant form M_Bez is strictly weight-graded (w(a_k) ≡ -k mod 3, class sizes
   (24, 22, 24), every nonzero entry satisfies r + s ≡ 2 mod 3). At b = 7, Q₄ is
   supported on weight 2 (18 terms), and the explicit 21-term integer witness w (supported
   on weight 0) satisfies M_Bez · w = Q₄ and ⟨Q₄, w⟩ = 0 identically over ℤ, placing w
   in the radical of M_Bez restricted to ker(Q₄).

3. Gap 4 — Exact unimodular rank-68 certificate (R68_inv_mul_R68, R68_ker_trivial,
   R_ker_radical_eq_span_w_ker):
   Restricting M_Bez to the exact ℤ-basis KB of ker(Q₄) (69 vectors, pivoting on
   a₁⁴ whose Q₄ coefficient is -1) yields the symmetric 69×69 Gram matrix R_ker.
   Its 68×68 principal submatrix R68 obtained by omitting coordinate 34 (a₀ a₄³,
   where w_ker[34] = -1) is unimodular over ℤ (det = 1), witnessed by an exact
   211-entry symmetric integer inverse R68_inv (R68_inv * R68 = I₆₈). Hence over every
   commutative ring R, ker_R(R68) = {0} and ker_R(R_ker) = R · w_ker (exact 1-D
   radical, rank 68).
-/

namespace Semaev

open MvPoly

-- ===========================================================================
-- Section 1: Gap 1 — The 18-term Q₄ Relation and S₄ Curve Completion
-- ===========================================================================

section Gap1

variable {R : Type} [Lean.Grind.CommRing R]

/-- The 18-term homogeneous quartic relation Q₄(b; a₀, a₁, a₂, a₃, a₄) on the
    z-coefficients of S₄ for the curve family y² = x³ + b. -/
def Q4 (b a0 a1 a2 a3 a4 : R) : R :=
  64 * a0 ^ 3 * a4
  - 16 * a0 ^ 2 * a2 ^ 2
  - 192 * a0 ^ 2 * a3 * a4 * b
  + 8 * a0 * a1 ^ 2 * a2
  + 32 * a0 * a1 * a2 * a4 * b
  + 32 * a0 * a2 ^ 2 * a3 * b
  - 256 * a0 * a2 * a4 ^ 2 * b ^ 2
  + 192 * a0 * a3 ^ 2 * a4 * b ^ 2
  - a1 ^ 4
  - 24 * a1 ^ 3 * a4 * b
  - 8 * a1 ^ 2 * a2 * a3 * b
  - 192 * a1 ^ 2 * a4 ^ 2 * b ^ 2
  - 32 * a1 * a2 * a3 * a4 * b ^ 2
  - 512 * a1 * a4 ^ 3 * b ^ 3
  + 64 * a2 ^ 3 * a4 * b ^ 2
  - 16 * a2 ^ 2 * a3 ^ 2 * b ^ 2
  + 256 * a2 * a3 * a4 ^ 2 * b ^ 3
  - 64 * a3 ^ 3 * a4 * b ^ 3

/-- Pure 5-variable algebraic core of Q₄: any quartic (a₀, …, a₄) admitting a
    curve-completion square ∑ a_k z^k + Π (z³ + b) = (v₂ z² + v₁ z + v₀)² satisfies Q₄ = 0
    identically in every commutative ring R. -/
theorem Q4_of_completion (b v0 v1 v2 Pi : R) :
    Q4 b (v0 ^ 2 - b * Pi) (2 * v0 * v1) (v1 ^ 2 + 2 * v0 * v2) (2 * v1 * v2 - Pi) (v2 ^ 2) = 0 := by
  unfold Q4
  grind

/-- Closed-form 4×4 Sylvester resultant of two quadratics a₂ U² + a₁ U + a₀ and
    c₂ U² + c₁ U + c₀. -/
theorem sylvesterDet_two (a : Nat → R) (c2 c1 c0 : R) :
    sylvesterDet 2 a c2 c1 c0 =
      (a 2 * c0 - a 0 * c2) ^ 2 - (a 2 * c1 - a 1 * c2) * (a 1 * c0 - a 0 * c1) := by
  have hfr4 : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
  have hfr3 : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
  have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  have hfr1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
  unfold sylvesterDet matDet
  rw [hfr4]
  simp only [listSum_cons, listSum_nil]
  unfold matDet
  rw [hfr3]
  simp only [listSum_cons, listSum_nil]
  unfold matDet
  rw [hfr2]
  simp only [listSum_cons, listSum_nil]
  unfold matDet
  rw [hfr1]
  simp only [listSum_cons, listSum_nil]
  unfold matDet
  simp [minor0, skipIdx, sylvesterMatrix, signPow]
  grind

/-- Curve-completion polynomial v₂(b, x₁, x₂, x₃) (= S₃(0, b; x₁, x₂, x₃)). -/
def s4v2 (b x1 x2 x3 : R) : R :=
  -4 * b * x1 - 4 * b * x2 - 4 * b * x3
  + x1 ^ 2 * x2 ^ 2 - 2 * x1 ^ 2 * x2 * x3 + x1 ^ 2 * x3 ^ 2
  - 2 * x1 * x2 ^ 2 * x3 - 2 * x1 * x2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2

/-- Curve-completion polynomial v₁(b, x₁, x₂, x₃). -/
def s4v1 (b x1 x2 x3 : R) : R :=
  -4 * b * x1 ^ 2 + 8 * b * x1 * x2 + 8 * b * x1 * x3
  - 4 * b * x2 ^ 2 + 8 * b * x2 * x3 - 4 * b * x3 ^ 2
  - 2 * x1 ^ 2 * x2 ^ 2 * x3 - 2 * x1 ^ 2 * x2 * x3 ^ 2 - 2 * x1 * x2 ^ 2 * x3 ^ 2

/-- Curve-completion polynomial v₀(b, x₁, x₂, x₃). -/
def s4v0 (b x1 x2 x3 : R) : R :=
  -8 * b ^ 2 - 4 * b * x1 ^ 2 * x2 - 4 * b * x1 ^ 2 * x3
  - 4 * b * x1 * x2 ^ 2 + 8 * b * x1 * x2 * x3 - 4 * b * x1 * x3 ^ 2
  - 4 * b * x2 ^ 2 * x3 - 4 * b * x2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2

/-- Curve-completion product Π(b, x₁, x₂, x₃) = 64 (x₁³ + b)(x₂³ + b)(x₃³ + b). -/
def s4Pi (b x1 x2 x3 : R) : R :=
  64 * (x1 ^ 3 + b) * (x2 ^ 3 + b) * (x3 ^ 3 + b)

/-- Explicit z-coefficients a₀, …, a₄ of S₄(0, b; x₁, x₂, x₃, z) via the completion form. -/
def s4a0 (b x1 x2 x3 : R) : R := s4v0 b x1 x2 x3 ^ 2 - b * s4Pi b x1 x2 x3
def s4a1 (b x1 x2 x3 : R) : R := 2 * s4v0 b x1 x2 x3 * s4v1 b x1 x2 x3
def s4a2 (b x1 x2 x3 : R) : R := s4v1 b x1 x2 x3 ^ 2 + 2 * s4v0 b x1 x2 x3 * s4v2 b x1 x2 x3
def s4a3 (b x1 x2 x3 : R) : R := 2 * s4v1 b x1 x2 x3 * s4v2 b x1 x2 x3 - s4Pi b x1 x2 x3
def s4a4 (b x1 x2 x3 : R) : R := s4v2 b x1 x2 x3 ^ 2

/-- Curve-completion identity for S₄ in any commutative ring R:
    the quadratic resultant defining S₄(0, b; x₁, x₂, x₃, z) equals
    (v₂ z² + v₁ z + v₀)² - Π (z³ + b). -/
theorem S4_res2_completion (b x1 x2 x3 z : R) :
    let f2 := (x1 - x2) ^ 2
    let f1 := -2 * ((x1 + x2) * (x1 * x2) + 2 * b)
    let f0 := (x1 * x2) ^ 2 - 4 * b * (x1 + x2)
    let g2 := (x3 - z) ^ 2
    let g1 := -2 * ((x3 + z) * (x3 * z) + 2 * b)
    let g0 := (x3 * z) ^ 2 - 4 * b * (x3 + z)
    (f2 * g0 - f0 * g2) ^ 2 - (f2 * g1 - f1 * g2) * (f1 * g0 - f0 * g1) =
      s4a4 b x1 x2 x3 * z ^ 4 + s4a3 b x1 x2 x3 * z ^ 3 + s4a2 b x1 x2 x3 * z ^ 2 +
      s4a1 b x1 x2 x3 * z + s4a0 b x1 x2 x3 := by
  dsimp only
  unfold s4a4 s4a3 s4a2 s4a1 s4a0 s4v2 s4v1 s4v0 s4Pi
  grind

/-- Pointwise Q₄ vanishing on S₄'s z-coefficients in any commutative ring R and any b : R. -/
theorem Q4_vanishes_on_S4_eval (b x1 x2 x3 : R) :
    Q4 b (s4a0 b x1 x2 x3) (s4a1 b x1 x2 x3) (s4a2 b x1 x2 x3)
      (s4a3 b x1 x2 x3) (s4a4 b x1 x2 x3) = 0 :=
  Q4_of_completion b (s4v0 b x1 x2 x3) (s4v1 b x1 x2 x3) (s4v2 b x1 x2 x3) (s4Pi b x1 x2 x3)

/-- Exact specialization to ℤ at b = 7 (secp256k1's y² = x³ + 7). -/
theorem Q4_vanishes_on_S4_int_b7 (x1 x2 x3 : Int) :
    Q4 7 (s4a0 7 x1 x2 x3) (s4a1 7 x1 x2 x3) (s4a2 7 x1 x2 x3)
      (s4a3 7 x1 x2 x3) (s4a4 7 x1 x2 x3) = 0 :=
  Q4_vanishes_on_S4_eval 7 x1 x2 x3

private theorem coeffIn_X_pow (v : Nat) : ∀ (m k : Nat),
    coeffIn v k ((X v : MvPoly R) ^ m) = if k = m then 1 else 0
  | 0, k => by
    rw [Lean.Grind.Semiring.pow_zero]
    exact coeffIn_of_isIndepOf (isIndepOf_one v) k
  | m + 1, k => by
    rw [Lean.Grind.Semiring.pow_succ, coeffIn_mul]
    by_cases hk : k = m + 1
    · subst hk
      rw [ite_eq_left rfl]
      have hmem : m ∈ List.range (m + 2) := List.mem_range.mpr (by omega)
      rw [listSum_erase_add (List.nodup_range) hmem]
      have hrest : listSum ((List.range (m + 2)).erase m)
          (fun j => coeffIn v j ((X v : MvPoly R) ^ m) * coeffIn v (m + 1 - j) (X v)) = 0 := by
        apply listSum_zero
        intro j hj
        have hjm : j ≠ m := fun h => by subst h; exact (List.nodup_range).not_mem_erase hj
        rw [coeffIn_X_pow v m j, ite_eq_right hjm]
        grind
      rw [hrest, coeffIn_X_pow v m m, ite_eq_left rfl, show m + 1 - m = 1 by omega,
        coeffIn_X, ite_eq_left rfl]
      grind
    · rw [ite_eq_right hk]
      apply listSum_zero
      intro j _
      by_cases hjm : j = m
      · rw [hjm]
        have hne : k - m ≠ 1 := by omega
        rw [coeffIn_X, ite_eq_right hne]; grind
      · rw [coeffIn_X_pow v m j, ite_eq_right hjm]; grind

private theorem coeffIn_S3_zero (b : R) {i j k : Nat} (hik : k ≠ i) (hjk : k ≠ j) :
    coeffIn k 2 (S3 (0 : R) b i j k) = (X i - X j) ^ 2 ∧
    coeffIn k 1 (S3 (0 : R) b i j k) = -2 * ((X i + X j) * (X i * X j) + 2 * C b) ∧
    coeffIn k 0 (S3 (0 : R) b i j k) = (X i * X j) ^ 2 - 4 * C b * (X i + X j) := by
  let c2 : MvPoly R := (X i - X j) ^ 2
  let c1 : MvPoly R := 2 * ((X i + X j) * (X i * X j + C (0 : R)) + 2 * C b)
  let c0 : MvPoly R := (X i * X j - C (0 : R)) ^ 2 - 4 * C b * (X i + X j)
  have h2 : isIndepOf k (2 : MvPoly R) := by
    have h : (2 : MvPoly R) = 1 + 1 := by grind
    rw [h]; exact isIndepOf_add (isIndepOf_one k) (isIndepOf_one k)
  have h4 : isIndepOf k (4 : MvPoly R) := by
    have h : (4 : MvPoly R) = 2 * 2 := by grind
    rw [h]; exact isIndepOf_mul h2 h2
  have hc2 : isIndepOf k c2 := isIndepOf_pow (isIndepOf_sub (isIndepOf_X hik) (isIndepOf_X hjk)) 2
  have hc1 : isIndepOf k c1 :=
    isIndepOf_mul h2
      (isIndepOf_add
        (isIndepOf_mul (isIndepOf_add (isIndepOf_X hik) (isIndepOf_X hjk))
          (isIndepOf_add (isIndepOf_mul (isIndepOf_X hik) (isIndepOf_X hjk)) (isIndepOf_C k 0)))
        (isIndepOf_mul h2 (isIndepOf_C k b)))
  have hc0 : isIndepOf k c0 :=
    isIndepOf_sub
      (isIndepOf_pow (isIndepOf_sub (isIndepOf_mul (isIndepOf_X hik) (isIndepOf_X hjk)) (isIndepOf_C k 0)) 2)
      (isIndepOf_mul (isIndepOf_mul h4 (isIndepOf_C k b))
        (isIndepOf_add (isIndepOf_X hik) (isIndepOf_X hjk)))
  have hS3 : S3 (0 : R) b i j k = c2 * (X k) ^ 2 - c1 * X k + c0 := rfl
  have hC0 : (C (0 : R) : MvPoly R) = 0 := C_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [hS3, coeffIn_add, coeffIn_sub, coeffIn_mul_indep_left hc2, coeffIn_mul_indep_left hc1,
      coeffIn_X_pow_two, coeffIn_X, coeffIn_of_isIndepOf hc0]
    simp; grind
  · rw [hS3, coeffIn_add, coeffIn_sub, coeffIn_mul_indep_left hc2, coeffIn_mul_indep_left hc1,
      coeffIn_X_pow_two, coeffIn_X, coeffIn_of_isIndepOf hc0]
    simp [c1, hC0]; grind
  · rw [hS3, coeffIn_add, coeffIn_sub, coeffIn_mul_indep_left hc2, coeffIn_mul_indep_left hc1,
      coeffIn_X_pow_two, coeffIn_X, coeffIn_of_isIndepOf hc0]
    simp [c0, hC0]; grind

/-- Exact expansion of Semaev.S 0 b 4 : MvPoly R in powers of X 3 using the
    curve-completion coefficients s4a0, …, s4a4. -/
theorem S4_eq_completion_poly (b : R) :
    S (0 : R) b 4 =
      s4a4 (C b) (X 0) (X 1) (X 2) * (X 3) ^ 4 +
      s4a3 (C b) (X 0) (X 1) (X 2) * (X 3) ^ 3 +
      s4a2 (C b) (X 0) (X 1) (X 2) * (X 3) ^ 2 +
      s4a1 (C b) (X 0) (X 1) (X 2) * (X 3) +
      s4a0 (C b) (X 0) (X 1) (X 2) := by
  have hS4 : S (0 : R) b 4 =
      quadRes 4 2 (rename (swapVar 2 4) (swapVar_inj 2 4) (S3 (0 : R) b 0 1 2)) (S3 (0 : R) b 2 3 4) := by
    rw [S_succ (0 : R) b 3 (by omega), S_three]
  rw [hS4]
  have hren2 : rename (swapVar 2 4) (swapVar_inj 2 4) (2 : MvPoly R) = 2 := by
    have h : (2 : MvPoly R) = 1 + 1 := by grind
    rw [h, rename_add, rename_one]
  have hren4 : rename (swapVar 2 4) (swapVar_inj 2 4) (4 : MvPoly R) = 4 := by
    have h : (4 : MvPoly R) = 2 * 2 := by grind
    rw [h, rename_mul, hren2]
  have hren : rename (swapVar 2 4) (swapVar_inj 2 4) (S3 (0 : R) b 0 1 2) = S3 (0 : R) b 0 1 4 := by
    unfold S3
    simp only [rename_add, rename_sub, rename_mul, rename_pow, rename_C, rename_X,
      hren2, hren4, swapVar]
    simp
  rw [hren]
  unfold quadRes
  rw [sylvesterDet_two]
  have hf := coeffIn_S3_zero b (i := 0) (j := 1) (k := 4) (by omega) (by omega)
  have hg := coeffIn_S3_zero b (i := 2) (j := 3) (k := 4) (by omega) (by omega)
  rw [hf.1, hf.2.1, hf.2.2, hg.1, hg.2.1, hg.2.2]
  exact S4_res2_completion (C b) (X 0) (X 1) (X 2) (X 3)

private theorem isIndepOf_3_s4a (b : R) :
    isIndepOf 3 (s4a0 (C b) (X 0) (X 1) (X 2)) ∧
    isIndepOf 3 (s4a1 (C b) (X 0) (X 1) (X 2)) ∧
    isIndepOf 3 (s4a2 (C b) (X 0) (X 1) (X 2)) ∧
    isIndepOf 3 (s4a3 (C b) (X 0) (X 1) (X 2)) ∧
    isIndepOf 3 (s4a4 (C b) (X 0) (X 1) (X 2)) := by
  have hb : isIndepOf 3 (C b : MvPoly R) := isIndepOf_C 3 b
  have hx0 : isIndepOf 3 (X 0 : MvPoly R) := isIndepOf_X (by omega)
  have hx1 : isIndepOf 3 (X 1 : MvPoly R) := isIndepOf_X (by omega)
  have hx2 : isIndepOf 3 (X 2 : MvPoly R) := isIndepOf_X (by omega)
  have h1 : isIndepOf 3 (1 : MvPoly R) := isIndepOf_one 3
  have h2 : isIndepOf 3 (2 : MvPoly R) := by
    have : (2 : MvPoly R) = 1 + 1 := by grind
    rw [this]; exact isIndepOf_add h1 h1
  have h4 : isIndepOf 3 (4 : MvPoly R) := by
    have : (4 : MvPoly R) = 2 * 2 := by grind
    rw [this]; exact isIndepOf_mul h2 h2
  have h8 : isIndepOf 3 (8 : MvPoly R) := by
    have : (8 : MvPoly R) = 2 * 4 := by grind
    rw [this]; exact isIndepOf_mul h2 h4
  have h64 : isIndepOf 3 (64 : MvPoly R) := by
    have : (64 : MvPoly R) = 8 * 8 := by grind
    rw [this]; exact isIndepOf_mul h8 h8
  have hv2 : isIndepOf 3 (s4v2 (C b) (X 0) (X 1) (X 2)) := by
    unfold s4v2
    repeat (first | apply isIndepOf_add | apply isIndepOf_sub | apply isIndepOf_neg
                  | apply isIndepOf_mul | apply isIndepOf_pow | assumption)
  have hv1 : isIndepOf 3 (s4v1 (C b) (X 0) (X 1) (X 2)) := by
    unfold s4v1
    repeat (first | apply isIndepOf_add | apply isIndepOf_sub | apply isIndepOf_neg
                  | apply isIndepOf_mul | apply isIndepOf_pow | assumption)
  have hv0 : isIndepOf 3 (s4v0 (C b) (X 0) (X 1) (X 2)) := by
    unfold s4v0
    repeat (first | apply isIndepOf_add | apply isIndepOf_sub | apply isIndepOf_neg
                  | apply isIndepOf_mul | apply isIndepOf_pow | assumption)
  have hpi : isIndepOf 3 (s4Pi (C b) (X 0) (X 1) (X 2)) := by
    unfold s4Pi
    repeat (first | apply isIndepOf_add | apply isIndepOf_sub | apply isIndepOf_neg
                  | apply isIndepOf_mul | apply isIndepOf_pow | assumption)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold s4a0; exact isIndepOf_sub (isIndepOf_pow hv0 2) (isIndepOf_mul hb hpi)
  · unfold s4a1; exact isIndepOf_mul (isIndepOf_mul h2 hv0) hv1
  · unfold s4a2; exact isIndepOf_add (isIndepOf_pow hv1 2) (isIndepOf_mul (isIndepOf_mul h2 hv0) hv2)
  · unfold s4a3; exact isIndepOf_sub (isIndepOf_mul (isIndepOf_mul h2 hv1) hv2) hpi
  · unfold s4a4; exact isIndepOf_pow hv2 2

/-- Exact extraction of all five X 3-coefficients of Semaev.S 0 b 4 : MvPoly R. -/
theorem S4_coeffIn_eq (b : R) :
    coeffIn 3 0 (S (0 : R) b 4) = s4a0 (C b) (X 0) (X 1) (X 2) ∧
    coeffIn 3 1 (S (0 : R) b 4) = s4a1 (C b) (X 0) (X 1) (X 2) ∧
    coeffIn 3 2 (S (0 : R) b 4) = s4a2 (C b) (X 0) (X 1) (X 2) ∧
    coeffIn 3 3 (S (0 : R) b 4) = s4a3 (C b) (X 0) (X 1) (X 2) ∧
    coeffIn 3 4 (S (0 : R) b 4) = s4a4 (C b) (X 0) (X 1) (X 2) := by
  have ⟨h0, h1, h2, h3, h4⟩ := isIndepOf_3_s4a b
  rw [S4_eq_completion_poly b]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [coeffIn_add, coeffIn_add, coeffIn_add, coeffIn_add,
      coeffIn_mul_indep_left h4, coeffIn_mul_indep_left h3,
      coeffIn_mul_indep_left h2, coeffIn_mul_indep_left h1,
      coeffIn_X_pow 3 4, coeffIn_X_pow 3 3, coeffIn_X_pow 3 2,
      coeffIn_X, coeffIn_of_isIndepOf h0]
    simp; grind

/-- Gap 1 Main Theorem (Q₄ identity on Semaev.S 0 b 4):
    In MvPoly R over any commutative ring R and any b : R, the five X 3-coefficients
    of Semaev.S 0 b 4 satisfy ProjectDXAI's 18-term quartic relation Q₄ = 0 identically. -/
theorem Q4_vanishes_on_S4 (b : R) :
    Q4 (C b)
      (coeffIn 3 0 (S (0 : R) b 4))
      (coeffIn 3 1 (S (0 : R) b 4))
      (coeffIn 3 2 (S (0 : R) b 4))
      (coeffIn 3 3 (S (0 : R) b 4))
      (coeffIn 3 4 (S (0 : R) b 4)) = 0 := by
  have ⟨h0, h1, h2, h3, h4⟩ := S4_coeffIn_eq b
  rw [h0, h1, h2, h3, h4]
  exact Q4_vanishes_on_S4_eval (C b) (X 0) (X 1) (X 2)

/-- Specialization of Q4_vanishes_on_S4 to ℤ at b = 7 (y² = x³ + 7). -/
theorem Q4_vanishes_on_S4_b7 :
    Q4 (C (7 : Int))
      (coeffIn 3 0 (S (0 : Int) 7 4))
      (coeffIn 3 1 (S (0 : Int) 7 4))
      (coeffIn 3 2 (S (0 : Int) 7 4))
      (coeffIn 3 3 (S (0 : Int) 7 4))
      (coeffIn 3 4 (S (0 : Int) 7 4)) = 0 :=
  Q4_vanishes_on_S4 (7 : Int)

end Gap1

-- ===========================================================================
-- Section 2: Sparse Integer Linear Algebra Helpers (Zero-Dependency Core)
-- ===========================================================================

section SparseHelpers

/-- Canonical ring homomorphism ℤ → R for any Lean.Grind.CommRing R. -/
def intToR {R : Type} [Lean.Grind.CommRing R] (z : Int) : R :=
  @IntCast.intCast R Lean.Grind.Ring.intCast z

private theorem intToR_zero {R : Type} [Lean.Grind.CommRing R] : intToR (R := R) 0 = 0 := by
  unfold intToR; exact Lean.Grind.Ring.intCast_zero

private theorem intToR_one {R : Type} [Lean.Grind.CommRing R] : intToR (R := R) 1 = 1 := by
  unfold intToR; exact Lean.Grind.Ring.intCast_one

private theorem intToR_neg {R : Type} [Lean.Grind.CommRing R] (a : Int) :
    intToR (R := R) (-a) = -intToR (R := R) a := by
  unfold intToR; exact Lean.Grind.Ring.intCast_neg a

private theorem intToR_add {R : Type} [Lean.Grind.CommRing R] (a b : Int) :
    intToR (R := R) (a + b) = intToR (R := R) a + intToR (R := R) b := by
  unfold intToR; exact Lean.Grind.Ring.intCast_add a b

private theorem intToR_mul {R : Type} [Lean.Grind.CommRing R] (a b : Int) :
    intToR (R := R) (a * b) = intToR (R := R) a * intToR (R := R) b := by
  unfold intToR; exact Lean.Grind.Ring.intCast_mul a b

private theorem intToR_int (z : Int) : intToR (R := Int) z = z := rfl

/-- Look up column j in a sparse row (col, val) list. -/
def rowLookup (row : List (Nat × Int)) (j : Nat) : Int :=
  match row with
  | [] => 0
  | (k, v) :: rest => if j = k then v else rowLookup rest j

/-- Sparse dot product of a (col, val) row with a vector v : Fin n → Int. -/
def sparseDot {n : Nat} (row : List (Nat × Int)) (v : Fin n → Int) : Int :=
  match row with
  | [] => 0
  | (k, c) :: rest => (if h : k < n then c * v ⟨k, h⟩ else 0) + sparseDot rest v

/-- Validity predicate for a sparse row on Fin n: all indices < n and pairwise distinct. -/
def rowValid (n : Nat) (row : List (Nat × Int)) : Bool :=
  match row with
  | [] => true
  | (k, _) :: rest => decide (k < n) && !(rest.any (fun p => p.1 == k)) && rowValid n rest

private theorem rowLookup_eq_zero_of_not_any (row : List (Nat × Int)) (k : Nat)
    (h : row.any (fun p => p.1 == k) = false) : rowLookup row k = 0 := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, c⟩
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    unfold rowLookup
    have hkj : k ≠ j := fun e => h.1 e.symm
    simp only [hkj, ite_false]
    exact ih h.2

theorem listSum_finRange_rowLookup {n : Nat} (row : List (Nat × Int))
    (hvalid : rowValid n row = true) (v : Fin n → Int) :
    listSum (List.finRange n) (fun j => rowLookup row j.val * v j) = sparseDot row v := by
  induction row with
  | nil =>
    simp only [rowLookup, sparseDot]
    apply listSum_zero
    intro j _
    grind
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [rowValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨⟨hk, hnot⟩, hrest_valid⟩
    let kf : Fin n := ⟨k, hk⟩
    have hmem : kf ∈ List.finRange n := List.mem_finRange kf
    rw [listSum_erase_add (List.nodup_finRange n) hmem]
    have hhead : rowLookup ((k, c) :: rest) kf.val * v kf = c * v kf := by
      simp [rowLookup, kf]
    have htail : listSum ((List.finRange n).erase kf) (fun j => rowLookup ((k, c) :: rest) j.val * v j) =
        listSum ((List.finRange n).erase kf) (fun j => rowLookup rest j.val * v j) := by
      apply listSum_congr
      intro j hj
      have hne : j ≠ kf := fun h => by subst h; exact (List.nodup_finRange n).not_mem_erase hj
      have hnev : j.val ≠ k := fun e => hne (Fin.ext e)
      simp [rowLookup, hnev]
    rw [hhead, htail]
    have hrest_full := ih hrest_valid
    rw [listSum_erase_add (List.nodup_finRange n) hmem] at hrest_full
    have hzero : rowLookup rest kf.val * v kf = 0 := by
      rw [rowLookup_eq_zero_of_not_any rest k hnot]; grind
    rw [hzero] at hrest_full
    simp only [sparseDot, hk, dite_true]
    grind

private theorem listSum_intToR {R : Type} [Lean.Grind.CommRing R] {α : Type}
    (L : List α) (f : α → Int) :
    intToR (R := R) (listSum L f) = listSum L (fun a => intToR (R := R) (f a)) := by
  induction L with
  | nil => rw [listSum_nil, listSum_nil, intToR_zero]
  | cons a l ih => rw [listSum_cons, listSum_cons, intToR_add, ih]

private theorem listSum_swap {R : Type} [Lean.Grind.CommRing R] {α β : Type}
    (L1 : List α) (L2 : List β) (f : α → β → R) :
    listSum L1 (fun a => listSum L2 (fun b => f a b)) =
    listSum L2 (fun b => listSum L1 (fun a => f a b)) := by
  induction L1 with
  | nil =>
    rw [listSum_nil]
    symm
    apply listSum_zero
    intro b _
    exact listSum_nil _
  | cons a l ih =>
    rw [listSum_cons, ih]
    have hadd : listSum L2 (fun b => f a b) + listSum L2 (fun b => listSum l (fun x => f x b)) =
        listSum L2 (fun b => f a b + listSum l (fun x => f x b)) :=
      (listSum_add L2 _ _).symm
    rw [hadd]
    apply listSum_congr
    intro b _
    rw [listSum_cons]

private theorem listSum_finRange_ite_eq {R : Type} [Lean.Grind.CommRing R] {n : Nat}
    (i : Fin n) (f : Fin n → R) :
    listSum (List.finRange n) (fun j => (if i = j then (1 : R) else 0) * f j) = f i := by
  rw [listSum_erase_add (List.nodup_finRange n) (List.mem_finRange i)]
  have hrest : listSum ((List.finRange n).erase i)
      (fun j => (if i = j then (1 : R) else 0) * f j) = 0 := by
    apply listSum_zero
    intro j hj
    have hne : i ≠ j := fun h => by subst h; exact (List.nodup_finRange n).not_mem_erase hj
    simp [hne]; grind
  rw [hrest]; simp; grind

end SparseHelpers

-- ===========================================================================
-- Section 3: Gap 3 — Exact Integer Self-Isotropy & Mod-3 Weight Grading
-- ===========================================================================

section Gap3

/-- The 70 degree-4 monomials (e₀, e₁, e₂, e₃, e₄) in (a₀, a₁, a₂, a₃, a₄) (lex order). -/
def monom4 (i : Fin 70) : Nat × Nat × Nat × Nat × Nat :=
  match i.val with
  | 0 => (0, 0, 0, 0, 4)
  | 1 => (0, 0, 0, 1, 3)
  | 2 => (0, 0, 0, 2, 2)
  | 3 => (0, 0, 0, 3, 1)
  | 4 => (0, 0, 0, 4, 0)
  | 5 => (0, 0, 1, 0, 3)
  | 6 => (0, 0, 1, 1, 2)
  | 7 => (0, 0, 1, 2, 1)
  | 8 => (0, 0, 1, 3, 0)
  | 9 => (0, 0, 2, 0, 2)
  | 10 => (0, 0, 2, 1, 1)
  | 11 => (0, 0, 2, 2, 0)
  | 12 => (0, 0, 3, 0, 1)
  | 13 => (0, 0, 3, 1, 0)
  | 14 => (0, 0, 4, 0, 0)
  | 15 => (0, 1, 0, 0, 3)
  | 16 => (0, 1, 0, 1, 2)
  | 17 => (0, 1, 0, 2, 1)
  | 18 => (0, 1, 0, 3, 0)
  | 19 => (0, 1, 1, 0, 2)
  | 20 => (0, 1, 1, 1, 1)
  | 21 => (0, 1, 1, 2, 0)
  | 22 => (0, 1, 2, 0, 1)
  | 23 => (0, 1, 2, 1, 0)
  | 24 => (0, 1, 3, 0, 0)
  | 25 => (0, 2, 0, 0, 2)
  | 26 => (0, 2, 0, 1, 1)
  | 27 => (0, 2, 0, 2, 0)
  | 28 => (0, 2, 1, 0, 1)
  | 29 => (0, 2, 1, 1, 0)
  | 30 => (0, 2, 2, 0, 0)
  | 31 => (0, 3, 0, 0, 1)
  | 32 => (0, 3, 0, 1, 0)
  | 33 => (0, 3, 1, 0, 0)
  | 34 => (0, 4, 0, 0, 0)
  | 35 => (1, 0, 0, 0, 3)
  | 36 => (1, 0, 0, 1, 2)
  | 37 => (1, 0, 0, 2, 1)
  | 38 => (1, 0, 0, 3, 0)
  | 39 => (1, 0, 1, 0, 2)
  | 40 => (1, 0, 1, 1, 1)
  | 41 => (1, 0, 1, 2, 0)
  | 42 => (1, 0, 2, 0, 1)
  | 43 => (1, 0, 2, 1, 0)
  | 44 => (1, 0, 3, 0, 0)
  | 45 => (1, 1, 0, 0, 2)
  | 46 => (1, 1, 0, 1, 1)
  | 47 => (1, 1, 0, 2, 0)
  | 48 => (1, 1, 1, 0, 1)
  | 49 => (1, 1, 1, 1, 0)
  | 50 => (1, 1, 2, 0, 0)
  | 51 => (1, 2, 0, 0, 1)
  | 52 => (1, 2, 0, 1, 0)
  | 53 => (1, 2, 1, 0, 0)
  | 54 => (1, 3, 0, 0, 0)
  | 55 => (2, 0, 0, 0, 2)
  | 56 => (2, 0, 0, 1, 1)
  | 57 => (2, 0, 0, 2, 0)
  | 58 => (2, 0, 1, 0, 1)
  | 59 => (2, 0, 1, 1, 0)
  | 60 => (2, 0, 2, 0, 0)
  | 61 => (2, 1, 0, 0, 1)
  | 62 => (2, 1, 0, 1, 0)
  | 63 => (2, 1, 1, 0, 0)
  | 64 => (2, 2, 0, 0, 0)
  | 65 => (3, 0, 0, 0, 1)
  | 66 => (3, 0, 0, 1, 0)
  | 67 => (3, 0, 1, 0, 0)
  | 68 => (3, 1, 0, 0, 0)
  | 69 => (4, 0, 0, 0, 0)
  | _ => (0, 0, 0, 0, 0)

theorem monom4_deg_eq_four :
    ∀ i : Fin 70, let (e0, e1, e2, e3, e4) := monom4 i; e0 + e1 + e2 + e3 + e4 = 4 := by
  decide

/-- Mod-3 ζ₃-weight of degree-4 monomial i, with w(a_k) ≡ -k mod 3 ([0, 2, 1, 0, 2]). -/
def weight4 (i : Fin 70) : Nat :=
  let (_, e1, e2, _, e4) := monom4 i
  (2 * e1 + e2 + 2 * e4) % 3

/-- Exact (24, 22, 24) mod-3 weight class dimensions on Sym⁴(a₀..a₄). -/
theorem weight4_class_counts :
    ((List.finRange 70).filter (fun i => weight4 i == 0)).length = 24 ∧
    ((List.finRange 70).filter (fun i => weight4 i == 1)).length = 22 ∧
    ((List.finRange 70).filter (fun i => weight4 i == 2)).length = 24 := by
  decide

/-- The 18-term Q₄ coefficient vector on Sym⁴(a₀..a₄) at b = 7. -/
def Q4_vec (i : Fin 70) : Int :=
  match i.val with
  | 3 => (-21952 : Int)
  | 6 => 87808
  | 11 => (-784 : Int)
  | 12 => 3136
  | 15 => (-175616 : Int)
  | 20 => (-1568 : Int)
  | 25 => (-9408 : Int)
  | 29 => (-56 : Int)
  | 31 => (-168 : Int)
  | 34 => (-1 : Int)
  | 37 => 9408
  | 39 => (-12544 : Int)
  | 43 => 224
  | 48 => 224
  | 53 => 8
  | 56 => (-1344 : Int)
  | 60 => (-16 : Int)
  | 65 => 64
  | _ => 0

/-- The exact 21-term integer self-isotropy witness w satisfying M_Bez · w = Q₄ and ⟨Q₄, w⟩ = 0. -/
def w_vec (i : Fin 70) : Int :=
  match i.val with
  | 4 => 40
  | 7 => (-4 : Int)
  | 9 => (-6 : Int)
  | 13 => 504
  | 16 => 4
  | 21 => (-112 : Int)
  | 22 => (-168 : Int)
  | 26 => (-112 : Int)
  | 30 => (-4704 : Int)
  | 32 => 9408
  | 35 => (-1 : Int)
  | 38 => 336
  | 40 => 56
  | 44 => (-7056 : Int)
  | 49 => 1568
  | 51 => (-1568 : Int)
  | 54 => 43904
  | 57 => 1568
  | 58 => (-784 : Int)
  | 63 => (-21952 : Int)
  | 66 => 21952
  | _ => 0

/-- Sparse row representation of the symmetric 70×70 integer Bézout resultant matrix M_Bez
    (219 nonzero entries total, max 8 per row). -/
def M_Bez_rows (i : Fin 70) : List (Nat × Int) :=
  match i.val with
  | 0 => [(69, 1)]
  | 1 => [(68, (-1 : Int))]
  | 2 => [(67, 1)]
  | 3 => [(66, (-1 : Int))]
  | 4 => [(65, 1)]
  | 5 => [(64, 1), (67, (-2 : Int))]
  | 6 => [(63, (-1 : Int)), (66, 3)]
  | 7 => [(62, 1), (65, (-4 : Int))]
  | 8 => [(61, (-1 : Int))]
  | 9 => [(60, 1), (62, (-2 : Int)), (65, 2)]
  | 10 => [(59, (-1 : Int)), (61, 3)]
  | 11 => [(58, 1)]
  | 12 => [(57, 1), (58, (-2 : Int))]
  | 13 => [(56, (-1 : Int))]
  | 14 => [(55, 1)]
  | 15 => [(54, (-1 : Int)), (63, 3), (66, (-3 : Int))]
  | 16 => [(53, 1), (60, (-2 : Int)), (62, (-1 : Int)), (65, 4)]
  | 17 => [(52, (-1 : Int)), (59, 2), (61, 1)]
  | 18 => [(51, 1), (58, (-2 : Int))]
  | 19 => [(50, (-1 : Int)), (52, 2), (59, 1), (61, (-5 : Int))]
  | 20 => [(49, 1), (51, (-3 : Int)), (57, (-3 : Int)), (58, 4)]
  | 21 => [(48, (-1 : Int)), (56, 3)]
  | 22 => [(47, (-1 : Int)), (48, 2), (56, 1)]
  | 23 => [(46, 1), (55, (-4 : Int))]
  | 24 => [(45, (-1 : Int))]
  | 25 => [(44, 1), (49, (-3 : Int)), (51, 3), (57, 3), (58, (-3 : Int))]
  | 26 => [(43, (-1 : Int)), (47, 2), (48, 1), (56, (-5 : Int))]
  | 27 => [(42, 1), (46, (-2 : Int)), (55, 2)]
  | 28 => [(41, 1), (42, (-2 : Int)), (46, (-1 : Int)), (55, 4)]
  | 29 => [(40, (-1 : Int)), (45, 3)]
  | 30 => [(39, 1)]
  | 31 => [(38, (-1 : Int)), (40, 3), (45, (-3 : Int))]
  | 32 => [(37, 1), (39, (-2 : Int))]
  | 33 => [(36, (-1 : Int))]
  | 34 => [(35, 1)]
  | 35 => [(34, 1), (53, (-4 : Int)), (60, 2), (62, 4), (65, (-4 : Int))]
  | 36 => [(33, (-1 : Int)), (50, 3), (52, 1), (59, (-5 : Int)), (61, (-1 : Int))]
  | 37 => [(32, 1), (49, (-3 : Int)), (51, (-1 : Int)), (57, 3), (58, 2)]
  | 38 => [(31, (-1 : Int)), (48, 3), (56, (-3 : Int))]
  | 39 => [(30, 1), (32, (-2 : Int)), (44, (-2 : Int)), (49, 4), (51, 2), (57, (-3 : Int)), (58, 2)]
  | 40 => [(29, (-1 : Int)), (31, 3), (43, 2), (47, 1), (48, (-8 : Int)), (56, 2)]
  | 41 => [(28, 1), (42, (-2 : Int)), (46, (-1 : Int)), (55, 4)]
  | 42 => [(27, 1), (28, (-2 : Int)), (41, (-2 : Int)), (42, 4), (55, (-4 : Int))]
  | 43 => [(26, (-1 : Int)), (40, 2), (45, 1)]
  | 44 => [(25, 1), (39, (-2 : Int))]
  | 45 => [(24, (-1 : Int)), (29, 3), (31, (-3 : Int)), (43, 1), (47, (-5 : Int)), (48, 2), (56, 5)]
  | 46 => [(23, 1), (27, (-2 : Int)), (28, (-1 : Int)), (41, (-1 : Int)), (46, 10), (55, (-8 : Int))]
  | 47 => [(22, (-1 : Int)), (26, 2), (40, 1), (45, (-5 : Int))]
  | 48 => [(21, (-1 : Int)), (22, 2), (26, 1), (38, 3), (40, (-8 : Int)), (45, 2)]
  | 49 => [(20, 1), (25, (-3 : Int)), (37, (-3 : Int)), (39, 4)]
  | 50 => [(19, (-1 : Int)), (36, 3)]
  | 51 => [(18, 1), (20, (-3 : Int)), (25, 3), (37, (-1 : Int)), (39, 2)]
  | 52 => [(17, (-1 : Int)), (19, 2), (36, 1)]
  | 53 => [(16, 1), (35, (-4 : Int))]
  | 54 => [(15, (-1 : Int))]
  | 55 => [(14, 1), (23, (-4 : Int)), (27, 2), (28, 4), (41, 4), (42, (-4 : Int)), (46, (-8 : Int)), (55, 6)]
  | 56 => [(13, (-1 : Int)), (21, 3), (22, 1), (26, (-5 : Int)), (38, (-3 : Int)), (40, 2), (45, 5)]
  | 57 => [(12, 1), (20, (-3 : Int)), (25, 3), (37, 3), (39, (-3 : Int))]
  | 58 => [(11, 1), (12, (-2 : Int)), (18, (-2 : Int)), (20, 4), (25, (-3 : Int)), (37, 2), (39, 2)]
  | 59 => [(10, (-1 : Int)), (17, 2), (19, 1), (36, (-5 : Int))]
  | 60 => [(9, 1), (16, (-2 : Int)), (35, 2)]
  | 61 => [(8, (-1 : Int)), (10, 3), (17, 1), (19, (-5 : Int)), (36, (-1 : Int))]
  | 62 => [(7, 1), (9, (-2 : Int)), (16, (-1 : Int)), (35, 4)]
  | 63 => [(6, (-1 : Int)), (15, 3)]
  | 64 => [(5, 1)]
  | 65 => [(4, 1), (7, (-4 : Int)), (9, 2), (16, 4), (35, (-4 : Int))]
  | 66 => [(3, (-1 : Int)), (6, 3), (15, (-3 : Int))]
  | 67 => [(2, 1), (5, (-2 : Int))]
  | 68 => [(1, (-1 : Int))]
  | 69 => [(0, 1)]
  | _ => []

/-- Entry (i, j) of the 70×70 integer Bézout resultant matrix M_Bez. -/
def M_Bez (i j : Fin 70) : Int :=
  rowLookup (M_Bez_rows i) j.val

theorem M_Bez_rows_valid : ∀ i : Fin 70, rowValid 70 (M_Bez_rows i) = true := by
  decide

theorem Q4_vec_support_size :
    ((List.finRange 70).filter (fun i => Q4_vec i != 0)).length = 18 := by
  decide

theorem Q4_vec_weight2 : ∀ i : Fin 70, Q4_vec i ≠ 0 → weight4 i = 2 := by
  decide

theorem w_vec_support_size :
    ((List.finRange 70).filter (fun i => w_vec i != 0)).length = 21 := by
  decide

theorem w_vec_weight0 : ∀ i : Fin 70, w_vec i ≠ 0 → weight4 i = 0 := by
  decide

theorem M_Bez_symm : ∀ i j : Fin 70, M_Bez i j = M_Bez j i := by
  decide

theorem M_Bez_weight_graded :
    ∀ i j : Fin 70, M_Bez i j ≠ 0 → (weight4 i + weight4 j) % 3 = 2 := by
  decide

/-- Gap 3 Certificate (i): M_Bez · w = Q₄ holds identically over ℤ. -/
theorem M_Bez_mul_w :
    ∀ i : Fin 70, listSum (List.finRange 70) (fun j => M_Bez i j * w_vec j) = Q4_vec i := by
  intro i
  change listSum (List.finRange 70) (fun j => rowLookup (M_Bez_rows i) j.val * w_vec j) = Q4_vec i
  rw [listSum_finRange_rowLookup (M_Bez_rows i) (M_Bez_rows_valid i) w_vec]
  revert i
  decide

/-- Gap 3 Certificate (ii): ⟨Q₄, w⟩ = 0 holds identically over ℤ (exact self-isotropy). -/
theorem Q4_dot_w :
    listSum (List.finRange 70) (fun i => Q4_vec i * w_vec i) = 0 := by
  decide

/-- Gap 3 Corollary: Over any commutative ring R, w lies in the radical of M_Bez
    restricted to ker(Q₄): for every u ∈ ker_R(Q₄), uᵀ M_Bez w = 0. -/
theorem w_in_radical_of_ker_Q4 {R : Type} [Lean.Grind.CommRing R] (u : Fin 70 → R)
    (hu : listSum (List.finRange 70) (fun i => intToR (R := R) (Q4_vec i) * u i) = 0) :
    listSum (List.finRange 70)
      (fun i => listSum (List.finRange 70)
        (fun j => u i * intToR (R := R) (M_Bez i j) * intToR (R := R) (w_vec j))) = 0 := by
  have hrow : ∀ i : Fin 70,
      listSum (List.finRange 70) (fun j => u i * intToR (R := R) (M_Bez i j) * intToR (R := R) (w_vec j)) =
      intToR (R := R) (Q4_vec i) * u i := by
    intro i
    have h1 : listSum (List.finRange 70)
        (fun j => u i * intToR (R := R) (M_Bez i j) * intToR (R := R) (w_vec j)) =
        u i * listSum (List.finRange 70) (fun j => intToR (R := R) (M_Bez i j * w_vec j)) := by
      rw [← listSum_mul_left]
      apply listSum_congr; intro j _; rw [intToR_mul]; grind
    rw [h1, ← listSum_intToR, M_Bez_mul_w i]
    grind
  exact (listSum_congr (List.finRange 70) _ _ (fun i _ => hrow i)).trans hu

end Gap3

-- ===========================================================================
-- Section 4: Gap 4 — Exact Unimodular Rank-68 Certificate on ker(Q₄)
-- ===========================================================================

section Gap4

/-- Pivot coordinate 34 (a₁⁴), where Q4_vec pivIdx = -1. -/
def pivIdx : Fin 70 := ⟨34, by omega⟩

theorem Q4_vec_pivIdx : Q4_vec pivIdx = -1 := by decide

/-- The 69 non-pivot coordinates Fin 69 ↪ Fin 70. -/
def nonPiv (r : Fin 69) : Fin 70 := skipIdx pivIdx r

/-- Exact ℤ-basis KB of ker(Q₄): KB r = e_{nonPiv r} + Q4_vec(nonPiv r) · e_{pivIdx}. -/
def KB (r : Fin 69) (k : Fin 70) : Int :=
  (if k = nonPiv r then 1 else 0) + (if k = pivIdx then Q4_vec (nonPiv r) else 0)

theorem KB_in_ker_Q4 :
    ∀ r : Fin 69, listSum (List.finRange 70) (fun k => Q4_vec k * KB r k) = 0 := by
  intro r
  have hsplit : ∀ k : Fin 70, Q4_vec k * KB r k =
      (if nonPiv r = k then (1 : Int) else 0) * Q4_vec k +
      (if pivIdx = k then (1 : Int) else 0) * (Q4_vec k * Q4_vec (nonPiv r)) := by
    intro k
    unfold KB
    by_cases h1 : k = nonPiv r <;> by_cases h2 : k = pivIdx
    · exact absurd (h1.symm.trans h2) (skipIdx_ne pivIdx r)
    · have h1' : nonPiv r = k := h1.symm
      have h2' : pivIdx ≠ k := fun e => h2 e.symm
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1', ite_eq_right h2']; grind
    · have h1' : nonPiv r ≠ k := fun e => h1 e.symm
      have h2' : pivIdx = k := h2.symm
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1', ite_eq_left h2']; grind
    · have h1' : nonPiv r ≠ k := fun e => h1 e.symm
      have h2' : pivIdx ≠ k := fun e => h2 e.symm
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']; grind
  have hsum := listSum_congr (List.finRange 70) _ _ (fun k _ => hsplit k)
  rw [hsum, listSum_add,
    listSum_finRange_ite_eq (nonPiv r), listSum_finRange_ite_eq pivIdx, Q4_vec_pivIdx]
  grind

/-- Exact 69×69 restricted Gram matrix R_ker i j = (KB i)ᵀ M_Bez (KB j). -/
def R_ker (i j : Fin 69) : Int :=
  M_Bez (nonPiv i) (nonPiv j)
  + Q4_vec (nonPiv j) * M_Bez (nonPiv i) pivIdx
  + Q4_vec (nonPiv i) * M_Bez pivIdx (nonPiv j)
  + Q4_vec (nonPiv i) * Q4_vec (nonPiv j) * M_Bez pivIdx pivIdx

/-- Proof that R_ker i j equals the full bilinear pairing ∑ a, ∑ c, KB i a * M_Bez a c * KB j c. -/
theorem R_ker_eq_pairing (i j : Fin 69) :
    listSum (List.finRange 70)
      (fun a => listSum (List.finRange 70) (fun c => KB i a * M_Bez a c * KB j c)) =
    R_ker i j := by
  have hinner : ∀ a : Fin 70,
      listSum (List.finRange 70) (fun c => KB i a * M_Bez a c * KB j c) =
      KB i a * (M_Bez a (nonPiv j) + Q4_vec (nonPiv j) * M_Bez a pivIdx) := by
    intro a
    have hsplit : ∀ c : Fin 70, KB i a * M_Bez a c * KB j c =
        (if nonPiv j = c then (1 : Int) else 0) * (KB i a * M_Bez a c) +
        (if pivIdx = c then (1 : Int) else 0) * (KB i a * M_Bez a c * Q4_vec (nonPiv j)) := by
      intro c; unfold KB
      by_cases h1 : c = nonPiv j <;> by_cases h2 : c = pivIdx
      · exact absurd (h1.symm.trans h2) (skipIdx_ne pivIdx j)
      · have h1' : nonPiv j = c := h1.symm; have h2' : pivIdx ≠ c := fun e => h2 e.symm
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1', ite_eq_right h2']; grind
      · have h1' : nonPiv j ≠ c := fun e => h1 e.symm; have h2' : pivIdx = c := h2.symm
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1', ite_eq_left h2']; grind
      · have h1' : nonPiv j ≠ c := fun e => h1 e.symm; have h2' : pivIdx ≠ c := fun e => h2 e.symm
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']; grind
    have hsum := listSum_congr (List.finRange 70) _ _ (fun c _ => hsplit c)
    rw [hsum, listSum_add,
      listSum_finRange_ite_eq (nonPiv j), listSum_finRange_ite_eq pivIdx]
    grind
  have hsum1 := listSum_congr (List.finRange 70) _ _ (fun a _ => hinner a)
  rw [hsum1]
  let g : Fin 70 → Int := fun a => M_Bez a (nonPiv j) + Q4_vec (nonPiv j) * M_Bez a pivIdx
  have houter : ∀ a : Fin 70, KB i a * g a =
      (if nonPiv i = a then (1 : Int) else 0) * g a +
      (if pivIdx = a then (1 : Int) else 0) * (Q4_vec (nonPiv i) * g a) := by
    intro a; unfold KB
    by_cases h1 : a = nonPiv i <;> by_cases h2 : a = pivIdx
    · exact absurd (h1.symm.trans h2) (skipIdx_ne pivIdx i)
    · have h1' : nonPiv i = a := h1.symm; have h2' : pivIdx ≠ a := fun e => h2 e.symm
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1', ite_eq_right h2']; grind
    · have h1' : nonPiv i ≠ a := fun e => h1 e.symm; have h2' : pivIdx = a := h2.symm
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1', ite_eq_left h2']; grind
    · have h1' : nonPiv i ≠ a := fun e => h1 e.symm; have h2' : pivIdx ≠ a := fun e => h2 e.symm
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']; grind
  have hsum2 := listSum_congr (List.finRange 70) _ _ (fun a _ => houter a)
  rw [hsum2, listSum_add,
    listSum_finRange_ite_eq (nonPiv i), listSum_finRange_ite_eq pivIdx]
  unfold R_ker; dsimp only [g]; grind

/-- Sparse rows of R_ker (245 nonzero entries total). -/
def R_ker_rows (i : Fin 69) : List (Nat × Int) :=
  match i.val with
  | 0 => [(68, 1)]
  | 1 => [(67, (-1 : Int))]
  | 2 => [(66, 1)]
  | 3 => [(34, (-21952 : Int)), (65, (-1 : Int))]
  | 4 => [(64, 1)]
  | 5 => [(63, 1), (66, (-2 : Int))]
  | 6 => [(34, 87808), (62, (-1 : Int)), (65, 3)]
  | 7 => [(61, 1), (64, (-4 : Int))]
  | 8 => [(60, (-1 : Int))]
  | 9 => [(59, 1), (61, (-2 : Int)), (64, 2)]
  | 10 => [(58, (-1 : Int)), (60, 3)]
  | 11 => [(34, (-784 : Int)), (57, 1)]
  | 12 => [(34, 3136), (56, 1), (57, (-2 : Int))]
  | 13 => [(55, (-1 : Int))]
  | 14 => [(54, 1)]
  | 15 => [(34, (-175616 : Int)), (53, (-1 : Int)), (62, 3), (65, (-3 : Int))]
  | 16 => [(52, 1), (59, (-2 : Int)), (61, (-1 : Int)), (64, 4)]
  | 17 => [(51, (-1 : Int)), (58, 2), (60, 1)]
  | 18 => [(50, 1), (57, (-2 : Int))]
  | 19 => [(49, (-1 : Int)), (51, 2), (58, 1), (60, (-5 : Int))]
  | 20 => [(34, (-1568 : Int)), (48, 1), (50, (-3 : Int)), (56, (-3 : Int)), (57, 4)]
  | 21 => [(47, (-1 : Int)), (55, 3)]
  | 22 => [(46, (-1 : Int)), (47, 2), (55, 1)]
  | 23 => [(45, 1), (54, (-4 : Int))]
  | 24 => [(44, (-1 : Int))]
  | 25 => [(34, (-9408 : Int)), (43, 1), (48, (-3 : Int)), (50, 3), (56, 3), (57, (-3 : Int))]
  | 26 => [(42, (-1 : Int)), (46, 2), (47, 1), (55, (-5 : Int))]
  | 27 => [(41, 1), (45, (-2 : Int)), (54, 2)]
  | 28 => [(40, 1), (41, (-2 : Int)), (45, (-1 : Int)), (54, 4)]
  | 29 => [(34, (-56 : Int)), (39, (-1 : Int)), (44, 3)]
  | 30 => [(38, 1)]
  | 31 => [(34, (-168 : Int)), (37, (-1 : Int)), (39, 3), (44, (-3 : Int))]
  | 32 => [(36, 1), (38, (-2 : Int))]
  | 33 => [(35, (-1 : Int))]
  | 34 => [(3, (-21952 : Int)), (6, 87808), (11, (-784 : Int)), (12, 3136), (15, (-175616 : Int)), (20, (-1568 : Int)), (25, (-9408 : Int)), (29, (-56 : Int)), (31, (-168 : Int)), (36, 9408), (38, (-12544 : Int)), (42, 224), (47, 224), (52, 4), (55, (-1344 : Int)), (59, (-14 : Int)), (61, 4), (64, 60)]
  | 35 => [(33, (-1 : Int)), (49, 3), (51, 1), (58, (-5 : Int)), (60, (-1 : Int))]
  | 36 => [(32, 1), (34, 9408), (48, (-3 : Int)), (50, (-1 : Int)), (56, 3), (57, 2)]
  | 37 => [(31, (-1 : Int)), (47, 3), (55, (-3 : Int))]
  | 38 => [(30, 1), (32, (-2 : Int)), (34, (-12544 : Int)), (43, (-2 : Int)), (48, 4), (50, 2), (56, (-3 : Int)), (57, 2)]
  | 39 => [(29, (-1 : Int)), (31, 3), (42, 2), (46, 1), (47, (-8 : Int)), (55, 2)]
  | 40 => [(28, 1), (41, (-2 : Int)), (45, (-1 : Int)), (54, 4)]
  | 41 => [(27, 1), (28, (-2 : Int)), (40, (-2 : Int)), (41, 4), (54, (-4 : Int))]
  | 42 => [(26, (-1 : Int)), (34, 224), (39, 2), (44, 1)]
  | 43 => [(25, 1), (38, (-2 : Int))]
  | 44 => [(24, (-1 : Int)), (29, 3), (31, (-3 : Int)), (42, 1), (46, (-5 : Int)), (47, 2), (55, 5)]
  | 45 => [(23, 1), (27, (-2 : Int)), (28, (-1 : Int)), (40, (-1 : Int)), (45, 10), (54, (-8 : Int))]
  | 46 => [(22, (-1 : Int)), (26, 2), (39, 1), (44, (-5 : Int))]
  | 47 => [(21, (-1 : Int)), (22, 2), (26, 1), (34, 224), (37, 3), (39, (-8 : Int)), (44, 2)]
  | 48 => [(20, 1), (25, (-3 : Int)), (36, (-3 : Int)), (38, 4)]
  | 49 => [(19, (-1 : Int)), (35, 3)]
  | 50 => [(18, 1), (20, (-3 : Int)), (25, 3), (36, (-1 : Int)), (38, 2)]
  | 51 => [(17, (-1 : Int)), (19, 2), (35, 1)]
  | 52 => [(16, 1), (34, 4)]
  | 53 => [(15, (-1 : Int))]
  | 54 => [(14, 1), (23, (-4 : Int)), (27, 2), (28, 4), (40, 4), (41, (-4 : Int)), (45, (-8 : Int)), (54, 6)]
  | 55 => [(13, (-1 : Int)), (21, 3), (22, 1), (26, (-5 : Int)), (34, (-1344 : Int)), (37, (-3 : Int)), (39, 2), (44, 5)]
  | 56 => [(12, 1), (20, (-3 : Int)), (25, 3), (36, 3), (38, (-3 : Int))]
  | 57 => [(11, 1), (12, (-2 : Int)), (18, (-2 : Int)), (20, 4), (25, (-3 : Int)), (36, 2), (38, 2)]
  | 58 => [(10, (-1 : Int)), (17, 2), (19, 1), (35, (-5 : Int))]
  | 59 => [(9, 1), (16, (-2 : Int)), (34, (-14 : Int))]
  | 60 => [(8, (-1 : Int)), (10, 3), (17, 1), (19, (-5 : Int)), (35, (-1 : Int))]
  | 61 => [(7, 1), (9, (-2 : Int)), (16, (-1 : Int)), (34, 4)]
  | 62 => [(6, (-1 : Int)), (15, 3)]
  | 63 => [(5, 1)]
  | 64 => [(4, 1), (7, (-4 : Int)), (9, 2), (16, 4), (34, 60)]
  | 65 => [(3, (-1 : Int)), (6, 3), (15, (-3 : Int))]
  | 66 => [(2, 1), (5, (-2 : Int))]
  | 67 => [(1, (-1 : Int))]
  | 68 => [(0, 1)]
  | _ => []

theorem R_ker_rows_valid : ∀ i : Fin 69, rowValid 69 (R_ker_rows i) = true := by
  decide

theorem R_ker_eq_sparse : ∀ i j : Fin 69, R_ker i j = rowLookup (R_ker_rows i) j.val := by
  decide

/-- The witness w expressed in KB coordinates (w_ker r = w_vec (nonPiv r)). -/
def w_ker (r : Fin 69) : Int := w_vec (nonPiv r)

/-- Dropped coordinate 34 (a₀ a₄³), where w_ker pDrop = -1. -/
def pDrop : Fin 69 := ⟨34, by omega⟩

theorem w_ker_pDrop : w_ker pDrop = -1 := by decide

theorem w_ker_ne_zero : ∃ r : Fin 69, w_ker r ≠ 0 :=
  ⟨pDrop, by rw [w_ker_pDrop]; omega⟩

/-- Gap 4 Upper Bound (rank ≤ 68): R_ker · w_ker = 0 identically over ℤ,
    so ker(R_ker) is nontrivial (spanned at least by w_ker ≠ 0). -/
theorem R_ker_mul_w_ker :
    ∀ i : Fin 69, listSum (List.finRange 69) (fun j => R_ker i j * w_ker j) = 0 := by
  intro i
  have hsum : listSum (List.finRange 69) (fun j => R_ker i j * w_ker j) =
      listSum (List.finRange 69) (fun j => rowLookup (R_ker_rows i) j.val * w_ker j) :=
    listSum_congr (List.finRange 69) _ _ (fun j _ => by rw [R_ker_eq_sparse i j])
  rw [hsum, listSum_finRange_rowLookup (R_ker_rows i) (R_ker_rows_valid i) w_ker]
  have hchk : (List.finRange 69).all (fun r => sparseDot (R_ker_rows r) w_ker == 0) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hchk i (List.mem_finRange i))

/-- The 68 remaining coordinates Fin 68 ↪ Fin 69 after dropping pDrop. -/
def idx68 (i : Fin 68) : Fin 69 := skipIdx pDrop i

/-- The 68×68 unimodular principal submatrix R68 of R_ker. -/
def R68 (i j : Fin 68) : Int := R_ker (idx68 i) (idx68 j)

/-- Sparse rows of R68 (max 8 entries per row). -/
def R68_rows (i : Fin 68) : List (Nat × Int) :=
  match i.val with
  | 0 => [(67, 1)]
  | 1 => [(66, (-1 : Int))]
  | 2 => [(65, 1)]
  | 3 => [(64, (-1 : Int))]
  | 4 => [(63, 1)]
  | 5 => [(62, 1), (65, (-2 : Int))]
  | 6 => [(61, (-1 : Int)), (64, 3)]
  | 7 => [(60, 1), (63, (-4 : Int))]
  | 8 => [(59, (-1 : Int))]
  | 9 => [(58, 1), (60, (-2 : Int)), (63, 2)]
  | 10 => [(57, (-1 : Int)), (59, 3)]
  | 11 => [(56, 1)]
  | 12 => [(55, 1), (56, (-2 : Int))]
  | 13 => [(54, (-1 : Int))]
  | 14 => [(53, 1)]
  | 15 => [(52, (-1 : Int)), (61, 3), (64, (-3 : Int))]
  | 16 => [(51, 1), (58, (-2 : Int)), (60, (-1 : Int)), (63, 4)]
  | 17 => [(50, (-1 : Int)), (57, 2), (59, 1)]
  | 18 => [(49, 1), (56, (-2 : Int))]
  | 19 => [(48, (-1 : Int)), (50, 2), (57, 1), (59, (-5 : Int))]
  | 20 => [(47, 1), (49, (-3 : Int)), (55, (-3 : Int)), (56, 4)]
  | 21 => [(46, (-1 : Int)), (54, 3)]
  | 22 => [(45, (-1 : Int)), (46, 2), (54, 1)]
  | 23 => [(44, 1), (53, (-4 : Int))]
  | 24 => [(43, (-1 : Int))]
  | 25 => [(42, 1), (47, (-3 : Int)), (49, 3), (55, 3), (56, (-3 : Int))]
  | 26 => [(41, (-1 : Int)), (45, 2), (46, 1), (54, (-5 : Int))]
  | 27 => [(40, 1), (44, (-2 : Int)), (53, 2)]
  | 28 => [(39, 1), (40, (-2 : Int)), (44, (-1 : Int)), (53, 4)]
  | 29 => [(38, (-1 : Int)), (43, 3)]
  | 30 => [(37, 1)]
  | 31 => [(36, (-1 : Int)), (38, 3), (43, (-3 : Int))]
  | 32 => [(35, 1), (37, (-2 : Int))]
  | 33 => [(34, (-1 : Int))]
  | 34 => [(33, (-1 : Int)), (48, 3), (50, 1), (57, (-5 : Int)), (59, (-1 : Int))]
  | 35 => [(32, 1), (47, (-3 : Int)), (49, (-1 : Int)), (55, 3), (56, 2)]
  | 36 => [(31, (-1 : Int)), (46, 3), (54, (-3 : Int))]
  | 37 => [(30, 1), (32, (-2 : Int)), (42, (-2 : Int)), (47, 4), (49, 2), (55, (-3 : Int)), (56, 2)]
  | 38 => [(29, (-1 : Int)), (31, 3), (41, 2), (45, 1), (46, (-8 : Int)), (54, 2)]
  | 39 => [(28, 1), (40, (-2 : Int)), (44, (-1 : Int)), (53, 4)]
  | 40 => [(27, 1), (28, (-2 : Int)), (39, (-2 : Int)), (40, 4), (53, (-4 : Int))]
  | 41 => [(26, (-1 : Int)), (38, 2), (43, 1)]
  | 42 => [(25, 1), (37, (-2 : Int))]
  | 43 => [(24, (-1 : Int)), (29, 3), (31, (-3 : Int)), (41, 1), (45, (-5 : Int)), (46, 2), (54, 5)]
  | 44 => [(23, 1), (27, (-2 : Int)), (28, (-1 : Int)), (39, (-1 : Int)), (44, 10), (53, (-8 : Int))]
  | 45 => [(22, (-1 : Int)), (26, 2), (38, 1), (43, (-5 : Int))]
  | 46 => [(21, (-1 : Int)), (22, 2), (26, 1), (36, 3), (38, (-8 : Int)), (43, 2)]
  | 47 => [(20, 1), (25, (-3 : Int)), (35, (-3 : Int)), (37, 4)]
  | 48 => [(19, (-1 : Int)), (34, 3)]
  | 49 => [(18, 1), (20, (-3 : Int)), (25, 3), (35, (-1 : Int)), (37, 2)]
  | 50 => [(17, (-1 : Int)), (19, 2), (34, 1)]
  | 51 => [(16, 1)]
  | 52 => [(15, (-1 : Int))]
  | 53 => [(14, 1), (23, (-4 : Int)), (27, 2), (28, 4), (39, 4), (40, (-4 : Int)), (44, (-8 : Int)), (53, 6)]
  | 54 => [(13, (-1 : Int)), (21, 3), (22, 1), (26, (-5 : Int)), (36, (-3 : Int)), (38, 2), (43, 5)]
  | 55 => [(12, 1), (20, (-3 : Int)), (25, 3), (35, 3), (37, (-3 : Int))]
  | 56 => [(11, 1), (12, (-2 : Int)), (18, (-2 : Int)), (20, 4), (25, (-3 : Int)), (35, 2), (37, 2)]
  | 57 => [(10, (-1 : Int)), (17, 2), (19, 1), (34, (-5 : Int))]
  | 58 => [(9, 1), (16, (-2 : Int))]
  | 59 => [(8, (-1 : Int)), (10, 3), (17, 1), (19, (-5 : Int)), (34, (-1 : Int))]
  | 60 => [(7, 1), (9, (-2 : Int)), (16, (-1 : Int))]
  | 61 => [(6, (-1 : Int)), (15, 3)]
  | 62 => [(5, 1)]
  | 63 => [(4, 1), (7, (-4 : Int)), (9, 2), (16, 4)]
  | 64 => [(3, (-1 : Int)), (6, 3), (15, (-3 : Int))]
  | 65 => [(2, 1), (5, (-2 : Int))]
  | 66 => [(1, (-1 : Int))]
  | 67 => [(0, 1)]
  | _ => []

theorem R68_rows_valid : ∀ i : Fin 68, rowValid 68 (R68_rows i) = true := by
  decide

theorem R68_eq_sparse : ∀ i j : Fin 68, R68 i j = rowLookup (R68_rows i) j.val := by
  decide

theorem R68_symm : ∀ i j : Fin 68, R68 i j = R68 j i := by
  decide

/-- Sparse rows of the exact symmetric integer inverse R68_inv of R68
    (211 nonzero entries total, max |entry| = 90, max 8 entries per row). -/
def R68_inv_rows (i : Fin 68) : List (Nat × Int) :=
  match i.val with
  | 0 => [(67, 1)]
  | 1 => [(66, (-1 : Int))]
  | 2 => [(62, 2), (65, 1)]
  | 3 => [(52, (-6 : Int)), (61, (-3 : Int)), (64, (-1 : Int))]
  | 4 => [(51, 12), (58, 6), (60, 4), (63, 1)]
  | 5 => [(62, 1)]
  | 6 => [(52, (-3 : Int)), (61, (-1 : Int))]
  | 7 => [(51, 5), (58, 2), (60, 1)]
  | 8 => [(33, (-27 : Int)), (48, (-12 : Int)), (50, (-7 : Int)), (57, (-3 : Int)), (59, (-1 : Int))]
  | 9 => [(51, 2), (58, 1)]
  | 10 => [(33, (-12 : Int)), (48, (-5 : Int)), (50, (-2 : Int)), (57, (-1 : Int))]
  | 11 => [(30, 34), (32, 18), (42, 15), (47, 8), (49, 2), (55, 2), (56, 1)]
  | 12 => [(30, 15), (32, 6), (42, 6), (47, 3), (55, 1)]
  | 13 => [(24, (-51 : Int)), (29, (-27 : Int)), (31, (-6 : Int)), (41, (-12 : Int)), (45, (-7 : Int)), (46, (-3 : Int)), (54, (-1 : Int))]
  | 14 => [(14, 90), (23, 48), (27, 28), (28, 12), (39, 12), (40, 6), (44, 4), (53, 1)]
  | 15 => [(52, (-1 : Int))]
  | 16 => [(51, 1)]
  | 17 => [(33, (-7 : Int)), (48, (-2 : Int)), (50, (-1 : Int))]
  | 18 => [(30, 18), (32, 10), (42, 6), (47, 3), (49, 1)]
  | 19 => [(33, (-3 : Int)), (48, (-1 : Int))]
  | 20 => [(30, 8), (32, 3), (42, 3), (47, 1)]
  | 21 => [(24, (-27 : Int)), (29, (-13 : Int)), (31, (-3 : Int)), (41, (-5 : Int)), (45, (-2 : Int)), (46, (-1 : Int))]
  | 22 => [(24, (-12 : Int)), (29, (-5 : Int)), (41, (-2 : Int)), (45, (-1 : Int))]
  | 23 => [(14, 48), (23, 24), (27, 12), (28, 5), (39, 5), (40, 2), (44, 1)]
  | 24 => [(13, (-51 : Int)), (21, (-27 : Int)), (22, (-12 : Int)), (26, (-7 : Int)), (36, (-6 : Int)), (38, (-3 : Int)), (43, (-1 : Int))]
  | 25 => [(30, 2), (42, 1)]
  | 26 => [(24, (-7 : Int)), (29, (-2 : Int)), (41, (-1 : Int))]
  | 27 => [(14, 28), (23, 12), (27, 4), (28, 2), (39, 2), (40, 1)]
  | 28 => [(14, 12), (23, 5), (27, 2), (39, 1)]
  | 29 => [(13, (-27 : Int)), (21, (-13 : Int)), (22, (-5 : Int)), (26, (-2 : Int)), (36, (-3 : Int)), (38, (-1 : Int))]
  | 30 => [(11, 34), (12, 15), (18, 18), (20, 8), (25, 2), (35, 2), (37, 1)]
  | 31 => [(13, (-6 : Int)), (21, (-3 : Int)), (36, (-1 : Int))]
  | 32 => [(11, 18), (12, 6), (18, 10), (20, 3), (35, 1)]
  | 33 => [(8, (-27 : Int)), (10, (-12 : Int)), (17, (-7 : Int)), (19, (-3 : Int)), (34, (-1 : Int))]
  | 34 => [(33, (-1 : Int))]
  | 35 => [(30, 2), (32, 1)]
  | 36 => [(24, (-6 : Int)), (29, (-3 : Int)), (31, (-1 : Int))]
  | 37 => [(30, 1)]
  | 38 => [(24, (-3 : Int)), (29, (-1 : Int))]
  | 39 => [(14, 12), (23, 5), (27, 2), (28, 1)]
  | 40 => [(14, 6), (23, 2), (27, 1)]
  | 41 => [(13, (-12 : Int)), (21, (-5 : Int)), (22, (-2 : Int)), (26, (-1 : Int))]
  | 42 => [(11, 15), (12, 6), (18, 6), (20, 3), (25, 1)]
  | 43 => [(24, (-1 : Int))]
  | 44 => [(14, 4), (23, 1)]
  | 45 => [(13, (-7 : Int)), (21, (-2 : Int)), (22, (-1 : Int))]
  | 46 => [(13, (-3 : Int)), (21, (-1 : Int))]
  | 47 => [(11, 8), (12, 3), (18, 3), (20, 1)]
  | 48 => [(8, (-12 : Int)), (10, (-5 : Int)), (17, (-2 : Int)), (19, (-1 : Int))]
  | 49 => [(11, 2), (18, 1)]
  | 50 => [(8, (-7 : Int)), (10, (-2 : Int)), (17, (-1 : Int))]
  | 51 => [(4, 12), (7, 5), (9, 2), (16, 1)]
  | 52 => [(3, (-6 : Int)), (6, (-3 : Int)), (15, (-1 : Int))]
  | 53 => [(14, 1)]
  | 54 => [(13, (-1 : Int))]
  | 55 => [(11, 2), (12, 1)]
  | 56 => [(11, 1)]
  | 57 => [(8, (-3 : Int)), (10, (-1 : Int))]
  | 58 => [(4, 6), (7, 2), (9, 1)]
  | 59 => [(8, (-1 : Int))]
  | 60 => [(4, 4), (7, 1)]
  | 61 => [(3, (-3 : Int)), (6, (-1 : Int))]
  | 62 => [(2, 2), (5, 1)]
  | 63 => [(4, 1)]
  | 64 => [(3, (-1 : Int))]
  | 65 => [(2, 1)]
  | 66 => [(1, (-1 : Int))]
  | 67 => [(0, 1)]
  | _ => []

/-- Entry (i, j) of the exact integer inverse R68_inv. -/
def R68_inv (i j : Fin 68) : Int := rowLookup (R68_inv_rows i) j.val

theorem R68_inv_rows_valid : ∀ i : Fin 68, rowValid 68 (R68_inv_rows i) = true := by
  decide

theorem R68_inv_symm : ∀ i j : Fin 68, R68_inv i j = R68_inv j i := by
  decide

private def checkR68Inv : Bool :=
  (List.finRange 68).all (fun i =>
    (List.finRange 68).all (fun j =>
      sparseDot (R68_inv_rows i) (fun k : Fin 68 => rowLookup (R68_rows j) k.val) ==
      if i == j then (1 : Int) else 0))

private theorem checkR68Inv_eq_true : checkR68Inv = true := by
  decide

/-- Gap 4 Unimodular Inverse Certificate (R68_inv * R68 = I₆₈ over ℤ):
    Kernel-checked exact identity over ℤ (no native_decide), proving R68 is unimodular
    (det = ±1) and invertible over every commutative ring R. -/
theorem R68_inv_mul_R68 :
    ∀ i j : Fin 68,
      listSum (List.finRange 68) (fun k => R68_inv i k * R68 k j) = if i = j then 1 else 0 := by
  intro i j
  have h1 : listSum (List.finRange 68) (fun k => R68_inv i k * R68 k j) =
      listSum (List.finRange 68) (fun k => rowLookup (R68_inv_rows i) k.val * rowLookup (R68_rows j) k.val) := by
    apply listSum_congr
    intro k _
    rw [R68_symm k j, R68_eq_sparse j k]; rfl
  rw [h1, listSum_finRange_rowLookup (R68_inv_rows i) (R68_inv_rows_valid i)
    (fun k => rowLookup (R68_rows j) k.val)]
  have hchk := checkR68Inv_eq_true
  unfold checkR68Inv at hchk
  have hrow := List.all_eq_true.mp hchk i (List.mem_finRange i)
  have hcell := List.all_eq_true.mp hrow j (List.mem_finRange j)
  simp only [beq_iff_eq] at hcell
  by_cases h : i = j <;> simp [h] at hcell ⊢ <;> exact hcell

/-- Right-inverse identity R68 * R68_inv = I₆₈ over ℤ (immediate from symmetry). -/
theorem R68_mul_R68_inv :
    ∀ i j : Fin 68,
      listSum (List.finRange 68) (fun k => R68 i k * R68_inv k j) = if i = j then 1 else 0 := by
  intro i j
  have h1 : listSum (List.finRange 68) (fun k => R68 i k * R68_inv k j) =
      listSum (List.finRange 68) (fun k => R68_inv j k * R68 k i) := by
    apply listSum_congr
    intro k _
    rw [R68_symm i k, R68_inv_symm k j]; grind
  rw [h1, R68_inv_mul_R68 j i]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Gap 4 Lower Bound (rank ≥ 68 over every commutative ring R):
    R68 has trivial kernel over every Lean.Grind.CommRing R (ℤ, ℚ, 𝔽_p for all p). -/
theorem R68_ker_trivial {R : Type} [Lean.Grind.CommRing R] (v : Fin 68 → R)
    (hv : ∀ i : Fin 68, listSum (List.finRange 68) (fun j => intToR (R := R) (R68 i j) * v j) = 0) :
    ∀ i : Fin 68, v i = 0 := by
  intro i
  have h0 : listSum (List.finRange 68)
      (fun k => intToR (R := R) (R68_inv i k) *
        listSum (List.finRange 68) (fun j => intToR (R := R) (R68 k j) * v j)) = 0 := by
    apply listSum_zero
    intro k _
    rw [hv k]; grind
  have h1 : listSum (List.finRange 68)
      (fun k => intToR (R := R) (R68_inv i k) *
        listSum (List.finRange 68) (fun j => intToR (R := R) (R68 k j) * v j)) =
      listSum (List.finRange 68)
        (fun j => intToR (R := R) (listSum (List.finRange 68) (fun k => R68_inv i k * R68 k j)) * v j) := by
    have hmul : ∀ k : Fin 68,
        intToR (R := R) (R68_inv i k) * listSum (List.finRange 68) (fun j => intToR (R := R) (R68 k j) * v j) =
        listSum (List.finRange 68) (fun j => intToR (R := R) (R68_inv i k * R68 k j) * v j) := by
      intro k
      rw [← listSum_mul_left]
      apply listSum_congr; intro j _; rw [intToR_mul]; grind
    have hsum := listSum_congr (List.finRange 68) _ _ (fun k _ => hmul k)
    rw [hsum, listSum_swap]
    apply listSum_congr
    intro j _
    rw [listSum_mul_right, listSum_intToR]
  rw [h1] at h0
  have h2 : listSum (List.finRange 68)
      (fun j => intToR (R := R) (listSum (List.finRange 68) (fun k => R68_inv i k * R68 k j)) * v j) = v i := by
    have hcongr : ∀ j : Fin 68,
        intToR (R := R) (listSum (List.finRange 68) (fun k => R68_inv i k * R68 k j)) * v j =
        (if i = j then (1 : R) else 0) * v j := by
      intro j
      rw [R68_inv_mul_R68 i j]
      by_cases h : i = j
      · simp only [h, ite_true, intToR_one]
      · simp only [h, ite_false, intToR_zero]
    have hsum := listSum_congr (List.finRange 68) _ _ (fun j _ => hcongr j)
    rw [hsum, listSum_finRange_ite_eq i v]
  rw [h2] at h0
  exact h0

/-- Gap 4 Exact Rank-68 / 1-D Radical Theorem:
    Over every commutative ring R, the kernel of R_ker (i.e. the radical of M_Bez
    restricted to ker(Q₄)) is exactly the 1-dimensional R-span of w_ker:
    every v ∈ ker_R(R_ker) satisfies v = -(v pDrop) · w_ker. -/
theorem R_ker_radical_eq_span_w_ker {R : Type} [Lean.Grind.CommRing R] (v : Fin 69 → R)
    (hv : ∀ i : Fin 69, listSum (List.finRange 69) (fun j => intToR (R := R) (R_ker i j) * v j) = 0) :
    ∀ i : Fin 69, v i = -(v pDrop) * intToR (R := R) (w_ker i) := by
  let u : Fin 69 → R := fun i => v i + v pDrop * intToR (R := R) (w_ker i)
  have hu_drop : u pDrop = 0 := by
    dsimp only [u]
    rw [w_ker_pDrop, intToR_neg, intToR_one]; grind
  have hu_ker : ∀ i : Fin 69,
      listSum (List.finRange 69) (fun j => intToR (R := R) (R_ker i j) * u j) = 0 := by
    intro i
    have hsplit : ∀ j : Fin 69,
        intToR (R := R) (R_ker i j) * u j =
        intToR (R := R) (R_ker i j) * v j + v pDrop * intToR (R := R) (R_ker i j * w_ker j) := by
      intro j; dsimp only [u]; rw [intToR_mul]; grind
    have hsum := listSum_congr (List.finRange 69) _ _ (fun j _ => hsplit j)
    rw [hsum, listSum_add, hv i,
      listSum_mul_left, ← listSum_intToR, R_ker_mul_w_ker i, intToR_zero]
    grind
  have hu68 : ∀ i : Fin 68,
      listSum (List.finRange 68) (fun j => intToR (R := R) (R68 i j) * u (idx68 j)) = 0 := by
    intro i
    have hfull := hu_ker (idx68 i)
    rw [listSum_erase_add (List.nodup_finRange 69) (List.mem_finRange pDrop), hu_drop] at hfull
    have hmap : (List.finRange 68).map idx68 = (List.finRange 69).erase pDrop := by decide
    have hsum : listSum (List.finRange 68) (fun j => intToR (R := R) (R68 i j) * u (idx68 j)) =
        listSum ((List.finRange 69).erase pDrop) (fun j => intToR (R := R) (R_ker (idx68 i) j) * u j) := by
      rw [← hmap, listSum_map]; rfl
    rw [hsum]; grind
  have htriv := R68_ker_trivial (fun j => u (idx68 j)) hu68
  intro i
  have hui : u i = 0 := by
    by_cases hi : i = pDrop
    · subst hi; exact hu_drop
    · by_cases hlt : i.val < pDrop.val
      · have h := htriv ⟨i.val, by omega⟩
        have heq : idx68 ⟨i.val, by omega⟩ = i := by
          unfold idx68 skipIdx; simp [hlt]
        rwa [heq] at h
      · have hne : i.val ≠ pDrop.val := fun e => hi (Fin.ext e)
        have h := htriv ⟨i.val - 1, by omega⟩
        have heq : idx68 ⟨i.val - 1, by omega⟩ = i := by
          unfold idx68 skipIdx
          have hge : ¬ (i.val - 1 < pDrop.val) := by omega
          simp only [hge, dite_false]
          apply Fin.ext; dsimp only; omega
        rwa [heq] at h
  dsimp only [u] at hui
  grind

/-- Integer specialization of R68_ker_trivial. -/
theorem R68_ker_trivial_int (v : Fin 68 → Int)
    (hv : ∀ i : Fin 68, listSum (List.finRange 68) (fun j => R68 i j * v j) = 0) :
    ∀ i : Fin 68, v i = 0 :=
  R68_ker_trivial (R := Int) v hv

/-- Integer specialization of R_ker_radical_eq_span_w_ker. -/
theorem R_ker_radical_eq_span_w_ker_int (v : Fin 69 → Int)
    (hv : ∀ i : Fin 69, listSum (List.finRange 69) (fun j => R_ker i j * v j) = 0) :
    ∀ i : Fin 69, v i = -(v pDrop) * w_ker i :=
  R_ker_radical_eq_span_w_ker (R := Int) v hv

end Gap4

end Semaev
