module

public import QWEEG.Poisson
public import QWEEG.Rounding

/-!
# QWEEG.Banaszczyk — Banaszczyk's Gaussian tail bound, and the discharge of `SamplingModel.close`

**Banaszczyk's lemma** (Banaszczyk 1993, Lemma 1.5; Micciancio–Regev 2004, Lemma 4.4 form):

  `ρ_s(L \ √n·s·B) ≤ 2⁻ⁿ · ρ_s(L)`.

* `tailMass_le_of_doubling` / `banaszczyk_of_doubling` : the bound for **any** countable family of
  lattice-point norms (`pts`) satisfying the mass-doubling inequality
  `MassDoubling n s pts : ρ_{2s}(L) ≤ 2ⁿ ρ_s(L)` (plus summability at `2s`). The proof is the
  classical scaling trick with `t = 1/4`: on the far set, `ρ_s(x) ≤ e^{-3πn/4} ρ_{2s}(x)`, so the
  tail is `≤ e^{-3πn/4}·2ⁿ·ρ_s(L) = (2e^{-3π/4})ⁿ ρ_s(L) ≤ 2⁻ⁿ ρ_s(L)`.
* `banaszczyk_Zn` : **fully proved for the integer lattice `ℤⁿ` at every width `s > 0`**, with
  `MassDoubling` discharged by Poisson summation (`QWEEG.Poisson.rhoSum_two_mul_le`).
* `closeToCoset_add_of_not_far` : the deterministic step "error in the typical set ⇒ sample close
  to the coset set".

**Moved:** the probabilistic layer (`gaussProb`, `gaussProb_not_far_ge`, `GaussianSamplingModel`,
`goodProb_ge`, `toSamplingModel`, `sampled_prob_ge`, `proxy_prob_ge`) now lives in
`QWEEG.LatticeSampling`, where it is a specialization of the general-lattice layer (same names
and statements).

**General lattices:** `MassDoubling n s pts` (`ρ_{2s}(L) ≤ 2ⁿ ρ_s(L)`) was the residue here; it is
now **proved for every lattice `L = B·ℤⁿ`** in `QWEEG.LatticeGaussian` (`GLattice.massDoubling`,
`GLattice.banaszczyk`, `banaszczyk_BZn`), so general-lattice Banaszczyk is hypothesis-free.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

/-! ## Abstract Banaszczyk bound from mass doubling -/

/-- The far set `{x : ‖x‖ > √n·s}` (as `n·s² < ‖x‖²`). -/
def farSet {ι : Type*} (n : ℕ) (s : ℝ) (pts : ι → ℝ) : Set ι := {i | (n : ℝ) * s ^ 2 < pts i ^ 2}

/-- Gaussian tail mass `ρ_s(L \ √n·s·B)`. -/
noncomputable def tailMass {ι : Type*} (n : ℕ) (s : ℝ) (pts : ι → ℝ) : ℝ :=
  ∑' i, (farSet n s pts).indicator (fun i => gaussianWeight s (pts i)) i

/-- **Mass doubling** `ρ_{2s}(L) ≤ 2ⁿ ρ_s(L)` (with summability at width `2s`). Proved for `ℤⁿ`
(`massDoubling_Zn`); for a general lattice this is the single named residue (a consequence of
Poisson summation over `L`). -/
def MassDoubling {ι : Type*} (n : ℕ) (s : ℝ) (pts : ι → ℝ) : Prop :=
  Summable (fun i => gaussianWeight (2 * s) (pts i)) ∧ rhoSum (2 * s) pts ≤ 2 ^ n * rhoSum s pts

/-- Pointwise scaling estimate on the far set: `ρ_s(x) ≤ e^{-3πn/4} ρ_{2s}(x)`. -/
theorem gaussianWeight_le_of_far {n : ℕ} {s r : ℝ} (hs : 0 < s) (h : (n : ℝ) * s ^ 2 < r ^ 2) :
    gaussianWeight s r ≤ Real.exp (-3 * π / 4) ^ n * gaussianWeight (2 * s) r := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hu : (n : ℝ) ≤ r ^ 2 / s ^ 2 := by rw [le_div_iff₀ hs2]; exact h.le
  rw [← Real.exp_nat_mul, gaussianWeight, gaussianWeight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have key : -π * r ^ 2 / s ^ 2 = (-3 * π / 4) * (r ^ 2 / s ^ 2) + -π * r ^ 2 / (2 * s) ^ 2 := by
    field_simp; ring
  rw [key]
  have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 3 * π / 4)
  nlinarith

/-- Numerical constant: `2·e^{-3π/4} ≤ 1/2` (indeed `≈ 0.19`). -/
theorem two_mul_exp_neg_three_pi_div_four_le : 2 * Real.exp (-3 * π / 4) ≤ 1 / 2 := by
  have hx : (9 : ℝ) / 4 ≤ 3 * π / 4 := by linarith [pi_gt_three]
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * π / 4)
  have hsq := mul_le_mul hx hx (by norm_num) (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp (3 * π / 4) := by nlinarith
  have hmul : Real.exp (-3 * π / 4) * Real.exp (3 * π / 4) = 1 := by
    rw [← Real.exp_add, show -3 * π / 4 + 3 * π / 4 = (0 : ℝ) by ring, Real.exp_zero]
  have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-3 * π / 4)).le
  linarith

/-- **Banaszczyk tail, sharp-constant form, from mass doubling:**
`ρ_s(L \ √n·s·B) ≤ (2e^{-3π/4})ⁿ ρ_s(L)`. -/
theorem tailMass_le_of_doubling {ι : Type*} {n : ℕ} {s : ℝ} (hs : 0 < s) {pts : ι → ℝ}
    (hsum : Summable (fun i => gaussianWeight s (pts i))) (hD : MassDoubling n s pts) :
    tailMass n s pts ≤ (2 * Real.exp (-3 * π / 4)) ^ n * rhoSum s pts := by
  have hterm : ∀ i, (farSet n s pts).indicator (fun i => gaussianWeight s (pts i)) i ≤
      Real.exp (-3 * π / 4) ^ n * gaussianWeight (2 * s) (pts i) := by
    intro i
    by_cases hi : i ∈ farSet n s pts
    · rw [Set.indicator_of_mem hi]; exact gaussianWeight_le_of_far hs hi
    · rw [Set.indicator_of_notMem hi]
      exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (gaussianWeight_pos _ _).le
  calc tailMass n s pts
      ≤ ∑' i, Real.exp (-3 * π / 4) ^ n * gaussianWeight (2 * s) (pts i) :=
        Summable.tsum_le_tsum hterm (hsum.indicator _) (hD.1.mul_left _)
    _ = Real.exp (-3 * π / 4) ^ n * rhoSum (2 * s) pts := by rw [tsum_mul_left]; rfl
    _ ≤ Real.exp (-3 * π / 4) ^ n * (2 ^ n * rhoSum s pts) := by
        gcongr; exact hD.2
    _ = (2 * Real.exp (-3 * π / 4)) ^ n * rhoSum s pts := by rw [mul_pow]; ring

/-- **Banaszczyk's lemma from mass doubling:** `ρ_s(L \ √n·s·B) ≤ 2⁻ⁿ ρ_s(L)`. -/
theorem banaszczyk_of_doubling {ι : Type*} {n : ℕ} {s : ℝ} (hs : 0 < s) {pts : ι → ℝ}
    (hsum : Summable (fun i => gaussianWeight s (pts i))) (hD : MassDoubling n s pts) :
    tailMass n s pts ≤ (1 / 2) ^ n * rhoSum s pts := by
  refine (tailMass_le_of_doubling hs hsum hD).trans ?_
  gcongr
  · exact rhoSum_nonneg s pts
  · exact two_mul_exp_neg_three_pi_div_four_le

/-- The same bound on a `DiscreteGaussianModel`, given its mass-doubling residue. -/
theorem DiscreteGaussianModel.banaszczyk {ι : Type*} (DG : DiscreteGaussianModel ι) (n : ℕ)
    (hD : MassDoubling n DG.s DG.pts) :
    tailMass n DG.s DG.pts ≤ (1 / 2) ^ n * DG.rho :=
  banaszczyk_of_doubling DG.s_pos DG.summable hD

/-! ## The integer lattice `ℤⁿ`: fully proved -/

/-- **Mass doubling on `ℤⁿ`, proved** (Poisson summation). -/
theorem massDoubling_Zn (n : ℕ) {s : ℝ} (hs : 0 < s) : MassDoubling n s (eucl (n := n)) :=
  ⟨rhoSum_eucl_summable n (by positivity), rhoSum_two_mul_le n hs.ne'⟩

/-- **Banaszczyk's lemma for `ℤⁿ` (fully proved):**
`ρ_s(ℤⁿ \ √n·s·B) ≤ 2⁻ⁿ ρ_s(ℤⁿ)` for every `s > 0`, Euclidean norm. -/
theorem banaszczyk_Zn (n : ℕ) {s : ℝ} (hs : 0 < s) :
    tailMass n s (eucl (n := n)) ≤ (1 / 2) ^ n * rhoSum s (eucl (n := n)) :=
  banaszczyk_of_doubling hs (rhoSum_eucl_summable n hs.ne') (massDoubling_Zn n hs)

/-- The concrete discrete-Gaussian model of `ℤⁿ` — its `summable` field is now a theorem. -/
noncomputable def zLatticeModel (n : ℕ) (s : ℝ) (hs : 0 < s) (eps : ℝ) (heps : 0 < eps) :
    DiscreteGaussianModel (Fin n → ℤ) where
  pts := eucl
  s := s
  s_pos := hs
  summable := rhoSum_eucl_summable n hs.ne'
  zero := 0
  eps := eps
  eps_pos := heps

/-- Sup-norm (the norm `CloseToCoset` uses on `Fin n → ℤ`) is at most the Euclidean norm. -/
theorem norm_le_eucl {n : ℕ} (e : Fin n → ℤ) : ‖e‖ ≤ eucl e := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ((e j : ℝ)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem eucl_le_of_not_far {n : ℕ} {s : ℝ} (hs : 0 < s) {e : Fin n → ℤ}
    (he : e ∈ (farSet n s (eucl (n := n)))ᶜ) : eucl e ≤ √(n : ℝ) * s := by
  have h1 : eucl e ^ 2 ≤ (n : ℝ) * s ^ 2 := not_lt.mp he
  have h2 : (√(n : ℝ) * s) ^ 2 = (n : ℝ) * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← h2] at h1
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 h1

theorem closeToCoset_add_of_not_far {n : ℕ} {s : ℝ} (hs : 0 < s) {D : Set (Fin n → ℤ)}
    {c e : Fin n → ℤ} (hc : c ∈ D) (he : e ∈ (farSet n s (eucl (n := n)))ᶜ) :
    CloseToCoset D (√(n : ℝ) * s) (c + e) :=
  ⟨c, hc, by rw [add_sub_cancel_left]; exact (norm_le_eucl e).trans (eucl_le_of_not_far hs he)⟩


end QWEEG
