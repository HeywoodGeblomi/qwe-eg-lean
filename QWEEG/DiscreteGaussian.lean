module

public import Mathlib

/-!
# QWEEG.DiscreteGaussian — frontier: a real discrete Gaussian `ρ_s(L)` + smoothing parameter

Pushes the M5 frontier by replacing the previously *opaque* carried reals
`DiscreteGaussianModel.rho` / `.eta` with **actual definitions** and proving their basic laws.

* `gaussianWeight s r = exp(-π r²/s²)` (moved here from M5's `Sampling.lean`): positive, `≤ 1`,
  `= 1` at `r = 0`.
* `rhoSum s pts = ∑' i, gaussianWeight s (pts i)` — the **discrete Gaussian mass** `ρ_s(L)` as a real
  `tsum` over the lattice-point norms `pts`. Proved: nonnegativity always; and, **given summability**,
  a single term lower-bounds the sum, hence `ρ_s(L) > 0`. Summability is proved outright for a finite
  index (truncated lattice); for the full infinite lattice it is a named hypothesis (see below).
* `smoothingParam pts ε = sInf { s | 0 < s ∧ ρ_{1/s} ≤ 1 + ε }` — the **smoothing parameter** `η_ε`
  as a concrete `sInf`. Proved: nonnegativity, and the defining set is monotone in `ε`.

### What stays a named hypothesis (honest)
Full-lattice **summability** of `rhoSum` needs Gaussian-decay-vs-polynomial comparison or Poisson
summation over a `ZLattice` (mathlib has `Mathlib/Algebra/Module/ZLattice/Summable.lean`
`summable_norm_zpow` for polynomial decay and `Mathlib/Analysis/SpecialFunctions/Gaussian/
PoissonSummation.lean`, but they are not composed here). So for infinite index we take
`Summable (fun i => gaussianWeight s (pts i))` as a field; everything downstream (`ρ>0`) is then
proved from it. No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open scoped BigOperators

/-- Continuous Gaussian weight `ρ_s(r) = exp(-π r² / s²)`. -/
noncomputable def gaussianWeight (s r : ℝ) : ℝ := Real.exp (-Real.pi * r ^ 2 / s ^ 2)

theorem gaussianWeight_pos (s r : ℝ) : 0 < gaussianWeight s r := Real.exp_pos _

theorem gaussianWeight_le_one (s r : ℝ) : gaussianWeight s r ≤ 1 := by
  unfold gaussianWeight
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ Real.pi * r ^ 2 / s ^ 2 := by positivity
  have h2 : -Real.pi * r ^ 2 / s ^ 2 = -(Real.pi * r ^ 2 / s ^ 2) := by ring
  rw [h2]; linarith

theorem gaussianWeight_zero (s : ℝ) : gaussianWeight s 0 = 1 := by
  unfold gaussianWeight; simp

/-- The discrete Gaussian mass `ρ_s(L) = ∑' i, exp(-π‖xᵢ‖²/s²)`, as a `tsum` over the lattice-point
norms `pts : ι → ℝ`. -/
noncomputable def rhoSum {ι : Type*} (s : ℝ) (pts : ι → ℝ) : ℝ :=
  ∑' i, gaussianWeight s (pts i)

theorem rhoSum_nonneg {ι : Type*} (s : ℝ) (pts : ι → ℝ) : 0 ≤ rhoSum s pts :=
  tsum_nonneg fun i => (gaussianWeight_pos s (pts i)).le

/-- Given summability, a single term lower-bounds the discrete Gaussian mass. -/
theorem term_le_rhoSum {ι : Type*} (s : ℝ) (pts : ι → ℝ)
    (hsum : Summable (fun i => gaussianWeight s (pts i))) (i : ι) :
    gaussianWeight s (pts i) ≤ rhoSum s pts := by
  unfold rhoSum
  have h := hsum.sum_le_tsum {i} (fun j _ => (gaussianWeight_pos s (pts j)).le)
  rwa [Finset.sum_singleton] at h

/-- **`ρ_s(L) > 0`** — proved from summability and any index (no longer an opaque field). -/
theorem rhoSum_pos {ι : Type*} (s : ℝ) (pts : ι → ℝ)
    (hsum : Summable (fun i => gaussianWeight s (pts i))) (i : ι) :
    0 < rhoSum s pts :=
  lt_of_lt_of_le (gaussianWeight_pos s (pts i)) (term_le_rhoSum s pts hsum i)

/-- Summability is **proved outright for a finite index** (a truncated lattice). -/
theorem rhoSum_summable_of_fintype {ι : Type*} [Fintype ι] (s : ℝ) (pts : ι → ℝ) :
    Summable (fun i => gaussianWeight s (pts i)) :=
  (hasSum_fintype _).summable

/-- The smoothing parameter `η_ε = sInf { s | 0 < s ∧ ρ_{1/s} ≤ 1 + ε }`. -/
noncomputable def smoothingParam {ι : Type*} (pts : ι → ℝ) (ε : ℝ) : ℝ :=
  sInf { s : ℝ | 0 < s ∧ rhoSum (1 / s) pts ≤ 1 + ε }

theorem smoothingParam_nonneg {ι : Type*} (pts : ι → ℝ) (ε : ℝ) :
    0 ≤ smoothingParam pts ε :=
  Real.sInf_nonneg fun _ hx => hx.1.le

/-- The defining set of the smoothing parameter grows with `ε`. -/
theorem smoothingSet_subset {ι : Type*} (pts : ι → ℝ) {ε ε' : ℝ} (h : ε ≤ ε') :
    { s : ℝ | 0 < s ∧ rhoSum (1 / s) pts ≤ 1 + ε } ⊆
      { s : ℝ | 0 < s ∧ rhoSum (1 / s) pts ≤ 1 + ε' } :=
  fun _ hs => ⟨hs.1, le_trans hs.2 (by linarith)⟩

/-- Smoothing parameter is antitone in `ε` (larger error ⇒ smaller width needed), when the smaller
error is already achievable. -/
theorem smoothingParam_antitone {ι : Type*} (pts : ι → ℝ) {ε ε' : ℝ} (h : ε ≤ ε')
    (hne : { s : ℝ | 0 < s ∧ rhoSum (1 / s) pts ≤ 1 + ε }.Nonempty) :
    smoothingParam pts ε' ≤ smoothingParam pts ε :=
  csInf_le_csInf ⟨0, fun _ hx => hx.1.le⟩ hne (smoothingSet_subset pts h)

end QWEEG
