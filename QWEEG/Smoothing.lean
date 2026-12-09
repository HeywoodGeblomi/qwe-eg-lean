module

public import QWEEG.RegevCoset

/-!
# QWEEG.Smoothing — smoothing over the dual lattice, eliminating `β`
-/

@[expose] public section

namespace QWEEG

open Real Complex

/-- Shorthand for Euclidean `ℝⁿ`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## Generic bounds from a Poisson-type expansion -/

/-- If `M = V·∑ᵢ phᵢ ρᵢ` with `|phᵢ| ≤ 1`, `ρ ≥ 0` summable, `ρ_{i₀} = 1`, `ph_{i₀} = 1`, then
`V(2 − ∑ρ) ≤ M ≤ V·∑ρ`. -/
theorem poisson_bounds {ι : Type*} {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hsum : Summable ρ)
    {i0 : ι} (h0 : ρ i0 = 1) {ph : ι → ℂ} (hph : ∀ i, ‖ph i‖ ≤ 1) (hph0 : ph i0 = 1)
    {V M : ℝ} (hV : 0 ≤ V) (hM : (M : ℂ) = V * ∑' i, ph i * ρ i) :
    V * (2 - ∑' i, ρ i) ≤ M ∧ M ≤ V * ∑' i, ρ i := by
  have hs : Summable (fun i => ph i * (ρ i : ℂ)) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ i)]
    exact mul_le_of_le_one_left (hρ i) (hph i)
  have hre1 : ∀ i, |(ph i).re| ≤ 1 := fun i => (Complex.abs_re_le_norm _).trans (hph i)
  have hsr : Summable (fun i => (ph i).re * ρ i) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ i)]
    exact mul_le_of_le_one_left (hρ i) (hre1 i)
  have hre : M = V * ∑' i, (ph i).re * ρ i := by
    have := congrArg Complex.re hM
    rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_tsum hs] at this
    rw [this]; congr 1; congr 1; funext i; exact Complex.re_mul_ofReal _ _
  have hup : ∑' i, (ph i).re * ρ i ≤ ∑' i, ρ i :=
    Summable.tsum_le_tsum (fun i => by
      have := (abs_le.1 (hre1 i)).2
      nlinarith [hρ i]) hsr hsum
  have hlo : 2 - ∑' i, ρ i ≤ ∑' i, (ph i).re * ρ i := by
    have hq : Summable (fun i => (ph i).re * ρ i + ρ i) := hsr.add hsum
    have h2 : (ph i0).re * ρ i0 + ρ i0 ≤ ∑' i, ((ph i).re * ρ i + ρ i) :=
      hq.le_tsum i0 fun i _ => by have := (abs_le.1 (hre1 i)).1; nlinarith [hρ i]
    rw [hph0, h0, Complex.one_re, Summable.tsum_add hsr hsum] at h2
    linarith
  rw [hre]
  exact ⟨mul_le_mul_of_nonneg_left hlo hV, mul_le_mul_of_nonneg_left hup hV⟩

/-! ## The dual lattice `L* = B^{-T} ℤⁿ` -/

variable {n : ℕ}

/-- `B^{-T}` as the adjoint of `B⁻¹`. -/
noncomputable def dualMap (B : Euc n ≃L[ℝ] Euc n) : Euc n →L[ℝ] Euc n :=
  ContinuousLinearMap.adjoint (B.symm : Euc n →L[ℝ] Euc n)

theorem dualMap_left (B : Euc n ≃L[ℝ] Euc n) (x : Euc n) :
    ContinuousLinearMap.adjoint (B : Euc n →L[ℝ] Euc n) (dualMap B x) = x := by
  have h := ContinuousLinearMap.adjoint_comp (B.symm : Euc n →L[ℝ] Euc n) (B : Euc n →L[ℝ] Euc n)
  rw [ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.adjoint_id] at h
  exact (DFunLike.congr_fun h x).symm

theorem dualMap_right (B : Euc n ≃L[ℝ] Euc n) (x : Euc n) :
    dualMap B (ContinuousLinearMap.adjoint (B : Euc n →L[ℝ] Euc n) x) = x := by
  have h := ContinuousLinearMap.adjoint_comp (B : Euc n →L[ℝ] Euc n) (B.symm : Euc n →L[ℝ] Euc n)
  rw [ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id] at h
  exact (DFunLike.congr_fun h x).symm

/-- `B^{-T}` as a continuous linear equivalence. -/
noncomputable def dualEquiv (B : Euc n ≃L[ℝ] Euc n) : Euc n ≃L[ℝ] Euc n :=
  ContinuousLinearEquiv.equivOfInverse (dualMap B)
    (ContinuousLinearMap.adjoint (B : Euc n →L[ℝ] Euc n)) (dualMap_left B) (dualMap_right B)

/-- Dual lattice point `B^{-T} w`. -/
noncomputable def dualVec (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) : Euc n := dualMap B (intVec w)

/-- Dual-lattice point norms `‖B^{-T} w‖`. -/
noncomputable def dualPts (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) : ℝ := ‖dualVec B w‖

theorem dualPts_zero (B : Euc n ≃L[ℝ] Euc n) : dualPts B 0 = 0 := by
  simp [dualPts, dualVec, intVec_zero]

theorem summable_dual (B : Euc n ≃L[ℝ] Euc n) {t : ℝ} (ht : t ≠ 0) :
    Summable (fun w => gaussianWeight t (dualPts B w)) := by
  have h := (GLattice.ofEquiv (dualEquiv B)).summable_mass ht 0
  simpa [GLattice.ofEquiv, dualPts, dualVec, dualEquiv] using h

/-- `|det B|`. -/
noncomputable def absDet (B : Euc n ≃L[ℝ] Euc n) : ℝ := |LinearMap.det (B : Euc n →ₗ[ℝ] Euc n)|

/-- **The Poisson identity for `L = B·ℤⁿ`** (as a proposition about `B`):
`ρ_s(L + c) = sⁿ/|det B| · ∑_{w∈ℤⁿ} e^{2πi⟨B^{-T}w, c⟩} ρ_{1/s}(B^{-T}w)`. -/
def PoissonFor (B : Euc n ≃L[ℝ] Euc n) : Prop :=
  ∀ {s : ℝ}, 0 < s → ∀ c : Euc n,
    (((GLattice.ofEquiv B).mass s c : ℝ) : ℂ) =
      ((s ^ n / absDet B : ℝ) : ℂ) * ∑' w, Complex.exp (2 * π * I * (inner ℝ (dualVec B w) c : ℝ)) *
        (gaussianWeight (1 / s) (dualPts B w) : ℂ)

/-- The dual smoothing parameter `η_ε(L) = smoothingParam (‖L*‖) ε`, i.e.
`inf { s > 0 | ρ_{1/s}(L*) ≤ 1 + ε }` (equivalently `ρ_{1/s}(L* ∖ {0}) ≤ ε`). -/
noncomputable def dualSmoothing (B : Euc n ≃L[ℝ] Euc n) (ε : ℝ) : ℝ := smoothingParam (dualPts B) ε

/-- `s` is `ε`-smoothing for `L = B·ℤⁿ`: `ρ_{1/s}(L*) ≤ 1 + ε`. -/
def IsSmooth (B : Euc n ≃L[ℝ] Euc n) (ε s : ℝ) : Prop := rhoSum (1 / s) (dualPts B) ≤ 1 + ε

theorem one_le_dualRho (B : Euc n ≃L[ℝ] Euc n) {s : ℝ} (hs : s ≠ 0) :
    1 ≤ rhoSum (1 / s) (dualPts B) := by
  have h := (summable_dual B (one_div_ne_zero hs)).le_tsum 0
    (fun j _ => (gaussianWeight_pos _ _).le)
  rwa [dualPts_zero, gaussianWeight_zero] at h

theorem absDet_pos (B : Euc n ≃L[ℝ] Euc n) : 0 < absDet B := by
  rw [absDet, abs_pos]
  exact (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero

namespace PoissonFor

variable {B : Euc n ≃L[ℝ] Euc n} (hP : PoissonFor B)
include hP

theorem bounds {s : ℝ} (hs : 0 < s) (c : Euc n) :
    s ^ n / absDet B * (2 - rhoSum (1 / s) (dualPts B)) ≤ (GLattice.ofEquiv B).mass s c ∧
      (GLattice.ofEquiv B).mass s c ≤ s ^ n / absDet B * rhoSum (1 / s) (dualPts B) := by
  have hV : 0 ≤ s ^ n / absDet B := div_nonneg (by positivity) (absDet_pos B).le
  refine poisson_bounds (fun w => (gaussianWeight_pos _ _).le)
    (summable_dual B (one_div_ne_zero hs.ne')) (i0 := 0) (by rw [dualPts_zero, gaussianWeight_zero])
    (fun w => ?_) ?_ hV (hP hs c)
  · rw [show (2 * π * I * (inner ℝ (dualVec B w) c : ℝ) : ℂ) =
      ((2 * π * inner ℝ (dualVec B w) c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · simp [dualVec, intVec_zero]

/-- `ρ_s(L) = sⁿ/|det B| · ρ_{1/s}(L*)`. -/
theorem mass_zero {s : ℝ} (hs : 0 < s) :
    (GLattice.ofEquiv B).mass s 0 = s ^ n / absDet B * rhoSum (1 / s) (dualPts B) := by
  have h := hP hs 0
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
  rw [rhoSum]
  exact_mod_cast h

/-- **Smoothing bounds.** If `ρ_{1/s}(L*) ≤ 1 + ε` then
`ρ_s(L+c) ∈ [1 − ε, 1 + ε] · sⁿ/|det B|`. -/
theorem mass_mem_Icc {ε s : ℝ} (hs : 0 < s) (hsm : IsSmooth B ε s) (c : Euc n) :
    s ^ n / absDet B * (1 - ε) ≤ (GLattice.ofEquiv B).mass s c ∧
      (GLattice.ofEquiv B).mass s c ≤ s ^ n / absDet B * (1 + ε) := by
  have hV : 0 ≤ s ^ n / absDet B := div_nonneg (by positivity) (absDet_pos B).le
  obtain ⟨h1, h2⟩ := hP.bounds hs c
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (by unfold IsSmooth at hsm; linarith) hV) h1,
    h2.trans (mul_le_mul_of_nonneg_left hsm hV)⟩

/-- **Coset ratio.** If `ρ_{1/s}(L*) ≤ 1 + ε` then `ρ_s(L+c) ≥ (1−ε)/(1+ε) · ρ_s(L)`. -/
theorem mass_ge {ε s : ℝ} (hs : 0 < s) (hsm : IsSmooth B ε s) (c : Euc n) :
    (1 - ε) / (1 + ε) * (GLattice.ofEquiv B).mass s 0 ≤ (GLattice.ofEquiv B).mass s c := by
  have hV : 0 ≤ s ^ n / absDet B := div_nonneg (by positivity) (absDet_pos B).le
  have h1 := one_le_dualRho B hs.ne'
  have hε : 0 < 1 + ε := by unfold IsSmooth at hsm; linarith
  obtain ⟨hlo, -⟩ := hP.mass_mem_Icc hs hsm c
  rw [hP.mass_zero hs]
  rcases le_or_gt ε 1 with hε1 | hε1
  · calc (1 - ε) / (1 + ε) * (s ^ n / absDet B * rhoSum (1 / s) (dualPts B))
        ≤ (1 - ε) / (1 + ε) * (s ^ n / absDet B * (1 + ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsm hV)
            (div_nonneg (by linarith) hε.le)
      _ = s ^ n / absDet B * (1 - ε) := by field_simp
      _ ≤ _ := hlo
  · have : (1 - ε) / (1 + ε) * (s ^ n / absDet B * rhoSum (1 / s) (dualPts B)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
        (mul_nonneg hV (rhoSum_nonneg _ _))
    exact this.trans ((GLattice.ofEquiv B).mass_nonneg s c)

end PoissonFor

/-! ## The smoothing parameter -/

theorem gaussianWeight_inv_anti {s s' : ℝ} (hs : 0 < s) (h : s ≤ s') (r : ℝ) :
    gaussianWeight (1 / s') r ≤ gaussianWeight (1 / s) r := by
  have hs' : 0 < s' := hs.trans_le h
  have e1 : -π * r ^ 2 / (1 / s') ^ 2 = -π * r ^ 2 * s' ^ 2 := by field_simp
  have e2 : -π * r ^ 2 / (1 / s) ^ 2 = -π * r ^ 2 * s ^ 2 := by field_simp
  unfold gaussianWeight
  rw [e1, e2, Real.exp_le_exp]
  have : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.le h 2
  nlinarith [sq_nonneg r, Real.pi_pos, mul_nonneg (sq_nonneg r) Real.pi_pos.le]

/-- Smoothing is upward closed in `s`. -/
theorem IsSmooth.mono {B : Euc n ≃L[ℝ] Euc n} {ε s s' : ℝ} (hs : 0 < s) (h : s ≤ s')
    (hsm : IsSmooth B ε s) : IsSmooth B ε s' :=
  le_trans (Summable.tsum_le_tsum (fun _ => gaussianWeight_inv_anti hs h _)
    (summable_dual B (one_div_ne_zero (hs.trans_le h).ne'))
    (summable_dual B (one_div_ne_zero hs.ne'))) hsm

/-- **Bridge to `η_ε`.** Above the dual smoothing parameter (when its defining set is nonempty),
`s` is `ε`-smoothing. -/
theorem isSmooth_of_lt {B : Euc n ≃L[ℝ] Euc n} {ε s : ℝ}
    (hne : { t : ℝ | 0 < t ∧ rhoSum (1 / t) (dualPts B) ≤ 1 + ε }.Nonempty)
    (h : dualSmoothing B ε < s) : IsSmooth B ε s := by
  obtain ⟨t, ⟨ht, hsm⟩, hlt⟩ := exists_lt_of_csInf_lt hne h
  exact IsSmooth.mono ht hlt.le hsm

theorem IsSmooth.nonneg {B : Euc n ≃L[ℝ] Euc n} {ε s : ℝ} (hs : s ≠ 0) (hsm : IsSmooth B ε s) :
    0 ≤ ε := by
  have := one_le_dualRho B hs; unfold IsSmooth at hsm; linarith

/-- `1 − 2⁻ⁿ/β = 1 − 2⁻ⁿ·(1+ε)/(1−ε)` for `β = (1−ε)/(1+ε)`. -/
theorem smooth_beta_eq (n : ℕ) (ε : ℝ) :
    (1 : ℝ) - (1 / 2) ^ n / ((1 - ε) / (1 + ε)) = 1 - (1 / 2) ^ n * ((1 + ε) / (1 - ε)) := by
  rw [div_div_eq_mul_div, mul_div_assoc]

theorem smooth_beta_pos {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : 0 < (1 - ε) / (1 + ε) :=
  div_pos (by linarith) (by linarith)

/-! ## Wiring: no `β` -/

namespace LatticeSamplingModel

variable (M : LatticeSamplingModel (Euc n) n)

/-- **`β` eliminated** (given the Poisson identity for `B`): for an error lattice `L = B·ℤⁿ` and
`ε`-smoothing `s` (`ρ_{1/s}(L*) ≤ 1 + ε`, `ε < 1`),
`Pr[CloseToCoset] ≥ 1 − 2⁻ⁿ·(1+ε)/(1−ε)` for **every** shift. -/
theorem goodProb_ge_of_smooth {B : Euc n ≃L[ℝ] Euc n} (hL : M.L = GLattice.ofEquiv B)
    (hP : PoissonFor B) {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth B ε M.s) :
    1 - (1 / 2) ^ n * ((1 + ε) / (1 - ε)) ≤ M.goodProb := by
  rw [← smooth_beta_eq]
  refine M.goodProb_ge_of_mass_ge (smooth_beta_pos (hsm.nonneg M.s_pos.ne') hε) ?_
  rw [hL]; exact hP.mass_ge M.s_pos hsm M.shift

/-- End-to-end real-valued recovery with `β` eliminated. -/
theorem recover_of_smooth {B : Euc n ≃L[ℝ] Euc n} (hL : M.L = GLattice.ofEquiv B)
    (hP : PoissonFor B) {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth B ε M.s) {lam : ℝ}
    (hsep : ∀ c ∈ M.dualCoset, ∀ c' ∈ M.dualCoset, c ≠ c' → lam ≤ ‖c - c'‖)
    (hrad : 2 * M.radius < lam) {m : ℕ} {read : Euc n → Fin (m + 2) → ℤ} {k : ℤ}
    (hk : read M.center = wVec m k) :
    1 - (1 / 2) ^ n * ((1 + ε) / (1 - ε)) ≤
      M.prob {z | recoverReal M.dualCoset M.radius read (M.sample z) = some k} := by
  rw [← smooth_beta_eq]
  refine M.recover_prob_ge_of_mass_ge hsep hrad hk
    (smooth_beta_pos (hsm.nonneg M.s_pos.ne') hε) ?_
  rw [hL]; exact hP.mass_ge M.s_pos hsm M.shift

end LatticeSamplingModel

variable {m : ℕ} {G : Type*} [CommGroup G]

/-- **Regev/EG end to end with `β` eliminated** (given the Poisson identity for the error basis
`B'`): error `D_{B'ℤ^{m+2}+shift, s}`, any shift, `ε`-smoothing `s`, radius `2√(m+2)·s < ‖B⁻¹‖⁻¹`. -/
theorem regev_recover_of_smooth (B : Euc (m + 2) ≃L[ℝ] Euc (m + 2)) (t : Euc (m + 2))
    (a : Fin m → G) (x g : G) (B' : Euc (m + 2) ≃L[ℝ] Euc (m + 2)) (hP : PoissonFor B')
    (shift : Euc (m + 2)) {k : ℤ} (hx : x = g ^ k) {s : ℝ} (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) (hrad : 2 * (√((m + 2 : ℕ) : ℝ) * s) < embedSep B)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth B' ε s) :
    1 - (1 / 2) ^ (m + 2) * ((1 + ε) / (1 - ε)) ≤
      (regevModel B t a x g (GLattice.ofEquiv B') shift hx s hs eps heps).prob
        {z | recoverReal (regevCoset a x g B t) (√((m + 2 : ℕ) : ℝ) * s) (readEmbed B t)
          ((regevModel B t a x g (GLattice.ofEquiv B') shift hx s hs eps heps).sample z) =
            some k} := by
  rw [← smooth_beta_eq]
  exact regev_recover_of_mass_ge B t a x g _ shift hx hs heps hrad
    (smooth_beta_pos (hsm.nonneg hs.ne') hε) (hP.mass_ge hs hsm shift)

end QWEEG
