module

public import QWEEG.PoissonGeneral

/-!
# QWEEG.DualCoset — the dual-coset output distribution `L*/ℤⁿ`

**Modelling choice (stated honestly).** We do not model the QFT amplitudes. A Regev/EG sample is
modelled as `u = y + e ∈ ℝⁿ`, read modulo `ℤⁿ`, where (independently)
* `y = B^{-T} w ∈ L*` with `w ∼ D_{L*,σ}`, the centered discrete Gaussian on the dual lattice
  `L* = B^{-T}ℤⁿ` of the primal `L = B·ℤⁿ` (the envelope of the QFT output), and
* `e = P z + c` with `z ∼ D_{Λ+c,s}`, a discrete Gaussian perturbation on a grid coset
  `Λ + c`, `Λ = P·ℤⁿ` (any invertible `P`, e.g. a fine grid `(1/R)ℤⁿ` or `dualEquiv B`).

The joint law on index pairs `(w, z)` is the product weight `D_{L*,σ}(w)·D_{Λ+c,s}(z)`
(`DualCosetModel.wt`, `prob`, `prob_univ`).

**(a) Concentration near `L*/ℤⁿ`.** `closeMod_prob_ge`: if `s` is `ε`-smoothing for `Λ`,
`Pr[u is within √n·s of L* modulo ℤⁿ] ≥ 1 − 2⁻ⁿ·(1+ε)/(1−ε)` (Banaszczyk on the grid coset,
`β` removed by `mass_ge_of_smooth`); `closeMod_prob_ge_zero`: `≥ 1 − 2⁻ⁿ` for `c = 0`.
`closeMod_add_int`: the event depends only on the residue `u mod ℤⁿ`.

**(b) Coset uniformity.** If `ℤⁿ ⊆ L*` (i.e. `L ⊆ ℤⁿ`, as for the relation lattice), the class
`y₀ + ℤⁿ` of `L*/ℤⁿ` has `D_{L*,σ}`-mass `ρ_σ(ℤⁿ + y₀)/ρ_σ(L*)` (`classProb_eq`), and for `σ`
`ε`-smoothing for `ℤⁿ` every class mass lies in `[1−ε, 1+ε]·σⁿ/ρ_σ(L*)` (`classProb_mem`),
any two are within ratio `(1−ε)/(1+ε)` (`classProb_ratio`), and each is within that ratio of
the average over any finite family of classes (`classProb_avg`).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

variable {n : ℕ}

/-! ## The dual lattice as a `GLattice`, and closeness modulo `ℤⁿ` -/

/-- `L* = B^{-T}ℤⁿ` as a `GLattice`. -/
noncomputable def dualLat (B : Euc n ≃L[ℝ] Euc n) : GLattice (Euc n) n :=
  GLattice.ofEquiv (dualEquiv B)

theorem dualLat_phi (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) : (dualLat B).φ w = dualVec B w :=
  rfl

/-- The dual lattice `L*` as a set of points. -/
noncomputable def dualSet (B : Euc n ≃L[ℝ] Euc n) : Set (Euc n) := Set.range (dualVec B)

theorem dualVec_add (B : Euc n ≃L[ℝ] Euc n) (w w' : Fin n → ℤ) :
    dualVec B (w + w') = dualVec B w + dualVec B w' := by
  simp only [dualVec, intVec_add, map_add]

theorem dualVec_injective (B : Euc n ≃L[ℝ] Euc n) : Function.Injective (dualVec B) := by
  intro w w' h
  apply intVec_injective
  exact (dualEquiv B).injective h

/-- `u` is within `r` of `D` **modulo `ℤⁿ`**: `dist(u, D + ℤⁿ) ≤ r` (attained). -/
def CloseMod (D : Set (Euc n)) (r : ℝ) (u : Euc n) : Prop :=
  ∃ y ∈ D, ∃ z : Fin n → ℤ, ‖u - (y + intVec z)‖ ≤ r

/-- `CloseMod` depends only on the residue `u mod ℤⁿ`. -/
theorem closeMod_add_int {D : Set (Euc n)} {r : ℝ} {u : Euc n} (z : Fin n → ℤ) :
    CloseMod D r (u + intVec z) ↔ CloseMod D r u := by
  constructor
  · rintro ⟨y, hy, z', h⟩
    refine ⟨y, hy, z' - z, ?_⟩
    have : intVec (z' - z) = intVec z' - intVec z := by
      rw [eq_sub_iff_add_eq, ← intVec_add, sub_add_cancel]
    rw [this]
    convert h using 2; abel
  · rintro ⟨y, hy, z', h⟩
    refine ⟨y, hy, z' + z, ?_⟩
    rw [intVec_add]
    convert h using 2; abel

/-! ## Banaszczyk on a grid coset, `β` removed -/

theorem cosetProb_typ_smooth (P : Euc n ≃L[ℝ] Euc n) {ε s : ℝ} (hs : 0 < s) (hε : ε < 1)
    (hsm : IsSmooth P ε s) (c : Euc n) :
    1 - (1 / 2) ^ n * ((1 + ε) / (1 - ε)) ≤
      (GLattice.ofEquiv P).cosetProb s c ((GLattice.ofEquiv P).farIdx s c)ᶜ := by
  rw [← smooth_beta_eq]
  exact (GLattice.ofEquiv P).cosetProb_not_far_ge_of_mass_ge hs c
    (smooth_beta_pos (hsm.nonneg hs.ne') hε) (mass_ge_of_smooth P hs hsm c)

/-! ## The dual-coset sampling model -/

/-- **Dual-coset sample model.** Index pair `(w, z)`; sample `u = B^{-T}w + (P z + c)`;
law `w ∼ D_{L*,σ}`, `z ∼ D_{Pℤⁿ+c,s}`, independent. -/
structure DualCosetModel (n : ℕ) where
  /-- Primal lattice basis: `L = B·ℤⁿ`, `L* = B^{-T}ℤⁿ`. -/
  B : Euc n ≃L[ℝ] Euc n
  /-- Envelope width of `y` over `L*`. -/
  σ : ℝ
  σ_pos : 0 < σ
  /-- Perturbation grid basis `Λ = P·ℤⁿ`. -/
  P : Euc n ≃L[ℝ] Euc n
  /-- Perturbation grid offset. -/
  c : Euc n
  /-- Perturbation width. -/
  s : ℝ
  s_pos : 0 < s

namespace DualCosetModel

variable (M : DualCosetModel n)

/-- The perturbation grid `Λ = P·ℤⁿ`. -/
noncomputable abbrev grid : GLattice (Euc n) n := GLattice.ofEquiv M.P

/-- The sample `u = y + e`, `y = B^{-T}w ∈ L*`, `e = P z + c`. -/
noncomputable def sample (p : (Fin n → ℤ) × (Fin n → ℤ)) : Euc n :=
  dualVec M.B p.1 + (M.grid.φ p.2 + M.c)

/-- `D_{L*,σ}` weight of `w`. -/
noncomputable def yW (w : Fin n → ℤ) : ℝ :=
  gaussianWeight M.σ ‖(dualLat M.B).φ w + 0‖ / (dualLat M.B).mass M.σ 0

/-- `D_{Λ+c,s}` weight of `z`. -/
noncomputable def eW (z : Fin n → ℤ) : ℝ :=
  gaussianWeight M.s ‖M.grid.φ z + M.c‖ / M.grid.mass M.s M.c

/-- Joint (product) weight. -/
noncomputable def wt (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ := M.yW p.1 * M.eW p.2

/-- Probability of a set of index pairs under the joint law. -/
noncomputable def prob (S : Set ((Fin n → ℤ) × (Fin n → ℤ))) : ℝ := ∑' p, S.indicator M.wt p

theorem yW_nonneg (w : Fin n → ℤ) : 0 ≤ M.yW w :=
  div_nonneg (gaussianWeight_pos _ _).le ((dualLat M.B).mass_nonneg _ _)

theorem eW_nonneg (z : Fin n → ℤ) : 0 ≤ M.eW z :=
  div_nonneg (gaussianWeight_pos _ _).le (M.grid.mass_nonneg _ _)

theorem wt_nonneg (p : (Fin n → ℤ) × (Fin n → ℤ)) : 0 ≤ M.wt p :=
  mul_nonneg (M.yW_nonneg _) (M.eW_nonneg _)

theorem summable_yW : Summable M.yW :=
  ((dualLat M.B).summable_mass M.σ_pos.ne' 0).div_const _

theorem summable_eW : Summable M.eW :=
  (M.grid.summable_mass M.s_pos.ne' M.c).div_const _

theorem tsum_yW : ∑' w, M.yW w = 1 := by
  unfold yW; rw [tsum_div_const]
  exact div_self ((dualLat M.B).mass_pos M.σ_pos.ne' 0).ne'

theorem tsum_eW : ∑' z, M.eW z = 1 := by
  unfold eW; rw [tsum_div_const]
  exact div_self (M.grid.mass_pos M.s_pos.ne' M.c).ne'

theorem summable_wt : Summable M.wt :=
  M.summable_yW.mul_of_nonneg M.summable_eW M.yW_nonneg M.eW_nonneg

/-- `D_{Λ+c,s}`-probability of a set of grid indices equals the `eW`-sum. -/
theorem tsum_ind_eW (T : Set (Fin n → ℤ)) :
    ∑' z, T.indicator M.eW z = M.grid.cosetProb M.s M.c T := by
  rw [GLattice.cosetProb, ← tsum_div_const]
  congr 1; funext z
  by_cases h : z ∈ T <;> simp [Set.indicator, h, eW]

/-- **Fubini form:** `Pr[S] = ∑_w D_{L*,σ}(w) · D_{Λ+c,s}({z | (w,z) ∈ S})`. -/
theorem prob_eq (S : Set ((Fin n → ℤ) × (Fin n → ℤ))) :
    M.prob S = ∑' w, M.yW w * M.grid.cosetProb M.s M.c {z | (w, z) ∈ S} := by
  have hS : Summable (S.indicator M.wt) := M.summable_wt.indicator S
  rw [prob, hS.tsum_prod' (fun w => (M.summable_wt.indicator S).prod_factor w)]
  congr 1; funext w
  rw [← tsum_ind_eW, ← tsum_mul_left]
  congr 1; funext z
  by_cases h : (w, z) ∈ S
  · simp [Set.indicator, h, wt]
  · simp [Set.indicator, h]

theorem prob_univ : M.prob Set.univ = 1 := by
  rw [prob_eq]
  simp only [Set.mem_univ, Set.ofPred_true, M.grid.cosetProb_univ M.s_pos.ne', mul_one]
  exact M.tsum_yW

/-- **Mixture bound:** a lower bound on every conditional (`w`-fibre) probability is a lower
bound on the joint probability. -/
theorem prob_ge_of_fibre {S : Set ((Fin n → ℤ) × (Fin n → ℤ))} {b : ℝ}
    (h : ∀ w, b ≤ M.grid.cosetProb M.s M.c {z | (w, z) ∈ S}) : b ≤ M.prob S := by
  rw [prob_eq]
  have hle : ∀ w, M.grid.cosetProb M.s M.c {z | (w, z) ∈ S} ≤ 1 := fun w => by
    rw [← M.grid.cosetProb_univ M.s_pos.ne' M.c]
    exact M.grid.cosetProb_mono M.s_pos.ne' _ (Set.subset_univ _)
  have hsum : Summable fun w => M.yW w * M.grid.cosetProb M.s M.c {z | (w, z) ∈ S} :=
    M.summable_yW.of_nonneg_of_le
      (fun w => mul_nonneg (M.yW_nonneg w) (M.grid.cosetProb_nonneg _ _ _))
      (fun w => mul_le_of_le_one_right (M.yW_nonneg w) (hle w))
  calc b = ∑' w, M.yW w * b := by rw [tsum_mul_right, M.tsum_yW, one_mul]
    _ ≤ _ := (M.summable_yW.mul_right b).tsum_le_tsum
        (fun w => mul_le_mul_of_nonneg_left (h w) (M.yW_nonneg w)) hsum

/-- Banaszczyk radius `√n·s`. -/
noncomputable def radius : ℝ := √(n : ℝ) * M.s

/-- A typical perturbation lands the sample within `√n·s` of `L*` modulo `ℤⁿ`. -/
theorem closeMod_of_typ (w : Fin n → ℤ) {z : Fin n → ℤ}
    (hz : z ∈ (M.grid.farIdx M.s M.c)ᶜ) :
    CloseMod (dualSet M.B) M.radius (M.sample (w, z)) :=
  ⟨dualVec M.B w, ⟨w, rfl⟩, 0, by
    rw [intVec_zero, add_zero, sample, add_sub_cancel_left]
    exact M.grid.norm_err_le_of_not_far M.s_pos hz⟩

/-- **(a) Concentration near `L*/ℤⁿ`:** for `s` `ε`-smoothing for the grid `Λ`,
`Pr[u within √n·s of L* mod ℤⁿ] ≥ 1 − 2⁻ⁿ·(1+ε)/(1−ε)`. -/
theorem closeMod_prob_ge {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth M.P ε M.s) :
    1 - (1 / 2) ^ n * ((1 + ε) / (1 - ε)) ≤
      M.prob {p | CloseMod (dualSet M.B) M.radius (M.sample p)} :=
  M.prob_ge_of_fibre fun w => (cosetProb_typ_smooth M.P M.s_pos hε hsm M.c).trans
    (M.grid.cosetProb_mono M.s_pos.ne' _ fun _ hz => M.closeMod_of_typ w hz)

/-- **(a), centered perturbation (`c = 0`):** `≥ 1 − 2⁻ⁿ`, no smoothing needed. -/
theorem closeMod_prob_ge_zero (hc : M.c = 0) :
    1 - (1 / 2) ^ n ≤ M.prob {p | CloseMod (dualSet M.B) M.radius (M.sample p)} :=
  M.prob_ge_of_fibre fun w => by
    have h := M.grid.cosetProb_not_far_ge_zero M.s_pos
    rw [← hc] at h
    exact h.trans (M.grid.cosetProb_mono M.s_pos.ne' _ fun _ hz => M.closeMod_of_typ w hz)

/-! ## (b) Coset uniformity over `L*/ℤⁿ` -/

/-- `D_{L*,σ}`-mass of the residue class `y₀ + ℤⁿ`. -/
noncomputable def classProb (y₀ : Euc n) : ℝ :=
  (dualLat M.B).cosetProb M.σ 0 {w | ∃ z, dualVec M.B w = y₀ + intVec z}

/-- If `ℤⁿ ⊆ L*`, the indices of the class `dualVec w₀ + ℤⁿ` are in bijection with `ℤⁿ`. -/
noncomputable def classEquiv (hZ : ∀ z : Fin n → ℤ, ∃ w, dualVec M.B w = intVec z)
    (w₀ : Fin n → ℤ) :
    (Fin n → ℤ) ≃ {w | ∃ z, dualVec M.B w = dualVec M.B w₀ + intVec z} :=
  Equiv.ofBijective
    (fun z => ⟨w₀ + (hZ z).choose, z, by rw [dualVec_add, (hZ z).choose_spec]⟩)
    ⟨fun z z' h => by
      have h1 := congrArg (fun p : {w | ∃ z, dualVec M.B w = dualVec M.B w₀ + intVec z} =>
        dualVec M.B p.1) h
      simp only [dualVec_add, (hZ z).choose_spec, (hZ z').choose_spec, add_right_inj] at h1
      exact intVec_injective h1,
    fun ⟨w, z, hw⟩ => ⟨z, by
      apply Subtype.ext
      apply dualVec_injective M.B
      simp only [dualVec_add, (hZ z).choose_spec, hw]⟩⟩

/-- **Class mass:** if `ℤⁿ ⊆ L*` (i.e. `L ⊆ ℤⁿ`), the class `y₀ + ℤⁿ` (`y₀ = B^{-T}w₀ ∈ L*`)
has `D_{L*,σ}`-mass `ρ_σ(ℤⁿ + y₀)/ρ_σ(L*)`. -/
theorem classProb_eq (hZ : ∀ z : Fin n → ℤ, ∃ w, dualVec M.B w = intVec z)
    (w₀ : Fin n → ℤ) :
    M.classProb (dualVec M.B w₀) =
      (GLattice.std n).mass M.σ (dualVec M.B w₀) / (dualLat M.B).mass M.σ 0 := by
  rw [classProb, GLattice.cosetProb]
  congr 1
  rw [← tsum_subtype, ← (M.classEquiv hZ w₀).tsum_eq, GLattice.mass]
  congr 1; funext z
  change gaussianWeight M.σ ‖dualVec M.B (w₀ + (hZ z).choose) + 0‖ =
    gaussianWeight M.σ ‖intVec z + dualVec M.B w₀‖
  rw [dualVec_add, (hZ z).choose_spec, add_zero, add_comm]

theorem absDet_refl : absDet (ContinuousLinearEquiv.refl ℝ (Euc n)) = 1 := by
  show |LinearMap.det (LinearMap.id : Euc n →ₗ[ℝ] Euc n)| = 1
  rw [LinearMap.det_id, abs_one]

/-- **(b) Coset uniformity, absolute form.** For `σ` `ε`-smoothing for `ℤⁿ`
(`ρ_{1/σ}(ℤⁿ) ≤ 1+ε`), every class of `L*/ℤⁿ` has mass in `[1−ε, 1+ε]·σⁿ/ρ_σ(L*)`. -/
theorem classProb_mem (hZ : ∀ z : Fin n → ℤ, ∃ w, dualVec M.B w = intVec z) {ε : ℝ}
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) (w₀ : Fin n → ℤ) :
    M.σ ^ n * (1 - ε) / (dualLat M.B).mass M.σ 0 ≤ M.classProb (dualVec M.B w₀) ∧
      M.classProb (dualVec M.B w₀) ≤ M.σ ^ n * (1 + ε) / (dualLat M.B).mass M.σ 0 := by
  have h := mass_Icc_of_smooth _ M.σ_pos hsm (dualVec M.B w₀)
  rw [absDet_refl, div_one] at h
  have hm := (dualLat M.B).mass_pos M.σ_pos.ne' 0
  rw [M.classProb_eq hZ w₀]
  exact ⟨div_le_div_of_nonneg_right h.1 hm.le, div_le_div_of_nonneg_right h.2 hm.le⟩

/-- **(b) Coset uniformity, ratio form:** any two classes of `L*/ℤⁿ` have masses within
ratio `(1−ε)/(1+ε)`. -/
theorem classProb_ratio (hZ : ∀ z : Fin n → ℤ, ∃ w, dualVec M.B w = intVec z) {ε : ℝ}
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) (w₀ w₁ : Fin n → ℤ) :
    (1 - ε) / (1 + ε) * M.classProb (dualVec M.B w₁) ≤ M.classProb (dualVec M.B w₀) := by
  have h0 := M.classProb_mem hZ hsm w₀
  have h1 := M.classProb_mem hZ hsm w₁
  have hε : 0 < 1 + ε := by have := hsm.nonneg M.σ_pos.ne'; linarith
  have hm := (dualLat M.B).mass_pos M.σ_pos.ne' 0
  have hσ : 0 < M.σ ^ n := pow_pos M.σ_pos n
  rcases le_or_gt 0 (1 - ε) with h | h
  · calc (1 - ε) / (1 + ε) * M.classProb (dualVec M.B w₁)
        ≤ (1 - ε) / (1 + ε) * (M.σ ^ n * (1 + ε) / (dualLat M.B).mass M.σ 0) :=
          mul_le_mul_of_nonneg_left h1.2 (div_nonneg h hε.le)
      _ = M.σ ^ n * (1 - ε) / (dualLat M.B).mass M.σ 0 := by field_simp
      _ ≤ _ := h0.1
  · have : (1 - ε) / (1 + ε) * M.classProb (dualVec M.B w₁) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h.le hε.le)
        ((dualLat M.B).cosetProb_nonneg _ _ _)
    exact this.trans ((dualLat M.B).cosetProb_nonneg _ _ _)

/-- Elementary: values in a `(1±ε)` band around `a` are within ratio of their average. -/
theorem band_avg {N : ℕ} (hN : 0 < N) {m : Fin N → ℝ} {a ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hm : ∀ j, a * (1 - ε) ≤ m j ∧ m j ≤ a * (1 + ε)) (i : Fin N) :
    (1 - ε) / (1 + ε) * ((∑ j, m j) / N) ≤ m i ∧ m i ≤ (1 + ε) / (1 - ε) * ((∑ j, m j) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum_lo : (N : ℝ) * (a * (1 - ε)) ≤ ∑ j, m j := by
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hm j).1
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hsum_hi : ∑ j, m j ≤ (N : ℝ) * (a * (1 + ε)) := by
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hm j).2
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hlo : a * (1 - ε) ≤ (∑ j, m j) / N := by rw [le_div_iff₀ hNr]; linarith
  have hhi : (∑ j, m j) / N ≤ a * (1 + ε) := by rw [div_le_iff₀ hNr]; linarith
  have h1 : 0 < 1 + ε := by linarith
  have h2 : 0 < 1 - ε := by linarith
  constructor
  · calc (1 - ε) / (1 + ε) * ((∑ j, m j) / N) ≤ (1 - ε) / (1 + ε) * (a * (1 + ε)) :=
          mul_le_mul_of_nonneg_left hhi (div_nonneg h2.le h1.le)
      _ = a * (1 - ε) := by field_simp
      _ ≤ m i := (hm i).1
  · calc m i ≤ a * (1 + ε) := (hm i).2
      _ = (1 + ε) / (1 - ε) * (a * (1 - ε)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (div_nonneg h1.le h2.le)

/-- **(b) Coset uniformity, average form:** for any finite nonempty family of classes
`B^{-T}w_j + ℤⁿ` (e.g. a full set of representatives of `L*/ℤⁿ`), each class mass is within
`[(1−ε)/(1+ε), (1+ε)/(1−ε)]` times the family average. -/
theorem classProb_avg (hZ : ∀ z : Fin n → ℤ, ∃ w, dualVec M.B w = intVec z) {ε : ℝ}
    (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) {N : ℕ}
    (hN : 0 < N) (w : Fin N → Fin n → ℤ) (i : Fin N) :
    (1 - ε) / (1 + ε) * ((∑ j, M.classProb (dualVec M.B (w j))) / N) ≤
        M.classProb (dualVec M.B (w i)) ∧
      M.classProb (dualVec M.B (w i)) ≤
        (1 + ε) / (1 - ε) * ((∑ j, M.classProb (dualVec M.B (w j))) / N) := by
  have hε0 : 0 ≤ ε := by
    have h := hsm.nonneg M.σ_pos.ne'
    exact h
  refine band_avg hN hε0 hε (a := M.σ ^ n / (dualLat M.B).mass M.σ 0) (fun j => ?_) i
  have h := M.classProb_mem hZ hsm (w j)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

end DualCosetModel

end QWEEG
