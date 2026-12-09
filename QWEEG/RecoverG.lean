module

public import QWEEG.Mismatch

/-!
# QWEEG.RecoverG — Part 3: `hD`-free transfer with the margin oracle

For **any** register modulus `D` (no `DualDiv`, no `|det B| ∣ D`):

* `regMapG`: the model's register readout `round(D·B^{-T}w) + z (mod D)`. The off-grid dual point
  is rounded to the register grid. `modVec_round_class` shows that `round(D·B^{-T}w) mod D`
  depends only on the class of `w` in `L*/ℤⁿ`.
* `lift_regMapG_close`: for a typical perturbation, the centered lift of the readout lies within
  the **margin radius** `r + √n/(2D)` of `B^{-T}w + ℤⁿ`. The rounding error is
  `‖δ/D‖ ≤ √n/(2D)` (`norm_offErr_le`).
* `regLawG`: the model register law, `∑_j classProb_j · pRef t (· − round(D·B^{-T}reps_j))`.
  `regImageG_eq` and `jointProb_regG_eq` give the model's register image.
* `tvDist_regLawG_measAvgL`, the single-sample bound:
  `TV(regLawG, measAvgL B Ψ_trunc) ≤ deltaMargin n D t ε`, where
  `deltaMargin = deltaQFT + mismatchQFT + ε/(1−ε)`.
* `regev_qft_recover_margin` (product form) and `regev_qft_recover_margin_union`: end-to-end
  recovery from `K` i.i.d. outcomes of the physical label-averaged QFT law `measAvgL`, with no
  `hD`, `hdet`, `DualDiv` or `hinv`. They use the margin oracle (Option A).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real QFT

section ModelG

variable {D : ℕ} [NeZero D] {n : ℕ}

/-- `round(D·B^{-T}w) ∈ ℤⁿ`: the register-grid rounding of the off-grid dual point. -/
noncomputable def roundIdx (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) : Fin n → ℤ :=
  fun i => round ((D : ℝ) * (dualVec B w).ofLp i)

/-- The rounding residual `δ = D·B^{-T}w − round(D·B^{-T}w) ∈ [−1/2, 1/2]ⁿ`. -/
noncomputable def offRes (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (D : ℝ) * (dualVec B w).ofLp i - (roundIdx (D := D) B w i : ℝ)

theorem abs_offRes_le (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) (i : Fin n) :
    |offRes (D := D) B w i| ≤ 1 / 2 :=
  abs_sub_round _

/-- The `L*`-modulated state is the off-grid state at `D·B^{-T}w = round + δ`. -/
theorem modState_eq_offState (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ)
    (Ψ : (Fin n → ZMod D) → ℂ) :
    modState B w Ψ =
      offState ((fun i => (roundIdx (D := D) B w i : ℝ)) + offRes (D := D) B w) Ψ := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  funext x
  rw [modState, offState, dChar, offPhase]
  congr 2
  norm_cast
  rw [PiLp.inner_apply, Finset.sum_div]
  have key : ∀ i, inner ℝ ((dualVec B w).ofLp i) ((intVec (liftZ x)).ofLp i) =
      ((fun i => (roundIdx (D := D) B w i : ℝ)) + offRes (D := D) B w) i *
        ((x i).valMinAbs : ℝ) / D := by
    intro i
    simp only [offRes, Pi.add_apply, liftZ, intVec_apply, RCLike.inner_apply, conj_trivial]
    field_simp
    ring
  simp only [key]

variable {M : DualCosetModel n} {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin n → ℤ)}
  (hreps : M.IsReps hB reps)

/-- **The `hD`-free register readout** of a latent pair `(w, z)`:
`round(D·B^{-T}w) + z (mod D)`. -/
noncomputable def regMapG (p : (Fin n → ℤ) × (Fin n → ℤ)) : Fin n → ZMod D :=
  modVec (roundIdx (D := D) M.B p.1 + p.2)

/-- The register shift of class `j`: `round(D·B^{-T}reps_j) mod D`. -/
noncomputable def xiG (j : Fin N) : Fin n → ZMod D := modVec (roundIdx (D := D) M.B (reps j))

theorem roundIdx_add_int {j : Fin N} (w : Fin n → ℤ) (z : Fin n → ℤ)
    (h : dualVec M.B w = dualVec M.B (reps j) + intVec z) :
    roundIdx (D := D) M.B w = roundIdx (D := D) M.B (reps j) + (D : ℤ) • z := by
  funext i
  simp only [roundIdx, h, PiLp.add_apply, intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, show (D : ℝ) * (z i : ℝ) = (((D : ℤ) * z i : ℤ) : ℝ) by push_cast; ring,
    round_add_intCast]

include hreps in
/-- **`round(D·B^{-T}w) mod D` is a class function on `L*/ℤⁿ`.** -/
theorem modVec_round_class (w : Fin n → ℤ) :
    modVec (D := D) (roundIdx (D := D) M.B w) = xiG (D := D) (M := M) (reps := reps)
      (M.classIdx hreps w) := by
  have hc := (M.classIdx_eq_iff hreps w (M.classIdx hreps w)).mp rfl
  obtain ⟨z, hz⟩ := (hB.classes_iff w (reps (M.classIdx hreps w))).mpr hc
  rw [xiG, roundIdx_add_int (reps := reps) w z hz, modVec_add]
  have h0 : modVec (D := D) ((D : ℤ) • z) = 0 := by
    funext i; simp [modVec]
  rw [h0, add_zero]

/-- **The `hD`-free model register law:** `p_G(u) = ∑_j classProb_j · pRef t (u − ξ_j)`, where
`ξ_j = round(D·B^{-T}reps_j) mod D`. -/
noncomputable def regLawG (t : ℝ) (u : Fin n → ZMod D) : ℝ :=
  ∑ j, M.classProb (dualVec M.B (reps j)) *
    pRef t (u - xiG (D := D) (M := M) (reps := reps) j)

include hreps in
/-- **Register image of `DualCosetModel` for arbitrary `D`:**
`Pr[regMapG(w,z) = u] = ∑_j classProb_j · pRef t (u − ξ_j)`. -/
theorem regImageG_eq {t : ℝ} (ht : 0 < t) (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (hs : M.s = dualWidthRho t) (u : Fin n → ZMod D) :
    ∑' p : (Fin n → ℤ) × (Fin n → ℤ), (if regMapG (D := D) (M := M) p = u then M.wt p else 0) =
      regLawG (D := D) (M := M) (reps := reps) t u := by
  classical
  have hpt : ∀ p : (Fin n → ℤ) × (Fin n → ℤ),
      (if regMapG (D := D) (M := M) p = u then M.wt p else 0) =
      ∑ j, {p : (Fin n → ℤ) × (Fin n → ℤ) | M.classIdx hreps p.1 = j ∧
        p.2 ∈ {z | modVec (D := D) z = u - xiG (D := D) (M := M) (reps := reps) j}}.indicator
          M.wt p := by
    intro p
    rw [Finset.sum_eq_single (M.classIdx hreps p.1)]
    · have hiff : regMapG (D := D) (M := M) p = u ↔ modVec (D := D) p.2 =
          u - xiG (D := D) (M := M) (reps := reps) (M.classIdx hreps p.1) := by
        rw [regMapG, modVec_add, modVec_round_class hreps, eq_sub_iff_add_eq, add_comm]
      by_cases h : regMapG (D := D) (M := M) p = u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Set.indicator_of_mem]
        exact ⟨rfl, hiff.mp h⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Set.indicator_of_notMem]
        rintro ⟨_, h2⟩
        exact h (hiff.mpr h2)
    · intro j _ hj
      rw [Set.indicator_of_notMem]
      rintro ⟨h1, _⟩
      exact hj h1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [tsum_congr hpt, Summable.tsum_finsetSum (fun j _ => M.summable_wt.indicator _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change M.prob _ = _
  rw [M.prob_classIdx_inter hreps j, cosetProb_reg ht hP hc hs]

include hreps in
theorem regLawG_nonneg {t : ℝ} (ht : 0 < t) (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (hs : M.s = dualWidthRho t) (u : Fin n → ZMod D) :
    0 ≤ regLawG (D := D) (M := M) (reps := reps) t u := by
  rw [← regImageG_eq hreps ht hP hc hs u]
  exact tsum_nonneg (fun p => by split_ifs; exacts [M.wt_nonneg p, le_rfl])

include hreps in
theorem regLawG_sum {t : ℝ} (ht : 0 < t) :
    ∑ u, regLawG (D := D) (M := M) (reps := reps) t u = 1 := by
  simp only [regLawG]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [SubEnum.sum_shift (fun u => pRef t u), pRef_sum ht, mul_one]
  exact M.classProb_sum hB hreps

/-- The uniform class mixture of shifted laws, `(1/N)·∑_j p_j(u − ξ_j)`. -/
noncomputable def mixG (p : Fin N → (Fin n → ZMod D) → ℝ) (u : Fin n → ZMod D) : ℝ :=
  (1 / (N : ℝ)) * ∑ j, p j (u - xiG (D := D) (M := M) (reps := reps) j)

/-- **TV contraction under the class mixture:** if every component pair is within `δ`, so is the
mixture. -/
theorem tvDist_mixG_le (hN : 0 < N) (p q : Fin N → (Fin n → ZMod D) → ℝ) {δ : ℝ}
    (h : ∀ j, tvDist (p j) (q j) ≤ δ) :
    tvDist (mixG (D := D) (M := M) (reps := reps) p) (mixG (D := D) (M := M) (reps := reps) q)
      ≤ δ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold tvDist
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ∑ u, |mixG (D := D) (M := M) (reps := reps) p u - mixG (D := D) (M := M) (reps := reps) q u|
      = ∑ u, (1 / (N : ℝ)) * |∑ j, (p j (u - xiG (D := D) (M := M) (reps := reps) j) -
          q j (u - xiG (D := D) (M := M) (reps := reps) j))| := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [mixG, mixG, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    _ ≤ ∑ u, (1 / (N : ℝ)) * ∑ j, |p j (u - xiG (D := D) (M := M) (reps := reps) j) -
          q j (u - xiG (D := D) (M := M) (reps := reps) j)| :=
        Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
          (Finset.abs_sum_le_sum_abs _ _) (by positivity))
    _ = (1 / (N : ℝ)) * ∑ j, ∑ a, |p j a - q j a| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        exact SubEnum.sum_shift (fun a => |p j a - q j a|) _
    _ ≤ (1 / (N : ℝ)) * ∑ _j : Fin N, δ * 2 := by
        gcongr with j
        have := h j
        unfold tvDist at this
        linarith
    _ = δ * 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

include hreps in
/-- **Class-uniformity term** (arbitrary `D`): `TV(p_G, mixG pRef) ≤ ε/(1−ε)`. -/
theorem tvDist_regLawG_mix {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) :
    tvDist (regLawG (D := D) (M := M) (reps := reps) t)
      (mixG (D := D) (M := M) (reps := reps) (fun _ => pRef t)) ≤ ε / (1 - ε) := by
  have hε0 : 0 ≤ ε := hsm.nonneg M.σ_pos.ne'
  have hdet : absDet M.B = N := (card_reps_eq_det hB hreps).symm
  have hN : (0 : ℝ) < N := by rw [← hdet]; exact absDet_pos M.B
  have h1e : 0 < 1 - ε := by linarith
  have hcl : ∀ j, |M.classProb (dualVec M.B (reps j)) - 1 / N| ≤ 2 * ε / ((1 - ε) * N) := by
    intro j
    obtain ⟨hlo, hhi⟩ := M.classProb_uniform hB hreps hε hsm j
    rw [hdet] at hlo hhi
    rw [abs_sub_le_iff]
    constructor
    · have : (1 + ε) / (1 - ε) * (1 / (N : ℝ)) - 1 / N = 2 * ε / ((1 - ε) * N) := by
        field_simp; ring
      linarith
    · have e : 1 / (N : ℝ) - (1 - ε) / (1 + ε) * (1 / N) = 2 * ε / ((1 + ε) * N) := by
        field_simp; ring
      have hle : 2 * ε / ((1 + ε) * N) ≤ 2 * ε / ((1 - ε) * N) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith) hN.le)
      linarith
  unfold tvDist
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ∑ u, |regLawG (D := D) (M := M) (reps := reps) t u -
        mixG (D := D) (M := M) (reps := reps) (fun _ => pRef t) u|
      = ∑ u, |∑ j, (M.classProb (dualVec M.B (reps j)) - 1 / N) *
          pRef t (u - xiG (D := D) (M := M) (reps := reps) j)| := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [regLawG, mixG, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ ≤ ∑ u, ∑ j, (2 * ε / ((1 - ε) * N)) *
          pRef t (u - xiG (D := D) (M := M) (reps := reps) j) := by
        refine Finset.sum_le_sum (fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun j _ => ?_)))
        rw [abs_mul, abs_of_nonneg (pRef_nonneg ht _)]
        exact mul_le_mul_of_nonneg_right (hcl j) (pRef_nonneg ht _)
    _ = 2 * ε / ((1 - ε) * N) * N := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, SubEnum.sum_shift (fun u => pRef t u), pRef_sum ht, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = ε / (1 - ε) * 2 := by field_simp

end ModelG

/-! ## The single-sample bound against the physical averaged law -/

section Single

variable {D : ℕ} [NeZero D] {n : ℕ} {M : DualCosetModel n} {hB : IsIntegral M.B}

/-- **The explicit `hD`-free single-sample `δ`:**
`deltaMargin n D t ε = deltaQFT n D t + mismatchQFT n D t + ε/(1−ε)`. -/
noncomputable def deltaMargin (n D : ℕ) (t ε : ℝ) : ℝ :=
  deltaQFT n D t + mismatchQFT n D t + ε / (1 - ε)

/-- The averaged law of the truncated Gaussian as a class mixture of off-grid laws. -/
theorem measAvgL_eq_mix {t : ℝ} :
    measAvgL M.B (psiTrunc t : (Fin n → ZMod D) → ℂ) =
      mixG (D := D) (M := M) (reps := canonReps hB)
        (fun j => measPn (offState (offRes (D := D) M.B (canonReps hB j))
          (psiTrunc t : (Fin n → ZMod D) → ℂ))) := by
  rw [measAvgL_eq hB (psiTrunc_ne t)]
  funext u
  rw [mixG]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [modState_eq_offState, measPn_offState_shift]
  rfl

/-- **Single-sample bound, arbitrary `D`:** the physical label-averaged QFT law of the truncated
Gaussian is within `deltaMargin` of the `hD`-free model register law. -/
theorem tvDist_regLawG_measAvgL {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) :
    tvDist (regLawG (D := D) (M := M) (reps := canonReps hB) t)
      (measAvgL M.B (psiTrunc t : (Fin n → ZMod D) → ℂ)) ≤ deltaMargin n D t ε := by
  have hN : 0 < canonN hB := natCard_dualQuot_pos hB
  have h1 := tvDist_regLawG_mix (D := D) (M.canonIsReps hB) ht hε hsm
  have h2 : tvDist (mixG (D := D) (M := M) (reps := canonReps hB) (fun _ => pRef t))
      (measAvgL M.B (psiTrunc t : (Fin n → ZMod D) → ℂ)) ≤
        deltaQFT n D t + mismatchQFT n D t := by
    rw [measAvgL_eq_mix]
    refine tvDist_mixG_le hN _ _ (fun j => ?_)
    rw [tvDist_comm]
    exact tvDist_offState_ref ht _ (abs_offRes_le _ _)
  rw [deltaMargin]
  linarith [tvDist_triangle (regLawG (D := D) (M := M) (reps := canonReps hB) t)
    (mixG (D := D) (M := M) (reps := canonReps hB) (fun _ => pRef t))
    (measAvgL M.B (psiTrunc t : (Fin n → ZMod D) → ℂ))]

end Single

/-! ## The margin: the readout's lift is within `r + √n/(2D)` of `L* + ℤⁿ` -/

section Lift

variable {D : ℕ} [NeZero D] {n : ℕ} {M : DualCosetModel n}

/-- The rounding error vector `δ/D` of the off-grid dual point. -/
noncomputable def offErr (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) : Euc n :=
  WithLp.toLp 2 (fun i => offRes (D := D) B w i / D)

/-- **Quantization error:** `‖δ/D‖ ≤ √n/(2D)`. -/
theorem norm_offErr_le (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) :
    ‖offErr (D := D) B w‖ ≤ √(n : ℝ) / (2 * D) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  rw [EuclideanSpace.norm_eq]
  have hpt : ∀ i, ‖(offErr (D := D) B w).ofLp i‖ ^ 2 ≤ (1 / (2 * D)) ^ 2 := by
    intro i
    have h := abs_offRes_le (D := D) B w i
    have h' : |offRes (D := D) B w i / D| ≤ 1 / (2 * D) := by
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      calc |offRes (D := D) B w i| ≤ 1 / 2 := h
        _ = 1 / (2 * D) * D := by field_simp
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h' 2
  have hsum : ∑ i, ‖(offErr (D := D) B w).ofLp i‖ ^ 2 ≤ (n : ℝ) * (1 / (2 * D)) ^ 2 := by
    calc ∑ i, ‖(offErr (D := D) B w).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, (1 / (2 * (D : ℝ))) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hpt i)
      _ = (n : ℝ) * (1 / (2 * D)) ^ 2 := by simp
  calc √(∑ i, ‖(offErr (D := D) B w).ofLp i‖ ^ 2) ≤ √((n : ℝ) * (1 / (2 * D)) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = √(n : ℝ) / (2 * D) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
        ring

/-- **The margin is exactly what the off-grid readout needs:** for `P = (1/D)·I`, `c = 0` and a
typical perturbation (`‖P z‖ ≤ √n·s`), the centered lift of `regMapG(w, z)` is within
`r + √n/(2D)` of `B^{-T}w + ℤⁿ`. -/
theorem lift_regMapG_close (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (p : (Fin n → ℤ) × (Fin n → ℤ)) (htyp : p.2 ∈ (M.grid.farIdx M.s M.c)ᶜ) :
    ∃ z : Fin n → ℤ, ‖liftReg (regMapG (D := D) (M := M) p) - (dualVec M.B p.1 + intVec z)‖ ≤
      M.marginRadius D := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  set y := roundIdx (D := D) M.B p.1 + p.2 with hy
  have hcz : ∀ i, ∃ c : ℤ, y i = ((y i : ZMod D)).valMinAbs + (D : ℤ) * c := by
    intro i
    have h1 : ((((y i : ZMod D)).valMinAbs : ℤ) : ZMod D) = (y i : ZMod D) := ZMod.coe_valMinAbs _
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    exact ⟨c, by linarith⟩
  choose c hc' using hcz
  refine ⟨-c, ?_⟩
  have heq : liftReg (regMapG (D := D) (M := M) p) - (dualVec M.B p.1 + intVec (-c)) =
      (M.grid.φ p.2 + M.c) - offErr (D := D) M.B p.1 := by
    have hφ : M.grid.φ p.2 = M.P (intVec p.2) := rfl
    rw [hφ, hP, hc, add_zero]
    ext i
    have hz : ((y i : ℤ) : ℝ) = ((((y i : ZMod D)).valMinAbs : ℤ) : ℝ) + (D : ℝ) * (c i : ℝ) := by
      exact_mod_cast hc' i
    have hyi : ((y i : ℤ) : ℝ) = (roundIdx (D := D) M.B p.1 i : ℝ) + (p.2 i : ℝ) := by
      rw [hy, Pi.add_apply]; push_cast; ring
    have e1 : (liftReg (regMapG (D := D) (M := M) p)).ofLp i =
        ((((y i : ZMod D)).valMinAbs : ℤ) : ℝ) / D := rfl
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1, intVec_apply,
      offErr, offRes, Pi.neg_apply, Int.cast_neg]
    have hv : ((((y i : ZMod D)).valMinAbs : ℤ) : ℝ) =
        (roundIdx (D := D) M.B p.1 i : ℝ) + (p.2 i : ℝ) - (D : ℝ) * (c i : ℝ) := by linarith
    rw [hv]
    field_simp
    ring
  rw [heq]
  calc ‖(M.grid.φ p.2 + M.c) - offErr (D := D) M.B p.1‖
      ≤ ‖M.grid.φ p.2 + M.c‖ + ‖offErr (D := D) M.B p.1‖ := norm_sub_le _ _
    _ ≤ M.radius + √(n : ℝ) / (2 * D) :=
        add_le_add (M.grid.norm_err_le_of_not_far M.s_pos htyp) (norm_offErr_le _ _)
    _ = M.marginRadius D := rfl

end Lift

/-! ## Model side: register image of `K` samples and the margin trigger -/

section ModelK

variable {D : ℕ} [NeZero D] {n : ℕ} {M : DualCosetModel n} {hB : IsIntegral M.B} {N : ℕ}
  {reps : Fin N → (Fin n → ℤ)} (hreps : M.IsReps hB reps)

include hreps in
/-- **Register image of `K` i.i.d. model samples, arbitrary `D`.** -/
theorem jointProb_regG_eq {t : ℝ} (ht : 0 < t) (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (hs : M.s = dualWidthRho t) {K : ℕ} (E : Finset (Fin K → Fin n → ZMod D)) :
    M.jointProb K {ω | (fun k => regMapG (D := D) (M := M) (ω k)) ∈ E} =
      ∑ u ∈ E, ∏ k, regLawG (D := D) (M := M) (reps := reps) t (u k) := by
  classical
  rw [DualCosetModel.jointProb, QWEEG.QFT.meas_pi_pushEvent]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun k _ => ?_
  rw [DualCosetModel.meas_apply, ENNReal.toReal_ofReal (M.prob_nonneg _), DualCosetModel.prob,
    ← regImageG_eq hreps ht hP hc hs]
  refine tsum_congr fun p => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

omit [NeZero D] in
/-- Union-bound form of the all-typical event for an arbitrary single-draw event `A`. -/
theorem jointProb_all_ge_union_set (A : Set ((Fin n → ℤ) × (Fin n → ℤ))) {p : ℝ}
    (h : 1 - p ≤ M.prob A) (K : ℕ) :
    1 - K * p ≤ M.jointProb K {ω | ∀ k, ω k ∈ A} := by
  rcases le_or_gt p 1 with hp | hp
  · have hp0 : 0 ≤ p := by
      have : M.prob A ≤ 1 := by
        rw [← M.prob_univ, DualCosetModel.prob, DualCosetModel.prob]
        exact (M.summable_wt.indicator _).tsum_le_tsum
          (fun q => Set.indicator_le_indicator_of_subset (Set.subset_univ _)
            (fun q => M.wt_nonneg q) q) (M.summable_wt.indicator _)
      linarith
    have hq := pi_all_ge M.meas (A := A) (q := 1 - p) (by linarith)
      (by rw [DualCosetModel.meas_apply]; exact ENNReal.ofReal_le_ofReal h) K
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) K
    rw [← sub_eq_add_neg] at hb
    have e : (1 : ℝ) + K * -p = 1 - K * p := by ring
    rw [DualCosetModel.jointProb]
    linarith
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      have hset : {ω : Fin 0 → (Fin n → ℤ) × (Fin n → ℤ) | ∀ k, ω k ∈ A} = Set.univ :=
        Set.eq_univ_of_forall fun ω k => k.elim0
      rw [hset, DualCosetModel.jointProb, MeasureTheory.measure_univ, ENNReal.toReal_one]
      simp
    · have : 1 - (K : ℝ) * p ≤ 0 := by
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK
        nlinarith
      exact this.trans (M.jointProb_nonneg K _)

end ModelK

section Trigger

variable {D : ℕ} [NeZero D] {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)}
  {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps}
  {a : Fin m → G} {x g : G} {K : ℕ}

/-- **The margin trigger (no `hD`, no `hinv`):** if the latent classes land in `S` and every
perturbation is typical, the `hD`-free register readouts lie in the QFT recovery event. -/
theorem trigger_sub_qftEventM (O : MarginProbReductionOracle M hB reps hreps a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k) (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) :
    {ω : Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ) |
        (fun k => M.classIdx hreps (ω k).1) ∈ O.S ∧ ∀ k, (ω k).2 ∈ (M.grid.farIdx M.s M.c)ᶜ}
      ⊆ {ω | (fun k => regMapG (D := D) (M := M) (ω k)) ∈ qftEventM O} := by
  rintro ω ⟨hcl, htyp⟩
  simp only [Set.mem_ofPred_eq, mem_qftEventM]
  exact O.recover_of_spec hsol (fun k => (ω k).1) _ hcl
    (fun k => lift_regMapG_close hP hc (ω k) (htyp k))

/-- **Model-side recovery bound, product form** (margin oracle, any `D`). -/
theorem margin_model_ge (O : MarginProbReductionOracle M hB reps hreps a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
      ≤ M.jointProb K {ω | (fun k => regMapG (D := D) (M := M) (ω k)) ∈ qftEventM O} := by
  set T := (M.grid.farIdx M.s M.c)ᶜ with hT
  have hcoset : 1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ M.grid.cosetProb M.s M.c T :=
    cosetProb_typ_smooth M.P M.s_pos hε' hgrid M.c
  have hd0 : (0 : ℝ) ≤ 1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) := by linarith
  have hsum := M.sum_factor_ge hreps hε hsm O.S T hd0 hcoset O.p_red_nonneg O.density
  have hjeq := M.jointProb_tuple_eq hreps O.S T
  calc ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
      ≤ M.jointProb K {ω | (fun k => M.classIdx hreps (ω k).1) ∈ O.S ∧ ∀ k, (ω k).2 ∈ T} := by
        rw [hjeq]; exact hsum
    _ ≤ _ := QWEEG.jointProb_mono M (trigger_sub_qftEventM O hsol hP hc)

/-- **Model-side recovery bound, union-bound form** (margin oracle, any `D`). -/
theorem margin_model_ge_union (O : MarginProbReductionOracle M hB reps hreps a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
      ≤ M.jointProb K {ω | (fun k => regMapG (D := D) (M := M) (ω k)) ∈ qftEventM O} := by
  set T := (M.grid.farIdx M.s M.c)ᶜ with hT
  set A := {ω : Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ) |
    (fun k => M.classIdx hreps (ω k).1) ∈ O.S} with hA
  set Bc := {ω : Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ) |
    ∀ k, ω k ∈ {q : (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ) | q.2 ∈ T}} with hBc
  have hAge : ((1 - ε) / (1 + ε)) ^ K * O.p_red ≤ M.jointProb K A :=
    M.classTuple_prob_ge hreps hε hsm O.S O.p_red_nonneg O.density
  have hcoset : 1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ M.grid.cosetProb M.s M.c T :=
    cosetProb_typ_smooth M.P M.s_pos hε' hgrid M.c
  have hBge : 1 - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ≤ M.jointProb K Bc :=
    jointProb_all_ge_union_set _ (by rw [prob_snd_eq]; exact hcoset) K
  have hinter := M.jointProb_inter_ge A Bc
  have hsub : A ∩ Bc ⊆ {ω | (fun k => regMapG (D := D) (M := M) (ω k)) ∈ qftEventM O} := by
    refine subset_trans ?_ (trigger_sub_qftEventM O hsol hP hc)
    rintro ω ⟨hcl, hcm⟩; exact ⟨hcl, hcm⟩
  have hmono := QWEEG.jointProb_mono M hsub
  linarith

end Trigger

/-! ## End to end: `hD`-free QFT-law recovery with the margin oracle -/

section FinalMargin

variable {D : ℕ} [NeZero D] {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)}
  {hB : IsIntegral M.B} {a : Fin m → G} {x g : G} {K : ℕ}

/-- **`hD`-free QFT-law recovery, product form (Option A).** For **any** register modulus `D`
(no `DualDiv`, no `|det B| ∣ D`, no `hinv`): `K` i.i.d. outcomes of the physical label-averaged
QFT law `measAvgL` of the truncated Gaussian register over `L = Bℤⁿ`, post-processed on their
centered lifts by a margin oracle, recover a valid discrete log with probability
`≥ ((1−ε)/(1+ε))^K·p_red·(1 − 2^{−(m+2)}(1+ε')/(1−ε'))^K − K·deltaMargin`,
`ε' = gridEps (m+2) D t`, `deltaMargin = deltaQFT + mismatchQFT + ε/(1−ε)`. -/
theorem regev_qft_recover_margin
    (O : MarginProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {t : ℝ} (ht : 0 < t) (hε' : gridEps (m + 2) D t < 1)
    (hp : (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)) ≤ 1)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t))) ^ K
        - K * deltaMargin (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL M.B (psiTrunc t) (u k) := by
  have h1 := margin_model_ge O hsol hε hsm hε' (isSmooth_grid_model hP ht hs) hp hP hc
  rw [jointProb_regG_eq (M.canonIsReps hB) ht hP hc hs] at h1
  have h3 := qft_recover_transfer (regLawG (D := D) (M := M) (reps := canonReps hB) t)
    (measAvgL M.B (psiTrunc t))
    (regLawG_nonneg (M.canonIsReps hB) ht hP hc hs) (measAvgL_nonneg hB (psiTrunc_ne t))
    (regLawG_sum (M.canonIsReps hB) ht) (measAvgL_sum hB (psiTrunc_ne t)) K
    (qftEventM O) h1
  have h4 := tvDist_regLawG_measAvgL (D := D) (hB := hB) ht hε hsm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- **`hD`-free QFT-law recovery, union-bound form (Option A).** No `p ≤ 1` needed:
`≥ ((1−ε)/(1+ε))^K·p_red − K·2^{−(m+2)}(1+ε')/(1−ε') − K·deltaMargin`. -/
theorem regev_qft_recover_margin_union
    (O : MarginProbReductionOracle M hB (canonReps hB) (M.canonIsReps hB) a x g K D)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {t : ℝ} (ht : 0 < t) (hε' : gridEps (m + 2) D t < 1)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red
        - K * ((1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) D t) / (1 - gridEps (m + 2) D t)))
        - K * deltaMargin (m + 2) D t ε
      ≤ ∑ u ∈ qftEventM O, ∏ k, measAvgL M.B (psiTrunc t) (u k) := by
  have h1 := margin_model_ge_union O hsol hε hsm hε' (isSmooth_grid_model hP ht hs) hP hc
  rw [jointProb_regG_eq (M.canonIsReps hB) ht hP hc hs] at h1
  have h3 := qft_recover_transfer (regLawG (D := D) (M := M) (reps := canonReps hB) t)
    (measAvgL M.B (psiTrunc t))
    (regLawG_nonneg (M.canonIsReps hB) ht hP hc hs) (measAvgL_nonneg hB (psiTrunc_ne t))
    (regLawG_sum (M.canonIsReps hB) ht) (measAvgL_sum hB (psiTrunc_ne t)) K
    (qftEventM O) h1
  have h4 := tvDist_regLawG_measAvgL (D := D) (hB := hB) ht hε hsm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

end FinalMargin

end QWEEG
