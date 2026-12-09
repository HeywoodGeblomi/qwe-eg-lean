module

public import QWEEG.Margin

/-!
# QWEEG.AvgL — Part 1: averaging over the oracle label `v₀ ∈ ℤⁿ/L` without `D·L* ⊆ ℤⁿ`

* `dChar B v w = e^{2πi⟨B^{-T}w, v⟩}`: the characters of `ℤⁿ/L` indexed by `L*/ℤⁿ`.
* `sum_dChar_canon` (**character orthogonality over `ℤⁿ/L`**): for `v ∈ ℤⁿ`,
  `∑_{j} e^{2πi⟨B^{-T}reps_j, v⟩} = |det B|·[v ∈ L]`, summed over the canonical representatives
  of `L*/ℤⁿ`. This holds for every integral `B`, with no `D`.
* `cutL`, `avgIntL`, `measAvgL`: the physical `v₀`-averaged QFT law, with no `D·L* ⊆ ℤⁿ`.
  - The register holds signed integers `x̃ ∈ (−D/2, D/2]ⁿ` (`liftZ`).
  - The oracle label is the class `x̃ + L ∈ ℤⁿ/L` (`PrimQuot`).
  - `cutL q Ψ` is the label-`q` branch, and the unnormalized intensities are summed over all
    labels the register hits.
* `avgIntL_eq` (**cross terms cancel for arbitrary `D`**):
  `∑_q |dftN(cutL q Ψ)(u)|² = (1/|det B|)·∑_j |dftN(e^{2πi⟨B^{-T}reps_j, x̃⟩}·Ψ)(u)|²`.
* `measAvgL_eq`: the averaged law is the uniform mixture over `L*/ℤⁿ` of the laws of the
  `L*`-modulated states.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real ComplexConjugate

/-! ## Characters of `ℤⁿ/L` indexed by `L*/ℤⁿ` -/

section Chars

variable {n : ℕ}

/-- `dChar B v w = e^{2πi⟨B^{-T}w, v⟩}`. -/
noncomputable def dChar (B : Euc n ≃L[ℝ] Euc n) (v w : Fin n → ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * ((inner ℝ (dualVec B w) (intVec v) : ℝ) : ℂ))

variable {B : Euc n ≃L[ℝ] Euc n}

theorem dChar_add_right (v w w' : Fin n → ℤ) :
    dChar B v (w + w') = dChar B v w * dChar B v w' := by
  rw [dChar, dChar, dChar, ← Complex.exp_add, dualVec_add, inner_add_left]
  congr 1; push_cast; ring

theorem exp_int_eq_one (k : ℤ) : Complex.exp (2 * π * Complex.I * ((k : ℝ) : ℂ)) = 1 := by
  rw [show 2 * (π : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem dChar_dualIdx (hB : IsIntegral B) (v z : Fin n → ℤ) : dChar B v (hB.dualIdx z) = 1 := by
  rw [dChar, hB.dualVec_dualIdx, inner_intVec]
  exact exp_int_eq_one _

theorem dChar_congr (hB : IsIntegral B) (v : Fin n → ℤ) {w w' : Fin n → ℤ}
    (h : w - w' ∈ LinearMap.range hB.dualIdx) : dChar B v w = dChar B v w' := by
  obtain ⟨z, hz⟩ := h
  rw [show w = w' + hB.dualIdx z by rw [hz]; abel, dChar_add_right, dChar_dualIdx, mul_one]

theorem dChar_of_mem (v w : Fin n → ℤ) (hv : ∃ z, intVec v = B (intVec z)) : dChar B v w = 1 := by
  obtain ⟨z, hz⟩ := hv
  rw [dChar, hz, QFT.inner_dualVec_B, inner_intVec]
  exact exp_int_eq_one _

theorem coord_symm_eq_inner (v : Fin n → ℤ) (j : Fin n) :
    (B.symm (intVec v)).ofLp j = inner ℝ (dualVec B (Pi.single j 1)) (intVec v) := by
  rw [dualVec, inner_dualMap, real_inner_comm, ← coord_eq_inner]

/-- **`L** = L`:** if every character of `ℤⁿ/L` is trivial at `v`, then `v ∈ L`. -/
theorem mem_of_dChar (v : Fin n → ℤ) (h : ∀ w, dChar B v w = 1) :
    ∃ z, intVec v = B (intVec z) := by
  have hj : ∀ j, ∃ k : ℤ, (B.symm (intVec v)).ofLp j = k := by
    intro j
    have h1 := h (Pi.single j 1)
    rw [dChar, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    rw [coord_symm_eq_inner]
    have hI : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((inner ℝ (dualVec B (Pi.single j 1)) (intVec v) : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hI
      rw [hk]; ring
    exact_mod_cast this
  choose k hk using hj
  refine ⟨k, ?_⟩
  have : B.symm (intVec v) = intVec k := by ext j; rw [hk j]; rfl
  rw [← this, ContinuousLinearEquiv.apply_symm_apply]

open Classical in
/-- **Character orthogonality over `ℤⁿ/L`** (any integral `B`, no `D`): summed over the canonical
representatives of `L*/ℤⁿ`, `∑_j e^{2πi⟨B^{-T}reps_j, v⟩} = |L*/ℤⁿ|·[v ∈ L]`. -/
theorem sum_dChar_canon (hB : IsIntegral B) (v : Fin n → ℤ) :
    ∑ j, dChar B v (canonReps hB j) =
      if (∃ z, intVec v = B (intVec z)) then (canonN hB : ℂ) else 0 := by
  split_ifs with hv
  · simp [dChar_of_mem v _ hv]
  · have hw : ∃ w₀, dChar B v w₀ ≠ 1 := by
      by_contra hc
      exact hv (mem_of_dChar v (fun w => by_contra fun h => hc ⟨w, h⟩))
    obtain ⟨w₀, hw₀⟩ := hw
    set σ : Fin (canonN hB) ≃ Fin (canonN hB) :=
      ((canonEquiv hB).trans (Equiv.addRight (Submodule.Quotient.mk w₀ : DualQuot hB))).trans
        (canonEquiv hB).symm with hσ
    have hrep : ∀ j, canonReps hB (σ j) - (canonReps hB j + w₀) ∈ LinearMap.range hB.dualIdx := by
      intro j
      rw [← Submodule.Quotient.eq, mk_canonReps, Submodule.Quotient.mk_add, mk_canonReps]
      simp [hσ]
    set T := ∑ j, dChar B v (canonReps hB j) with hT
    have hT' : T = dChar B v w₀ * T := by
      calc T = ∑ j, dChar B v (canonReps hB (σ j)) :=
            (Equiv.sum_comp σ (fun j => dChar B v (canonReps hB j))).symm
        _ = ∑ j, dChar B v w₀ * dChar B v (canonReps hB j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [dChar_congr hB v (hrep j), dChar_add_right, mul_comm]
        _ = _ := by rw [← Finset.mul_sum]
    have h0 : (1 - dChar B v w₀) * T = 0 := by rw [sub_mul, one_mul, ← hT', sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hw₀
    · exact h

end Chars

/-! ## The physical `v₀`-averaged QFT law over `ℤⁿ/L`, arbitrary `D` -/

section Register

open QFT

variable {n D : ℕ} [NeZero D]

/-- Centered integer lift `x̃ ∈ (−D/2, D/2]ⁿ` of a register value (the signed-integer register). -/
def liftZ (x : Fin n → ZMod D) : Fin n → ℤ := fun i => (x i).valMinAbs

/-- The primal lattice `L = B·ℤⁿ` as an additive subgroup of index vectors. -/
def latSub (B : Euc n ≃L[ℝ] Euc n) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | ∃ z, intVec v = B (intVec z)}
  zero_mem' := ⟨0, by simp [intVec_zero]⟩
  add_mem' := by
    rintro a b ⟨z, hz⟩ ⟨z', hz'⟩
    exact ⟨z + z', by rw [intVec_add, intVec_add, map_add, hz, hz']⟩
  neg_mem' := by
    rintro a ⟨z, hz⟩
    exact ⟨-z, by rw [intVec_neg', intVec_neg', map_neg, hz]⟩

/-- The oracle-label group `ℤⁿ/L`. -/
abbrev PrimQuot (B : Euc n ≃L[ℝ] Euc n) : Type := (Fin n → ℤ) ⧸ latSub B

/-- The oracle label of a register value: the class `x̃ + L` of its signed-integer lift. -/
def label (B : Euc n ≃L[ℝ] Euc n) (x : Fin n → ZMod D) : PrimQuot B :=
  QuotientAddGroup.mk (liftZ x)

theorem label_eq_iff (B : Euc n ≃L[ℝ] Euc n) (x x' : Fin n → ZMod D) :
    label B x = label B x' ↔ ∃ z, intVec (liftZ x - liftZ x') = B (intVec z) := by
  rw [label, label, QuotientAddGroup.eq_iff_sub_mem]
  rfl

open Classical in
/-- The label-`q` branch of a register state: `1[x̃ ∈ q] · Ψ(x)`. -/
noncomputable def cutL (B : Euc n ≃L[ℝ] Euc n) (q : PrimQuot B) (Ψ : (Fin n → ZMod D) → ℂ)
    (x : Fin n → ZMod D) : ℂ :=
  if label B x = q then Ψ x else 0

open Classical in
/-- The (finitely many) labels hit by the register. -/
noncomputable def labels (B : Euc n ≃L[ℝ] Euc n) : Finset (PrimQuot B) :=
  Finset.univ.image (label (D := D) B)

/-- Unnormalized QFT intensity at `u`, summed over all oracle labels (label register traced out). -/
noncomputable def avgIntL (B : Euc n ≃L[ℝ] Euc n) (Ψ : (Fin n → ZMod D) → ℂ)
    (u : Fin n → ZMod D) : ℝ :=
  ∑ q ∈ labels (D := D) B, ‖dftN (cutL B q Ψ) u‖ ^ 2

/-- **The `v₀`-averaged QFT law over `ℤⁿ/L`** (any `D`): normalized `∑_q |dftN(cutL q Ψ)|²`. -/
noncomputable def measAvgL (B : Euc n ≃L[ℝ] Euc n) (Ψ : (Fin n → ZMod D) → ℂ)
    (u : Fin n → ZMod D) : ℝ :=
  avgIntL B Ψ u / ∑ u', avgIntL B Ψ u'

/-- The `L*`-modulated state `e^{2πi⟨B^{-T}w, x̃⟩}·Ψ(x)`. -/
noncomputable def modState (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) (Ψ : (Fin n → ZMod D) → ℂ)
    (x : Fin n → ZMod D) : ℂ :=
  dChar B (liftZ x) w * Ψ x

/-- The DFT kernel. -/
noncomputable def eK (x u : Fin n → ZMod D) : ℂ := ∏ i, ZMod.stdAddChar (-(x i * u i))

theorem normSq_dftN_eq (Φ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    ((‖dftN Φ u‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ x', (eK x u * conj (eK x' u)) * (Φ x * conj (Φ x')) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', dftN, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [map_mul, eK, eK]; ring

theorem dChar_mul_conj (B : Euc n ≃L[ℝ] Euc n) (v v' w : Fin n → ℤ) :
    dChar B v w * conj (dChar B v' w) = dChar B (v - v') w := by
  rw [dChar, dChar, dChar, ← Complex.exp_conj, ← Complex.exp_add, intVec_sub, inner_sub_right]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

open Classical in
theorem sum_cutL_pair (B : Euc n ≃L[ℝ] Euc n) (Ψ : (Fin n → ZMod D) → ℂ)
    (x x' : Fin n → ZMod D) :
    ∑ q ∈ labels (D := D) B, cutL B q Ψ x * conj (cutL B q Ψ x') =
      if label B x = label B x' then Ψ x * conj (Ψ x') else 0 := by
  classical
  rw [Finset.sum_eq_single (label B x)]
  · by_cases h : label B x = label B x'
    · simp [cutL, h]
    · simp [cutL, h, Ne.symm h]
  · intro q _ hq
    simp [cutL, Ne.symm hq]
  · intro h
    exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ x)) h

/-- **Part 1: averaging over `v₀ ∈ ℤⁿ/L` without `D·L* ⊆ ℤⁿ`.** For every integral `B` and every
register modulus `D`, all cross terms `w₁ − w₂ ∉ ℤⁿ` cancel by character orthogonality over
`ℤⁿ/L` (`sum_dChar_canon`):
`∑_q |dftN(cutL q Ψ)(u)|² = (1/|det B|)·∑_j |dftN(e^{2πi⟨B^{-T}reps_j, x̃⟩}Ψ)(u)|²`. -/
theorem avgIntL_eq {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B) (Ψ : (Fin n → ZMod D) → ℂ)
    (u : Fin n → ZMod D) :
    avgIntL B Ψ u = (1 / (canonN hB : ℝ)) *
      ∑ j, ‖dftN (modState B (canonReps hB j) Ψ) u‖ ^ 2 := by
  classical
  have hN : (canonN hB : ℂ) ≠ 0 := by exact_mod_cast (natCard_dualQuot_pos hB).ne'
  apply Complex.ofReal_injective
  rw [avgIntL, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.sum_congr rfl (fun q _ => normSq_dftN_eq _ _),
    Finset.sum_congr rfl (fun j _ => normSq_dftN_eq _ _)]
  -- left side: labels collapse to `[label x = label x']`
  have hL : ∑ q ∈ labels (D := D) B, ∑ x, ∑ x', (eK x u * conj (eK x' u)) *
      (cutL B q Ψ x * conj (cutL B q Ψ x')) =
      ∑ x, ∑ x', (eK x u * conj (eK x' u)) *
        (if label B x = label B x' then Ψ x * conj (Ψ x') else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [← Finset.mul_sum, sum_cutL_pair]
  -- right side: characters sum to `N·[x̃ − x̃' ∈ L]`
  have hR : ∑ j, ∑ x, ∑ x', (eK x u * conj (eK x' u)) *
      (modState B (canonReps hB j) Ψ x * conj (modState B (canonReps hB j) Ψ x')) =
      ∑ x, ∑ x', (eK x u * conj (eK x' u)) * (Ψ x * conj (Ψ x')) *
        (if (∃ z, intVec (liftZ x - liftZ x') = B (intVec z)) then (canonN hB : ℂ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [← sum_dChar_canon hB, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [modState, modState, map_mul, ← dChar_mul_conj]
    ring
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [← label_eq_iff]
  split_ifs
  · push_cast; field_simp
  · simp

theorem norm_dChar (B : Euc n ≃L[ℝ] Euc n) (v w : Fin n → ℤ) : ‖dChar B v w‖ = 1 := by
  rw [dChar, show 2 * (π : ℂ) * Complex.I * ((inner ℝ (dualVec B w) (intVec v) : ℝ) : ℂ) =
    ((2 * π * inner ℝ (dualVec B w) (intVec v) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_modState (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) (Ψ : (Fin n → ZMod D) → ℂ)
    (x : Fin n → ZMod D) : ‖modState B w Ψ x‖ = ‖Ψ x‖ := by
  rw [modState, norm_mul, norm_dChar, one_mul]

theorem modState_ne (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) {Ψ : (Fin n → ZMod D) → ℂ}
    (hΨ : ∃ v, Ψ v ≠ 0) : ∃ v, modState B w Ψ v ≠ 0 := by
  obtain ⟨v, hv⟩ := hΨ
  exact ⟨v, fun h => hv (norm_eq_zero.mp (by rw [← norm_modState B w, h, norm_zero]))⟩

/-- Modulation does not change the total QFT intensity (Parseval). -/
theorem sum_dftN_modState (B : Euc n ≃L[ℝ] Euc n) (w : Fin n → ℤ) (Ψ : (Fin n → ZMod D) → ℂ) :
    ∑ u, ‖dftN (modState B w Ψ) u‖ ^ 2 = ∑ u, ‖dftN Ψ u‖ ^ 2 := by
  rw [parsevalN, parsevalN]
  simp only [norm_modState]

/-- **The averaged law is the uniform mixture over `L*/ℤⁿ` of the modulated laws** (any `D`):
`measAvgL Ψ = (1/|det B|)·∑_j measPn(e^{2πi⟨B^{-T}reps_j, x̃⟩}Ψ)`. -/
theorem measAvgL_eq {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B) {Ψ : (Fin n → ZMod D) → ℂ}
    (hΨ : ∃ v, Ψ v ≠ 0) :
    measAvgL B Ψ = fun u => (1 / (canonN hB : ℝ)) *
      ∑ j, measPn (modState B (canonReps hB j) Ψ) u := by
  funext u
  have hN : (0 : ℝ) < canonN hB := by exact_mod_cast natCard_dualQuot_pos hB
  obtain ⟨u0, hu0⟩ := dftN_ne_of_ne Ψ hΨ
  have hZ : 0 < ∑ w, ‖dftN Ψ w‖ ^ 2 :=
    Finset.sum_pos' (fun w _ => by positivity) ⟨u0, Finset.mem_univ _, by positivity⟩
  have hden : ∑ u', avgIntL B Ψ u' = ∑ w, ‖dftN Ψ w‖ ^ 2 := by
    simp only [avgIntL_eq hB]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_dftN_modState, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [measAvgL, hden, avgIntL_eq hB]
  simp only [measPn, sum_dftN_modState]
  rw [← Finset.sum_div]
  ring

theorem measAvgL_nonneg {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B) {Ψ : (Fin n → ZMod D) → ℂ}
    (hΨ : ∃ v, Ψ v ≠ 0) (u : Fin n → ZMod D) : 0 ≤ measAvgL B Ψ u := by
  rw [measAvgL_eq hB hΨ]
  have hN : (0 : ℝ) < canonN hB := by exact_mod_cast natCard_dualQuot_pos hB
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => measPn_nonneg _ _))

theorem measAvgL_sum {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B) {Ψ : (Fin n → ZMod D) → ℂ}
    (hΨ : ∃ v, Ψ v ≠ 0) : ∑ u, measAvgL B Ψ u = 1 := by
  rw [measAvgL_eq hB hΨ]
  have hN : (0 : ℝ) < canonN hB := by exact_mod_cast natCard_dualQuot_pos hB
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [measPn_sum_one _ (modState_ne B _ hΨ), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

end Register

end QWEEG
