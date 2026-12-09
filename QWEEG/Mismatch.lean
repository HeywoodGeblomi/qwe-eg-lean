module

public import QWEEG.AvgL

/-!
# QWEEG.Mismatch — Parts 2–3: off-grid modulations and the grid-mismatch TV bound

The `j`-th mixture component of the `hD`-free averaged law (`measAvgL_eq`) is the QFT law of
the truncated Gaussian modulated by the dual point `B^{-T}reps_j`. On the register its frequency
is `a = D·B^{-T}reps_j ∈ ℝⁿ`, which is **off-grid** (`a ∉ ℤⁿ`) unless `D·L* ⊆ ℤⁿ`. Split `a` as
`a = r + δ` with `r = round a ∈ ℤⁿ` and `δ ∈ [−1/2, 1/2]ⁿ`.

* `dftN_offState_shift` and `measPn_offState_shift`: the integer part `r` is an exact register
  shift by `r mod D`.
* `tvDist_offState_le` (**grid-mismatch bound, uniform over `δ ∈ [−1/2,1/2]ⁿ`**):
  `TV(measPn(e^{2πi⟨δ,x̃⟩/D}·Ψ_trunc), measPn Ψ_trunc) ≤ mismatchQFT n D t`, where
  `mismatchQFT n D t = 2·(n t/D)·√(π·ρ_t(ℤ)/e)`. The proof uses the primal `ℓ²` bound,
  `|e^{iθ}−1| ≤ |θ|`, Cauchy–Schwarz, and a per-coordinate second-moment bound for the Gaussian.
* `tvDist_offState_ref` (**off-grid cross-term + truncation bound, uniform in `δ`**):
  `TV(measPn(e^{2πi⟨δ,x̃⟩/D}Ψ_trunc), pRef t) ≤ deltaQFT n D t + mismatchQFT n D t`.
  The existing on-grid cross-term and truncation bounds (`deltaQFT`) apply unchanged, and the
  off-grid center enters only through `mismatchQFT`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real ComplexConjugate QFT

variable {n D : ℕ} [NeZero D]

/-- The register phase `e^{2πi⟨θ, x̃⟩/D}` for a real frequency `θ ∈ ℝⁿ`. -/
noncomputable def offPhase (θ : Fin n → ℝ) (x : Fin n → ZMod D) : ℂ :=
  Complex.exp (2 * π * Complex.I * (((∑ i, θ i * ((x i).valMinAbs : ℝ)) / D : ℝ) : ℂ))

/-- The off-grid modulated state `e^{2πi⟨θ, x̃⟩/D}·Ψ(x)`. -/
noncomputable def offState (θ : Fin n → ℝ) (Ψ : (Fin n → ZMod D) → ℂ) (x : Fin n → ZMod D) : ℂ :=
  offPhase θ x * Ψ x

theorem norm_offPhase (θ : Fin n → ℝ) (x : Fin n → ZMod D) : ‖offPhase θ x‖ = 1 := by
  rw [offPhase, show 2 * (π : ℂ) * Complex.I * (((∑ i, θ i * ((x i).valMinAbs : ℝ)) / D : ℝ) : ℂ)
    = ((2 * π * ((∑ i, θ i * ((x i).valMinAbs : ℝ)) / D) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem offState_ne (θ : Fin n → ℝ) {Ψ : (Fin n → ZMod D) → ℂ} (hΨ : ∃ v, Ψ v ≠ 0) :
    ∃ v, offState θ Ψ v ≠ 0 := by
  obtain ⟨v, hv⟩ := hΨ
  exact ⟨v, mul_ne_zero (fun h => by simpa [h] using norm_offPhase (D := D) θ v) hv⟩

/-- An integer frequency is a register character: `e^{2πi⟨r, x̃⟩/D} = χ(x·(r mod D))`. -/
theorem offPhase_int (r : Fin n → ℤ) (x : Fin n → ZMod D) :
    offPhase (fun i => (r i : ℝ)) x = ZMod.stdAddChar (dotZ x (modVec r)) := by
  have hx : dotZ x (modVec (D := D) r) = ((∑ i, (x i).valMinAbs * r i : ℤ) : ZMod D) := by
    rw [dotZ]; push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rfl
  rw [hx, ZMod.stdAddChar_coe, offPhase]
  congr 1
  push_cast
  rw [mul_div_assoc]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem offPhase_add (θ θ' : Fin n → ℝ) (x : Fin n → ZMod D) :
    offPhase (θ + θ') x = offPhase θ x * offPhase θ' x := by
  rw [offPhase, offPhase, offPhase, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast; ring

/-- **Integer part of an off-grid frequency = exact register shift:**
`dftN(e^{2πi⟨r+δ, x̃⟩/D}Ψ)(u) = dftN(e^{2πi⟨δ, x̃⟩/D}Ψ)(u − r mod D)`. -/
theorem dftN_offState_shift (r : Fin n → ℤ) (δ : Fin n → ℝ) (Ψ : (Fin n → ZMod D) → ℂ)
    (u : Fin n → ZMod D) :
    dftN (offState ((fun i => (r i : ℝ)) + δ) Ψ) u = dftN (offState δ Ψ) (u - modVec r) := by
  rw [dftN_eq_dot, dftN_eq_dot]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [offState, offState, offPhase_add, offPhase_int]
  rw [show -(dotZ x (u - modVec r)) = -(dotZ x u) + dotZ x (modVec (D := D) r) by
    simp only [dotZ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring]
  rw [AddChar.map_add_eq_mul]
  ring

theorem measPn_offState_shift (r : Fin n → ℤ) (δ : Fin n → ℝ) (Ψ : (Fin n → ZMod D) → ℂ)
    (u : Fin n → ZMod D) :
    measPn (offState ((fun i => (r i : ℝ)) + δ) Ψ) u = measPn (offState δ Ψ) (u - modVec r) := by
  rw [measPn, measPn, dftN_offState_shift]
  congr 1
  simp only [dftN_offState_shift]
  exact SubEnum.sum_shift (fun u => ‖dftN (offState δ Ψ) u‖ ^ 2) _

/-- TV is invariant under a common register shift. -/
theorem tvDist_shift (p q : (Fin n → ZMod D) → ℝ) (c : Fin n → ZMod D) :
    tvDist (fun u => p (u - c)) (fun u => q (u - c)) = tvDist p q := by
  unfold tvDist
  congr 1
  exact SubEnum.sum_shift (fun u => |p u - q u|) c

/-! ## The grid-mismatch bound -/

theorem sum_valMinAbs_le_tsum {f : ℤ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hs : Summable f) :
    ∑ r : ZMod D, f r.valMinAbs ≤ ∑' k, f k := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := fun r : ZMod D => r.valMinAbs) (f := f)
    (fun a _ b _ h => ZMod.valMinAbs_inj.mp h)]
  exact hs.sum_le_tsum _ (fun k _ => hf0 k)

/-- 1-D second-moment pointwise bound: `x²·ρ_t(x)² ≤ t²/(πe)·ρ_t(x)` (from `y e^{−y} ≤ 1/e`). -/
theorem moment_pt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    x ^ 2 * gaussianWeight t x ^ 2 ≤ t ^ 2 / (π * Real.exp 1) * gaussianWeight t x := by
  set y := π * x ^ 2 / t ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hg : gaussianWeight t x = Real.exp (-y) := by
    unfold gaussianWeight; congr 1; rw [hy]; ring
  have hx2 : x ^ 2 = t ^ 2 / π * y := by rw [hy]; field_simp
  have hye : y * Real.exp (-y) ≤ Real.exp (-1) := by
    have h1 := Real.add_one_le_exp (y - 1)
    have h2 : Real.exp (y - 1) * Real.exp (-y) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    calc y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-1) := h2
  have hc : t ^ 2 / (π * Real.exp 1) = t ^ 2 / π * Real.exp (-1) := by
    rw [Real.exp_neg]; field_simp
  rw [hg, hx2, hc]
  have hA : 0 ≤ t ^ 2 / π * Real.exp (-y) := by positivity
  have := mul_le_mul_of_nonneg_left hye hA
  calc t ^ 2 / π * y * Real.exp (-y) ^ 2 = t ^ 2 / π * Real.exp (-y) * (y * Real.exp (-y)) := by
        ring
    _ ≤ t ^ 2 / π * Real.exp (-y) * Real.exp (-1) := this
    _ = t ^ 2 / π * Real.exp (-1) * Real.exp (-y) := by ring

theorem sum_prod_fin (f : Fin n → ZMod D → ℝ) :
    ∑ x : Fin n → ZMod D, ∏ i, f i (x i) = ∏ i, ∑ r, f i r := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem norm_psiTrunc_sq (t : ℝ) (x : Fin n → ZMod D) :
    ‖psiTrunc t x‖ ^ 2 = ∏ i, gaussianWeight t ((x i).valMinAbs : ℝ) ^ 2 := by
  rw [psiTrunc_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]

/-- **Per-coordinate second moment of the truncated Gaussian:**
`∑ₓ x̃ᵢ²·|Ψ_trunc(x)|² ≤ (t²·ρ_t(ℤ)/(πe))·∑ₓ |Ψ_trunc(x)|²`. -/
theorem second_moment_le {t : ℝ} (ht : 0 < t) (i : Fin n) :
    ∑ x : Fin n → ZMod D, ((x i).valMinAbs : ℝ) ^ 2 * ‖psiTrunc t x‖ ^ 2 ≤
      (t ^ 2 * (∑' k : ℤ, gaussianWeight t (k : ℝ)) / (π * Real.exp 1)) *
        ∑ x : Fin n → ZMod D, ‖psiTrunc t x‖ ^ 2 := by
  classical
  set g : ZMod D → ℝ := fun r => gaussianWeight t (r.valMinAbs : ℝ) ^ 2 with hg
  set S := ∑' k : ℤ, gaussianWeight t (k : ℝ) with hS
  set C := t ^ 2 * S / (π * Real.exp 1) with hC
  set F : Fin n → ZMod D → ℝ := fun k r => (if k = i then (r.valMinAbs : ℝ) ^ 2 else 1) * g r
    with hF
  have hB1 : 1 ≤ ∑ r, g r := by
    have h0 : g 0 = 1 := by simp [hg, ZMod.valMinAbs_zero, gaussianWeight]
    rw [← h0]
    exact Finset.single_le_sum (f := g) (fun r _ => by simp only [hg]; positivity)
      (Finset.mem_univ (0 : ZMod D))
  have hA : ∑ r, (r.valMinAbs : ℝ) ^ 2 * g r ≤ C * ∑ r, g r := by
    have h1 : ∑ r, (r.valMinAbs : ℝ) ^ 2 * g r ≤
        ∑ r : ZMod D, t ^ 2 / (π * Real.exp 1) * gaussianWeight t (r.valMinAbs : ℝ) :=
      Finset.sum_le_sum (fun r _ => moment_pt ht _)
    have h2 : ∑ r : ZMod D, gaussianWeight t (r.valMinAbs : ℝ) ≤ S :=
      sum_valMinAbs_le_tsum (f := fun k : ℤ => gaussianWeight t (k : ℝ))
        (fun k => (gaussianWeight_pos _ _).le) (summable_gauss_int ht)
    have hS0 : 0 ≤ S := tsum_nonneg (fun k => (gaussianWeight_pos _ _).le)
    rw [← Finset.mul_sum] at h1
    have hk : 0 ≤ t ^ 2 / (π * Real.exp 1) := by positivity
    calc ∑ r, (r.valMinAbs : ℝ) ^ 2 * g r ≤ t ^ 2 / (π * Real.exp 1) * S :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hk)
      _ = C * 1 := by rw [hC]; ring
      _ ≤ C * ∑ r, g r := mul_le_mul_of_nonneg_left hB1 (by positivity)
  have hlhs : ∑ x : Fin n → ZMod D, ((x i).valMinAbs : ℝ) ^ 2 * ‖psiTrunc t x‖ ^ 2 =
      ∏ k, ∑ r, F k r := by
    rw [← sum_prod_fin]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [norm_psiTrunc_sq]
    simp only [hF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
      hg]
  have hrhs : ∑ x : Fin n → ZMod D, ‖psiTrunc t x‖ ^ 2 = ∏ _k : Fin n, ∑ r, g r := by
    rw [← sum_prod_fin]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [norm_psiTrunc_sq]
  rw [hlhs, hrhs]
  calc ∏ k, ∑ r, F k r ≤ ∏ k : Fin n, ((if k = i then C else 1) * ∑ r, g r) := by
        refine Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg (fun r _ => ?_)) (fun k _ => ?_)
        · simp only [hF]; split_ifs <;> positivity
        · simp only [hF]
          split_ifs
          · exact hA
          · simp
    _ = C * ∏ _k : Fin n, ∑ r, g r := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp

/-- **Superseded by `mismatchQFT'` (`MismatchTight.lean`, `O(√n·t/D)`); kept for the original
`regev_qft_recover_margin`.** **The explicit grid-mismatch term**
`mismatchQFT n D t = 2·√(π n² t² ρ_t(ℤ)/(e D²)) = 2·(n t/D)·√(π ρ_t(ℤ)/e)`. -/
noncomputable def mismatchQFT (n D : ℕ) (t : ℝ) : ℝ :=
  2 * √(π * (n : ℝ) ^ 2 * t ^ 2 * (∑' k : ℤ, gaussianWeight t (k : ℝ)) / (Real.exp 1 * D ^ 2))

theorem mismatchQFT_nonneg (n D : ℕ) (t : ℝ) : 0 ≤ mismatchQFT n D t := by
  unfold mismatchQFT; positivity

/-- Pointwise phase bound: `|e^{2πi⟨δ,x̃⟩/D} − 1|² ≤ (π² n/D²)·‖x̃‖²` for `|δᵢ| ≤ 1/2`. -/
theorem norm_offPhase_sub_one_sq (δ : Fin n → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2)
    (x : Fin n → ZMod D) :
    ‖offPhase δ x - 1‖ ^ 2 ≤ π ^ 2 * n / D ^ 2 * ∑ i, ((x i).valMinAbs : ℝ) ^ 2 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  set θ : ℝ := 2 * π * ((∑ i, δ i * ((x i).valMinAbs : ℝ)) / D) with hθ
  have he : offPhase δ x = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [offPhase, hθ]; congr 1; push_cast; ring
  have h1 : ‖offPhase δ x - 1‖ ≤ |θ| := by
    rw [he]; exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs θ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ δ (fun i => ((x i).valMinAbs : ℝ))
  have hδ2 : ∑ i, δ i ^ 2 ≤ n / 4 := by
    calc ∑ i, δ i ^ 2 ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum (fun i _ => by
          have := hδ i
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2)
      _ = n / 4 := by simp; ring
  have hX : 0 ≤ ∑ i, ((x i).valMinAbs : ℝ) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc ‖offPhase δ x - 1‖ ^ 2 ≤ |θ| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (2 * π / D) ^ 2 * (∑ i, δ i * ((x i).valMinAbs : ℝ)) ^ 2 := by
        rw [sq_abs, hθ]; field_simp
    _ ≤ (2 * π / D) ^ 2 * ((n / 4) * ∑ i, ((x i).valMinAbs : ℝ) ^ 2) := by
        gcongr
        exact hcs.trans (mul_le_mul_of_nonneg_right hδ2 hX)
    _ = π ^ 2 * n / D ^ 2 * ∑ i, ((x i).valMinAbs : ℝ) ^ 2 := by field_simp; ring

/-- **Grid-mismatch TV bound, uniform over `δ ∈ [−1/2, 1/2]ⁿ`:**
`TV(measPn(e^{2πi⟨δ,x̃⟩/D}·Ψ_trunc), measPn Ψ_trunc) ≤ mismatchQFT n D t`. -/
theorem tvDist_offState_le {t : ℝ} (ht : 0 < t) (δ : Fin n → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2) :
    tvDist (measPn (offState δ (psiTrunc t : (Fin n → ZMod D) → ℂ)))
      (measPn (psiTrunc t : (Fin n → ZMod D) → ℂ)) ≤ mismatchQFT n D t := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  set ψ : (Fin n → ZMod D) → ℂ := psiTrunc t with hψ
  set S := ∑' k : ℤ, gaussianWeight t (k : ℝ) with hS
  set Kc : ℝ := π * (n : ℝ) ^ 2 * t ^ 2 * S / (Real.exp 1 * D ^ 2) with hKc
  have hS0 : 0 ≤ S := tsum_nonneg (fun k => (gaussianWeight_pos _ _).le)
  have hpt : ∀ x, ‖(offState δ ψ - ψ) x‖ ^ 2 ≤
      π ^ 2 * n / D ^ 2 * ((∑ i, ((x i).valMinAbs : ℝ) ^ 2) * ‖ψ x‖ ^ 2) := by
    intro x
    rw [Pi.sub_apply, offState, show offPhase δ x * ψ x - ψ x = (offPhase δ x - 1) * ψ x by ring,
      norm_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_offPhase_sub_one_sq δ hδ x) (sq_nonneg _)
  have hsum : ∑ x, ‖(offState δ ψ - ψ) x‖ ^ 2 ≤ Kc * ∑ x, ‖ψ x‖ ^ 2 := by
    calc ∑ x, ‖(offState δ ψ - ψ) x‖ ^ 2
        ≤ ∑ x, π ^ 2 * n / D ^ 2 * ((∑ i, ((x i).valMinAbs : ℝ) ^ 2) * ‖ψ x‖ ^ 2) :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = π ^ 2 * n / D ^ 2 * ∑ i, ∑ x : Fin n → ZMod D,
            ((x i).valMinAbs : ℝ) ^ 2 * ‖ψ x‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul]
      _ ≤ π ^ 2 * n / D ^ 2 * ∑ _i : Fin n,
            (t ^ 2 * S / (π * Real.exp 1)) * ∑ x : Fin n → ZMod D, ‖ψ x‖ ^ 2 := by
          gcongr with i
          exact second_moment_le ht i
      _ = Kc * ∑ x, ‖ψ x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKc]
          field_simp
  have hl2pos : 0 < l2 ψ := l2_pos_of_ne ψ (psiTrunc_ne t)
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hratio : l2 (offState δ ψ - ψ) ≤ √Kc * l2 ψ := by
    rw [l2, l2, ← Real.sqrt_mul hKc0]
    exact Real.sqrt_le_sqrt hsum
  refine (tvDist_measPn_le _ _ (offState_ne δ (psiTrunc_ne t)) (psiTrunc_ne t)).trans ?_
  rw [mismatchQFT, ← hS, ← hKc, mul_div_assoc]
  gcongr
  rw [div_le_iff₀ hl2pos]
  exact hratio

/-- **Off-grid cross-term + truncation bound, uniform in `δ ∈ [−1/2,1/2]ⁿ`:**
`TV(measPn(e^{2πi⟨δ,x̃⟩/D}Ψ_trunc), pRef t) ≤ deltaQFT n D t + mismatchQFT n D t`. -/
theorem tvDist_offState_ref {t : ℝ} (ht : 0 < t) (δ : Fin n → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2) :
    tvDist (measPn (offState δ (psiTrunc t : (Fin n → ZMod D) → ℂ))) (pRef t) ≤
      deltaQFT n D t + mismatchQFT n D t := by
  have h1 := tvDist_offState_le (D := D) ht δ hδ
  have h2 := tvDist_qft_ref (n := n) (D := D) ht
  have h3 := tvDist_triangle (measPn (offState δ (psiTrunc t : (Fin n → ZMod D) → ℂ)))
    (measPn (psiTrunc t : (Fin n → ZMod D) → ℂ)) (pRef t)
  linarith

end QWEEG
