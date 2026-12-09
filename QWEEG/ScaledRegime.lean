module

public import QWEEG.GeometricReduction

/-!
# The rescaled regime: `hpar` proved for any solver factor `γ`

With `n = m+2`, `y = n+K`, a scale `M_s ≥ 1` with `γλ ≤ δ₀·M_s`:
* `σ = 4√y` (unchanged, `σC`), `t = tS = 16·M_s·√(nK) + 8√y`,
  `D = DS = 2^(3⌈log₂ y⌉ + 2⌈log₂ M_s⌉ + 14)` (`DS_ge : 16384·y³·M_s² ≤ D`),
  `ρ = rhoS = √n·(1/(√2 t) + 1/(2D))`, `T = TS = 1/(ρ√K)`.
* `gridEpsS_le : gridEps ≤ 1/1250`, `K_mul_deltaMarginS_le : K·deltaMargin' ≤ 1/25`
  (truncation re-checked for the new `t`, `D`; uniform in `M_s`).
* `hpar_scaled : γ·μ·(1/T + ρ) = √2·γλ·ρ(√K+1) ≤ δ₀/2 < δ₀`.
* `regev_qft_recover_scaled(_union)`, `geomOracleS`, `regev_qft_recover_geom_scaled(_union)`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real QFT

/-! ## Parameters, scaled by `M_s ≥ γλ/δ₀` -/

/-- `t = 16·M_s·√(nK) + 8√y` (`n = m+2`, `y = n+K`). -/
noncomputable def tS (m K Ms : ℕ) : ℝ :=
  16 * Ms * √(((m + 2 : ℕ) : ℝ) * K) + 8 * √(yC m K : ℝ)
/-- `log₂ D = 3⌈log₂ y⌉ + 2⌈log₂ M_s⌉ + 14`. -/
def kS (m K Ms : ℕ) : ℕ := 3 * Nat.clog 2 (yC m K) + 2 * Nat.clog 2 Ms + 14
/-- `D = 2^kS`. -/
def DS (m K Ms : ℕ) : ℕ := 2 ^ kS m K Ms

instance DS.neZero (m K Ms : ℕ) : NeZero (DS m K Ms) := ⟨pow_ne_zero _ two_ne_zero⟩

section facts

variable (m K Ms : ℕ)

theorem tS_pos : 0 < tS m K Ms := by
  have hy := yC_ge m K
  have : 0 < √(yC m K : ℝ) := Real.sqrt_pos.mpr (by linarith)
  unfold tS; positivity

theorem tS_ge_sqrt : 8 * √(yC m K : ℝ) ≤ tS m K Ms := by
  unfold tS; have : 0 ≤ 16 * (Ms : ℝ) * √(((m + 2 : ℕ) : ℝ) * K) := by positivity
  linarith

theorem tS_ge_main : 16 * (Ms : ℝ) * √(((m + 2 : ℕ) : ℝ) * K) ≤ tS m K Ms := by
  unfold tS; have : 0 ≤ 8 * √(yC m K : ℝ) := by positivity
  linarith

variable {m K Ms}

theorem sqrt_nK_le_y : √(((m + 2 : ℕ) : ℝ) * K) ≤ (yC m K : ℝ) := by
  have hn := n_le_yC m K
  have hK := K_le_yC m K
  have hy := yC_ge m K
  rw [Real.sqrt_le_left (by linarith)]
  have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem tS_le (hMs : 1 ≤ Ms) : tS m K Ms ≤ 24 * ((yC m K : ℝ) * Ms) := by
  have hy := yC_ge m K
  have hM : (1 : ℝ) ≤ Ms := by exact_mod_cast hMs
  have h1 := sqrt_nK_le_y (m := m) (K := K)
  have h2 : √(yC m K : ℝ) ≤ (yC m K : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  unfold tS
  nlinarith

theorem tS_sq_ge (hK : 1 ≤ K) (hMs : 1 ≤ Ms) :
    128 * ((yC m K : ℝ) * Ms) ≤ tS m K Ms ^ 2 := by
  have hy := yC_ge m K
  have hM : (1 : ℝ) ≤ Ms := by exact_mod_cast hMs
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hyv : (yC m K : ℝ) = ((m + 2 : ℕ) : ℝ) + K := by unfold yC; push_cast; ring
  have hmain := tS_ge_main m K Ms
  have h0 : 0 ≤ 16 * (Ms : ℝ) * √(((m + 2 : ℕ) : ℝ) * K) := by positivity
  have hsq : (16 * (Ms : ℝ) * √(((m + 2 : ℕ) : ℝ) * K)) ^ 2 =
      256 * (Ms : ℝ) ^ 2 * (((m + 2 : ℕ) : ℝ) * K) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h2 : (16 * (Ms : ℝ) * √(((m + 2 : ℕ) : ℝ) * K)) ^ 2 ≤ tS m K Ms ^ 2 := by gcongr
  have h3 : (yC m K : ℝ) ≤ 2 * (((m + 2 : ℕ) : ℝ) * K) := by rw [hyv]; nlinarith
  have h4 : (Ms : ℝ) ≤ (Ms : ℝ) ^ 2 := by nlinarith
  have h5 : (yC m K : ℝ) * Ms ≤ 2 * (((m + 2 : ℕ) : ℝ) * K) * (Ms : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ 2 * (((m + 2 : ℕ) : ℝ) * K) := by positivity
    nlinarith
  nlinarith

theorem DS_ge : 16384 * (yC m K : ℝ) ^ 3 * (Ms : ℝ) ^ 2 ≤ (DS m K Ms : ℝ) := by
  have hy := Nat.le_pow_clog one_lt_two (yC m K)
  have hm := Nat.le_pow_clog one_lt_two Ms
  have hy' : (yC m K : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (yC m K) := by exact_mod_cast hy
  have hm' : (Ms : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 Ms := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ yC m K := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ Ms := Nat.cast_nonneg _
  have : (DS m K Ms : ℝ) = 16384 * ((2 : ℝ) ^ Nat.clog 2 (yC m K)) ^ 3 *
      ((2 : ℝ) ^ Nat.clog 2 Ms) ^ 2 := by
    unfold DS kS; push_cast; ring
  rw [this]; gcongr

theorem tS_le_DS (hMs : 1 ≤ Ms) : tS m K Ms ≤ (DS m K Ms : ℝ) := by
  have hy := yC_ge m K
  have hM : (1 : ℝ) ≤ Ms := by exact_mod_cast hMs
  have h1 := tS_le (m := m) (K := K) hMs
  have h2 := DS_ge (m := m) (K := K) (Ms := Ms)
  have : 24 * ((yC m K : ℝ) * Ms) ≤ 16384 * (yC m K : ℝ) ^ 3 * (Ms : ℝ) ^ 2 := by
    have hy2 : (1 : ℝ) ≤ (yC m K : ℝ) ^ 2 := by nlinarith
    have : (yC m K : ℝ) ≤ (yC m K : ℝ) ^ 3 := by
      have : (yC m K : ℝ) ^ 3 = (yC m K : ℝ) * (yC m K : ℝ) ^ 2 := by ring
      rw [this]; nlinarith
    have : (Ms : ℝ) ≤ (Ms : ℝ) ^ 2 := by nlinarith
    have : (0 : ℝ) ≤ (yC m K : ℝ) ^ 3 := by positivity
    nlinarith
  linarith

theorem exp_tS (hK : 1 ≤ K) (hMs : 1 ≤ Ms) :
    Real.exp (-π * tS m K Ms ^ 2 / 4) ≤ Real.exp (-(96 * ((yC m K : ℝ) * Ms))) := by
  have h := tS_sq_ge (m := m) hK hMs
  rw [Real.exp_le_exp]
  have hpi := Real.pi_gt_three
  have hu : 0 ≤ (yC m K : ℝ) * Ms := by positivity
  nlinarith

theorem exp_DS (hMs : 1 ≤ Ms) (c : ℝ) (hc : c = 2 ∨ c = 4) :
    Real.exp (-π * (DS m K Ms : ℝ) ^ 2 / (c * tS m K Ms ^ 2)) ≤
      Real.exp (-(10000 * ((yC m K : ℝ) * Ms))) := by
  have hy := yC_ge m K
  have hM : (1 : ℝ) ≤ Ms := by exact_mod_cast hMs
  have htp := tS_pos m K Ms
  have htle := tS_le (m := m) (K := K) hMs
  have hD := DS_ge (m := m) (K := K) (Ms := Ms)
  have hc0 : 0 < c := by rcases hc with rfl | rfl <;> norm_num
  have hc4 : c ≤ 4 := by rcases hc with rfl | rfl <;> norm_num
  set u := (yC m K : ℝ) * Ms with hu
  have hu1 : 2 ≤ u := by rw [hu]; nlinarith
  rw [Real.exp_le_exp, neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  have ht2 : tS m K Ms ^ 2 ≤ 576 * u ^ 2 := by
    have := pow_le_pow_left₀ htp.le htle 2; nlinarith
  have hD2 : (16384 * (yC m K : ℝ) ^ 3 * (Ms : ℝ) ^ 2) ^ 2 ≤ (DS m K Ms : ℝ) ^ 2 := by
    have : 0 ≤ 16384 * (yC m K : ℝ) ^ 3 * (Ms : ℝ) ^ 2 := by positivity
    gcongr
  have hpi := Real.pi_gt_three
  -- `(16384 y³ M²)² = 16384²·y⁶M⁴ ≥ 16384²·u³` since `y³M ≥ 1`
  have hy3 : u ^ 3 ≤ (yC m K : ℝ) ^ 6 * (Ms : ℝ) ^ 4 := by
    rw [hu]
    have : (1 : ℝ) ≤ (yC m K : ℝ) ^ 3 * Ms := by
      have : (1 : ℝ) ≤ (yC m K : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have : (0 : ℝ) ≤ (yC m K : ℝ) ^ 3 * (Ms : ℝ) ^ 3 := by positivity
    nlinarith
  have hE : (16384 * (yC m K : ℝ) ^ 3 * (Ms : ℝ) ^ 2) ^ 2 =
      16384 ^ 2 * ((yC m K : ℝ) ^ 6 * (Ms : ℝ) ^ 4) := by ring
  have hL : 10000 * u * (c * tS m K Ms ^ 2) ≤ 10000 * u * (4 * (576 * u ^ 2)) := by
    have : c * tS m K Ms ^ 2 ≤ 4 * (576 * u ^ 2) := by
      have := sq_nonneg (tS m K Ms); nlinarith
    have : 0 ≤ 10000 * u := by linarith
    nlinarith
  have hR : 10000 * u * (4 * (576 * u ^ 2)) ≤ π * (DS m K Ms : ℝ) ^ 2 := by
    have : 10000 * u * (4 * (576 * u ^ 2)) = 23040000 * u ^ 3 := by ring
    rw [this]
    have : 23040000 * u ^ 3 ≤ 3 * (16384 ^ 2 * ((yC m K : ℝ) ^ 6 * (Ms : ℝ) ^ 4)) := by
      nlinarith
    have : 3 * (16384 ^ 2 * ((yC m K : ℝ) ^ 6 * (Ms : ℝ) ^ 4)) ≤ π * (DS m K Ms : ℝ) ^ 2 := by
      rw [← hE]; have := sq_nonneg (16384 * (yC m K : ℝ) ^ 3 * (Ms : ℝ) ^ 2); nlinarith
    linarith
  linarith

/-- `gridEps ≤ 8n·e^{−10000·yM_s} ≤ 1/1250`. -/
theorem gridEpsS_le (hMs : 1 ≤ Ms) : gridEps (m + 2) (DS m K Ms) (tS m K Ms) ≤ 1 / 1250 := by
  have hy2 := yC_ge m K
  have hM : (1 : ℝ) ≤ Ms := by exact_mod_cast hMs
  have hn := n_le_yC m K
  set u := (yC m K : ℝ) * Ms with hu
  have hyu : (yC m K : ℝ) ≤ u := by rw [hu]; nlinarith
  have hE := exp_DS (m := m) (K := K) hMs 2 (Or.inl rfl)
  rw [← hu] at hE
  have h1 := pow_mul_exp_neg_le (c := 10000) (y := u) (by norm_num) (by linarith) 1
  have hp := Real.exp_pos (-(10000 * u))
  have hp' := Real.exp_pos (-π * (DS m K Ms : ℝ) ^ 2 / (2 * tS m K Ms ^ 2))
  have hn0 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  have hg := gridEps_le (n := m + 2) (D := DS m K Ms) (tS_pos m K Ms) (by nlinarith)
  nlinarith

theorem mismatch_budget {n y K Ms t D u : ℝ} (hn : n ≤ y) (hKy : K ≤ y) (hK0 : 0 ≤ K)
    (hy2 : 2 ≤ y) (hM : 1 ≤ Ms) (htle : t ≤ 24 * u) (hu : u = y * Ms)
    (hD : 16384 * y ^ 3 * Ms ^ 2 ≤ D) : K * (5 * (√n * t / D)) ≤ 1 / 100 := by
  have hy0 : 0 ≤ y := by linarith
  have hsy : √y ≤ y := by rw [Real.sqrt_le_left hy0]; nlinarith
  have hsn : √n ≤ y := (Real.sqrt_le_sqrt hn).trans hsy
  have hy3 : 0 < y ^ 3 * Ms ^ 2 := by positivity
  have hDp : 0 < D := by linarith
  have hsn0 : 0 ≤ √n := Real.sqrt_nonneg _
  have ht : t ≤ 24 * (y * Ms) := hu ▸ htle
  have hmain : K * (√n * t) ≤ 24 * (y ^ 3 * Ms) := by
    by_cases ht0 : t ≤ 0
    · have : K * (√n * t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK0 (mul_nonpos_of_nonneg_of_nonpos hsn0 ht0)
      have : 0 ≤ y ^ 3 * Ms := by positivity
      linarith
    · push Not at ht0
      calc K * (√n * t) ≤ y * (y * (24 * (y * Ms))) := by gcongr
        _ = 24 * (y ^ 3 * Ms) := by ring
  rw [show K * (5 * (√n * t / D)) = 5 * (K * (√n * t)) / D by ring, div_le_iff₀ hDp]
  have h1 : y ^ 3 * Ms ≤ y ^ 3 * Ms ^ 2 := by
    have : (0 : ℝ) ≤ y ^ 3 := by positivity
    have : Ms ≤ Ms ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  nlinarith

/-- **`K·deltaMargin' ≤ 1/25`** in the rescaled regime (any `M_s ≥ 1`, `K ≥ 1`). -/
theorem K_mul_deltaMarginS_le (hK : 1 ≤ K) (hMs : 1 ≤ Ms) :
    (K : ℝ) * deltaMargin' (m + 2) (DS m K Ms) (tS m K Ms) (epsC m K) ≤ 1 / 25 := by
  have hy2 := yC_ge m K
  have hM : (1 : ℝ) ≤ Ms := by exact_mod_cast hMs
  have hn := n_le_yC m K
  have hKy := K_le_yC m K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD := DS_ge (m := m) (K := K) (Ms := Ms)
  set y : ℝ := ((yC m K : ℕ) : ℝ) with hy
  set u := y * Ms with hu
  have hyu : y ≤ u := by rw [hu]; nlinarith
  have hu0 : 0 ≤ u := by linarith
  have htp := tS_pos m K Ms
  have htle : tS m K Ms ≤ 24 * u := tS_le hMs
  have ht1 : 1 ≤ tS m K Ms := by
    have h8 := tS_ge_sqrt m K Ms
    have : 1 ≤ √y := by rw [Real.one_le_sqrt]; linarith
    linarith
  have htD := tS_le_DS (m := m) (K := K) hMs
  have hE1 := exp_DS (m := m) (K := K) hMs 4 (Or.inr rfl)
  have hE2 := exp_tS (m := m) hK hMs
  rw [← hy, ← hu] at hE1 hE2
  have f1 := pow_mul_exp_neg_le (c := 10000) (y := u) (by norm_num) hu0 1
  have f4 := pow_mul_exp_neg_le (c := 10000) (y := u) (by norm_num) hu0 4
  have g1 := pow_mul_exp_neg_le (c := 96) (y := u) (by norm_num) hu0 1
  have g3 := pow_mul_exp_neg_le (c := 96) (y := u) (by norm_num) hu0 3
  norm_num at f1 f4 g1 g3
  have pe1 := Real.exp_pos (-(10000 * u))
  have pe2 := Real.exp_pos (-(96 * u))
  have q1 := Real.exp_pos (-π * (DS m K Ms : ℝ) ^ 2 / (4 * tS m K Ms ^ 2))
  have q2 := Real.exp_pos (-π * tS m K Ms ^ 2 / 4)
  have h1 : Real.exp (-π * (DS m K Ms : ℝ) ^ 2 / (4 * tS m K Ms ^ 2)) ≤ 1 / 2 := by nlinarith
  have h2 : Real.exp (-π * tS m K Ms ^ 2 / 4) ≤ 1 / 4 := by nlinarith
  have hb := deltaMargin'_le (n := m + 2) ht1 htD h1 h2 (epsC_nonneg m K)
    (by linarith [epsC_le_sixth m K])
  have hKe := K_mul_epsC_le m K
  set e1 := Real.exp (-π * (DS m K Ms : ℝ) ^ 2 / (4 * tS m K Ms ^ 2))
  set e2 := Real.exp (-π * tS m K Ms ^ 2 / 4)
  set n : ℝ := ((m + 2 : ℕ) : ℝ)
  set t := tS m K Ms with htdef
  have T1 : (K : ℝ) * (2 * √(16 * n * t * e1)) ≤ 1 / 1000 := by
    set s := √(16 * n * t * e1)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 16 * n * t * e1 := Real.sq_sqrt (by positivity)
    have hX : (K : ℝ) ^ 2 * (16 * n * t * e1) ≤ 384 * (u ^ 4 * Real.exp (-(10000 * u))) := by
      calc (K : ℝ) ^ 2 * (16 * n * t * e1)
          ≤ u ^ 2 * (16 * u * (24 * u) * Real.exp (-(10000 * u))) := by
            have : (K : ℝ) ^ 2 ≤ u ^ 2 := by
              have := hKy.trans hyu; gcongr
            gcongr; linarith
        _ = 384 * (u ^ 4 * Real.exp (-(10000 * u))) := by ring
    have : ((K : ℝ) * s) ^ 2 ≤ (1 / 2000) ^ 2 := by
      rw [mul_pow, hs2]; nlinarith
    have hKs : 0 ≤ (K : ℝ) * s := mul_nonneg hK0 hs0
    nlinarith
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have T2 : (K : ℝ) * (12 * √2 * n * t * e2) ≤ 1 / 100 := by
    have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
    calc (K : ℝ) * (12 * √2 * n * t * e2)
        ≤ u * (12 * (3 / 2) * u * (24 * u) * Real.exp (-(96 * u))) := by
          gcongr
          · linarith
          · linarith
      _ = 432 * (u ^ 3 * Real.exp (-(96 * u))) := by ring
      _ ≤ 432 * (1 / 147456) := by gcongr
      _ ≤ 1 / 100 := by norm_num
  have T3 : (K : ℝ) * (5 * (√n * t / DS m K Ms)) ≤ 1 / 100 :=
    mismatch_budget hn hKy hK0 hy2 hM htle (by rw [hu]) hD
  have hexp : (K : ℝ) * deltaMargin' (m + 2) (DS m K Ms) t (epsC m K) ≤
      (K : ℝ) * (2 * √(16 * n * t * e1) + 12 * √2 * n * t * e2 + 5 * (√n * t / DS m K Ms) +
        2 * epsC m K) := mul_le_mul_of_nonneg_left hb hK0
  have hsplit : (K : ℝ) * (2 * √(16 * n * t * e1) + 12 * √2 * n * t * e2 +
      5 * (√n * t / DS m K Ms) + 2 * epsC m K) = (K : ℝ) * (2 * √(16 * n * t * e1)) +
      (K : ℝ) * (12 * √2 * n * t * e2) + (K : ℝ) * (5 * (√n * t / DS m K Ms)) +
      2 * ((K : ℝ) * epsC m K) := by ring
  linarith

theorem cosetS_le (hMs : 1 ≤ Ms) : (1 / 2 : ℝ) ^ (m + 2) *
    ((1 + gridEps (m + 2) (DS m K Ms) (tS m K Ms)) /
    (1 - gridEps (m + 2) (DS m K Ms) (tS m K Ms))) ≤ 101 / 100 * (1 / 2) ^ (m + 2) := by
  have h := ratio_le_of_small (le_trans (gridEpsS_le (m := m) (K := K) hMs) (by norm_num))
  rw [mul_comm (101 / 100 : ℝ)]
  gcongr

end facts

/-! ## The margin radius, `T = 1/(ρ√K)` and `hpar` -/

/-- `ρ = √n·(1/(√2·t) + 1/(2D))`, the margin radius of the rescaled model. -/
noncomputable def rhoS (m K Ms : ℕ) : ℝ :=
  √(((m + 2 : ℕ) : ℝ)) * (dualWidthRho (tS m K Ms) + 1 / (2 * (DS m K Ms : ℝ)))

/-- `T = 1/(ρ√K)`. -/
noncomputable def TS (m K Ms : ℕ) : ℝ := 1 / (rhoS m K Ms * √(K : ℝ))

theorem rhoS_pos (m K Ms : ℕ) : 0 < rhoS m K Ms := by
  have := dualWidthRho_pos (tS_pos m K Ms)
  have : (0 : ℝ) < DS m K Ms := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (DS m K Ms))
  unfold rhoS; positivity

theorem TS_pos {m K : ℕ} (Ms : ℕ) (hK : 1 ≤ K) : 0 < TS m K Ms := by
  have := rhoS_pos m K Ms
  have : 0 < √(K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  unfold TS; positivity

theorem marginRadius_dlpModelS {G : Type*} [CommGroup G] {m K Ms : ℕ} {a : Fin m → G} {x g : G}
    (R : RelBasis a x g) {σ : ℝ} (hσ : 0 < σ) :
    (dlpModel R (DS m K Ms) hσ (tS_pos m K Ms)).marginRadius (DS m K Ms) = rhoS m K Ms := by
  rw [DualCosetModel.marginRadius_eq]; rfl

/-- **`hpar` holds in the rescaled regime** whenever `γ·λ ≤ δ₀·M_s`: with `T = 1/(ρ√K)` the
left side is `√2·γλ·ρ(√K + 1) ≤ δ₀/2`. -/
theorem hpar_scaled {m K Ms : ℕ} (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ lam δ₀ : ℝ} (hδ0 : 0 < δ₀) (hM : γ * lam ≤ δ₀ * Ms) :
    γ * muE lam (TS m K Ms) K (rhoS m K Ms) * (1 / TS m K Ms + rhoS m K Ms) < δ₀ := by
  set ρ := rhoS m K Ms with hρ
  have hρ0 : 0 < ρ := rhoS_pos m K Ms
  set r := √(K : ℝ) with hr
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; exact hK1
  have hr2 : r ^ 2 = K := Real.sq_sqrt (by linarith)
  have hT : TS m K Ms = 1 / (ρ * r) := rfl
  have hmu : muE lam (TS m K Ms) K ρ = lam * √2 := by
    rw [muE, hT]; congr 2
    field_simp
    rw [hr2]; ring
  have hinv : 1 / TS m K Ms = ρ * r := by rw [hT]; field_simp
  rw [hmu, hinv]
  -- `M_s·√2·ρ·(r+1) ≤ 1/2`
  have hM1 : (1 : ℝ) ≤ Ms := by exact_mod_cast hMs
  set t := tS m K Ms with htd
  have htp : 0 < t := tS_pos m K Ms
  have hDt : t ≤ (DS m K Ms : ℝ) := tS_le_DS hMs
  set nn : ℝ := ((m + 2 : ℕ) : ℝ) with hnn
  have hn0 : 0 ≤ nn := Nat.cast_nonneg _
  set a := (Ms : ℝ) * √(nn * K) with ha
  have hta : 16 * a ≤ t := by rw [ha, ← mul_assoc]; exact tS_ge_main m K Ms
  have hsplit : √(nn * K) = √nn * r := by rw [hr, Real.sqrt_mul hn0]
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2b : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 < √2 := by positivity
  have hDp : 0 < (DS m K Ms : ℝ) := by linarith
  have hkey : (Ms : ℝ) * (√2 * ρ * (r + 1)) ≤ 1 / 2 := by
    have hrr : r + 1 ≤ 2 * r := by linarith
    have hρe : ρ = √nn * (1 / (√2 * t) + 1 / (2 * (DS m K Ms : ℝ))) := by
      rw [hρ, rhoS, dualWidthRho]
    have hA : (Ms : ℝ) * √nn * (r + 1) ≤ 2 * a := by
      rw [ha, hsplit]
      have : 0 ≤ (Ms : ℝ) * √nn := by positivity
      nlinarith
    have hA0 : 0 ≤ (Ms : ℝ) * √nn * (r + 1) := by positivity
    have e1 : (Ms : ℝ) * (√2 * ρ * (r + 1)) =
        (Ms : ℝ) * √nn * (r + 1) / t + √2 * ((Ms : ℝ) * √nn * (r + 1)) / (2 * DS m K Ms) := by
      rw [hρe]; field_simp
    have b1 : (Ms : ℝ) * √nn * (r + 1) / t ≤ 1 / 8 := by
      rw [div_le_iff₀ htp]; linarith
    have b2 : √2 * ((Ms : ℝ) * √nn * (r + 1)) / (2 * DS m K Ms) ≤ 3 / 32 := by
      rw [div_le_iff₀ (by positivity)]
      have : √2 * ((Ms : ℝ) * √nn * (r + 1)) ≤ 3 / 2 * (2 * a) := by
        have := mul_le_mul hs2b hA hA0 (by norm_num); linarith
      nlinarith
    rw [e1]; linarith
  have hq0 : 0 ≤ √2 * ρ * (r + 1) := by positivity
  calc γ * (lam * √2) * (ρ * r + ρ) = (γ * lam) * (√2 * ρ * (r + 1)) := by ring
    _ ≤ (δ₀ * Ms) * (√2 * ρ * (r + 1)) := mul_le_mul_of_nonneg_right hM hq0
    _ = δ₀ * ((Ms : ℝ) * (√2 * ρ * (r + 1))) := by ring
    _ ≤ δ₀ * (1 / 2) := mul_le_mul_of_nonneg_left hkey hδ0.le
    _ < δ₀ := by linarith

/-! ## Recovery in the rescaled regime -/

section recovery

variable {G : Type*} [CommGroup G] {m K Ms : ℕ} {a : Fin m → G} {x g : G}

/-- The rescaled model `dlpModel (relC …) (DS m K Ms)` with `σ = 4√y`, `t = tS`. -/
noncomputable abbrev modelS (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) (K Ms : ℕ) : DualCosetModel (m + 2) :=
  dlpModel (relC ha hsol hg) (DS m K Ms) (σC_pos m K) (tS_pos m K Ms)

attribute [local irreducible] DS kS tS

/-- **Rescaled recovery, union form** (any margin oracle on `modelS`). -/
theorem regev_qft_recover_scaled_union (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms)
    (O : MarginProbReductionOracle (modelS ha hsol hg K Ms) (relC ha hsol hg).isIntegral
      (canonReps (relC ha hsol hg).isIntegral)
      ((modelS ha hsol hg K Ms).canonIsReps (relC ha hsol hg).isIntegral) a x g K (DS m K Ms)) :
    49 / 50 * O.p_red - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM O, ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) := by
  have hε : epsC m K < 1 := by linarith [epsC_le_sixth m K]
  have hg' : gridEps (m + 2) (DS m K Ms) (tS m K Ms) < 1 := by
    linarith [gridEpsS_le (m := m) (K := K) hMs]
  have h := regev_qft_recover_margin_union'_general ha hsol hg (σC_pos m K) (tS_pos m K Ms) O
    (ε := epsC m K) hε (hsmC m K) hg'
  refine le_trans ?_ h
  clear h
  have hF := factorC_ge m K
  have hc := cosetS_le (m := m) (K := K) hMs
  have hd := K_mul_deltaMarginS_le (m := m) hK hMs
  have hp := O.p_red_nonneg
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : 49 / 50 * O.p_red ≤ ((1 - epsC m K) / (1 + epsC m K)) ^ K * O.p_red :=
    mul_le_mul_of_nonneg_right hF hp
  have h2 := mul_le_mul_of_nonneg_left hc hK0
  linarith

/-- **Rescaled recovery, product form.** -/
theorem regev_qft_recover_scaled (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms)
    (O : MarginProbReductionOracle (modelS ha hsol hg K Ms) (relC ha hsol hg).isIntegral
      (canonReps (relC ha hsol hg).isIntegral)
      ((modelS ha hsol hg K Ms).canonIsReps (relC ha hsol hg).isIntegral) a x g K (DS m K Ms)) :
    49 / 50 * O.p_red * (1 - 101 / 100 * (1 / 2) ^ (m + 2)) ^ K - 1 / 25
      ≤ ∑ u ∈ qftEventM O, ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) := by
  have hε : epsC m K < 1 := by linarith [epsC_le_sixth m K]
  have hg' : gridEps (m + 2) (DS m K Ms) (tS m K Ms) < 1 := by
    linarith [gridEpsS_le (m := m) (K := K) hMs]
  have hc := cosetS_le (m := m) (K := K) hMs
  have hq := half_pow_le_quarter m
  have hpp : (1 / 2 : ℝ) ^ (m + 2) * ((1 + gridEps (m + 2) (DS m K Ms) (tS m K Ms)) /
      (1 - gridEps (m + 2) (DS m K Ms) (tS m K Ms))) ≤ 1 := by nlinarith
  have h := regev_qft_recover_margin'_general ha hsol hg (σC_pos m K) (tS_pos m K Ms) O
    (ε := epsC m K) hε (hsmC m K) hg' hpp
  refine le_trans ?_ h
  clear h
  have hF := factorC_ge m K
  have hd := K_mul_deltaMarginS_le (m := m) hK hMs
  have hp := O.p_red_nonneg
  have hb0 : 0 ≤ 1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2) := by nlinarith
  have hX : (1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2)) ^ K ≤
      (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) (DS m K Ms) (tS m K Ms)) /
        (1 - gridEps (m + 2) (DS m K Ms) (tS m K Ms)))) ^ K :=
    pow_le_pow_left₀ hb0 (by linarith) K
  have hX0 : 0 ≤ (1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2)) ^ K := pow_nonneg hb0 K
  have hF0 : (0 : ℝ) ≤ ((1 - epsC m K) / (1 + epsC m K)) ^ K := by linarith
  have h1 : 49 / 50 * O.p_red * (1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2)) ^ K ≤
      ((1 - epsC m K) / (1 + epsC m K)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) (DS m K Ms) (tS m K Ms)) /
          (1 - gridEps (m + 2) (DS m K Ms) (tS m K Ms)))) ^ K := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hF hp) hX hX0 (by positivity)
  linarith

/-- `hpar` for the geometric oracle on `modelS`. -/
theorem hpar_modelS (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ lam δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hM : γ * lam ≤ δ₀ * Ms) :
    γ * muE lam (TS m K Ms) K ((modelS ha hsol hg K Ms).marginRadius (DS m K Ms)) *
      (1 / TS m K Ms + (modelS ha hsol hg K Ms).marginRadius (DS m K Ms)) < δ₀ := by
  rw [marginRadius_dlpModelS]
  exact hpar_scaled hK hMs hδ0 hM

/-- **The geometric oracle in the rescaled regime**: `T = 1/(ρ√K)`, `hpar` proved. -/
noncomputable def geomOracleS (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms) :
    MarginProbReductionOracle (modelS ha hsol hg K Ms) (relC ha hsol hg).isIntegral
      (canonReps (relC ha hsol hg).isIntegral)
      ((modelS ha hsol hg K Ms).canonIsReps (relC ha hsol hg).isIntegral) a x g K (DS m K Ms) :=
  geomOracle (relC ha hsol hg) rfl _ _ _ Sol (DS m K Ms) lam δ₀ (TS_pos Ms hK) hγ hlam hδ hL
    (hpar_modelS ha hsol hg hK hMs hδ0 hM)

/-- **End to end, union form, `hpar` proved.** Remaining hypotheses: `ShortBasisLe`
(`λ_{m+2}(L) ≤ λ`), the solver's `γ`-contract, and `γλ ≤ δ₀·M_s`; the `Sep`/rank condition
enters through `S` (`p_red`). -/
theorem regev_qft_recover_geom_scaled_union (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms) :
    49 / 50 * (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM).p_red
      - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) :=
  regev_qft_recover_scaled_union ha hsol hg hK hMs _

/-- **End to end, product form, `hpar` proved.** -/
theorem regev_qft_recover_geom_scaled (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms) :
    49 / 50 * (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM).p_red
        * (1 - 101 / 100 * (1 / 2) ^ (m + 2)) ^ K - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) :=
  regev_qft_recover_scaled ha hsol hg hK hMs _

end recovery

end QWEEG
