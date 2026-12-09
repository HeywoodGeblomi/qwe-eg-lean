module

public import QWEEG.RelBasisGeneral

/-!
# Numeric discharge of the analytic side conditions

Explicit bounds discharging `hsm`, `hε'`, `hp` and bounding `deltaMargin'`, then a concrete
regime in which every numeric side condition of `regev_qft_recover_margin'_general` /
`_union'_general` is proved.

* Tail: `wrapTail_le_geom : ρ_a(ℤ∖0) ≤ 2q/(1−q)`, `q = e^{−π/a²}`; `wrapTail_le_four`.
* `hsm`: `smEps n σ = (1 + ρ_{1/σ}(ℤ∖0))ⁿ − 1`, `isSmooth_refl_smEps` (exact),
  `smEps_le : smEps n σ ≤ 8n·e^{−πσ²}`.
* `hε'`, `hp`: `gridEps_le : gridEps n D t ≤ 8n·e^{−πD²/(2t²)}`.
* Numerics: `theta1_one_le : θ(1) ≤ 3/2`, `tsum_gauss_le_two_mul : ρ_t(ℤ) ≤ 2t`, `cMis_le : cMis ≤ 5`.
* `deltaQFT_le`, `deltaMargin'_le`.
* Regime (`y = m+2+K`): `σC = 4√y`, `tC = 8√y`, `DC = 2^(2⌈log₂ y⌉+12)`, `epsC = smEps (m+2) σC`;
  `K_mul_epsC_le : K·ε ≤ 1/144`, `gridEpsC_le : gridEps ≤ 1/1250`,
  `K_mul_deltaMarginC_le : K·deltaMargin' ≤ 1/25`, `factorC_ge : ((1−ε)/(1+ε))^K ≥ 49/50`.
* Corollaries: `regev_qft_recover_concrete_union`, `regev_qft_recover_concrete`,
  `regev_qft_recover_concrete_pos`.

Only `norm_num`/`nlinarith` and mathlib's `π > 3`, `π < 3.15`, `1 + x ≤ eˣ`,
`1 + x + x²/2 ≤ eˣ` and `xᵏ/k! ≤ eˣ` are used.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real QFT

/-! ## Elementary real bounds -/

/-- `e^x ≤ 1/(1−x)` for `x < 1`. -/
theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  rw [le_div_iff₀ (by linarith)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- `y^k e^{−cy} ≤ k!/c^k` for `c > 0`, `y ≥ 0`. -/
theorem pow_mul_exp_neg_le {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (k : ℕ) :
    y ^ k * Real.exp (-(c * y)) ≤ k.factorial / c ^ k := by
  have h := Real.pow_div_factorial_le_exp (c * y) (mul_nonneg hc.le hy) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have he : Real.exp (c * y) * Real.exp (-(c * y)) = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  have hpos := Real.exp_pos (-(c * y))
  calc y ^ k * Real.exp (-(c * y)) * c ^ k = (c ^ k * y ^ k) * Real.exp (-(c * y)) := by ring
    _ ≤ (Real.exp (c * y) * k.factorial) * Real.exp (-(c * y)) := by gcongr
    _ = k.factorial := by rw [mul_comm (Real.exp _), mul_assoc, he, mul_one]

/-- `(1 + w)ⁿ − 1 ≤ 2nw` when `0 ≤ w` and `nw ≤ 1/2`. -/
theorem pow_one_add_sub_one_le {w : ℝ} (hw : 0 ≤ w) {n : ℕ} (h : n * w ≤ 1 / 2) :
    (1 + w) ^ n - 1 ≤ 2 * n * w := by
  have h1 : (1 + w) ^ n ≤ Real.exp (n * w) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp w]) n
  have h2 := exp_le_inv_one_sub (x := n * w) (by linarith)
  have hnw : 0 ≤ (n : ℝ) * w := by positivity
  have h3 : 1 / (1 - n * w) ≤ 1 + 2 * (n * w) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-! ## The wrap tail -/

/-- **Geometric tail bound:** `ρ_a(ℤ∖0) ≤ 2q/(1−q)`, `q = e^{−π/a²}` (uses `z² ≥ |z|`). -/
theorem wrapTail_le_geom {a : ℝ} (ha : 0 < a) :
    wrapTail a ≤ 2 * Real.exp (-π / a ^ 2) / (1 - Real.exp (-π / a ^ 2)) := by
  set q := Real.exp (-π / a ^ 2) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]; have := Real.pi_pos; have : 0 < a ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  set g : ℤ → ℝ := fun z => if z = 0 then 0 else q ^ z.natAbs with hg
  have hg1 : HasSum (fun n : ℕ => g n) (q / (1 - q)) := by
    have h := (hasSum_geometric_of_lt_one hq0 hq1).sub (hasSum_ite_eq 0 (1 : ℝ))
    have : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [(by linarith : (1 - q) ≠ 0)]; ring
    rw [this] at h
    refine h.congr_fun (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hg]
    · have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [hg, hn.ne']
  have hg2 : HasSum (fun n : ℕ => g (-(n + 1 : ℤ))) (q / (1 - q)) := by
    have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
    rw [← div_eq_mul_inv] at h
    refine h.congr_fun (fun n => ?_)
    have : (-(n + 1 : ℤ)) ≠ 0 := by omega
    simp only [hg, this, ite_false]
    rw [show (-(n + 1 : ℤ)).natAbs = n + 1 by omega, pow_succ, mul_comm]
  have hgs := hg1.of_nat_of_neg_add_one hg2
  have hle : ∀ z : ℤ, (if z = 0 then 0 else gaussianWeight a (z : ℝ)) ≤ g z := by
    intro z
    by_cases hz : z = 0
    · simp [hz, hg]
    · simp only [hz, ite_false, hg, gaussianWeight]
      rw [hq, ← Real.exp_nat_mul, Real.exp_le_exp]
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
      have h2 : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [h2]
      have h3 : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
      have hpa : 0 < π / a ^ 2 := by have := Real.pi_pos; positivity
      have : -π * (z : ℝ) ^ 2 / a ^ 2 = -(π / a ^ 2) * (z : ℝ) ^ 2 := by ring
      rw [this, show |(z : ℝ)| * (-π / a ^ 2) = -(π / a ^ 2) * |(z : ℝ)| by ring]
      nlinarith
  calc wrapTail a ≤ ∑' z, g z :=
        Summable.tsum_le_tsum hle (summable_wrapTail ha) hgs.summable
    _ = q / (1 - q) + q / (1 - q) := hgs.tsum_eq
    _ = 2 * q / (1 - q) := by ring

/-- `ρ_a(ℤ∖0) ≤ 4e^{−π/a²}` whenever `e^{−π/a²} ≤ 1/2`. -/
theorem wrapTail_le_four {a : ℝ} (ha : 0 < a) (hq : Real.exp (-π / a ^ 2) ≤ 1 / 2) :
    wrapTail a ≤ 4 * Real.exp (-π / a ^ 2) := by
  refine (wrapTail_le_geom ha).trans ?_
  have := Real.exp_pos (-π / a ^ 2)
  rw [div_le_iff₀ (by linarith)]
  nlinarith


/-! ## `hsm`: smoothing of `ℤⁿ` at width `σ` -/

/-- The exact smoothing error of `ℤⁿ` at `σ`: `ε_sm(n, σ) = (1 + ρ_{1/σ}(ℤ∖0))ⁿ − 1`. -/
noncomputable def smEps (n : ℕ) (σ : ℝ) : ℝ := (1 + wrapTail (1 / σ)) ^ n - 1

/-- **`hsm` discharged exactly:** `ℤⁿ` is `ε_sm(n, σ)`-smooth at `σ`. -/
theorem isSmooth_refl_smEps {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) (smEps n σ) σ := by
  unfold IsSmooth smEps
  rw [rhoSum_dualPts_scalar (D := 1) (fun v => by simp) (by positivity)]
  simp

theorem smEps_nonneg (n : ℕ) (σ : ℝ) : 0 ≤ smEps n σ := by
  have := wrapTail_nonneg (1 / σ)
  have : 1 ≤ (1 + wrapTail (1 / σ)) ^ n := one_le_pow₀ (by linarith)
  unfold smEps; linarith

/-- **Explicit smoothing bound:** `ε_sm(n, σ) ≤ 8n·e^{−πσ²}` once `n·e^{−πσ²} ≤ 1/8`. -/
theorem smEps_le {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (hn : n * Real.exp (-π * σ ^ 2) ≤ 1 / 8) :
    smEps n σ ≤ 8 * n * Real.exp (-π * σ ^ 2) := by
  have he : -π / (1 / σ) ^ 2 = -π * σ ^ 2 := by field_simp
  have hq0 := Real.exp_pos (-π * σ ^ 2)
  have hn1 : (1 : ℝ) ≤ n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (by exact_mod_cast h)
  rcases hn1 with hn1 | hn0
  · have hq : Real.exp (-π * σ ^ 2) ≤ 1 / 2 := by nlinarith
    have hw := wrapTail_le_four (a := 1 / σ) (by positivity) (by rw [he]; exact hq)
    rw [he] at hw
    have hw0 := wrapTail_nonneg (1 / σ)
    have := pow_one_add_sub_one_le hw0 (n := n) (by nlinarith)
    unfold smEps; nlinarith
  · subst hn0; simp [smEps]

/-! ## `hε'` and `hp`: the grid smoothing error -/

/-- **Explicit grid bound:** `gridEps n D t ≤ 8n·e^{−πD²/(2t²)}` once `n·e^{−πD²/(2t²)} ≤ 1/8`. -/
theorem gridEps_le {n D : ℕ} [NeZero D] {t : ℝ} (ht : 0 < t)
    (hn : n * Real.exp (-π * D ^ 2 / (2 * t ^ 2)) ≤ 1 / 8) :
    gridEps n D t ≤ 8 * n * Real.exp (-π * D ^ 2 / (2 * t ^ 2)) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have he : -π / (√2 * t / D) ^ 2 = -π * D ^ 2 / (2 * t ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp
  have hq0 := Real.exp_pos (-π * D ^ 2 / (2 * t ^ 2))
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0; simp [gridEps]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hq : Real.exp (-π * D ^ 2 / (2 * t ^ 2)) ≤ 1 / 2 := by nlinarith
    have hw := wrapTail_le_four (a := √2 * t / D) (by positivity) (by rw [he]; exact hq)
    rw [he] at hw
    have hw0 := wrapTail_nonneg (√2 * t / D)
    have := pow_one_add_sub_one_le hw0 (n := n) (by nlinarith)
    unfold gridEps; nlinarith

/-- `(1 + γ)/(1 − γ) ≤ 101/100` for `0 ≤ γ ≤ 1/201`. -/
theorem ratio_le_of_small {γ : ℝ} (h : γ ≤ 1 / 201) :
    (1 + γ) / (1 - γ) ≤ 101 / 100 := by
  rw [div_le_iff₀ (by linarith)]; linarith

/-! ## Theta and `cMis` numerics -/

theorem exp_neg_pi_le : Real.exp (-π) ≤ 2 / 17 := by
  have h := Real.quadratic_le_exp_of_nonneg Real.pi_pos.le
  have h3 := Real.pi_gt_three
  have he : Real.exp π * Real.exp (-π) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-π)
  nlinarith

/-- `θ(1) = ∑_k e^{−πk²} ≤ 3/2`. -/
theorem theta1_one_le : theta1 1 ≤ 3 / 2 := by
  have h : theta1 1 = 1 + wrapTail 1 := by
    rw [← tsum_gauss_eq_one_add_wrapTail one_pos, theta1]
    congr 1; funext k; rw [gaussianWeight]; congr 1; ring
  have hq : Real.exp (-π / 1 ^ 2) = Real.exp (-π) := by norm_num
  have h1 := wrapTail_le_four (a := 1) one_pos (by rw [hq]; linarith [exp_neg_pi_le])
  rw [hq] at h1
  rw [h]; linarith [exp_neg_pi_le]

/-- `ρ_t(ℤ) ≤ 2t` for `t ≥ 1`. -/
theorem tsum_gauss_le_two_mul {t : ℝ} (ht : 1 ≤ t) :
    ∑' k : ℤ, gaussianWeight t (k : ℝ) ≤ 2 * t := by
  rw [tsum_gauss_eq_theta (by linarith)]
  have := theta1_le_theta1_one (a := t ^ 2) (by nlinarith)
  have := theta1_one_le
  nlinarith

/-- **`cMis ≤ 5`** (`cMis² = 2π·θ(1)·e^{π/2−1} ≤ 2·3.15·1.5/(2 − 3.15/2) < 25`). -/
theorem cMis_le : cMis ≤ 5 := by
  have hθ := theta1_one_le
  have hθ0 : 0 ≤ theta1 1 := theta1_nonneg 1
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  have hx : π / 2 - 1 < 1 := by linarith
  have hexp := exp_le_inv_one_sub hx
  have hsplit : Real.exp (π / 2) = Real.exp (π / 2 - 1) * Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  set c0 := 2 * Real.exp (π / 2) * theta1 1 / (π * Real.exp 1) with hc0
  have hc0' : π ^ 2 * c0 = 2 * π * theta1 1 * Real.exp (π / 2 - 1) := by
    rw [hc0, hsplit]; field_simp
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  have hE : Real.exp (π / 2 - 1) ≤ 1 / (1 - (π / 2 - 1)) := hexp
  have hE' : Real.exp (π / 2 - 1) ≤ 100 / 42 := by
    refine hE.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hE0 := Real.exp_pos (π / 2 - 1)
  have hsq : (π * √c0) ^ 2 ≤ 25 := by
    rw [mul_pow, Real.sq_sqrt hc00, hc0']
    have : theta1 1 * Real.exp (π / 2 - 1) ≤ 3 / 2 * (100 / 42) := by
      gcongr
    nlinarith
  have hnn : 0 ≤ π * √c0 := by positivity
  show π * √c0 ≤ 5
  nlinarith

/-! ## `deltaQFT` and `deltaMargin'` -/

/-- **Explicit `deltaQFT` bound** for `t ≥ 1`, with `e₁ = e^{−πD²/(4t²)} ≤ 1/2`,
`e₂ = e^{−πt²/4} ≤ 1/4`: `deltaQFT n D t ≤ 2√(16·n·t·e₁) + 12√2·n·t·e₂`. -/
theorem deltaQFT_le {n D : ℕ} [NeZero D] {t : ℝ} (ht : 1 ≤ t)
    (h1 : Real.exp (-π * D ^ 2 / (4 * t ^ 2)) ≤ 1 / 2)
    (h2 : Real.exp (-π * t ^ 2 / 4) ≤ 1 / 4) :
    deltaQFT n D t ≤ 2 * √(16 * n * t * Real.exp (-π * D ^ 2 / (4 * t ^ 2))) +
      12 * √2 * n * t * Real.exp (-π * t ^ 2 / 4) := by
  have ht0 : 0 < t := by linarith
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have he1 : -π / (2 * t / D) ^ 2 = -π * D ^ 2 / (4 * t ^ 2) := by field_simp; ring
  have he2 : -π / (2 / t) ^ 2 = -π * t ^ 2 / 4 := by field_simp; ring
  have hw1 := wrapTail_le_four (a := 2 * t / D) (by positivity) (by rw [he1]; exact h1)
  have hw2 := wrapTail_le_four (a := 2 / t) (by positivity) (by rw [he2]; linarith)
  rw [he1] at hw1; rw [he2] at hw2
  have hw10 := wrapTail_nonneg (2 * t / D)
  have hw20 := wrapTail_nonneg (2 / t)
  have hS := tsum_gauss_le_two_mul ht
  have hS0 : 0 ≤ ∑' k : ℤ, gaussianWeight t (k : ℝ) :=
    tsum_nonneg (fun k => (gaussianWeight_pos _ _).le)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold deltaQFT
  have hA : 2 * (n : ℝ) * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ) ≤
      16 * n * t * Real.exp (-π * D ^ 2 / (4 * t ^ 2)) := by
    calc 2 * (n : ℝ) * wrapTail (2 * t / D) * ∑' x : ℤ, gaussianWeight t (x : ℝ)
        ≤ 2 * n * (4 * Real.exp (-π * D ^ 2 / (4 * t ^ 2))) * (2 * t) := by gcongr
      _ = 16 * n * t * Real.exp (-π * D ^ 2 / (4 * t ^ 2)) := by ring
  have hB : wrapTail (2 / t) * (2 + wrapTail (2 / t)) ≤
      12 * Real.exp (-π * t ^ 2 / 4) := by
    have : wrapTail (2 / t) ≤ 1 := by linarith
    nlinarith [Real.exp_pos (-π * t ^ 2 / 4)]
  have hsA := Real.sqrt_le_sqrt hA
  have hB' : (n : ℝ) * (√2 * t * (wrapTail (2 / t) * (2 + wrapTail (2 / t)))) ≤
      n * (√2 * t * (12 * Real.exp (-π * t ^ 2 / 4))) := by gcongr
  nlinarith

/-- **Explicit `deltaMargin'` bound** for `1 ≤ t ≤ D`, `0 ≤ ε ≤ 1/2`. -/
theorem deltaMargin'_le {n D : ℕ} [NeZero D] {t ε : ℝ} (ht : 1 ≤ t) (htD : t ≤ D)
    (h1 : Real.exp (-π * D ^ 2 / (4 * t ^ 2)) ≤ 1 / 2)
    (h2 : Real.exp (-π * t ^ 2 / 4) ≤ 1 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    deltaMargin' n D t ε ≤ 2 * √(16 * n * t * Real.exp (-π * D ^ 2 / (4 * t ^ 2))) +
      12 * √2 * n * t * Real.exp (-π * t ^ 2 / 4) + 5 * (√n * t / D) + 2 * ε := by
  have hq := deltaQFT_le (n := n) ht h1 h2
  have hm := mismatchQFT'_le (n := n) ht htD
  have hc := cMis_le
  have hD : (0 : ℝ) < D := by linarith
  have hx : 0 ≤ √n * t / D := by positivity
  have hm' : mismatchQFT' n D t ≤ 5 * (√n * t / D) :=
    hm.trans (mul_le_mul_of_nonneg_right hc hx)
  have he : ε / (1 - ε) ≤ 2 * ε := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold deltaMargin'; linarith

/-! ## A concrete regime, parametric in `(m, K)`

With `n = m + 2` and `y = m + 2 + K`: `σ = 4√y`, `t = 8√y`,
`D = 2^(2⌈log₂ y⌉ + 12)` (a power of two with `4096·y² ≤ D ≤ 16384·y²`),
`ε = ε_sm(n, σ)`. -/

/-- `y = m + 2 + K`. -/
def yC (m K : ℕ) : ℕ := m + 2 + K
/-- `σ = 4√y`. -/
noncomputable def σC (m K : ℕ) : ℝ := 4 * √(yC m K : ℝ)
/-- `t = 8√y`. -/
noncomputable def tC (m K : ℕ) : ℝ := 8 * √(yC m K : ℝ)
/-- `k = 2⌈log₂ y⌉ + 12`. -/
def kC (m K : ℕ) : ℕ := 2 * Nat.clog 2 (yC m K) + 12
/-- `D = 2^k`. -/
def DC (m K : ℕ) : ℕ := 2 ^ kC m K
/-- `ε = ε_sm(m+2, σ)`. -/
noncomputable def epsC (m K : ℕ) : ℝ := smEps (m + 2) (σC m K)

instance DC.neZero (m K : ℕ) : NeZero (DC m K) := ⟨pow_ne_zero _ two_ne_zero⟩

theorem σC_pos (m K : ℕ) : 0 < σC m K := by
  unfold σC yC; have : (0 : ℝ) < (m + 2 + K : ℕ) := by positivity
  positivity

theorem tC_pos (m K : ℕ) : 0 < tC m K := by
  unfold tC yC; have : (0 : ℝ) < (m + 2 + K : ℕ) := by positivity
  positivity

section regime

variable (m K : ℕ)

theorem yC_ge : (2 : ℝ) ≤ (yC m K : ℝ) := by unfold yC; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) K]

theorem n_le_yC : ((m + 2 : ℕ) : ℝ) ≤ (yC m K : ℝ) := by unfold yC; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]

theorem K_le_yC : (K : ℝ) ≤ (yC m K : ℝ) := by unfold yC; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem DC_ge : 4096 * (yC m K : ℝ) ^ 2 ≤ (DC m K : ℝ) := by
  have h := Nat.le_pow_clog one_lt_two (yC m K)
  have h' : (yC m K : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (yC m K) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ yC m K := Nat.cast_nonneg _
  have : (DC m K : ℝ) = 4096 * ((2 : ℝ) ^ Nat.clog 2 (yC m K)) ^ 2 := by
    unfold DC kC; push_cast; ring
  rw [this]; gcongr

/-- The exponent bookkeeping: all four Gaussian exponentials are tiny. -/
theorem exp_σC : Real.exp (-π * σC m K ^ 2) ≤ Real.exp (-(48 * (yC m K : ℝ))) := by
  have hy : (0 : ℝ) ≤ yC m K := Nat.cast_nonneg _
  rw [Real.exp_le_exp, σC, mul_pow, Real.sq_sqrt hy]
  nlinarith [Real.pi_gt_three]

theorem exp_tC : Real.exp (-π * tC m K ^ 2 / 4) ≤ Real.exp (-(48 * (yC m K : ℝ))) := by
  have hy : (0 : ℝ) ≤ yC m K := Nat.cast_nonneg _
  rw [Real.exp_le_exp, tC, mul_pow, Real.sq_sqrt hy]
  nlinarith [Real.pi_gt_three]

theorem exp_DC (c : ℝ) (hc : c = 2 ∨ c = 4) :
    Real.exp (-π * (DC m K : ℝ) ^ 2 / (c * tC m K ^ 2)) ≤
      Real.exp (-(10000 * (yC m K : ℝ))) := by
  have hy2 := yC_ge m K
  have hy : (0 : ℝ) < yC m K := by linarith
  have hD := DC_ge m K
  have hc0 : 0 < c := by rcases hc with rfl | rfl <;> norm_num
  have hc4 : c ≤ 4 := by rcases hc with rfl | rfl <;> norm_num
  have ht2 : tC m K ^ 2 = 64 * (yC m K : ℝ) := by
    rw [tC, mul_pow, Real.sq_sqrt hy.le]; norm_num
  rw [Real.exp_le_exp, ht2, neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  have hD2 : (4096 * (yC m K : ℝ) ^ 2) ^ 2 ≤ (DC m K : ℝ) ^ 2 := by gcongr
  have hpi := Real.pi_gt_three
  have hy3 : (yC m K : ℝ) ^ 2 * 2 ≤ (yC m K : ℝ) ^ 3 := by nlinarith
  have : 10000 * (yC m K : ℝ) * (c * (64 * (yC m K : ℝ))) ≤
      π * (4096 * (yC m K : ℝ) ^ 2) ^ 2 := by nlinarith
  nlinarith

/-- `ε ≤ 8n·e^{−48y}`, hence `K·ε ≤ 1/144` and `ε ≤ 1/6`. -/
theorem epsC_le : epsC m K ≤ 8 * ((m + 2 : ℕ) : ℝ) * Real.exp (-(48 * (yC m K : ℝ))) := by
  have hy2 := yC_ge m K
  have hn := n_le_yC m K
  have hE := exp_σC m K
  have h1 := pow_mul_exp_neg_le (c := 48) (y := yC m K) (by norm_num) (by linarith) 1
  have hp := Real.exp_pos (-(48 * (yC m K : ℝ)))
  have hp' := Real.exp_pos (-π * σC m K ^ 2)
  have hn0 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  have hsm := smEps_le (n := m + 2) (σC_pos m K) (by nlinarith)
  unfold epsC
  refine hsm.trans ?_
  gcongr

theorem epsC_nonneg : 0 ≤ epsC m K := smEps_nonneg _ _

theorem K_mul_epsC_le : (K : ℝ) * epsC m K ≤ 1 / 144 := by
  have hy2 := yC_ge m K
  have hn := n_le_yC m K
  have hK := K_le_yC m K
  have h := epsC_le m K
  have h2 := pow_mul_exp_neg_le (c := 48) (y := yC m K) (by norm_num) (by linarith) 2
  have hp := Real.exp_pos (-(48 * (yC m K : ℝ)))
  have hn0 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  norm_num at h2
  calc (K : ℝ) * epsC m K ≤ K * (8 * ((m + 2 : ℕ) : ℝ) * Real.exp (-(48 * (yC m K : ℝ)))) := by
        gcongr
    _ ≤ (yC m K : ℝ) * (8 * (yC m K : ℝ) * Real.exp (-(48 * (yC m K : ℝ)))) := by gcongr
    _ = 8 * ((yC m K : ℝ) ^ 2 * Real.exp (-(48 * (yC m K : ℝ)))) := by ring
    _ ≤ 8 * (1 / 1152) := by gcongr
    _ ≤ 1 / 144 := by norm_num

theorem epsC_le_sixth : epsC m K ≤ 1 / 6 := by
  have hy2 := yC_ge m K
  have hn := n_le_yC m K
  have h := epsC_le m K
  have h1 := pow_mul_exp_neg_le (c := 48) (y := yC m K) (by norm_num) (by linarith) 1
  have hp := Real.exp_pos (-(48 * (yC m K : ℝ)))
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  nlinarith

/-- `gridEps ≤ 8n·e^{−10000y} ≤ 1/1250`. -/
theorem gridEpsC_le : gridEps (m + 2) (DC m K) (tC m K) ≤ 1 / 1250 := by
  have hy2 := yC_ge m K
  have hn := n_le_yC m K
  have hE := exp_DC m K 2 (Or.inl rfl)
  have h1 := pow_mul_exp_neg_le (c := 10000) (y := yC m K) (by norm_num) (by linarith) 1
  have hp := Real.exp_pos (-(10000 * (yC m K : ℝ)))
  have hp' := Real.exp_pos (-π * (DC m K : ℝ) ^ 2 / (2 * tC m K ^ 2))
  have hn0 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  have hg := gridEps_le (n := m + 2) (D := DC m K) (tC_pos m K) (by nlinarith)
  nlinarith

/-- **`K·deltaMargin' ≤ 1/25`** in the regime. -/
theorem K_mul_deltaMarginC_le :
    (K : ℝ) * deltaMargin' (m + 2) (DC m K) (tC m K) (epsC m K) ≤ 1 / 25 := by
  have hy2 := yC_ge m K
  have hy0 : (0 : ℝ) ≤ yC m K := by linarith
  have hn := n_le_yC m K
  have hK := K_le_yC m K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD := DC_ge m K
  set y : ℝ := ((yC m K : ℕ) : ℝ) with hy
  have hsy1 : 1 ≤ √y := by rw [Real.one_le_sqrt]; linarith
  have hsyy : √y ≤ y := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsq : √y ^ 2 = y := Real.sq_sqrt hy0
  have ht1 : 1 ≤ tC m K := by rw [tC, ← hy]; linarith
  have htD : tC m K ≤ DC m K := by rw [tC, ← hy]; nlinarith
  have hE1 := exp_DC m K 4 (Or.inr rfl)
  have hE2 := exp_tC m K
  rw [← hy] at hE1 hE2
  have f1 := pow_mul_exp_neg_le (c := 10000) (y := y) (by norm_num) hy0 1
  have f4 := pow_mul_exp_neg_le (c := 10000) (y := y) (by norm_num) hy0 4
  have g1 := pow_mul_exp_neg_le (c := 48) (y := y) (by norm_num) hy0 1
  have g3 := pow_mul_exp_neg_le (c := 48) (y := y) (by norm_num) hy0 3
  norm_num at f1 f4 g1 g3
  have pe1 := Real.exp_pos (-(10000 * y))
  have pe2 := Real.exp_pos (-(48 * y))
  have q1 := Real.exp_pos (-π * (DC m K : ℝ) ^ 2 / (4 * tC m K ^ 2))
  have q2 := Real.exp_pos (-π * tC m K ^ 2 / 4)
  have h1 : Real.exp (-π * (DC m K : ℝ) ^ 2 / (4 * tC m K ^ 2)) ≤ 1 / 2 := by nlinarith
  have h2 : Real.exp (-π * tC m K ^ 2 / 4) ≤ 1 / 4 := by nlinarith
  have hb := deltaMargin'_le (n := m + 2) ht1 htD h1 h2 (epsC_nonneg m K)
    (by linarith [epsC_le_sixth m K])
  have hKe := K_mul_epsC_le m K
  set e1 := Real.exp (-π * (DC m K : ℝ) ^ 2 / (4 * tC m K ^ 2))
  set e2 := Real.exp (-π * tC m K ^ 2 / 4)
  set n : ℝ := ((m + 2 : ℕ) : ℝ)
  set t := tC m K with htdef
  have htv : t = 8 * √y := by rw [htdef, tC]
  have ht0 : 0 < t := by linarith
  -- term 1: `K·2√(16 n t e₁) ≤ 1/1000`
  have T1 : (K : ℝ) * (2 * √(16 * n * t * e1)) ≤ 1 / 1000 := by
    set s := √(16 * n * t * e1)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 16 * n * t * e1 := Real.sq_sqrt (by positivity)
    have hX : (K : ℝ) ^ 2 * (16 * n * t * e1) ≤ 128 * (y ^ 4 * Real.exp (-(10000 * y))) := by
      have : t ≤ 8 * y := by rw [htv]; linarith
      calc (K : ℝ) ^ 2 * (16 * n * t * e1) ≤ y ^ 2 * (16 * y * (8 * y) * Real.exp (-(10000 * y))) := by
            gcongr
        _ = 128 * (y ^ 4 * Real.exp (-(10000 * y))) := by ring
    have : ((K : ℝ) * s) ^ 2 ≤ (1 / 2000) ^ 2 := by
      rw [mul_pow, hs2]; nlinarith
    have hKs : 0 ≤ (K : ℝ) * s := mul_nonneg hK0 hs0
    nlinarith
  -- term 2: `K·12√2·n·t·e₂ ≤ 1/100`
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have T2 : (K : ℝ) * (12 * √2 * n * t * e2) ≤ 1 / 100 := by
    have : t ≤ 8 * y := by rw [htv]; linarith
    have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
    calc (K : ℝ) * (12 * √2 * n * t * e2) ≤ y * (12 * (3 / 2) * y * (8 * y) * Real.exp (-(48 * y))) := by
          gcongr
      _ = 144 * (y ^ 3 * Real.exp (-(48 * y))) := by ring
      _ ≤ 144 * (1 / 18432) := by gcongr
      _ ≤ 1 / 100 := by norm_num
  -- term 3: `K·5√n·t/D ≤ 1/100`
  have T3 : (K : ℝ) * (5 * (√n * t / DC m K)) ≤ 1 / 100 := by
    have hDp : (0 : ℝ) < DC m K := by linarith [sq_nonneg y]
    have hsn : √n ≤ √y := Real.sqrt_le_sqrt hn
    have : (K : ℝ) * (√n * t) ≤ 8 * y ^ 2 := by
      rw [htv]
      calc (K : ℝ) * (√n * (8 * √y)) ≤ y * (√y * (8 * √y)) := by gcongr
        _ = 8 * y * √y ^ 2 := by ring
        _ = 8 * y ^ 2 := by rw [hsq]; ring
    rw [show (K : ℝ) * (5 * (√n * t / DC m K)) = 5 * ((K : ℝ) * (√n * t)) / DC m K by ring,
      div_le_iff₀ hDp]
    nlinarith
  have hexp : (K : ℝ) * deltaMargin' (m + 2) (DC m K) t (epsC m K) ≤
      (K : ℝ) * (2 * √(16 * n * t * e1) + 12 * √2 * n * t * e2 + 5 * (√n * t / DC m K) +
        2 * epsC m K) := mul_le_mul_of_nonneg_left hb hK0
  have hsplit : (K : ℝ) * (2 * √(16 * n * t * e1) + 12 * √2 * n * t * e2 +
      5 * (√n * t / DC m K) + 2 * epsC m K) = (K : ℝ) * (2 * √(16 * n * t * e1)) +
      (K : ℝ) * (12 * √2 * n * t * e2) + (K : ℝ) * (5 * (√n * t / DC m K)) +
      2 * ((K : ℝ) * epsC m K) := by ring
  linarith

/-- `hsm` in the regime. -/
theorem hsmC : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) (epsC m K) (σC m K) :=
  isSmooth_refl_smEps (σC_pos m K)

/-- `((1−ε)/(1+ε))^K ≥ 1 − 2Kε ≥ 49/50` in the regime. -/
theorem factorC_ge : (49 / 50 : ℝ) ≤ ((1 - epsC m K) / (1 + epsC m K)) ^ K := by
  have h0 := epsC_nonneg m K
  have h6 := epsC_le_sixth m K
  have hK := K_mul_epsC_le m K
  have hb : 1 - 2 * epsC m K ≤ (1 - epsC m K) / (1 + epsC m K) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hB := one_add_mul_le_pow (a := -(2 * epsC m K)) (by linarith) K
  have hP : (1 + -(2 * epsC m K)) ^ K ≤ ((1 - epsC m K) / (1 + epsC m K)) ^ K :=
    pow_le_pow_left₀ (by linarith) (by linarith) K
  nlinarith

/-- `hp` and the per-sample coset term: `(1/2)^(m+2)·(1+γ)/(1−γ) ≤ (101/100)(1/2)^(m+2) ≤ 1`. -/
theorem cosetC_le : (1 / 2 : ℝ) ^ (m + 2) * ((1 + gridEps (m + 2) (DC m K) (tC m K)) /
    (1 - gridEps (m + 2) (DC m K) (tC m K))) ≤ 101 / 100 * (1 / 2) ^ (m + 2) := by
  have h := ratio_le_of_small (le_trans (gridEpsC_le m K) (by norm_num))
  rw [mul_comm (101 / 100 : ℝ)]
  gcongr

theorem half_pow_le_quarter : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 4 := by
  rw [pow_add]
  have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  nlinarith

end regime

/-! ## Concrete corollaries: only `ha`, `hsol`, `hg` and the margin oracle remain -/

section concrete

variable {G : Type*} [CommGroup G] {m K : ℕ} {a : Fin m → G} {x g : G}

/-- **Concrete recovery, union-bound form.** In the regime `σ = 4√y`, `t = 8√y`,
`D = 2^(2⌈log₂ y⌉+12)`, `ε = ε_sm(m+2, σ)` (`y = m+2+K`), every numeric side condition is
discharged and the success probability is at least
`(49/50)·p_red − (101/100)·K·2^{−(m+2)} − 1/25`. -/
theorem regev_qft_recover_concrete_union (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g)
    (O : MarginProbReductionOracle
      (dlpModel (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg) (DC m K) (σC_pos m K)
        (tC_pos m K))
      (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral
      (canonReps (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral)
      ((dlpModel (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg) (DC m K) (σC_pos m K)
        (tC_pos m K)).canonIsReps
        (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral) a x g K (DC m K)) :
    49 / 50 * O.p_red - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM O, ∏ k,
          measAvgL (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).B
            (psiTrunc (tC m K)) (u k) := by
  have hε : epsC m K < 1 := by linarith [epsC_le_sixth m K]
  have hg' : gridEps (m + 2) (DC m K) (tC m K) < 1 := by linarith [gridEpsC_le m K]
  have h := regev_qft_recover_margin_union'_general ha hsol hg (σC_pos m K) (tC_pos m K) O (ε := epsC m K) hε
    (hsmC m K) hg'
  refine le_trans ?_ h
  clear h
  have hF := factorC_ge m K
  have hc := cosetC_le m K
  have hd := K_mul_deltaMarginC_le m K
  have hp := O.p_red_nonneg
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : 49 / 50 * O.p_red ≤ ((1 - epsC m K) / (1 + epsC m K)) ^ K * O.p_red :=
    mul_le_mul_of_nonneg_right hF hp
  have h2 := mul_le_mul_of_nonneg_left hc hK0
  linarith

/-- **Concrete recovery, product form.** Same regime; the success probability is at least
`(49/50)·p_red·(1 − (101/100)·2^{−(m+2)})^K − 1/25`. -/
theorem regev_qft_recover_concrete (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g)
    (O : MarginProbReductionOracle
      (dlpModel (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg) (DC m K) (σC_pos m K)
        (tC_pos m K))
      (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral
      (canonReps (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral)
      ((dlpModel (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg) (DC m K) (σC_pos m K)
        (tC_pos m K)).canonIsReps
        (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral) a x g K (DC m K)) :
    49 / 50 * O.p_red * (1 - 101 / 100 * (1 / 2) ^ (m + 2)) ^ K - 1 / 25
      ≤ ∑ u ∈ qftEventM O, ∏ k,
          measAvgL (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).B
            (psiTrunc (tC m K)) (u k) := by
  have hε : epsC m K < 1 := by linarith [epsC_le_sixth m K]
  have hg' : gridEps (m + 2) (DC m K) (tC m K) < 1 := by linarith [gridEpsC_le m K]
  have hc := cosetC_le m K
  have hq := half_pow_le_quarter m
  have hpp : (1 / 2 : ℝ) ^ (m + 2) * ((1 + gridEps (m + 2) (DC m K) (tC m K)) /
      (1 - gridEps (m + 2) (DC m K) (tC m K))) ≤ 1 := by nlinarith
  have h := regev_qft_recover_margin'_general ha hsol hg (σC_pos m K) (tC_pos m K) O (ε := epsC m K) hε
    (hsmC m K) hg' hpp
  refine le_trans ?_ h
  clear h
  have hF := factorC_ge m K
  have hd := K_mul_deltaMarginC_le m K
  have hp := O.p_red_nonneg
  have hb0 : 0 ≤ 1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2) := by nlinarith
  have hX : (1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2)) ^ K ≤
      (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) (DC m K) (tC m K)) /
        (1 - gridEps (m + 2) (DC m K) (tC m K)))) ^ K :=
    pow_le_pow_left₀ hb0 (by linarith) K
  have hX0 : 0 ≤ (1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2)) ^ K := pow_nonneg hb0 K
  have hF0 : (0 : ℝ) ≤ ((1 - epsC m K) / (1 + epsC m K)) ^ K := by linarith
  have h1 : 49 / 50 * O.p_red * (1 - 101 / 100 * (1 / 2 : ℝ) ^ (m + 2)) ^ K ≤
      ((1 - epsC m K) / (1 + epsC m K)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + gridEps (m + 2) (DC m K) (tC m K)) /
          (1 - gridEps (m + 2) (DC m K) (tC m K)))) ^ K := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hF hp) hX hX0 (by positivity)
  linarith

/-- **Positivity threshold (union form):** the success probability is strictly positive
whenever `p_red > (50/49)·((101/100)·K·2^{−(m+2)} + 1/25)`. -/
theorem regev_qft_recover_concrete_pos (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g)
    (O : MarginProbReductionOracle
      (dlpModel (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg) (DC m K) (σC_pos m K)
        (tC_pos m K))
      (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral
      (canonReps (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral)
      ((dlpModel (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg) (DC m K) (σC_pos m K)
        (tC_pos m K)).canonIsReps
        (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).isIntegral) a x g K (DC m K))
    (hp : 50 / 49 * (101 / 100 * K * (1 / 2) ^ (m + 2) + 1 / 25) < O.p_red) :
    0 < ∑ u ∈ qftEventM O, ∏ k,
          measAvgL (relBasisGeneral ha (isOfFinOrder_of_sol hsol hg) hg).B
            (psiTrunc (tC m K)) (u k) := by
  refine lt_of_lt_of_le ?_ (regev_qft_recover_concrete_union ha hsol hg O)
  linarith

end concrete

end QWEEG
