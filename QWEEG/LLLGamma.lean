module

public import QWEEG.DminBound

/-!
# Non-vacuous bounds for the LLL factor `γ = 2^{(n+K−1)/2}`

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open Real QFT

/-! ## Parametric loss bound -/

/-- **Threshold → `2^{n/2}·b ≤ u + v`** (squared form, no half powers): if
`2^n(2δ₀)² ≤ u²` and `2^n ≤ v²d²` then `2^n(2δ₀ + 1/d)² ≤ (u+v)²`. With
`δ₀ ≤ 2^{−n/2−3}` (`u = 1/4`) and `d ≥ 2^{n/2+3}` (`v = 1/8`) this is `(3/8)²`; with
`d ≥ 2^{n/2+2}` (`v = 1/4`) it is `(1/2)²`. -/
theorem two_pow_mul_b_sq_le {n : ℕ} {δ₀ d u v : ℝ} (hδ : 0 ≤ δ₀) (hd : 0 < d) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h1 : 2 ^ n * (2 * δ₀) ^ 2 ≤ u ^ 2) (h2 : 2 ^ n ≤ v ^ 2 * d ^ 2) :
    2 ^ n * (2 * δ₀ + 1 / d) ^ 2 ≤ (u + v) ^ 2 := by
  set s := √((2 : ℝ) ^ n) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 ^ n := Real.sq_sqrt (by positivity)
  have e1 : s * (2 * δ₀) ≤ u := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hu (two_ne_zero), mul_pow, hs2]; exact h1
  have e2 : s / d ≤ v := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hv (two_ne_zero), div_pow, hs2,
      div_le_iff₀ (by positivity)]
    exact h2
  have e : 2 ^ n * (2 * δ₀ + 1 / d) ^ 2 = (s * (2 * δ₀) + s / d) ^ 2 := by
    rw [← hs2]; field_simp
  rw [e]
  have : 0 ≤ s * (2 * δ₀) + s / d := by positivity
  exact pow_le_pow_left₀ this (by linarith) 2

/-- **Loss bound for the LLL `γ`** (squared form). With `1 ≤ γ`, `γ² ≤ 2^{n+K−1}` and
`2^n·b² ≤ q²`:
`((2⌊√2γλ⌋+1)^n·b^K)² ≤ (2√2λ+1)^{2n}·2^{n(n−1)}·q^{2K}`.
The `2^{nK/2}` from `γ^n` cancels against `b^K`; so `K = O(n² + n log λ)` (with `q < 1`) drives
the loss to `0`. -/
theorem lll_loss_sq_le {n K : ℕ} (hn : 1 ≤ n) {γ lam b q : ℝ} (hγ1 : 1 ≤ γ)
    (hγ : γ ^ 2 ≤ 2 ^ (n + K - 1)) (hlam : 0 ≤ lam) (hbq : 2 ^ n * b ^ 2 ≤ q ^ 2) :
    ((((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ n : ℕ) : ℝ) * b ^ K) ^ 2 ≤
      (2 * √2 * lam + 1) ^ (2 * n) * 2 ^ (n * (n - 1)) * (q ^ 2) ^ K := by
  set F : ℝ := ((2 * ⌊γ * (lam * √2)⌋₊ + 1 : ℕ) : ℝ) with hFdef
  have hγ0 : 0 ≤ γ := by linarith
  have hF0 : 0 ≤ F := by positivity
  have hfl : (⌊γ * (lam * √2)⌋₊ : ℝ) ≤ γ * (lam * √2) := Nat.floor_le (by positivity)
  have hF : F ≤ γ * (2 * √2 * lam + 1) := by
    rw [hFdef]; push_cast
    have : 0 ≤ γ * (lam * √2) := by positivity
    nlinarith
  set P := (2 * √2 * lam + 1) ^ 2 with hP
  have hF2 : F ^ 2 ≤ γ ^ 2 * P := by
    rw [hP, ← mul_pow]; exact pow_le_pow_left₀ hF0 hF 2
  have eL : ((((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ n : ℕ) : ℝ) * b ^ K) ^ 2 = (F ^ 2) ^ n * (b ^ 2) ^ K := by
    rw [Nat.cast_pow, ← hFdef, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm n 2, mul_comm K 2]
  rw [eL]
  have hγn : (γ ^ 2) ^ n ≤ 2 ^ (n * (n - 1)) * (2 ^ n) ^ K := by
    calc (γ ^ 2) ^ n ≤ ((2 : ℝ) ^ (n + K - 1)) ^ n := pow_le_pow_left₀ (by positivity) hγ n
      _ = 2 ^ (n * (n - 1)) * (2 ^ n) ^ K := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [show n' + 1 + K - 1 = n' + K by omega]; ring
  have hbK : (2 ^ n) ^ K * (b ^ 2) ^ K ≤ (q ^ 2) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbq K
  have hPn : (2 * √2 * lam + 1) ^ (2 * n) = P ^ n := by rw [hP, pow_mul]
  rw [hPn]
  calc (F ^ 2) ^ n * (b ^ 2) ^ K ≤ (γ ^ 2 * P) ^ n * (b ^ 2) ^ K := by
        gcongr
    _ = (γ ^ 2) ^ n * P ^ n * (b ^ 2) ^ K := by rw [mul_pow]
    _ ≤ (2 ^ (n * (n - 1)) * (2 ^ n) ^ K) * P ^ n * (b ^ 2) ^ K := by gcongr
    _ = P ^ n * 2 ^ (n * (n - 1)) * ((2 ^ n) ^ K * (b ^ 2) ^ K) := by ring
    _ ≤ P ^ n * 2 ^ (n * (n - 1)) * (q ^ 2) ^ K := by gcongr

/-! ## End to end for the LLL `γ` -/

section recovery

variable {G : Type*} [CommGroup G] {m K Ms : ℕ} {a : Fin m → G} {x g : G}

attribute [local irreducible] DS kS tS

/-- **Parametric LLL-`γ` corollary.** Hypotheses: `ShortBasisLe`, the solver's `γ` contract with
`1 ≤ γ`, `γ² ≤ 2^{n+K−1}` (LLL), `γλ ≤ δ₀·M_s`, `0 < δ₀ ≤ 1`, `0 < d_min ≤ minFac |im φ|`,
`2^n(2δ₀ + 1/d_min)² ≤ q²` and `(2√2λ+1)^{2n}·2^{n(n−1)}·q^{2K} ≤ ε²`. Then
`P[success] ≥ 49/50·(1 − ε) − 101/100·K·2^{−n} − 1/25`. -/
theorem regev_qft_recover_lll (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms) {γ : ℝ}
    (Sol : ApproxBasisSolver (m + 2) K (TS m K Ms) γ) (lam δ₀ : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam) (hM : γ * lam ≤ δ₀ * Ms)
    {dmin : ℕ} (hdmin0 : 0 < dmin) (hdmin : dmin ≤ Nat.minFac (imCard a x g))
    (hγ1 : 1 ≤ γ) (hγL : γ ^ 2 ≤ 2 ^ (m + 2 + K - 1)) {q ε : ℝ} (hε : 0 ≤ ε)
    (hbq : 2 ^ (m + 2) * (2 * δ₀ + 1 / (dmin : ℝ)) ^ 2 ≤ q ^ 2)
    (hKε : (2 * √2 * lam + 1) ^ (2 * (m + 2)) * 2 ^ ((m + 2) * (m + 2 - 1)) * (q ^ 2) ^ K ≤ ε ^ 2) :
    49 / 50 * (1 - ε) - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) := by
  have h := regev_qft_recover_dmin ha hsol hg hK hMs Sol lam δ₀ hγ hlam hδ0 hδ hL hM hdmin0 hdmin
  have hd0 : (0 : ℝ) < dmin := by exact_mod_cast hdmin0
  have hb0 : 0 ≤ 2 * δ₀ + 1 / (dmin : ℝ) := by positivity
  have hsq := lll_loss_sq_le (n := m + 2) (K := K) (by omega) hγ1 hγL hlam hbq
  set X := ((((2 * ⌊γ * (lam * √2)⌋₊ + 1) ^ (m + 2) : ℕ) : ℝ) * (2 * δ₀ + 1 / (dmin : ℝ)) ^ K)
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ ε := by
    rw [← pow_le_pow_iff_left₀ hX0 hε two_ne_zero]; exact hsq.trans hKε
  linarith

/-! ## The concrete check: `n = 16`, `K = 160`, `λ = 16`, `δ₀ = 2^{−11}`, `d_min ≥ 2^{11}` -/

theorem gamma_le_of_sq {γ : ℝ} (hγ : γ ^ 2 ≤ 2 ^ 175) : γ ≤ 2 ^ 88 := by
  by_contra h
  push Not at h
  have : (2 : ℝ) ^ 176 < γ ^ 2 := by
    rw [show (2 : ℝ) ^ 176 = (2 ^ 88) ^ 2 by norm_num]
    exact pow_lt_pow_left₀ h (by norm_num) two_ne_zero
  linarith [show (2 : ℝ) ^ 175 < 2 ^ 176 by norm_num]

theorem hM_lll16 {γ : ℝ} (hγ : γ ^ 2 ≤ 2 ^ 175) :
    γ * 16 ≤ 1 / 2 ^ 11 * ((2 ^ 103 : ℕ) : ℝ) := by
  have := gamma_le_of_sq hγ
  push_cast
  nlinarith

/-- `b ≤ 3·2^{−11}` and `(2⌊√2·16γ⌋+1)^16·b^160 < 2^{−17}` (proved with `norm_num`). -/
theorem loss_lll16 {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ^ 2 ≤ 2 ^ 175) :
    ((((2 * ⌊γ * (16 * √2)⌋₊ + 1) ^ (14 + 2) : ℕ) : ℝ) *
      (2 * (1 / 2 ^ 11) + 1 / ((2 ^ 11 : ℕ) : ℝ)) ^ 160) < 1 / 2 ^ 17 := by
  set v := γ * (16 * √2) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv2 : v ^ 2 ≤ (2 ^ 92) ^ 2 := by
    rw [hv, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hv92' : v ≤ 2 ^ 92 := (pow_le_pow_iff_left₀ hv0 (by norm_num) two_ne_zero).mp hv2
  have hv92 : v ≤ ((2 ^ 92 : ℕ) : ℝ) := by exact_mod_cast hv92'
  have hfl : ⌊v⌋₊ ≤ 2 ^ 92 := Nat.floor_le_of_le hv92
  have hbase : (((2 * ⌊v⌋₊ + 1) ^ (14 + 2) : ℕ) : ℝ) ≤ ((2 * 2 ^ 92 + 1 : ℕ) : ℝ) ^ 16 := by
    rw [← Nat.cast_pow]
    exact_mod_cast Nat.pow_le_pow_left (by omega) 16
  have hb : 2 * (1 / 2 ^ 11) + 1 / ((2 ^ 11 : ℕ) : ℝ) = 3 / 2 ^ 11 := by push_cast; ring
  rw [hb]
  calc (((2 * ⌊v⌋₊ + 1) ^ (14 + 2) : ℕ) : ℝ) * (3 / 2 ^ 11) ^ 160
      ≤ ((2 * 2 ^ 92 + 1 : ℕ) : ℝ) ^ 16 * (3 / 2 ^ 11) ^ 160 := by gcongr
    _ < 1 / 2 ^ 17 := by norm_num

/-- `log₂ D = kS = 244` for `(m, K, M_s) = (14, 160, 2^103)`: `3·⌈log₂ 176⌉ + 2·103 + 14`. -/
theorem kS_lll16 : kS 14 160 (2 ^ 103) = 244 := by
  have h1 : Nat.clog 2 176 = 8 := by
    apply le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
    by_contra h
    push Not at h
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (Nat.le_of_lt_succ h)
    norm_num at this
  have h2 : Nat.clog 2 (2 ^ 103) = 103 := Nat.clog_pow 2 103 (by norm_num)
  unfold kS yC
  rw [show 14 + 2 + 160 = 176 by rfl, h1, h2]

variable {a : Fin 14 → G}

/-- **Concrete `p_red`** (`n = 16`, `K = 160`, `λ = 16`, `γ² ≤ 2^{175}`, `δ₀ = 2^{−11}`,
`d_min = 2^{11} ≤ minFac |im φ|`, `M_s = 2^{103}`): `p_red > 1 − 2^{−17} > 0.99999`. -/
theorem p_red_lll16 (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) {γ : ℝ} (Sol : ApproxBasisSolver (14 + 2) 160 (TS 14 160 (2 ^ 103)) γ)
    (hγ0 : 0 ≤ γ) (hγ : γ ^ 2 ≤ 2 ^ 175) (hL : ShortBasisLe a x g 16)
    (hdmin : 2 ^ 11 ≤ Nat.minFac (imCard a x g)) :
    1 - 1 / 2 ^ 17 < (geomOracleS ha hsol hg (by norm_num) (by norm_num) Sol 16 (1 / 2 ^ 11) hγ0
        (by norm_num) (by norm_num) (by norm_num) hL (hM_lll16 hγ)).p_red ∧
      (99999 : ℝ) / 100000 < 1 - 1 / 2 ^ 17 := by
  have h := geomOracleS_p_red_ge_dmin ha hsol hg (K := 160) (Ms := 2 ^ 103) (by norm_num)
    (by norm_num) Sol 16 (1 / 2 ^ 11) hγ0 (by norm_num) (by norm_num) (by norm_num) hL
    (hM_lll16 hγ) (dmin := 2 ^ 11) (by norm_num) hdmin
  have hl := loss_lll16 hγ0 hγ
  refine ⟨by linarith, by norm_num⟩

/-- **Concrete end to end:** `P[success] ≥ 0.937` for `n = 16`, `K = 160`, `λ = 16`,
`γ² ≤ 2^{175}` (`γ = 2^{87.5}` allowed), `δ₀ = 2^{−11}`, `d_min = 2^{11}`, `M_s = 2^{103}`
(`log₂ D = 244`, `kS_lll16`). -/
theorem regev_qft_recover_lll16 (ha : ∀ i, IsOfFinOrder (a i)) (hsol : ∃ k : ℤ, x = g ^ k)
    (hg : IsOfFinOrder g) {γ : ℝ} (Sol : ApproxBasisSolver (14 + 2) 160 (TS 14 160 (2 ^ 103)) γ)
    (hγ0 : 0 ≤ γ) (hγ : γ ^ 2 ≤ 2 ^ 175) (hL : ShortBasisLe a x g 16)
    (hdmin : 2 ^ 11 ≤ Nat.minFac (imCard a x g)) :
    (937 : ℝ) / 1000 ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg (by norm_num) (by norm_num) Sol 16
        (1 / 2 ^ 11) hγ0 (by norm_num) (by norm_num) (by norm_num) hL (hM_lll16 hγ)), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS 14 160 (2 ^ 103))) (u k) := by
  have h1 := regev_qft_recover_geom_scaled_union ha hsol hg (K := 160) (Ms := 2 ^ 103)
    (by norm_num) (by norm_num) Sol 16 (1 / 2 ^ 11) hγ0 (by norm_num) (by norm_num) (by norm_num)
    hL (hM_lll16 hγ)
  have h2 := (p_red_lll16 ha hsol hg Sol hγ0 hγ hL hdmin).1
  have : (937 : ℝ) / 1000 ≤ 49 / 50 * (1 - 1 / 2 ^ 17) - 101 / 100 * (160 : ℕ) * (1 / 2) ^ (14 + 2)
      - 1 / 25 := by norm_num
  linarith

end recovery

end QWEEG
