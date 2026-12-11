module

public import QWEEG.LLLCorollaries

/-!
# General `n`: explicit `K`, `M_s`, `δ₀` for the LLL solver

For `n = m + 2`, `λ ≤ 2^l` and a target `ε = 2^{−r}`:
* `Kn n l r = n(l+2) + n² + r` (so `K = O(n² + n log λ)` is a theorem, `loss_Kn`);
* `δ₀ = 2^{−(n+3)}`, `q = 1/2`, `d_min² ≥ 16·2^n`;
* `M_s = 2^{sMs}`, `sMs = 2n + K + l + 3` (`hM_gen`);
* `log₂ D = kS ≤ 7n + 5K + 2l + 20` (`kS_le_gen`).

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open QFT

/-- The explicit number of samples `K = n(l+2) + n² + r`. -/
def Kn (n l r : ℕ) : ℕ := n * (l + 2) + n * n + r

/-- The explicit scale exponent `M_s = 2^{sMs}`. -/
def sMs (n K l : ℕ) : ℕ := 2 * n + K + l + 3

theorem one_le_Kn {n : ℕ} (hn : 1 ≤ n) (l r : ℕ) : 1 ≤ Kn n l r := by
  unfold Kn; nlinarith

theorem sqrt_two_pow_le (N : ℕ) : √((2 : ℝ) ^ (N - 1)) ≤ 2 ^ N := by
  rw [Real.sqrt_le_left (by positivity), ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem delta_gen_le_one (n : ℕ) : (1 : ℝ) / 2 ^ (n + 3) ≤ 1 := by
  rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

theorem one_le_two_pow_nat (s : ℕ) : 1 ≤ 2 ^ s := Nat.one_le_two_pow

/-- `γλ ≤ δ₀·M_s` for `γ = √(2^{n+K−1})`, `λ ≤ 2^l`, `δ₀ = 2^{−(n+3)}`, `M_s = 2^{sMs}`. -/
theorem hM_gen {n K l : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hl : lam ≤ 2 ^ l) :
    √((2 : ℝ) ^ (n + K - 1)) * lam ≤ 1 / 2 ^ (n + 3) * ((2 ^ sMs n K l : ℕ) : ℝ) := by
  have h1 : √((2 : ℝ) ^ (n + K - 1)) * lam ≤ 2 ^ (n + K) * 2 ^ l :=
    mul_le_mul (sqrt_two_pow_le (n + K)) hl hlam (by positivity)
  have h2 : 1 / 2 ^ (n + 3) * ((2 ^ sMs n K l : ℕ) : ℝ) = 2 ^ (n + K) * 2 ^ l := by
    push_cast
    rw [sMs, show 2 * n + K + l + 3 = (n + K) + l + (n + 3) by ring, pow_add, pow_add]
    field_simp
    ring
  rw [h2]; exact h1

/-- `2^n(2δ₀ + 1/d)² ≤ (1/2)²` for `δ₀ = 2^{−(n+3)}` and `d² ≥ 16·2^n`. -/
theorem hbq_gen {n dmin : ℕ} (hd0 : 0 < dmin) (hd : 16 * 2 ^ n ≤ dmin ^ 2) :
    (2 : ℝ) ^ n * (2 * (1 / 2 ^ (n + 3)) + 1 / (dmin : ℝ)) ^ 2 ≤ (1 / 2) ^ 2 := by
  have hdR : (0 : ℝ) < dmin := by exact_mod_cast hd0
  have h := two_pow_mul_b_sq_le (n := n) (δ₀ := 1 / 2 ^ (n + 3)) (d := dmin) (u := 1 / 4)
    (v := 1 / 4) (by positivity) hdR (by norm_num) (by norm_num) ?_ ?_
  · rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num] at h; exact h
  · have ht : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_add]
    field_simp
    nlinarith
  · have : ((16 * 2 ^ n : ℕ) : ℝ) ≤ ((dmin ^ 2 : ℕ) : ℝ) := by exact_mod_cast hd
    push_cast at this
    nlinarith

theorem two_sqrt_two_lam_le {l : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hl : lam ≤ 2 ^ l) :
    2 * √2 * lam + 1 ≤ 2 ^ (l + 2) := by
  have hs : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have h2 : 2 * √2 * lam ≤ 3 * lam := by nlinarith
  rw [pow_add]; nlinarith

/-- **`K = O(n² + n log λ)` as a theorem:** with `K = Kn n l r`, `λ ≤ 2^l`, `q = 1/2`, the LLL loss
`(2√2λ+1)^{2n}·2^{n(n−1)}·q^{2K} ≤ (2^{−r})²`. -/
theorem loss_Kn {n l r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hl : lam ≤ 2 ^ l) :
    (2 * √2 * lam + 1) ^ (2 * n) * 2 ^ (n * (n - 1)) * (((1 : ℝ) / 2) ^ 2) ^ Kn n l r ≤
      (1 / 2 ^ r) ^ 2 := by
  have hb := two_sqrt_two_lam_le hlam hl
  have hE : (l + 2) * (2 * n) + n * (n - 1) + 2 * r ≤ 2 * Kn n l r := by
    unfold Kn
    have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    nlinarith
  set K := Kn n l r
  set E := (l + 2) * (2 * n) + n * (n - 1)
  calc (2 * √2 * lam + 1) ^ (2 * n) * 2 ^ (n * (n - 1)) * (((1 : ℝ) / 2) ^ 2) ^ K
      ≤ ((2 : ℝ) ^ (l + 2)) ^ (2 * n) * 2 ^ (n * (n - 1)) * (((1 : ℝ) / 2) ^ 2) ^ K := by
        gcongr
    _ = (2 : ℝ) ^ E * ((1 : ℝ) / 2) ^ (2 * K) := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
    _ ≤ (2 : ℝ) ^ (2 * K - 2 * r) * ((1 : ℝ) / 2) ^ (2 * K) := by
        gcongr
        · norm_num
        · omega
    _ = (1 / 2 ^ r) ^ 2 := by
        rw [show 2 * K = (2 * K - 2 * r) + 2 * r by omega, pow_add, div_pow, one_pow]
        rw [show 2 * K - 2 * r + 2 * r - 2 * r = 2 * K - 2 * r by omega]
        have e : ((1 : ℝ) / 2 ^ r) ^ 2 = 1 / 2 ^ (2 * r) := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm r 2]
        rw [e]
        have : (0 : ℝ) < 2 ^ (2 * K - 2 * r) := by positivity
        field_simp
        rw [← mul_pow]; norm_num

/-- **`log₂ D` for the explicit parameters:** `kS = 3⌈log₂(n+K)⌉ + 2·sMs + 14 ≤ 7n + 5K + 2l + 20`
(`n = m + 2`). -/
theorem kS_gen_eq (m K l : ℕ) :
    kS m K (2 ^ sMs (m + 2) K l) = 3 * Nat.clog 2 (m + 2 + K) + 2 * sMs (m + 2) K l + 14 := by
  unfold kS yC
  rw [Nat.clog_pow 2 _ (by norm_num)]

theorem kS_le_gen (m K l : ℕ) :
    kS m K (2 ^ sMs (m + 2) K l) ≤ 7 * (m + 2) + 5 * K + 2 * l + 20 := by
  rw [kS_gen_eq]
  have : Nat.clog 2 (m + 2 + K) ≤ m + 2 + K :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold sMs; omega

/-! ## End to end for general `n` -/

section recovery

attribute [local irreducible] DS kS tS

variable {G : Type*} [CommGroup G] {m : ℕ} {a : Fin m → G} {x g : G}

/-- **General `n = m + 2`, explicit parameters.** With `λ ≤ 2^l`, `K = Kn n l r`,
`M_s = 2^{sMs n K l}`, `δ₀ = 2^{−(n+3)}`, the concrete LLL solver and `0 < d_min ≤ minFac |im φ|`
with `16·2^n ≤ d_min²`:
`P[success] ≥ 49/50·(1 − 2^{−r}) − 101/100·K·2^{−n} − 1/25`. -/
theorem regev_qft_recover_lllN (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (l r : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hl : lam ≤ 2 ^ l) (hL : ShortBasisLe a x g lam)
    {dmin : ℕ} (hdmin0 : 0 < dmin) (hdmin : dmin ≤ Nat.minFac (imCard a x g))
    (hd16 : 16 * 2 ^ (m + 2) ≤ dmin ^ 2) :
    49 / 50 * (1 - 1 / 2 ^ r) - 101 / 100 * (Kn (m + 2) l r : ℕ) * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg (one_le_Kn (by omega) l r)
          (one_le_two_pow_nat (sMs (m + 2) (Kn (m + 2) l r) l))
          (lllSolS m (Kn (m + 2) l r) (2 ^ sMs (m + 2) (Kn (m + 2) l r) l)
            (one_le_Kn (by omega) l r)) lam (1 / 2 ^ (m + 2 + 3))
          (Real.sqrt_nonneg _) hlam (by positivity) (delta_gen_le_one (m + 2)) hL
          (hM_gen hlam hl)), ∏ k,
          measAvgL (relC ha hsol hg).B
            (psiTrunc (tS m (Kn (m + 2) l r) (2 ^ sMs (m + 2) (Kn (m + 2) l r) l))) (u k) :=
  regev_qft_recover_lllC ha hsol hg _ _ lam _ hlam _ _ hL (hM_gen hlam hl) hdmin0 hdmin
    (by positivity) (hbq_gen hdmin0 hd16) (loss_Kn hlam hl)

/-- **General `n`, prime order:** `d_min = |im φ|`, hypothesis `16·2^n ≤ |im φ|²`. -/
theorem regev_qft_recover_prime_lllN (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (l r : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hl : lam ≤ 2 ^ l) (hL : ShortBasisLe a x g lam)
    (hprime : (imCard a x g).Prime) (hd16 : 16 * 2 ^ (m + 2) ≤ imCard a x g ^ 2) :
    49 / 50 * (1 - 1 / 2 ^ r) - 101 / 100 * (Kn (m + 2) l r : ℕ) * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg (one_le_Kn (by omega) l r)
          (one_le_two_pow_nat (sMs (m + 2) (Kn (m + 2) l r) l))
          (lllSolS m (Kn (m + 2) l r) (2 ^ sMs (m + 2) (Kn (m + 2) l r) l)
            (one_le_Kn (by omega) l r)) lam (1 / 2 ^ (m + 2 + 3))
          (Real.sqrt_nonneg _) hlam (by positivity) (delta_gen_le_one (m + 2)) hL
          (hM_gen hlam hl)), ∏ k,
          measAvgL (relC ha hsol hg).B
            (psiTrunc (tS m (Kn (m + 2) l r) (2 ^ sMs (m + 2) (Kn (m + 2) l r) l))) (u k) :=
  regev_qft_recover_lllN ha hsol hg l r hlam hl hL hprime.pos (le_of_eq hprime.minFac_eq.symm) hd16

/-- **General `n`, cyclic DLP:** `aᵢ ∈ ⟨g⟩`, `ord g` prime, `16·2^n ≤ (ord g)²`. -/
theorem regev_qft_recover_cyclic_lllN (ha : ∀ i, a i ∈ Subgroup.zpowers g)
    (hsol : ∃ k : ℤ, x = g ^ k) (hp : (orderOf g).Prime) (l r : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hl : lam ≤ 2 ^ l) (hL : ShortBasisLe a x g lam) (hd16 : 16 * 2 ^ (m + 2) ≤ orderOf g ^ 2) :
    49 / 50 * (1 - 1 / 2 ^ r) - 101 / 100 * (Kn (m + 2) l r : ℕ) * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS
          (isOfFinOrder_of_mem_zpowers' (isOfFinOrder_of_orderOf_prime hp) ha) hsol
          (isOfFinOrder_of_orderOf_prime hp) (one_le_Kn (by omega) l r)
          (one_le_two_pow_nat (sMs (m + 2) (Kn (m + 2) l r) l))
          (lllSolS m (Kn (m + 2) l r) (2 ^ sMs (m + 2) (Kn (m + 2) l r) l)
            (one_le_Kn (by omega) l r)) lam (1 / 2 ^ (m + 2 + 3))
          (Real.sqrt_nonneg _) hlam (by positivity) (delta_gen_le_one (m + 2)) hL
          (hM_gen hlam hl)), ∏ k,
          measAvgL (relC (isOfFinOrder_of_mem_zpowers' (isOfFinOrder_of_orderOf_prime hp) ha) hsol
            (isOfFinOrder_of_orderOf_prime hp)).B
            (psiTrunc (tS m (Kn (m + 2) l r) (2 ^ sMs (m + 2) (Kn (m + 2) l r) l))) (u k) := by
  have hc := imCard_eq_orderOf ha hsol
  exact regev_qft_recover_prime_lllN _ hsol _ l r hlam hl hL (hc ▸ hp) (hc ▸ hd16)

end recovery

/-- Non-vacuity check: `n = 16`, `λ ≤ 2^4`, `r = 10` gives `K = 362` and a bound `≥ 0.93`. -/
theorem lllN_example_bound :
    (93 : ℝ) / 100 ≤ 49 / 50 * (1 - 1 / 2 ^ 10) - 101 / 100 * (Kn (14 + 2) 4 10 : ℕ) * (1 / 2) ^ (14 + 2)
      - 1 / 25 := by
  norm_num [Kn]

theorem lllN_example_kS : kS 14 (Kn (14 + 2) 4 10) (2 ^ sMs (14 + 2) (Kn (14 + 2) 4 10) 4) ≤ 1950 := by
  have := kS_le_gen 14 (Kn (14 + 2) 4 10) 4
  simp only [Kn] at this ⊢
  omega

end QWEEG
