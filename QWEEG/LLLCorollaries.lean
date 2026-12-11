module

public import QWEEG.LLLSolver

/-!
# End-to-end corollaries with the concrete LLL solver

* Prime order (`d_min = |im φ|`) with `lllSolS`, parametric and `n = 16`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG

open QFT

section recovery

attribute [local irreducible] DS kS tS

variable {G : Type*} [CommGroup G] {m K Ms : ℕ} {a : Fin m → G} {x g : G}

/-! ## Prime order + LLL -/

/-- **Prime order + LLL, parametric.** `regev_qft_recover_lllC` with `d_min = |im φ|`. -/
theorem regev_qft_recover_prime_lll (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hK : 1 ≤ K) (hMs : 1 ≤ Ms)
    (lam δ₀ : ℝ) (hlam : 0 ≤ lam)
    (hδ0 : 0 < δ₀) (hδ : δ₀ ≤ 1) (hL : ShortBasisLe a x g lam)
    (hM : √(2 ^ (m + 2 + K - 1)) * lam ≤ δ₀ * Ms)
    (hprime : (imCard a x g).Prime) {q ε : ℝ} (hε : 0 ≤ ε)
    (hbq : 2 ^ (m + 2) * (2 * δ₀ + 1 / (imCard a x g : ℝ)) ^ 2 ≤ q ^ 2)
    (hKε : (2 * √2 * lam + 1) ^ (2 * (m + 2)) * 2 ^ ((m + 2) * (m + 2 - 1)) * (q ^ 2) ^ K ≤ ε ^ 2) :
    49 / 50 * (1 - ε) - 101 / 100 * K * (1 / 2) ^ (m + 2) - 1 / 25
      ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg hK hMs (lllSolS m K Ms hK) lam δ₀
          (Real.sqrt_nonneg _) hlam hδ0 hδ hL hM), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS m K Ms)) (u k) :=
  regev_qft_recover_lllC ha hsol hg hK hMs lam δ₀ hlam hδ0 hδ hL hM hprime.pos
    (le_of_eq hprime.minFac_eq.symm) hε hbq hKε

/-- **Prime order + LLL, `n = 16`** (`K = 160`, `λ = 16`, `δ₀ = 2^{−11}`, `M_s = 2^{103}`):
hypotheses `|im φ|` prime, `2^{11} ≤ |im φ|`, `ShortBasisLe a x g 16`. -/
theorem regev_qft_recover_prime_lll16 {a : Fin 14 → G} (ha : ∀ i, IsOfFinOrder (a i))
    (hsol : ∃ k : ℤ, x = g ^ k) (hg : IsOfFinOrder g) (hL : ShortBasisLe a x g 16)
    (hprime : (imCard a x g).Prime) (h11 : 2 ^ 11 ≤ imCard a x g) :
    (937 : ℝ) / 1000 ≤ ∑ u ∈ qftEventM (geomOracleS ha hsol hg (by norm_num) (by norm_num)
        (lllSolS 14 160 (2 ^ 103) (by norm_num)) 16
        (1 / 2 ^ 11) (Real.sqrt_nonneg _) (by norm_num) (by norm_num) (by norm_num) hL
        (hM_lll16 lllGamma16_sq)), ∏ k,
          measAvgL (relC ha hsol hg).B (psiTrunc (tS 14 160 (2 ^ 103))) (u k) :=
  regev_qft_recover_lll16C ha hsol hg hL (by rw [hprime.minFac_eq]; exact h11)

end recovery

end QWEEG
