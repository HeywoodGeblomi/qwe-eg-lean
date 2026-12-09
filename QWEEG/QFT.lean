module

public import QWEEG.DualCoset

/-!
# QWEEG.QFT — finite QFT measurement law and its unitarity (Item 3, honest core)

We model the circuit's output register as `ZMod N` (`N = D`, the QFT modulus), the measured
distribution as `|amp(u)|²` normalised, and relate it to the quantum Fourier transform
`ZMod.dft` over `ZMod N`.

Proved here (fully, axioms ⊆ {propext, Classical.choice, Quot.sound}):

* `parseval_C` / `parseval`: **Plancherel/Parseval for the finite QFT**:
  `∑ₖ ‖𝓕 Φ k‖² = N · ∑ⱼ ‖Φ j‖²` (via `AddChar.sum_mulShift` orthogonality of `stdAddChar`).
* `qft` (the `1/√N`-normalised QFT) and `qft_unitary`: `∑ᵤ ‖qft Φ u‖² = ∑ⱼ ‖Φ j‖²`.
* `measP`: the **measurement distribution** `|𝓕 Φ u|² / Z`, with `measP_nonneg` and
  `measP_sum_one` (it is a genuine probability distribution), and `measP_eq_parseval`
  giving the explicit normaliser `Z = N·∑‖Φ‖²`.
* `gaussAmp`/`measP_gauss`: the Gaussian state `amp(v) = ρ_{t}(v)` and its measurement law in
  explicit QFT char-sum (Poisson) form.
* `gaussianWeight_sq`/`sqrt_gaussianWeight`/`fourier_gaussianWeight` and the corrected,
  **proved** circuit-parameter dictionary (`dualWidthRho`, `dualWidthSqrtRho`, `gridWidthOf`).
* `tvDist` and `prob_ge_of_tvDist`: a fully general total-variation transfer tool, the honest
  mechanism by which an ε-close identity (the *flagged* remaining gap) would carry the
  `ProbOracle` end-to-end bounds to the QFT law.

**Honest scope.** We do *not* prove the finite-theta/Poisson transformation "QFT of a Gaussian is a
periodic Gaussian", nor the exact/ε-close identity between this finite register law and the
continuous `DualCosetModel` law on `ℤⁿ×ℤⁿ`, nor the `n`-dimensional product register. Those are
the flagged gaps; see the README.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG.QFT

open ZMod AddChar ComplexConjugate Finset Real
open scoped BigOperators

variable {N : ℕ} [NeZero N]

/-! ## Plancherel / Parseval for the finite QFT -/

set_option maxHeartbeats 2000000 in
/-- The complex Plancherel identity `∑ₖ conj(𝓕Φ k)·𝓕Φ k = N·∑ⱼ conj(Φ j)·Φ j`. -/
theorem parseval_C (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, conj ((𝓕 Φ) k) * (𝓕 Φ) k = (N : ℂ) * ∑ j : ZMod N, conj (Φ j) * Φ j := by
  have hdft : ∀ k, (𝓕 Φ) k = ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * Φ j := by
    intro k; rw [ZMod.dft_apply]; simp [smul_eq_mul]
  calc ∑ k : ZMod N, conj ((𝓕 Φ) k) * (𝓕 Φ) k
      = ∑ k : ZMod N, (∑ i : ZMod N, ZMod.stdAddChar (i * k) * conj (Φ i))
          * (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * Φ j) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hdft k, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg, mul_comm]
    _ = ∑ k : ZMod N, ∑ i : ZMod N, ∑ j : ZMod N,
          (ZMod.stdAddChar (i * k) * ZMod.stdAddChar (-(j * k))) * (conj (Φ i) * Φ j) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = ∑ i : ZMod N, ∑ j : ZMod N, (∑ k : ZMod N,
          ZMod.stdAddChar (i * k) * ZMod.stdAddChar (-(j * k))) * (conj (Φ i) * Φ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ i : ZMod N, ∑ j : ZMod N, (if i = j then (N : ℂ) else 0) * (conj (Φ i) * Φ j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1
        have hthis : ∀ k : ZMod N, ZMod.stdAddChar (i * k) * ZMod.stdAddChar (-(j * k))
            = ZMod.stdAddChar (k * (i - j)) := by
          intro k; rw [← AddChar.map_add_eq_mul]; congr 1; ring
        simp_rw [hthis]
        have hb := AddChar.sum_mulShift (i - j) (ZMod.isPrimitive_stdAddChar N)
        rw [hb]
        simp only [sub_eq_zero]
        split_ifs <;> simp [ZMod.card N]
    _ = (N : ℂ) * ∑ j : ZMod N, conj (Φ j) * Φ j := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; simp at h

set_option maxHeartbeats 2000000 in
/-- **Parseval for the finite QFT:** `∑ₖ ‖𝓕 Φ k‖² = N · ∑ⱼ ‖Φ j‖²`. -/
theorem parseval (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖(𝓕 Φ) k‖ ^ 2 = (N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
  have e : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := parseval_C Φ
  simp_rw [e] at h
  exact_mod_cast h

/-! ## The normalised QFT is unitary -/

/-- The `1/√N`-normalised quantum Fourier transform on the register `ZMod N`. -/
noncomputable def qft (Φ : ZMod N → ℂ) : ZMod N → ℂ := fun u => ((Real.sqrt N : ℝ) : ℂ)⁻¹ * (𝓕 Φ) u

theorem qft_apply (Φ : ZMod N → ℂ) (u : ZMod N) :
    qft Φ u = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * (𝓕 Φ) u := rfl

/-- **Unitarity of the QFT:** it preserves the `ℓ²` norm, `∑ᵤ ‖qft Φ u‖² = ∑ⱼ ‖Φ j‖²`. -/
theorem qft_unitary (Φ : ZMod N → ℂ) :
    ∑ u : ZMod N, ‖qft Φ u‖ ^ 2 = ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsqrt : Real.sqrt N ≠ 0 := by positivity
  have hone : ∀ u : ZMod N, ‖qft Φ u‖ ^ 2 = (N : ℝ)⁻¹ * ‖(𝓕 Φ) u‖ ^ 2 := by
    intro u
    rw [qft_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hN), inv_pow, Real.sq_sqrt hN.le]
  simp_rw [hone, ← Finset.mul_sum, parseval, ← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity), one_mul]

/-! ## The measurement distribution -/

/-- The **measurement distribution** of the state `Φ`: `|𝓕 Φ u|²` normalised by its total. -/
noncomputable def measP (Φ : ZMod N → ℂ) (u : ZMod N) : ℝ :=
    ‖(𝓕 Φ) u‖ ^ 2 / ∑ k : ZMod N, ‖(𝓕 Φ) k‖ ^ 2

/-- The normaliser in closed form: `Z = N · ∑ⱼ ‖Φ j‖²`. -/
theorem measP_eq_parseval (Φ : ZMod N → ℂ) (u : ZMod N) :
    measP Φ u = ‖(𝓕 Φ) u‖ ^ 2 / ((N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2) := by
  rw [measP, parseval]

theorem measP_nonneg (Φ : ZMod N → ℂ) (u : ZMod N) : 0 ≤ measP Φ u :=
  div_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

/-- The measurement law is a genuine probability distribution (sums to `1`), whenever the state is
nonzero. -/
theorem measP_sum_one (Φ : ZMod N → ℂ) (hΦ : ∃ j, Φ j ≠ 0) :
    ∑ u : ZMod N, measP Φ u = 1 := by
  have hpos : 0 < ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
    obtain ⟨j, hj⟩ := hΦ
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨j, Finset.mem_univ j, ?_⟩
    have : (0 : ℝ) < ‖Φ j‖ := by simpa using hj
    positivity
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hZ : (0 : ℝ) < ∑ k : ZMod N, ‖(𝓕 Φ) k‖ ^ 2 := by rw [parseval]; positivity
  simp_rw [measP, ← Finset.sum_div]
  rw [div_self hZ.ne']

/-! ## The Gaussian state and its measurement law -/

/-- The Gaussian amplitude on the register: `amp(v) = ρ_t(v) = exp(-π v²/t²)` (reusing
`gaussianWeight`). With `t = s₀` this is the probability amplitude `∝ ρ`; the `√ρ` convention of
Regev uses `t = s₀·√2`. -/
noncomputable def gaussAmp (t : ℝ) (v : ZMod N) : ℂ := (gaussianWeight t (v.val : ℝ) : ℝ)

omit [NeZero N] in
theorem gaussAmp_ne_zero (t : ℝ) : ∃ v : ZMod N, gaussAmp t v ≠ 0 := by
  refine ⟨0, ?_⟩
  simp only [gaussAmp, ne_eq, Complex.ofReal_eq_zero]
  exact (gaussianWeight_pos t _).ne'

/-- **Measurement law of the Gaussian state**, in explicit QFT char-sum (Poisson) form:
`measP(amp)(u) = |∑ᵥ ρ_t(v)·stdAddChar(-(v·u))|² / (N·∑ᵥ ρ_t(v)²)`. -/
theorem measP_gauss (t : ℝ) (u : ZMod N) :
    measP (gaussAmp t) u =
      ‖∑ v : ZMod N, ZMod.stdAddChar (-(v * u)) * gaussAmp t v‖ ^ 2
        / ((N : ℝ) * ∑ v : ZMod N, ‖gaussAmp t v‖ ^ 2) := by
  rw [measP_eq_parseval, ZMod.dft_apply]
  simp [smul_eq_mul]

/-! ## Amplitude convention and the corrected circuit-parameter dictionary

**Amplitude convention, fixed explicitly** (`ρ_R(x) = gaussianWeight R x = exp(-π x²/R²)`):

* With amplitude `ρ_R` the position-domain state is `ψ = ρ_R`; its (continuous) Fourier transform
  `ψ̂` carries `ρ_{1/R}` (`fourier_gaussianWeight`, dual width `1/R`), so the measured
  `|ψ̂|²` carries `ρ_{1/R}² = ρ_{1/(√2·R)}` — dual **Gaussian** width `1/(√2·R)` on the `(1/D)ℤⁿ`
  grid (`ampRho_dual_sq`, `dualWidthRho`).
* With amplitude `√ρ_R = ρ_{√2·R}` (`sqrt_gaussianWeight`), `ψ̂` carries `ρ_{1/(√2·R)}`, so
  `|ψ̂|²` carries `ρ_{1/(√2·R)}² = ρ_{1/(2·R)}` — dual width `1/(2·R)` (`ampSqrtRho_dual_sq`,
  `dualWidthSqrtRho`).

The **grid spacing** (`P = (1/D)·I`, i.e. `gridWidthOf D = 1/D`) is kept separate from the
**Gaussian width** (set by `1/R`), as required for matching `DualCosetModel`.

*What changed from the previous dictionary.* The earlier `sigmaOf s₀ := 1/s₀` is removed: it
omitted the `√2` from squaring the dual amplitude and conflated the amplitude convention with the
measured width. The corrected widths are `dualWidthRho R = 1/(√2·R)` (amplitude `ρ_R`) and
`dualWidthSqrtRho R = 1/(2·R)` (amplitude `√ρ_R`), now backed by the proved identities below. -/

/-- `ρ_R(x)² = ρ_{R/√2}(x)`: squaring a Gaussian divides its width by `√2`. -/
theorem gaussianWeight_sq (R x : ℝ) (hR : R ≠ 0) :
    (gaussianWeight R x) ^ 2 = gaussianWeight (R / Real.sqrt 2) x := by
  rw [sq, gaussianWeight, gaussianWeight, ← Real.exp_add]
  congr 1
  have h2 : (R / Real.sqrt 2) ^ 2 = R ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [h2]; field_simp; ring

/-- `√(ρ_R(x)) = ρ_{√2·R}(x)`: the Regev `√ρ` amplitude is a Gaussian of width `√2·R`. -/
theorem sqrt_gaussianWeight (R x : ℝ) (hR : R ≠ 0) :
    Real.sqrt (gaussianWeight R x) = gaussianWeight (Real.sqrt 2 * R) x := by
  rw [gaussianWeight, gaussianWeight, ← Real.exp_half]
  congr 1
  have h2 : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [h2]; field_simp

open Complex in
/-- **Continuous dual width `1/R` (the honest link to the Fourier/Poisson machinery).** The Fourier
transform of the Gaussian amplitude `ρ_R` is `Rⁿ·ρ_{1/R}` (instantiation of `fourier_gaussian_std`),
so `ψ̂ ∝ ρ_{1/R}`. -/
theorem fourier_gaussianWeight {n : ℕ} {R : ℝ} (hR : 0 < R) (η : Euc n) :
    ∫ y : Euc n, (gaussianWeight R ‖y‖ : ℂ) * Complex.exp (-(2 * π * Complex.I * (inner ℝ η y : ℂ)))
      = ((R ^ n : ℝ) : ℂ) * (gaussianWeight (1 / R) ‖η‖ : ℂ) := by
  have hintegrand : ∀ y : Euc n,
      (gaussianWeight R ‖y‖ : ℂ) * Complex.exp (-(2 * π * Complex.I * (inner ℝ η y : ℂ)))
        = Complex.exp (-((π / R ^ 2 : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2
            + (-(2 * π * Complex.I)) * (inner ℝ η y : ℂ)) := by
    intro y
    rw [gaussianWeight, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [hintegrand]
  rw [fourier_gaussian_std hR η, gaussianWeight_inv R ‖η‖ hR.ne']
  push_cast; ring

/-- Dual (measurement-domain) Gaussian width for amplitude `ρ_R`: `1/(√2·R)`. -/
noncomputable def dualWidthRho (R : ℝ) : ℝ := 1 / (Real.sqrt 2 * R)
/-- Dual (measurement-domain) Gaussian width for amplitude `√ρ_R = ρ_{√2·R}`: `1/(2·R)`. -/
noncomputable def dualWidthSqrtRho (R : ℝ) : ℝ := 1 / (2 * R)
/-- Grid width of the fine perturbation on `(1/D)ℤⁿ`: `s = 1/D` (separate from the Gaussian width). -/
noncomputable def gridWidthOf (D : ℕ) : ℝ := (D : ℝ)⁻¹

/-- **Proved width relation, amplitude `ρ_R`:** `|ψ̂|² = ρ_{1/R}² = ρ_{dualWidthRho R}`. -/
theorem ampRho_dual_sq (R x : ℝ) (hR : R ≠ 0) :
    (gaussianWeight (1 / R) x) ^ 2 = gaussianWeight (dualWidthRho R) x := by
  rw [gaussianWeight_sq (1 / R) x (one_div_ne_zero hR), dualWidthRho]
  congr 1
  rw [one_div, one_div, div_eq_mul_inv, mul_inv, mul_comm]

/-- **Proved width relation, amplitude `√ρ_R`:** `|ψ̂|² = ρ_{1/(√2R)}² = ρ_{dualWidthSqrtRho R}`. -/
theorem ampSqrtRho_dual_sq (R x : ℝ) (hR : R ≠ 0) :
    (gaussianWeight (1 / (Real.sqrt 2 * R)) x) ^ 2 = gaussianWeight (dualWidthSqrtRho R) x := by
  rw [gaussianWeight_sq (1 / (Real.sqrt 2 * R)) x (one_div_ne_zero (by positivity)),
    dualWidthSqrtRho]
  congr 1
  rw [div_div]
  congr 1
  rw [mul_assoc, mul_comm R, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]

theorem gridWidthOf_mul {D : ℕ} (hD : D ≠ 0) : gridWidthOf D * (D : ℝ) = 1 := by
  rw [gridWidthOf, inv_mul_cancel₀ (by exact_mod_cast hD)]

/-! ## A total-variation transfer tool

The honest mechanism to carry the `ProbOracle` end-to-end bounds (`regev_prob_recover`,
`regev_prob_recover_union`) to the QFT measurement law: once an ε-close identity between the two
laws is established (the flagged gap), the loss in any event probability is at most the
total-variation distance. -/

/-- Total-variation (`½ · ℓ¹`) distance between two real distributions on a `Fintype`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
    (∑ a, |p a - q a|) / 2

theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ tvDist p q :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

/-- **TV transfer:** for distributions `p, q` summing to `1`, every event probability under `q`
is within `tvDist p q` of its probability under `p`. This is the generic step that would transport
a lower bound on a recovery event from `p` (the `DualCosetModel` law) to `q` (the QFT law). -/
theorem prob_ge_of_tvDist {α : Type*} [Fintype α] [DecidableEq α] (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (E : Finset α) :
    ∑ a ∈ E, q a ≥ (∑ a ∈ E, p a) - tvDist p q := by
  have key : (∑ a ∈ E, p a) - (∑ a ∈ E, q a) ≤ tvDist p q := by
    have hd : (∑ a ∈ E, p a) - (∑ a ∈ E, q a) = ∑ a ∈ E, (p a - q a) := by
      rw [Finset.sum_sub_distrib]
    have hEq : (∑ a ∈ E, (p a - q a)) = ∑ a ∈ Eᶜ, (q a - p a) := by
      have hc : (∑ a ∈ E, (p a - q a)) + ∑ a ∈ Eᶜ, (p a - q a) = 0 := by
        rw [Finset.sum_add_sum_compl E (fun a => p a - q a), Finset.sum_sub_distrib, hp, hq]; ring
      have hz : (∑ a ∈ Eᶜ, (q a - p a)) + ∑ a ∈ Eᶜ, (p a - q a) = 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero (fun a _ => by ring)
      linarith
    have b1 : (∑ a ∈ E, (p a - q a)) ≤ ∑ a ∈ E, |p a - q a| :=
      Finset.sum_le_sum (fun a _ => le_abs_self _)
    have b2 : (∑ a ∈ Eᶜ, (q a - p a)) ≤ ∑ a ∈ Eᶜ, |p a - q a| := by
      refine (Finset.sum_le_sum (fun a _ => le_abs_self _)).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun a _ => abs_sub_comm _ _)
    have htot : (∑ a ∈ E, |p a - q a|) + ∑ a ∈ Eᶜ, |p a - q a| = ∑ a, |p a - q a| :=
      Finset.sum_add_sum_compl E (fun a => |p a - q a|)
    rw [hd, tvDist]
    linarith [b1, b2, htot, hEq]
  linarith [key]


/-! ## n-dimensional register `(ZMod D)ⁿ = Fin n → ZMod D` (tensor-product DFT)

Lift of `qft`, `qft_unitary`, `measP`, `measP_gauss` to the product register via product characters
`∏ᵢ stdAddChar(·)` and product Parseval. -/

section NDim

variable {n D : ℕ} [NeZero D]

/-- Product-character orthogonality: `∑ᵤ ∏ᵢ χ(wᵢuᵢ)·χ(−vᵢuᵢ) = D^n·[w = v]`. -/
theorem prod_ortho (w v : Fin n → ZMod D) :
    ∑ u : Fin n → ZMod D, ∏ i, (ZMod.stdAddChar (w i * u i) * ZMod.stdAddChar (-(v i * u i)))
      = if w = v then (D : ℂ) ^ n else 0 := by
  have hcomb : ∀ (u : Fin n → ZMod D) (i : Fin n),
      ZMod.stdAddChar (w i * u i) * ZMod.stdAddChar (-(v i * u i))
        = ZMod.stdAddChar (u i * (w i - v i)) := by
    intro u i; rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hcomb]
  have key := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod D)))
    (fun i x => ZMod.stdAddChar (x * (w i - v i)))
  rw [Fintype.piFinset_univ] at key
  rw [← key]
  have hfac : ∀ i : Fin n, (∑ x : ZMod D, ZMod.stdAddChar (x * (w i - v i)))
      = if w i = v i then (D : ℂ) else 0 := by
    intro i
    rw [AddChar.sum_mulShift (w i - v i) (ZMod.isPrimitive_stdAddChar D)]
    simp only [sub_eq_zero]
    split_ifs <;> simp [ZMod.card D]
  simp_rw [hfac]
  by_cases h : w = v
  · subst h; simp [Finset.prod_const, Finset.card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hz : ∏ i, (if w i = v i then (D : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hz]; simp [h]

/-- The **tensor-product (n-dimensional) DFT** on the register `Fin n → ZMod D`. -/
noncomputable def dftN (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) : ℂ :=
    ∑ v : Fin n → ZMod D, (∏ i, ZMod.stdAddChar (-(v i * u i))) * Ψ v

theorem dftN_apply (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    dftN Ψ u = ∑ v : Fin n → ZMod D, (∏ i, ZMod.stdAddChar (-(v i * u i))) * Ψ v := rfl

set_option maxHeartbeats 4000000 in
/-- Complex product-Plancherel: `∑ᵤ conj(dftN Ψ u)·dftN Ψ u = D^n·∑ᵥ conj(Ψ v)·Ψ v`. -/
theorem parsevalN_C (Ψ : (Fin n → ZMod D) → ℂ) :
    ∑ u : Fin n → ZMod D, conj (dftN Ψ u) * dftN Ψ u
      = (D : ℂ) ^ n * ∑ v : Fin n → ZMod D, conj (Ψ v) * Ψ v := by
  calc ∑ u : Fin n → ZMod D, conj (dftN Ψ u) * dftN Ψ u
      = ∑ u : Fin n → ZMod D,
          (∑ w : Fin n → ZMod D, (∏ i, ZMod.stdAddChar (w i * u i)) * conj (Ψ w))
            * (∑ v : Fin n → ZMod D, (∏ i, ZMod.stdAddChar (-(v i * u i))) * Ψ v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [dftN_apply, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [← AddChar.map_neg_eq_conj, neg_neg]
    _ = ∑ u : Fin n → ZMod D, ∑ w : Fin n → ZMod D, ∑ v : Fin n → ZMod D,
          ((∏ i, ZMod.stdAddChar (w i * u i)) * (∏ i, ZMod.stdAddChar (-(v i * u i))))
            * (conj (Ψ w) * Ψ v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        refine Finset.sum_congr rfl (fun v _ => ?_)
        ring
    _ = ∑ w : Fin n → ZMod D, ∑ v : Fin n → ZMod D,
          (∑ u : Fin n → ZMod D,
            (∏ i, ZMod.stdAddChar (w i * u i)) * (∏ i, ZMod.stdAddChar (-(v i * u i))))
            * (conj (Ψ w) * Ψ v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ w : Fin n → ZMod D, ∑ v : Fin n → ZMod D,
          (if w = v then (D : ℂ) ^ n else 0) * (conj (Ψ w) * Ψ v) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        refine Finset.sum_congr rfl (fun v _ => ?_)
        congr 1
        rw [← prod_ortho w v]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.prod_mul_distrib]
    _ = (D : ℂ) ^ n * ∑ v : Fin n → ZMod D, conj (Ψ v) * Ψ v := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hwv; simp [hwv]
        · intro h; simp at h

set_option maxHeartbeats 4000000 in
/-- **Product Parseval:** `∑ᵤ ‖dftN Ψ u‖² = D^n·∑ᵥ ‖Ψ v‖²`. -/
theorem parsevalN (Ψ : (Fin n → ZMod D) → ℂ) :
    ∑ u : Fin n → ZMod D, ‖dftN Ψ u‖ ^ 2 = (D : ℝ) ^ n * ∑ v : Fin n → ZMod D, ‖Ψ v‖ ^ 2 := by
  have e : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := parsevalN_C Ψ
  simp_rw [e] at h
  exact_mod_cast h

/-- The `1/√(D^n)`-normalised n-dimensional QFT. -/
noncomputable def qftN (Ψ : (Fin n → ZMod D) → ℂ) : (Fin n → ZMod D) → ℂ :=
    fun u => ((Real.sqrt ((D : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * dftN Ψ u

theorem qftN_apply (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    qftN Ψ u = ((Real.sqrt ((D : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * dftN Ψ u := rfl

/-- **Unitarity of the n-dimensional QFT:** `∑ᵤ ‖qftN Ψ u‖² = ∑ᵥ ‖Ψ v‖²`. -/
theorem qftN_unitary (Ψ : (Fin n → ZMod D) → ℂ) :
    ∑ u : Fin n → ZMod D, ‖qftN Ψ u‖ ^ 2 = ∑ v : Fin n → ZMod D, ‖Ψ v‖ ^ 2 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hDn : (0 : ℝ) < (D : ℝ) ^ n := by positivity
  have hone : ∀ u : Fin n → ZMod D, ‖qftN Ψ u‖ ^ 2 = ((D : ℝ) ^ n)⁻¹ * ‖dftN Ψ u‖ ^ 2 := by
    intro u
    rw [qftN_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hDn), inv_pow, Real.sq_sqrt hDn.le]
  simp_rw [hone, ← Finset.mul_sum, parsevalN, ← mul_assoc]
  rw [inv_mul_cancel₀ hDn.ne', one_mul]

/-- The **n-dimensional measurement distribution**. -/
noncomputable def measPn (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) : ℝ :=
    ‖dftN Ψ u‖ ^ 2 / ∑ k : Fin n → ZMod D, ‖dftN Ψ k‖ ^ 2

theorem measPn_eq_parseval (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    measPn Ψ u = ‖dftN Ψ u‖ ^ 2 / ((D : ℝ) ^ n * ∑ v : Fin n → ZMod D, ‖Ψ v‖ ^ 2) := by
  rw [measPn, parsevalN]

theorem measPn_nonneg (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) : 0 ≤ measPn Ψ u :=
  div_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

theorem measPn_sum_one (Ψ : (Fin n → ZMod D) → ℂ) (hΨ : ∃ v, Ψ v ≠ 0) :
    ∑ u : Fin n → ZMod D, measPn Ψ u = 1 := by
  have hpos : 0 < ∑ v : Fin n → ZMod D, ‖Ψ v‖ ^ 2 := by
    obtain ⟨v, hv⟩ := hΨ
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨v, Finset.mem_univ v, ?_⟩
    have : (0 : ℝ) < ‖Ψ v‖ := by simpa using hv
    positivity
  have hDn : (0 : ℝ) < (D : ℝ) ^ n := by
    have : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    positivity
  have hZ : (0 : ℝ) < ∑ k : Fin n → ZMod D, ‖dftN Ψ k‖ ^ 2 := by rw [parsevalN]; positivity
  simp_rw [measPn, ← Finset.sum_div]
  rw [div_self hZ.ne']

/-- The **n-dimensional Gaussian state** `∏ᵢ ρ_t(vᵢ)` (= `ρ_t(v)` on the integer vector `v`). -/
noncomputable def gaussAmpN (t : ℝ) (v : Fin n → ZMod D) : ℂ := ∏ i, gaussAmp t (v i)

omit [NeZero D] in
theorem gaussAmpN_ne_zero (t : ℝ) : ∃ v : Fin n → ZMod D, gaussAmpN t v ≠ 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simp only [gaussAmpN, gaussAmp, ne_eq, Finset.prod_eq_zero_iff, not_exists, not_and]
  intro i _
  simp only [Complex.ofReal_eq_zero]
  exact (gaussianWeight_pos t _).ne'

/-- **n-dimensional Gaussian measurement law** in explicit product-char (Poisson) form. -/
theorem measPn_gauss (t : ℝ) (u : Fin n → ZMod D) :
    measPn (gaussAmpN t) u =
      ‖∑ v : Fin n → ZMod D, (∏ i, ZMod.stdAddChar (-(v i * u i))) * gaussAmpN t v‖ ^ 2
        / ((D : ℝ) ^ n * ∑ v : Fin n → ZMod D, ‖gaussAmpN t v‖ ^ 2) := by
  rw [measPn_eq_parseval, dftN_apply]

end NDim


/-! ## Step 3: product TV subadditivity, the coupling map, and the transfer

The `DualCosetModel` law lives on `ℤⁿ×ℤⁿ` while `measP`/`measPn` lives on the finite register.
The honest comparison is on a common finite space, reached by the **coupling map** `f` that sends a
register outcome `u` to its sample residue `u/D (mod ℤⁿ)` (`pushforward`). `tvDist_pushforward_le`
is the data-processing inequality (the map cannot increase TV), `tvDist_prod_le` is the K-fold
product subadditivity (`TV(⊗ᴷ) ≤ K·δ`), and `qft_recover_transfer` carries a `DualCosetModel`-style
lower bound `C` to the QFT law with loss `K·δ`, via `prob_ge_of_tvDist`. -/

section Transfer

variable {α : Type*} [Fintype α]

/-- `∑ᵤ ∏ₖ q(uₖ) = (∑ q)ᴷ = 1` for a probability vector `q`. -/
theorem sum_prod_eq_one (q : α → ℝ) (hq : ∑ a, q a = 1) (K : ℕ) :
    ∑ u : Fin K → α, ∏ k, q (u k) = 1 := by
  have key := Finset.prod_univ_sum (fun _ : Fin K => (univ : Finset α)) (fun _ a => q a)
  rw [Fintype.piFinset_univ] at key
  rw [← key]; simp [hq]

/-- **`ℓ¹` product subadditivity:** `∑ᵤ |∏ₖ p(uₖ) − ∏ₖ q(uₖ)| ≤ K·∑ₐ |p a − q a|`. -/
theorem l1_prod_le (p q : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (K : ℕ) :
    ∑ u : Fin K → α, |(∏ k, p (u k)) - ∏ k, q (u k)| ≤ (K : ℝ) * ∑ a, |p a - q a| := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : ∑ u : Fin (K+1) → α, |(∏ k, p (u k)) - ∏ k, q (u k)|
        = ∑ a : α, ∑ u' : Fin K → α,
            |p a * (∏ k, p (u' k)) - q a * (∏ k, q (u' k))| := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (K+1) => α))
            (fun u => |(∏ k, p (u k)) - ∏ k, q (u k)|)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u' _ => ?_))
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hsplit]
    have hterm : ∀ (a : α) (u' : Fin K → α),
        |p a * (∏ k, p (u' k)) - q a * (∏ k, q (u' k))|
          ≤ p a * |(∏ k, p (u' k)) - ∏ k, q (u' k)| + |p a - q a| * (∏ k, q (u' k)) := by
      intro a u'
      have hrw : p a * (∏ k, p (u' k)) - q a * (∏ k, q (u' k))
          = p a * ((∏ k, p (u' k)) - ∏ k, q (u' k)) + (p a - q a) * (∏ k, q (u' k)) := by ring
      rw [hrw]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hp0 a),
        abs_of_nonneg (Finset.prod_nonneg (fun k _ => hq0 (u' k)))]
    calc ∑ a : α, ∑ u' : Fin K → α, |p a * (∏ k, p (u' k)) - q a * (∏ k, q (u' k))|
        ≤ ∑ a : α, ∑ u' : Fin K → α,
            (p a * |(∏ k, p (u' k)) - ∏ k, q (u' k)| + |p a - q a| * (∏ k, q (u' k))) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun u' _ => hterm a u'))
      _ = (∑ a, p a) * (∑ u' : Fin K → α, |(∏ k, p (u' k)) - ∏ k, q (u' k)|)
            + (∑ a, |p a - q a|) * (∑ u' : Fin K → α, ∏ k, q (u' k)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 1 * ((K : ℝ) * ∑ a, |p a - q a|) + (∑ a, |p a - q a|) * 1 := by
          rw [hp, sum_prod_eq_one q hq K]; gcongr
      _ = ((K + 1 : ℕ) : ℝ) * ∑ a, |p a - q a| := by push_cast; ring

/-- **K-fold product TV subadditivity:** `TV(⊗ᴷp, ⊗ᴷq) ≤ K·TV(p,q)`. -/
theorem tvDist_prod_le (p q : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (K : ℕ) :
    tvDist (fun u : Fin K → α => ∏ k, p (u k)) (fun u => ∏ k, q (u k))
      ≤ (K : ℝ) * tvDist p q := by
  have h := l1_prod_le p q hp0 hq0 hp hq K
  rw [tvDist, tvDist, ← mul_div_assoc]
  linarith [h]

/-! ### The coupling / pushforward map -/

/-- Pushforward of a distribution `p` on `α` along `f : α → β`:
`(pushforward p f) b = ∑_{a : f a = b} p a`. (Instantiate `f` as `u ↦ u/D (mod ℤⁿ)`.) -/
noncomputable def pushforward {β : Type*} [Fintype β] [DecidableEq β]
    (p : α → ℝ) (f : α → β) (b : β) : ℝ :=
    ∑ a ∈ univ.filter (fun a => f a = b), p a

/-- The pushforward preserves total mass: `∑_b (pushforward p f) b = ∑_a p a`. -/
theorem pushforward_sum {β : Type*} [Fintype β] [DecidableEq β] (p : α → ℝ) (f : α → β) :
    ∑ b, pushforward p f b = ∑ a, p a := by
  simp only [pushforward]
  exact Finset.sum_fiberwise univ f p

theorem pushforward_sum_one {β : Type*} [Fintype β] [DecidableEq β] (p : α → ℝ) (f : α → β)
    (hp : ∑ a, p a = 1) : ∑ b, pushforward p f b = 1 := by
  rw [pushforward_sum, hp]

/-- **Event probabilities transfer through the map:** the pushforward mass of an event `E ⊆ β`
equals the original mass of its preimage. -/
theorem pushforward_event {β : Type*} [Fintype β] [DecidableEq β] (p : α → ℝ) (f : α → β)
    (E : Finset β) :
    ∑ b ∈ E, pushforward p f b = ∑ a ∈ univ.filter (fun a => f a ∈ E), p a := by
  simp only [pushforward]
  exact Finset.sum_fiberwise_eq_sum_filter univ E f p

/-- **Data-processing inequality:** a deterministic map cannot increase total-variation distance. -/
theorem tvDist_pushforward_le {β : Type*} [Fintype β] [DecidableEq β] (p q : α → ℝ) (f : α → β) :
    tvDist (pushforward p f) (pushforward q f) ≤ tvDist p q := by
  rw [tvDist, tvDist]
  have hle : ∑ b, |pushforward p f b - pushforward q f b| ≤ ∑ a, |p a - q a| := by
    calc ∑ b, |pushforward p f b - pushforward q f b|
        ≤ ∑ b, ∑ a ∈ univ.filter (fun a => f a = b), |p a - q a| := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          rw [pushforward, pushforward, ← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, |p a - q a| := Finset.sum_fiberwise univ f (fun a => |p a - q a|)
  linarith [hle]

/-! ### The transfer into recovery bounds -/

/-- **Transfer of a recovery lower bound to the QFT law.** If the reference (DualCosetModel) K-fold
product law `⊗ᴷp` assigns probability `≥ C` to a recovery event `E`, then the QFT K-fold product
law `⊗ᴷq` assigns it `≥ C − K·δ`, where `δ = TV(p,q)` is the single-sample TV distance. This is the
vehicle carrying `regev_prob_recover`/`regev_prob_recover_union` to the QFT law. -/
theorem qft_recover_transfer [DecidableEq α] (p q : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (K : ℕ) (E : Finset (Fin K → α))
    {C : ℝ} (hC : C ≤ ∑ u ∈ E, ∏ k, p (u k)) :
    ∑ u ∈ E, ∏ k, q (u k) ≥ C - (K : ℝ) * tvDist p q := by
  have hP1 : ∑ u : Fin K → α, (∏ k, p (u k)) = 1 := sum_prod_eq_one p hp K
  have hQ1 : ∑ u : Fin K → α, (∏ k, q (u k)) = 1 := sum_prod_eq_one q hq K
  have htrans := prob_ge_of_tvDist (fun u : Fin K → α => ∏ k, p (u k))
    (fun u => ∏ k, q (u k)) hP1 hQ1 E
  have hsub := tvDist_prod_le p q hp0 hq0 hp hq K
  calc ∑ u ∈ E, ∏ k, q (u k)
      ≥ (∑ u ∈ E, ∏ k, p (u k))
          - tvDist (fun u : Fin K → α => ∏ k, p (u k)) (fun u => ∏ k, q (u k)) := htrans
    _ ≥ C - (K : ℝ) * tvDist p q := by linarith

end Transfer

end QWEEG.QFT
