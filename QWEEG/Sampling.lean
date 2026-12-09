module

public import QWEEG.SuccessProbability

/-!
# QWEEG.Sampling — M5 (part 2): discrete-Gaussian layer + discharge of `GoodSample`

This is the genuine analytic frontier (SCOPING.md §4/§5/§7). mathlib does **not** have the
discrete Gaussian over a lattice `ρ_s(L)`, the smoothing parameter `η_ε(L)`, or Banaszczyk
transference. So we proceed honestly:

* We define a faithful `GoodSample` notion — **closeness to a dual-lattice coset** — and prove the
  elementary facts about it (membership ⇒ close, monotonicity in `δ`).
* We carry the hard analytic facts (Gaussian mass, smoothing bound, Banaszczyk tail) as **fields of
  structures** (`DiscreteGaussianModel`, `SamplingModel`), never as `axiom`s, and prove the
  elementary consequences that are actually true (`gaussianWeight` positive and `≤ 1`).
* The **discharge theorem** shows: *from the sampling model's analytic field* (the Banaszczyk-type
  closeness guarantee), the `GoodSample` predicate used by M3/M4 holds. The remaining research gap is
  exactly those named hypotheses — nothing more is hidden.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open scoped BigOperators

/-! ## Faithful `GoodSample`: closeness to a dual-lattice coset -/

/-- A vector `v` is a good sample at radius `δ` if it lies within `δ` of the dual-lattice coset set
`D` (Regev/EG: the quantum output is close to a coset of `L*/ℤ^d`). -/
def CloseToCoset {V : Type*} [SeminormedAddCommGroup V] (D : Set V) (δ : ℝ) (v : V) : Prop :=
  ∃ c ∈ D, ‖v - c‖ ≤ δ

theorem closeToCoset_of_mem {V : Type*} [SeminormedAddCommGroup V] {D : Set V} {δ : ℝ}
    (hδ : 0 ≤ δ) {v : V} (hv : v ∈ D) : CloseToCoset D δ v :=
  ⟨v, hv, by simpa using hδ⟩

theorem closeToCoset_mono {V : Type*} [SeminormedAddCommGroup V] {D : Set V} {δ δ' : ℝ}
    (h : δ ≤ δ') {v : V} (hv : CloseToCoset D δ v) : CloseToCoset D δ' v := by
  obtain ⟨c, hc, hdist⟩ := hv
  exact ⟨c, hc, le_trans hdist h⟩

/-! ## Discrete-Gaussian layer as typed hypotheses -/

/-- The (continuous) Gaussian weight `ρ_s(r) = exp(-π r² / s²)` of a point at distance `r`. We can
prove its elementary properties; the *lattice sum* `ρ_s(L) = ∑_{x∈L} ρ_s(‖x‖)` and its analytic
bounds are carried as hypotheses in `DiscreteGaussianModel`. -/
noncomputable def gaussianWeight (s r : ℝ) : ℝ := Real.exp (-Real.pi * r ^ 2 / s ^ 2)

theorem gaussianWeight_pos (s r : ℝ) : 0 < gaussianWeight s r := Real.exp_pos _

theorem gaussianWeight_le_one (s r : ℝ) : gaussianWeight s r ≤ 1 := by
  unfold gaussianWeight
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ Real.pi * r ^ 2 / s ^ 2 := by positivity
  have h2 : -Real.pi * r ^ 2 / s ^ 2 = -(Real.pi * r ^ 2 / s ^ 2) := by ring
  rw [h2]; linarith

/-- The discrete-Gaussian analytic layer, as **typed hypotheses** (the genuine mathlib gap):
Gaussian width `s`, total mass `ρ_s(L) = rho`, smoothing error `ε`, smoothing parameter `η_ε(L)`,
and the smoothing inequality `η_ε ≤ s`. All are fields, never `axiom`s. -/
structure DiscreteGaussianModel where
  /-- Gaussian width. -/
  s : ℝ
  s_pos : 0 < s
  /-- Discrete Gaussian mass `ρ_s(L)` (the sum over the lattice; carried, not computed). -/
  rho : ℝ
  rho_pos : 0 < rho
  /-- Smoothing error parameter `ε`. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- Smoothing parameter `η_ε(L)` (carried; its existence/value is the analytic gap). -/
  eta : ℝ
  eta_nonneg : 0 ≤ eta
  /-- Smoothing hypothesis: the width is above the smoothing parameter. -/
  smoothing : eta ≤ s

namespace DiscreteGaussianModel

variable (DG : DiscreteGaussianModel)

theorem rho_ne_zero : DG.rho ≠ 0 := ne_of_gt DG.rho_pos

/-- Above the smoothing parameter the width is positive (elementary consequence). -/
theorem eta_lt_or_eq_le : DG.eta ≤ DG.s := DG.smoothing

end DiscreteGaussianModel

/-! ## The sampling model and the discharge theorem -/

/-- The quantum sampling model with its Banaszczyk-type guarantee carried as a **field**. `sampled v`
means "the quantum stage produced `v`"; `close` is the analytic hypothesis that any produced sample
lies within `δ` of the dual-lattice coset set `dualCoset`. -/
structure SamplingModel (V : Type*) [SeminormedAddCommGroup V] where
  /-- The dual-lattice coset set `L*/ℤ^d` (as a set of representatives). -/
  dualCoset : Set V
  /-- Sampling radius. -/
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  /-- The analytic layer backing the radius `δ`. -/
  gaussian : DiscreteGaussianModel
  /-- Which vectors the quantum stage can produce. -/
  sampled : V → Prop
  /-- **Banaszczyk-type tail guarantee (the genuine analytic gap), as a field.** Every produced
  sample is within `δ` of a dual-lattice coset. -/
  close : ∀ v, sampled v → CloseToCoset dualCoset δ v

namespace SamplingModel

variable {V : Type*} [SeminormedAddCommGroup V] (M : SamplingModel V)

/-- The faithful good-sample predicate induced by the model. -/
def goodPredicate : V → Prop := fun v => CloseToCoset M.dualCoset M.δ v

/-- The M0/M3/M4 `QuantumOutputModel` whose `GoodSample` is the faithful closeness predicate. -/
def toQuantumOutputModel : QuantumOutputModel V where
  GoodSample := M.goodPredicate
  δ := M.δ

/-- **Discharge theorem.** From the sampling model's analytic `close` field, every produced sample
satisfies the `GoodSample` predicate of the induced `QuantumOutputModel`. The only hypothesis used
is the named Banaszczyk-type field — the remaining analytic frontier is isolated there. -/
theorem goodSample_of_sampling (v : V) (hv : M.sampled v) :
    (M.toQuantumOutputModel).GoodSample v :=
  M.close v hv

end SamplingModel

/-- **Bridge to the M3/M4 structural proxy.** On `ℤ`-vectors, the downstream `GoodSample` proxy is
`v (xIdx n) = 1`. Given the faithful discharge *and* an explicit decoding/rounding hypothesis
`hdecode` (closeness-to-coset ⇒ the structured `x`-exponent rounds to `1`), the proxy used by
`modelOf` in M4 holds. `hdecode` is the remaining (named) rounding gap — not an `axiom`. -/
theorem proxy_of_sampling {n : ℕ} (M : SamplingModel (Fin (n + 2) → ℤ))
    (v : Fin (n + 2) → ℤ) (hv : M.sampled v)
    (hdecode : ∀ w, CloseToCoset M.dualCoset M.δ w → w (xIdx n) = 1) :
    (modelOf n).GoodSample v :=
  hdecode v (M.goodSample_of_sampling v hv)

end QWEEG
