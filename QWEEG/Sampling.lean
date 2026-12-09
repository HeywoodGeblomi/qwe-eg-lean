module

public import QWEEG.SuccessProbability
public import QWEEG.DiscreteGaussian

/-!
# QWEEG.Sampling — discrete-Gaussian layer + discharge of `GoodSample` (M5, frontier-updated)

The faithful `GoodSample` notion (closeness to a dual-lattice coset) and the discharge of the
M3/M4 `GoodSample` predicate from a `SamplingModel`. Frontier update: the discrete-Gaussian data is
now the **proved** `rhoSum`/`smoothingParam` from `QWEEG.DiscreteGaussian` (so `ρ_s(L) > 0` and
`η_ε ≥ 0` are theorems, not fields); only summability and the Banaszczyk-type closeness remain named.

**Update (rounding + Banaszczyk):** `hdecode` is discharged in `QWEEG.Rounding`
(`hdecode_of_structured`, `proxy_of_sampling_structured`), and `close` is a theorem for the
Gaussian-error model in `QWEEG.Banaszczyk` (`GaussianSamplingModel.toSamplingModel`,
`goodProb_ge`). The general structure below is kept for backward compatibility.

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

/-! ## Discrete-Gaussian layer — now concrete (`rho`/`eta` are proved, not opaque) -/

/-- The discrete-Gaussian analytic layer. Frontier update: instead of opaque reals, it carries the
lattice-point norms `pts`, the width `s`, a **summability** hypothesis, a distinguished point `zero`
(the lattice origin), and the error `eps`. The mass `ρ_s(L)` and smoothing `η_ε` are then **defined**
(`rho`, `eta`) and their basic laws are **proved** (`rho_pos`, `eta_nonneg`). -/
structure DiscreteGaussianModel (ι : Type*) where
  /-- Norms of the lattice points. -/
  pts : ι → ℝ
  /-- Gaussian width. -/
  s : ℝ
  s_pos : 0 < s
  /-- Summability of the Gaussian weights (proved for finite `ι` via `rhoSum_summable_of_fintype`;
  a named hypothesis for the full infinite lattice — the residual analytic gap). -/
  summable : Summable (fun i => gaussianWeight s (pts i))
  /-- A distinguished lattice point (the origin), witnessing `ρ_s(L) > 0`. -/
  zero : ι
  /-- Smoothing error parameter `ε`. -/
  eps : ℝ
  eps_pos : 0 < eps

namespace DiscreteGaussianModel

variable {ι : Type*} (DG : DiscreteGaussianModel ι)

/-- The discrete Gaussian mass `ρ_s(L)`, now **defined** as `rhoSum` (not an opaque field). -/
noncomputable def rho : ℝ := rhoSum DG.s DG.pts

/-- The smoothing parameter `η_ε`, now **defined** as `smoothingParam` (not an opaque field). -/
noncomputable def eta : ℝ := smoothingParam DG.pts DG.eps

/-- `ρ_s(L) ≥ 0`, proved. -/
theorem rho_nonneg : 0 ≤ DG.rho := rhoSum_nonneg DG.s DG.pts

/-- **`ρ_s(L) > 0`, proved** from summability + the origin (previously an assumed field). -/
theorem rho_pos : 0 < DG.rho := rhoSum_pos DG.s DG.pts DG.summable DG.zero

theorem rho_ne_zero : DG.rho ≠ 0 := ne_of_gt DG.rho_pos

/-- `η_ε ≥ 0`, proved (previously an assumed field). -/
theorem eta_nonneg : 0 ≤ DG.eta := smoothingParam_nonneg DG.pts DG.eps

end DiscreteGaussianModel

/-! ## The sampling model and the discharge theorem -/

/-- The quantum sampling model with its Banaszczyk-type guarantee carried as a **field**. `sampled v`
means "the quantum stage produced `v`"; `close` is the analytic hypothesis that any produced sample
lies within `δ` of the dual-lattice coset set `dualCoset`. -/
structure SamplingModel (V : Type*) [SeminormedAddCommGroup V] (ι : Type*) where
  /-- The dual-lattice coset set `L*/ℤ^d` (as a set of representatives). -/
  dualCoset : Set V
  /-- Sampling radius. -/
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  /-- The (now concrete) discrete-Gaussian layer backing the radius `δ`. -/
  gaussian : DiscreteGaussianModel ι
  /-- Which vectors the quantum stage can produce. -/
  sampled : V → Prop
  /-- **Banaszczyk-type tail guarantee (the genuine analytic gap), as a field.** Every produced
  sample is within `δ` of a dual-lattice coset. -/
  close : ∀ v, sampled v → CloseToCoset dualCoset δ v

namespace SamplingModel

variable {V : Type*} [SeminormedAddCommGroup V] {ι : Type*} (M : SamplingModel V ι)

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
theorem proxy_of_sampling {n : ℕ} {ι : Type*} (M : SamplingModel (Fin (n + 2) → ℤ) ι)
    (v : Fin (n + 2) → ℤ) (hv : M.sampled v)
    (hdecode : ∀ w, CloseToCoset M.dualCoset M.δ w → w (xIdx n) = 1) :
    (modelOf n).GoodSample v :=
  hdecode v (M.goodSample_of_sampling v hv)

end QWEEG
