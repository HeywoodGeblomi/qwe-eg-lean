module

public import QWEEG.LatticeGaussian

/-!
# QWEEG.LatticeSampling — the probabilistic sampling layer over a general lattice

The error of a quantum sample is a discrete Gaussian over a lattice coset `L + c`, where
`L = φ(ℤⁿ)` is any `GLattice` (in particular `GLattice.ofEquiv B`, i.e. `L = B·ℤⁿ`).

**General layer (`GLattice` / `LatticeSamplingModel`).**
* `GLattice.cosetProb L s c S` : probability under `D_{L+c,s}` of a set `S ⊆ ℤⁿ` of lattice indices
  (index `z` ↦ error `φ z + c`). `cosetProb_univ`, `cosetProb_mono`, `cosetProb_nonneg`.
* `GLattice.cosetProb_not_far_ge` : `Pr_{D_{L+c,s}}[‖e‖ ≤ √n·s] ≥ 1 − 2⁻ⁿ·ρ_s(L)/ρ_s(L+c)`
  (from `GLattice.banaszczyk_coset`); `..._zero` (centered, `≥ 1 − 2⁻ⁿ`), `..._of_mem` (`c ∈ L`),
  `..._of_mass_ge` (given `ρ_s(L+c) ≥ β·ρ_s(L)`, `≥ 1 − 2⁻ⁿ/β`).
* `LatticeSamplingModel E n` : sample `= center + (φ z + shift)`, `z ∼ D_{L+shift,s}`;
  `goodProb_ge`, `goodProb_ge_of_shift_zero`, `goodProb_ge_of_shift_mem`, `goodProb_ge_of_mass_ge`,
  `toSamplingModel` (the `close` field is proved), `sampled_prob_ge`, and the decoder-generic
  `prob_ge_of_decode` (any predicate implied by closeness, e.g. a rounding/decoding step).

**ℤⁿ layer (unchanged names, now corollaries).** `gaussProb n s S` is the specialization
`(GLattice.std n).cosetProb s 0 S` with `GLattice.std n = GLattice.ofEquiv (refl)`
(`gaussProb_eq_cosetProb`), and `gaussProb_not_far_ge` is derived from the general bound.
`GaussianSamplingModel`, `goodProb_ge`, `toSamplingModel`, `sampled_prob_ge`, `proxy_prob_ge` keep
their statements and the current integer-error regime (`√(n+2)·s < 1`).

**The shift ratio.** For a non-lattice shift `c`, `ρ_s(L+c) ≤ ρ_s(L)`, so the bound carries the
factor `ρ_s(L)/ρ_s(L+c) ≥ 1`. Removing it needs a smoothing-parameter lower bound
`ρ_s(L+c) ≥ β·ρ_s(L)` — exposed as the explicit hypothesis of `..._of_mass_ge`, not assumed.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

theorem sqrt_bound_of_not_far {n : ℕ} {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (h : ¬ ((n : ℝ) * s ^ 2 < r ^ 2)) : r ≤ √(n : ℝ) * s := by
  have h1 : r ^ 2 ≤ (n : ℝ) * s ^ 2 := not_lt.mp h
  have h2 : (√(n : ℝ) * s) ^ 2 = (n : ℝ) * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← h2] at h1
  exact (pow_le_pow_iff_left₀ hr (by positivity) two_ne_zero).1 h1

namespace GLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (L : GLattice E n)

theorem mass_pos {s : ℝ} (hs : s ≠ 0) (c : E) : 0 < L.mass s c :=
  (L.summable_mass hs c).tsum_pos (fun _ => (gaussianWeight_pos _ _).le) 0
    (gaussianWeight_pos _ _)

/-- Far index set `{z : ‖φ z + c‖ > √n·s}`. -/
def farIdx (s : ℝ) (c : E) : Set (Fin n → ℤ) := farSet n s (fun z => ‖L.φ z + c‖)

/-- **Discrete Gaussian `D_{L+c,s}`**: probability of a set `S` of lattice indices. -/
noncomputable def cosetProb (s : ℝ) (c : E) (S : Set (Fin n → ℤ)) : ℝ :=
  (∑' z, S.indicator (fun z => gaussianWeight s ‖L.φ z + c‖) z) / L.mass s c

theorem cosetProb_nonneg (s : ℝ) (c : E) (S : Set (Fin n → ℤ)) : 0 ≤ L.cosetProb s c S :=
  div_nonneg (tsum_nonneg fun z => Set.indicator_nonneg (fun _ _ => (gaussianWeight_pos _ _).le) z)
    (L.mass_nonneg s c)

theorem cosetProb_univ {s : ℝ} (hs : s ≠ 0) (c : E) : L.cosetProb s c Set.univ = 1 := by
  rw [cosetProb, Set.indicator_univ]
  exact div_self (L.mass_pos hs c).ne'

theorem cosetProb_mono {s : ℝ} (hs : s ≠ 0) (c : E) {S T : Set (Fin n → ℤ)} (h : S ⊆ T) :
    L.cosetProb s c S ≤ L.cosetProb s c T := by
  have hsum := L.summable_mass hs c
  refine div_le_div_of_nonneg_right ?_ (L.mass_nonneg s c)
  exact Summable.tsum_le_tsum
    (fun z => Set.indicator_le_indicator_of_subset h (fun _ => (gaussianWeight_pos _ _).le) z)
    (hsum.indicator S) (hsum.indicator T)

theorem norm_err_le_of_not_far {s : ℝ} (hs : 0 < s) {c : E} {z : Fin n → ℤ}
    (hz : z ∈ (L.farIdx s c)ᶜ) : ‖L.φ z + c‖ ≤ √(n : ℝ) * s :=
  sqrt_bound_of_not_far hs (norm_nonneg _) hz

/-- **Banaszczyk, probabilistic form over a lattice coset:**
`Pr_{z∼D_{L+c,s}}[‖φ z + c‖ ≤ √n·s] ≥ 1 − 2⁻ⁿ·ρ_s(L)/ρ_s(L+c)`. -/
theorem cosetProb_not_far_ge {s : ℝ} (hs : 0 < s) (c : E) :
    1 - (1 / 2) ^ n * (L.mass s 0 / L.mass s c) ≤ L.cosetProb s c (L.farIdx s c)ᶜ := by
  have hsum := L.summable_mass hs.ne' c
  have hm : 0 < L.mass s c := L.mass_pos hs.ne' c
  have hsplit : tailMass n s (fun z => ‖L.φ z + c‖) +
      ∑' z, (L.farIdx s c)ᶜ.indicator (fun z => gaussianWeight s ‖L.φ z + c‖) z =
      L.mass s c := by
    rw [tailMass, ← Summable.tsum_add (hsum.indicator _) (hsum.indicator _)]
    unfold mass; congr 1; funext z
    exact congrFun (Set.indicator_self_add_compl _ _) z
  have ht := L.banaszczyk_coset hs c
  rw [← mass_zero_eq] at ht
  rw [cosetProb, le_div_iff₀ hm]
  have : (1 - (1 / 2 : ℝ) ^ n * (L.mass s 0 / L.mass s c)) * L.mass s c =
      L.mass s c - (1 / 2) ^ n * L.mass s 0 := by field_simp
  rw [this]; linarith

/-- Centered lattice Gaussian `D_{L,s}`: `Pr[‖e‖ ≤ √n·s] ≥ 1 − 2⁻ⁿ`. -/
theorem cosetProb_not_far_ge_zero {s : ℝ} (hs : 0 < s) :
    1 - (1 / 2) ^ n ≤ L.cosetProb s 0 (L.farIdx s 0)ᶜ := by
  have h := L.cosetProb_not_far_ge hs 0
  rwa [div_self (L.mass_pos hs.ne' 0).ne', mul_one] at h

/-- Shift by a lattice vector: same bound as centered. -/
theorem cosetProb_not_far_ge_of_mem {s : ℝ} (hs : 0 < s) (y : Fin n → ℤ) :
    1 - (1 / 2) ^ n ≤ L.cosetProb s (L.φ y) (L.farIdx s (L.φ y))ᶜ := by
  have h := L.cosetProb_not_far_ge hs (L.φ y)
  have hy : L.mass s (L.φ y) = L.mass s 0 := by
    simpa using L.mass_add_lattice s 0 y
  rwa [hy, div_self (L.mass_pos hs.ne' 0).ne', mul_one] at h

/-- Given a smoothing-type lower bound `ρ_s(L+c) ≥ β·ρ_s(L)`, `Pr[‖e‖ ≤ √n·s] ≥ 1 − 2⁻ⁿ/β`. -/
theorem cosetProb_not_far_ge_of_mass_ge {s : ℝ} (hs : 0 < s) (c : E) {β : ℝ} (hβ : 0 < β)
    (hmass : β * L.mass s 0 ≤ L.mass s c) :
    1 - (1 / 2) ^ n / β ≤ L.cosetProb s c (L.farIdx s c)ᶜ := by
  refine le_trans ?_ (L.cosetProb_not_far_ge hs c)
  have hm0 := L.mass_pos hs.ne' 0
  have hm := L.mass_pos hs.ne' c
  have hr : L.mass s 0 / L.mass s c ≤ 1 / β := by
    rw [div_le_div_iff₀ hm hβ]; linarith
  have : (1 / 2 : ℝ) ^ n * (L.mass s 0 / L.mass s c) ≤ (1 / 2) ^ n * (1 / β) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  rw [mul_one_div] at this
  linarith

/-- The standard lattice `ℤⁿ ⊆ ℝⁿ` as `GLattice.ofEquiv (refl)`. -/
noncomputable def std (n : ℕ) : GLattice (EuclideanSpace ℝ (Fin n)) n :=
  ofEquiv (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))

theorem std_norm (n : ℕ) (z : Fin n → ℤ) : ‖(std n).φ z‖ = eucl z := by
  change ‖intVec z‖ = eucl z
  rw [eucl, ← norm_intVec_sq, Real.sqrt_sq (norm_nonneg _)]

end GLattice

/-! ## General lattice sampling model -/

/-- **Sampling model over a general lattice.** A sample is `center + (φ z + shift)` with
`z ∼ D_{L+shift,s}`, i.e. the error is a discrete Gaussian over the coset `L + shift`. -/
structure LatticeSamplingModel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) where
  L : GLattice E n
  shift : E
  dualCoset : Set E
  center : E
  center_mem : center ∈ dualCoset
  s : ℝ
  s_pos : 0 < s
  eps : ℝ
  eps_pos : 0 < eps

namespace LatticeSamplingModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (M : LatticeSamplingModel E n)

/-- The sample produced from lattice index `z`. -/
def sample (z : Fin n → ℤ) : E := M.center + (M.L.φ z + M.shift)

/-- Banaszczyk radius `√n·s`. -/
noncomputable def radius : ℝ := √(n : ℝ) * M.s

theorem radius_nonneg : 0 ≤ M.radius := mul_nonneg (Real.sqrt_nonneg _) M.s_pos.le

/-- Probability under the error distribution `D_{L+shift,s}`. -/
noncomputable def prob (S : Set (Fin n → ℤ)) : ℝ := M.L.cosetProb M.s M.shift S

/-- The shift ratio `ρ_s(L)/ρ_s(L+shift) ≥ 1` (`= 1` for lattice shifts). -/
noncomputable def massRatio : ℝ := M.L.mass M.s 0 / M.L.mass M.s M.shift

theorem one_le_massRatio : 1 ≤ M.massRatio := by
  rw [massRatio, le_div_iff₀ (M.L.mass_pos M.s_pos.ne' _), one_mul]
  exact M.L.mass_le_mass_zero M.s_pos.ne' _

/-- The typical (non-far) index set. -/
def typical : Set (Fin n → ℤ) := (M.L.farIdx M.s M.shift)ᶜ

theorem closeToCoset_sample {z : Fin n → ℤ} (hz : z ∈ M.typical) :
    CloseToCoset M.dualCoset M.radius (M.sample z) :=
  ⟨M.center, M.center_mem, by
    rw [sample, add_sub_cancel_left]; exact M.L.norm_err_le_of_not_far M.s_pos hz⟩

theorem typical_prob_ge : 1 - (1 / 2) ^ n * M.massRatio ≤ M.prob M.typical :=
  M.L.cosetProb_not_far_ge M.s_pos M.shift

/-- **Decoder-generic bound** (the interface for later decoding/rounding steps): any predicate
implied by closeness to the coset set holds with probability `≥ 1 − 2⁻ⁿ·massRatio`. -/
theorem prob_ge_of_decode {Good : E → Prop}
    (hdec : ∀ v, CloseToCoset M.dualCoset M.radius v → Good v) :
    1 - (1 / 2) ^ n * M.massRatio ≤ M.prob {z | Good (M.sample z)} :=
  M.typical_prob_ge.trans
    (M.L.cosetProb_mono M.s_pos.ne' _ fun _ hz => hdec _ (M.closeToCoset_sample hz))

/-- Probability that the sample is close to the coset set. -/
noncomputable def goodProb : ℝ :=
  M.prob {z | CloseToCoset M.dualCoset M.radius (M.sample z)}

/-- **`Pr[sample within √n·s of the dual coset] ≥ 1 − 2⁻ⁿ·ρ_s(L)/ρ_s(L+shift)`.** -/
theorem goodProb_ge : 1 - (1 / 2) ^ n * M.massRatio ≤ M.goodProb :=
  M.prob_ge_of_decode fun _ h => h

theorem massRatio_eq_one_of_shift_mem {y : Fin n → ℤ} (h : M.shift = M.L.φ y) :
    M.massRatio = 1 := by
  rw [massRatio, h]
  have hy : M.L.mass M.s (M.L.φ y) = M.L.mass M.s 0 := by
    simpa using M.L.mass_add_lattice M.s 0 y
  rw [hy, div_self (M.L.mass_pos M.s_pos.ne' 0).ne']

/-- Lattice shift (in particular `shift = 0`, the centered `D_{L,s}`): `≥ 1 − 2⁻ⁿ`. -/
theorem goodProb_ge_of_shift_mem {y : Fin n → ℤ} (h : M.shift = M.L.φ y) :
    1 - (1 / 2) ^ n ≤ M.goodProb := by
  have := M.goodProb_ge
  rwa [M.massRatio_eq_one_of_shift_mem h, mul_one] at this

theorem goodProb_ge_of_shift_zero (h : M.shift = 0) : 1 - (1 / 2) ^ n ≤ M.goodProb :=
  M.goodProb_ge_of_shift_mem (y := 0) (by rw [h, map_zero])

/-- Given `ρ_s(L+shift) ≥ β·ρ_s(L)` (e.g. from smoothing), `≥ 1 − 2⁻ⁿ/β`. -/
theorem goodProb_ge_of_mass_ge {β : ℝ} (hβ : 0 < β)
    (hmass : β * M.L.mass M.s 0 ≤ M.L.mass M.s M.shift) :
    1 - (1 / 2) ^ n / β ≤ M.goodProb :=
  (M.L.cosetProb_not_far_ge_of_mass_ge M.s_pos M.shift hβ hmass).trans
    (M.L.cosetProb_mono M.s_pos.ne' _ fun _ hz => M.closeToCoset_sample hz)

/-- The discrete-Gaussian model of the error coset (its `summable` field is a theorem). -/
noncomputable def gaussian : DiscreteGaussianModel (Fin n → ℤ) where
  pts := fun z => ‖M.L.φ z + M.shift‖
  s := M.s
  s_pos := M.s_pos
  summable := M.L.summable_mass M.s_pos.ne' M.shift
  zero := 0
  eps := M.eps
  eps_pos := M.eps_pos

/-- The induced `SamplingModel`: `sampled` = samples from typical indices; `close` is **proved**. -/
noncomputable def toSamplingModel : SamplingModel E (Fin n → ℤ) where
  dualCoset := M.dualCoset
  δ := M.radius
  δ_nonneg := M.radius_nonneg
  gaussian := M.gaussian
  sampled v := ∃ z ∈ M.typical, v = M.sample z
  close := by
    rintro v ⟨z, hz, rfl⟩
    exact M.closeToCoset_sample hz

/-- The sampled (typical) set carries probability `≥ 1 − 2⁻ⁿ·massRatio`. -/
theorem sampled_prob_ge :
    1 - (1 / 2) ^ n * M.massRatio ≤ M.prob {z | M.toSamplingModel.sampled (M.sample z)} :=
  M.typical_prob_ge.trans (M.L.cosetProb_mono M.s_pos.ne' _ fun z hz => ⟨z, hz, rfl⟩)

/-- Constructor for `L = B·ℤⁿ`. -/
noncomputable def ofEquiv {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (shift : EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (center : EuclideanSpace ℝ (Fin n)) (hc : center ∈ D) (s : ℝ) (hs : 0 < s)
    (eps : ℝ) (heps : 0 < eps) : LatticeSamplingModel (EuclideanSpace ℝ (Fin n)) n :=
  ⟨GLattice.ofEquiv B, shift, D, center, hc, s, hs, eps, heps⟩

end LatticeSamplingModel

/-! ## `ℤⁿ` layer — specializations of the general layer -/

/-- Probability of a set `S` of error vectors under the discrete Gaussian `D_{ℤⁿ,s}`. -/
noncomputable def gaussProb (n : ℕ) (s : ℝ) (S : Set (Fin n → ℤ)) : ℝ :=
  (∑' e, S.indicator (fun e => gaussianWeight s (eucl e)) e) / rhoSum s (eucl (n := n))

theorem gaussProb_mono {n : ℕ} {s : ℝ} (hs : 0 < s) {S T : Set (Fin n → ℤ)} (h : S ⊆ T) :
    gaussProb n s S ≤ gaussProb n s T := by
  have hsum := rhoSum_eucl_summable n hs.ne'
  refine div_le_div_of_nonneg_right ?_ (rhoSum_nonneg _ _)
  exact Summable.tsum_le_tsum
    (fun e => Set.indicator_le_indicator_of_subset h (fun _ => (gaussianWeight_pos _ _).le) e)
    (hsum.indicator S) (hsum.indicator T)

/-- `gaussProb` is the `ℤⁿ` specialization `(GLattice.std n).cosetProb s 0`. -/
theorem gaussProb_eq_cosetProb (n : ℕ) (s : ℝ) (S : Set (Fin n → ℤ)) :
    gaussProb n s S = (GLattice.std n).cosetProb s 0 S := by
  simp only [gaussProb, GLattice.cosetProb, GLattice.mass, rhoSum, add_zero, GLattice.std_norm]

theorem farSet_eucl_eq (n : ℕ) (s : ℝ) :
    farSet n s (eucl (n := n)) = (GLattice.std n).farIdx s 0 := by
  ext z; simp [farSet, GLattice.farIdx, GLattice.std_norm]

/-- **Banaszczyk, probabilistic form on `ℤⁿ`:** `Pr_{e∼D_{ℤⁿ,s}}[‖e‖₂ ≤ √n·s] ≥ 1 − 2⁻ⁿ`
(now a corollary of `GLattice.cosetProb_not_far_ge_zero`). -/
theorem gaussProb_not_far_ge (n : ℕ) {s : ℝ} (hs : 0 < s) :
    1 - (1 / 2) ^ n ≤ gaussProb n s (farSet n s (eucl (n := n)))ᶜ := by
  rw [gaussProb_eq_cosetProb, farSet_eucl_eq]
  exact (GLattice.std n).cosetProb_not_far_ge_zero hs

/-! ## Gaussian sampling model: `close` becomes a theorem -/

/-- Sampling model with an explicit Gaussian error: a sample is `center + e` with
`e ∼ D_{ℤⁿ,s}` and `center` a dual-coset representative. No analytic field. -/
structure GaussianSamplingModel (n : ℕ) where
  dualCoset : Set (Fin n → ℤ)
  center : Fin n → ℤ
  center_mem : center ∈ dualCoset
  s : ℝ
  s_pos : 0 < s
  eps : ℝ
  eps_pos : 0 < eps

namespace GaussianSamplingModel

variable {n : ℕ} (G : GaussianSamplingModel n)

/-- Banaszczyk radius `√n·s`. -/
noncomputable def radius : ℝ := √(n : ℝ) * G.s

theorem radius_nonneg : 0 ≤ G.radius := mul_nonneg (Real.sqrt_nonneg _) G.s_pos.le

/-- Probability that the sample is close to the coset set. -/
noncomputable def goodProb : ℝ :=
  gaussProb n G.s {e | CloseToCoset G.dualCoset G.radius (G.center + e)}

/-- **`Pr[sample is within √n·s of the dual coset] ≥ 1 − 2⁻ⁿ`** — a theorem. -/
theorem goodProb_ge : 1 - (1 / 2) ^ n ≤ G.goodProb :=
  (gaussProb_not_far_ge n G.s_pos).trans
    (gaussProb_mono G.s_pos fun _ he => closeToCoset_add_of_not_far G.s_pos G.center_mem he)

/-- The induced `SamplingModel`: `sampled` is the Banaszczyk typical set, and the former
analytic field `close` is **proved**. -/
noncomputable def toSamplingModel : SamplingModel (Fin n → ℤ) (Fin n → ℤ) where
  dualCoset := G.dualCoset
  δ := G.radius
  δ_nonneg := G.radius_nonneg
  gaussian := zLatticeModel n G.s G.s_pos G.eps G.eps_pos
  sampled v := ∃ e ∈ (farSet n G.s (eucl (n := n)))ᶜ, v = G.center + e
  close := by
    rintro v ⟨e, he, rfl⟩
    exact closeToCoset_add_of_not_far G.s_pos G.center_mem he

/-- The typical set (`sampled`) carries probability `≥ 1 − 2⁻ⁿ`. -/
theorem sampled_prob_ge :
    1 - (1 / 2) ^ n ≤ gaussProb n G.s {e | G.toSamplingModel.sampled (G.center + e)} :=
  (gaussProb_not_far_ge n G.s_pos).trans (gaussProb_mono G.s_pos fun e he => ⟨e, he, rfl⟩)

/-- **End-to-end (Banaszczyk + rounding):** with structured coset representatives and
`√(n+2)·s < 1`, the M4 `GoodSample` proxy holds with probability `≥ 1 − 2^{-(n+2)}`. -/
theorem proxy_prob_ge {n : ℕ} (G : GaussianSamplingModel (n + 2))
    (hD : ∀ c ∈ G.dualCoset, c (xIdx n) = 1) (hr : G.radius < 1) :
    1 - (1 / 2) ^ (n + 2) ≤ gaussProb (n + 2) G.s {e | (modelOf n).GoodSample (G.center + e)} :=
  G.goodProb_ge.trans (gaussProb_mono G.s_pos fun _ he => hdecode_of_structured hD hr _ he)

end GaussianSamplingModel

end QWEEG
