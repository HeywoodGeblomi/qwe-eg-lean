module

public import QWEEG.DualCosetFin

/-!
# QWEEG.ProbOracle — a probabilistic reduction contract (Item 2)

This replaces the all-good-tuples requirement of `ReductionOracle.spec` by a **success set**
`S ⊆ (classes of L*/ℤ^{m+2})^K` of density `≥ p_red`, i.e. `|S| ≥ p_red·|det B|^K`. The reduction
must output a valid relation vector `w_{k₀}` whenever the `K` latent coset classes fall in `S` and
all `K` perturbations stay within `√(m+2)·s`. `ReductionOracle` and its theorems are untouched.

* `meas_pi_finsetEvent`: a discrete Fubini identity — for i.i.d. draws, the probability that the
  class-tuple lands in `S` and every draw satisfies `good` is `∑_{t∈S} ∏_k μ{class = t_k ∧ good}`.
* `DualCosetModel.classIdx` and `prob_classIdx_inter`: the single-draw marginal
  `Pr[class = j ∧ z ∈ T] = classProb(reps j) · D_{Λ+c,s}(T)`.
* `classTuple_prob_ge`: **`Pr[classes ∈ S] ≥ ((1−ε)/(1+ε))^K · p_red`** (consumes
  `classProb_uniform` and `card_reps_eq_det`).
* `ProbReductionOracle`, `recover`, `recover_sound`, and the end-to-end
  `regev_prob_recover` (product form `((1−ε)/(1+ε))^K·p_red·(1−p)^K`) and
  `regev_prob_recover_union` (`((1−ε)/(1+ε))^K·p_red − K·p`), `p = 2^{-(m+2)}(1+ε')/(1−ε')`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real MeasureTheory

variable {n : ℕ}

/-! ## A discrete Fubini identity for `K` i.i.d. draws -/

/-- For `K` i.i.d. draws from `μ`, the measure of "the class-tuple `(f ∘ ·)` lies in the finite
set `S`, and every draw satisfies `good`" factors as `∑_{t∈S} ∏_k μ{x | f x = t k ∧ good x}`. -/
theorem meas_pi_finsetEvent {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Countable Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N K : ℕ} (f : Ω → Fin N)
    (good : Set Ω) (S : Finset (Fin K → Fin N)) :
    ((Measure.pi fun _ : Fin K => μ)
        {ω | (fun k => f (ω k)) ∈ S ∧ ∀ k, ω k ∈ good}).toReal
      = ∑ t ∈ S, ∏ k, (μ {x | f x = t k ∧ x ∈ good}).toReal := by
  have hev : {ω : Fin K → Ω | (fun k => f (ω k)) ∈ S ∧ ∀ k, ω k ∈ good}
      = ⋃ t ∈ S, Set.univ.pi (fun k => {x | f x = t k ∧ x ∈ good}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_const,
      exists_prop]
    constructor
    · rintro ⟨hS, hg⟩
      exact ⟨fun k => f (ω k), hS, fun k => ⟨rfl, hg k⟩⟩
    · rintro ⟨t, htS, h⟩
      have hfk : (fun k => f (ω k)) = t := funext fun k => (h k).1
      exact ⟨by rw [hfk]; exact htS, fun k => (h k).2⟩
  rw [hev]
  rw [measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun t _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Measure.pi_pi, ENNReal.toReal_prod]
  · intro t _ t' _ htt'
    obtain ⟨k, hk⟩ := Function.ne_iff.1 htt'
    refine Set.disjoint_left.2 fun ω hω hω' => ?_
    have h1 : f (ω k) = t k := (Set.mem_univ_pi.1 hω k).1
    have h2 : f (ω k) = t' k := (Set.mem_univ_pi.1 hω' k).1
    exact hk (h1 ▸ h2)
  · exact fun t _ => MeasurableSet.univ_pi fun k => (Set.to_countable _).measurableSet

/-! ## The class index and its single-draw marginal -/

namespace DualCosetModel

variable (M : DualCosetModel n)

/-- The coset class (in dual coordinates `ℤⁿ/range(Bᵀ)`) of the index `w`: the unique `j` with
`w − reps j ∈ range(Bᵀ)`. -/
noncomputable def classIdx {N : ℕ} {hB : IsIntegral M.B} {reps : Fin N → (Fin n → ℤ)}
    (hreps : M.IsReps hB reps) (w : Fin n → ℤ) : Fin N := (hreps w).choose

variable {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin n → ℤ)}

theorem classIdx_eq_iff (hreps : M.IsReps hB reps) (w : Fin n → ℤ) (j : Fin N) :
    M.classIdx hreps w = j ↔ w - reps j ∈ LinearMap.range hB.dualIdx := by
  constructor
  · rintro rfl; exact (hreps w).choose_spec.1
  · intro h; exact ((hreps w).choose_spec.2 j h).symm

theorem classIdx_setEq (hreps : M.IsReps hB reps) (j : Fin N) :
    {w | M.classIdx hreps w = j} = {w | ∃ z, dualVec M.B w = dualVec M.B (reps j) + intVec z} := by
  ext w
  simp only [Set.mem_ofPred_eq]
  rw [M.classIdx_eq_iff hreps w j, hB.classes_iff w (reps j)]

/-- `classProb` of the class of `reps j` is the `yW`-mass of its index set. -/
theorem classProb_eq_tsum (hreps : M.IsReps hB reps) (j : Fin N) :
    M.classProb (dualVec M.B (reps j)) = ∑' w, {w | M.classIdx hreps w = j}.indicator M.yW w := by
  rw [classProb, GLattice.cosetProb, ← tsum_div_const, ← M.classIdx_setEq hreps j]
  congr 1; funext w
  by_cases h : M.classIdx hreps w = j
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, yW]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_div]

/-- **Single-draw marginal:** `Pr[class = j ∧ z ∈ T] = classProb(reps j) · D_{Λ+c,s}(T)`. -/
theorem prob_classIdx_inter (hreps : M.IsReps hB reps) (j : Fin N) (T : Set (Fin n → ℤ)) :
    M.prob {p | M.classIdx hreps p.1 = j ∧ p.2 ∈ T}
      = M.classProb (dualVec M.B (reps j)) * M.grid.cosetProb M.s M.c T := by
  rw [prob_eq, M.classProb_eq_tsum hreps j, ← tsum_mul_right]
  congr 1; funext w
  by_cases h : M.classIdx hreps w = j
  · have hset : {z | (w, z) ∈ {p : (Fin n → ℤ) × (Fin n → ℤ) | M.classIdx hreps p.1 = j ∧ p.2 ∈ T}}
        = T := by ext z; simp [h]
    rw [hset, Set.indicator_of_mem h]
  · have hset : {z | (w, z) ∈ {p : (Fin n → ℤ) × (Fin n → ℤ) | M.classIdx hreps p.1 = j ∧ p.2 ∈ T}}
        = (∅ : Set (Fin n → ℤ)) := by ext z; simp [h]
    rw [hset, Set.indicator_of_notMem h, GLattice.cosetProb, Set.indicator_empty]
    simp

theorem prob_nonneg (S : Set ((Fin n → ℤ) × (Fin n → ℤ))) : 0 ≤ M.prob S :=
  tsum_nonneg fun p => Set.indicator_nonneg (fun p _ => M.wt_nonneg p) p

variable {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin n → ℤ)}

/-- `Pr[class-tuple ∈ S ∧ every draw's perturbation ∈ T]` factors over `S`. -/
theorem jointProb_tuple_eq (hreps : M.IsReps hB reps) {K : ℕ}
    (S : Finset (Fin K → Fin N)) (T : Set (Fin n → ℤ)) :
    M.jointProb K {ω | (fun k => M.classIdx hreps (ω k).1) ∈ S ∧ ∀ k, (ω k).2 ∈ T}
      = ∑ t ∈ S, ∏ _k : Fin K,
          M.classProb (dualVec M.B (reps (t _k))) * M.grid.cosetProb M.s M.c T := by
  rw [jointProb]
  rw [show {ω : Fin K → (Fin n → ℤ) × (Fin n → ℤ) |
        (fun k => M.classIdx hreps (ω k).1) ∈ S ∧ ∀ k, (ω k).2 ∈ T}
      = {ω | (fun k => (fun p => M.classIdx hreps p.1) (ω k)) ∈ S ∧ ∀ k, ω k ∈ {p | p.2 ∈ T}}
      from rfl]
  rw [meas_pi_finsetEvent M.meas (fun p => M.classIdx hreps p.1) {p | p.2 ∈ T} S]
  refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun k _ => ?_
  rw [meas_apply, ENNReal.toReal_ofReal (M.prob_nonneg _)]
  rw [show {x : (Fin n → ℤ) × (Fin n → ℤ) |
        (fun p => M.classIdx hreps p.1) x = t k ∧ x ∈ {p | p.2 ∈ T}}
      = {p | M.classIdx hreps p.1 = t k ∧ p.2 ∈ T} from rfl]
  rw [prob_classIdx_inter]

end DualCosetModel

/-! ## The class-tuple probability bound (consumes `classProb_uniform`) -/

namespace DualCosetModel

variable (M : DualCosetModel n) {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin n → ℤ)}

/-- `0 ≤ (1−ε)/(1+ε)·(1/|det B|)` under `ℤⁿ`-smoothing. -/
theorem class_lb_nonneg {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) :
    0 ≤ (1 - ε) / (1 + ε) * (1 / absDet M.B) := by
  have h0 : 0 ≤ ε := hsm.nonneg M.σ_pos.ne'
  have := absDet_pos M.B
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)

/-- The per-class-tuple factor dominates `((1−ε)/(1+ε)·1/|det B|·d)^K` whenever `d` lower-bounds
the perturbation mass `D_{Λ+c,s}(T)`. -/
theorem prod_factor_ge (hreps : M.IsReps hB reps) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) {K : ℕ} (t : Fin K → Fin N)
    (T : Set (Fin n → ℤ)) {d : ℝ} (hd0 : 0 ≤ d) (hdle : d ≤ M.grid.cosetProb M.s M.c T) :
    ((1 - ε) / (1 + ε) * (1 / absDet M.B) * d) ^ K ≤
      ∏ _k : Fin K, M.classProb (dualVec M.B (reps (t _k))) * M.grid.cosetProb M.s M.c T := by
  have e : ((1 - ε) / (1 + ε) * (1 / absDet M.B) * d) ^ K
      = ∏ _k : Fin K, ((1 - ε) / (1 + ε) * (1 / absDet M.B) * d) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e]
  apply Finset.prod_le_prod₀
  · intro k _
    exact mul_nonneg (M.class_lb_nonneg hε hsm) hd0
  · intro k _
    exact mul_le_mul (M.classProb_uniform hB hreps hε hsm (t k)).1 hdle hd0
      ((M.class_lb_nonneg hε hsm).trans (M.classProb_uniform hB hreps hε hsm (t k)).1)

/-- The sum over `S` of the factors is `≥ ((1−ε)/(1+ε))^K·p_red·d^K`, using the density
`|S| ≥ p_red·|det B|^K`. -/
theorem sum_factor_ge (hreps : M.IsReps hB reps) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) {K : ℕ}
    (S : Finset (Fin K → Fin N)) (T : Set (Fin n → ℤ)) {d : ℝ} (hd0 : 0 ≤ d)
    (hdle : d ≤ M.grid.cosetProb M.s M.c T) {p_red : ℝ} (_hp0 : 0 ≤ p_red)
    (hdens : p_red * absDet M.B ^ K ≤ (S.card : ℝ)) :
    ((1 - ε) / (1 + ε)) ^ K * p_red * d ^ K ≤
      ∑ _t ∈ S, ∏ _k : Fin K,
        M.classProb (dualVec M.B (reps (_t _k))) * M.grid.cosetProb M.s M.c T := by
  have hDpos := absDet_pos M.B
  set D := absDet M.B with hD
  set cc := (1 - ε) / (1 + ε) with hcc
  have hlb0 : 0 ≤ cc * (1 / D) * d := mul_nonneg (M.class_lb_nonneg hε hsm) hd0
  have hstep : (S.card : ℝ) * (cc * (1 / D) * d) ^ K ≤
      ∑ _t ∈ S, ∏ _k : Fin K,
        M.classProb (dualVec M.B (reps (_t _k))) * M.grid.cosetProb M.s M.c T := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun t _ => M.prod_factor_ge hreps hε hsm t T hd0 hdle
  refine le_trans ?_ hstep
  have hDK : (0 : ℝ) < D ^ K := pow_pos hDpos K
  have hDne : D ^ K ≠ 0 := (pow_pos hDpos K).ne'
  have key : ((cc) ^ K * p_red * d ^ K)
      = (p_red * D ^ K) * (cc * (1 / D) * d) ^ K := by
    rw [mul_pow, mul_pow, one_div, inv_pow]
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_right hdens (by positivity)

/-- **Class-tuple bound (Item 2 deliverable):** the probability that the `K` independent draws'
coset classes land in the success set `S` is `≥ ((1−ε)/(1+ε))^K · p_red`. -/
theorem classTuple_prob_ge (hreps : M.IsReps hB reps) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) {K : ℕ}
    (S : Finset (Fin K → Fin N)) {p_red : ℝ} (hp0 : 0 ≤ p_red)
    (hdens : p_red * absDet M.B ^ K ≤ (S.card : ℝ)) :
    ((1 - ε) / (1 + ε)) ^ K * p_red ≤
      M.jointProb K {ω | (fun k => M.classIdx hreps (ω k).1) ∈ S} := by
  have hev : {ω : Fin K → (Fin n → ℤ) × (Fin n → ℤ) | (fun k => M.classIdx hreps (ω k).1) ∈ S}
      = {ω | (fun k => M.classIdx hreps (ω k).1) ∈ S ∧
          ∀ k, (ω k).2 ∈ (Set.univ : Set (Fin n → ℤ))} := by
    ext ω; simp
  rw [hev, M.jointProb_tuple_eq hreps S Set.univ]
  have h := M.sum_factor_ge hreps hε hsm S Set.univ (d := 1) (by norm_num)
    (by rw [M.grid.cosetProb_univ M.s_pos.ne']) hp0 hdens
  simpa using h

/-- `Pr[A ∩ B] ≥ Pr[A] + Pr[B] − 1` for the product law. -/
theorem jointProb_inter_ge {K : ℕ} (A B : Set (Fin K → (Fin n → ℤ) × (Fin n → ℤ))) :
    M.jointProb K A + M.jointProb K B - 1 ≤ M.jointProb K (A ∩ B) := by
  set ν := Measure.pi fun _ : Fin K => M.meas with hν
  have hBm : MeasurableSet B := (Set.to_countable B).measurableSet
  have key := measure_union_add_inter (μ := ν) A hBm
  have hu : (ν (A ∪ B)).toReal ≤ 1 := by
    have : ν (A ∪ B) ≤ 1 := le_of_le_of_eq (measure_mono (Set.subset_univ _)) (measure_univ)
    calc (ν (A ∪ B)).toReal ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono (by simp) this
      _ = 1 := ENNReal.toReal_one
  have hkey := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hkey
  simp only [jointProb, ← hν]
  linarith

end DualCosetModel

/-! ## The probabilistic reduction contract -/

variable {G : Type*} [CommGroup G] {m : ℕ}

/-- **Probabilistic reduction oracle (Item 2).** `S` is a success set of class-tuples with density
`≥ p_red` (`density`). The reduction `reduce` must output a valid relation vector `w_{k₀}` whenever
the `K` latent coset classes (`classIdx` of each draw's `w`-part) land in `S` **and** every
perturbation keeps the sample within `√(m+2)·s` of `L*` modulo `ℤ^{m+2}` (`CloseMod`). It replaces
the all-tuples requirement of `ReductionOracle.spec`; `ReductionOracle` is untouched. -/
structure ProbReductionOracle (M : DualCosetModel (m + 2)) (hB : IsIntegral M.B) {N : ℕ}
    (reps : Fin N → (Fin (m + 2) → ℤ)) (hreps : M.IsReps hB reps) (a : Fin m → G) (x g : G)
    (K : ℕ) where
  /-- The success set of coset-class tuples. -/
  S : Finset (Fin K → Fin N)
  /-- Its density lower bound. -/
  p_red : ℝ
  /-- `p_red ≥ 0`. -/
  p_red_nonneg : 0 ≤ p_red
  /-- **Density `≥ p_red`:** `|S| ≥ p_red · |det B|^K`. -/
  density : p_red * absDet M.B ^ K ≤ (S.card : ℝ)
  /-- The classical post-processing on `K` real samples. -/
  reduce : (Fin K → Euc (m + 2)) → Option (Fin (m + 2) → ℤ)
  /-- **Probabilistic contract:** success on every latent configuration with classes in `S` and all
  perturbations within radius. -/
  spec : (∃ k : ℤ, x = g ^ k) →
    ∀ ω : Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ),
      (fun k => M.classIdx hreps (ω k).1) ∈ S →
      (∀ k, CloseMod (dualSet M.B) M.radius (M.sample (ω k))) →
      ∃ k₀ : ℤ, reduce (fun k => M.sample (ω k)) = some (wVec m k₀)
        ∧ wVec m k₀ ∈ relationLattice a x g

namespace ProbReductionOracle

variable {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B} {N : ℕ}
  {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps} {a : Fin m → G} {x g : G} {K : ℕ}
  (O : ProbReductionOracle M hB reps hreps a x g K)

/-- Recovery: run the reduction, then read `k₀` off the structured vector. -/
def recover (u : Fin K → Euc (m + 2)) : Option ℤ := (O.reduce u).bind (recoverVec m)

/-- The event "recovery returns a discrete log of `x`" on `K` samples. -/
def dlogEvent : Set (Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ)) :=
  {ω | ∃ k₀ : ℤ, O.recover (fun k => M.sample (ω k)) = some k₀ ∧ x = g ^ k₀}

/-- If the classes land in `S` and all samples are `CloseMod`, recovery returns a valid dlog. -/
theorem trigger_sub_dlog (hsol : ∃ k : ℤ, x = g ^ k) :
    {ω | (fun k => M.classIdx hreps (ω k).1) ∈ O.S ∧
        ∀ k, CloseMod (dualSet M.B) M.radius (M.sample (ω k))} ⊆ O.dlogEvent := by
  rintro ω ⟨hcl, hcm⟩
  obtain ⟨k₀, hred, hmem⟩ := O.spec hsol ω hcl hcm
  exact ⟨k₀, by rw [recover, hred, Option.bind_some, recoverVec_wVec],
    (T5_encoding_soundness a x g k₀).mp hmem⟩

end ProbReductionOracle

/-! ## End-to-end probabilistic recovery -/

/-- **End to end, product form.** `K` i.i.d. dual-coset samples, `ℤ^{m+2}`-smoothing `ε` for the
class envelope, grid-smoothing `ε'` for the perturbation (`p = 2^{-(m+2)}(1+ε')/(1−ε') ≤ 1`), and
a probabilistic oracle of density `p_red`:
`Pr[recover = valid dlog] ≥ ((1−ε)/(1+ε))^K · p_red · (1−p)^K`. -/
theorem regev_prob_recover {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B} {N : ℕ}
    {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps} {a : Fin m → G} {x g : G} {K : ℕ}
    (O : ProbReductionOracle M hB reps hreps a x g K) (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red *
        (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K ≤ M.jointProb K O.dlogEvent := by
  set T := (M.grid.farIdx M.s M.c)ᶜ with hT
  have hcoset : 1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ M.grid.cosetProb M.s M.c T :=
    cosetProb_typ_smooth M.P M.s_pos hε' hgrid M.c
  have hd0 : (0 : ℝ) ≤ 1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) := by linarith
  have hsum := M.sum_factor_ge hreps hε hsm O.S T hd0 hcoset O.p_red_nonneg O.density
  have hjeq := M.jointProb_tuple_eq hreps O.S T
  have hsub : {ω | (fun k => M.classIdx hreps (ω k).1) ∈ O.S ∧ ∀ k, (ω k).2 ∈ T}
      ⊆ O.dlogEvent := by
    refine subset_trans ?_ (O.trigger_sub_dlog hsol)
    rintro ω ⟨hcl, hcm⟩
    exact ⟨hcl, fun k => M.closeMod_of_typ (ω k).1 (hcm k)⟩
  calc ((1 - ε) / (1 + ε)) ^ K * O.p_red *
          (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
      ≤ M.jointProb K {ω | (fun k => M.classIdx hreps (ω k).1) ∈ O.S ∧ ∀ k, (ω k).2 ∈ T} := by
        rw [hjeq]; exact hsum
    _ ≤ M.jointProb K O.dlogEvent := jointProb_mono M hsub

/-- **End to end, union-bound form:** `Pr[recover = valid dlog] ≥ ((1−ε)/(1+ε))^K·p_red − K·p`,
with `p = 2^{-(m+2)}(1+ε')/(1−ε')`. No `p ≤ 1` needed. -/
theorem regev_prob_recover_union {M : DualCosetModel (m + 2)} {hB : IsIntegral M.B} {N : ℕ}
    {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps} {a : Fin m → G} {x g : G} {K : ℕ}
    (O : ProbReductionOracle M hB reps hreps a x g K) (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
      ≤ M.jointProb K O.dlogEvent := by
  set A := {ω : Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ) |
    (fun k => M.classIdx hreps (ω k).1) ∈ O.S} with hA
  set Bc := {ω : Fin K → (Fin (m + 2) → ℤ) × (Fin (m + 2) → ℤ) |
    ∀ k, CloseMod (dualSet M.B) M.radius (M.sample (ω k))} with hBc
  have hAge : ((1 - ε) / (1 + ε)) ^ K * O.p_red ≤ M.jointProb K A :=
    M.classTuple_prob_ge hreps hε hsm O.S O.p_red_nonneg O.density
  have hBge : 1 - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ≤ M.jointProb K Bc :=
    M.joint_all_ge_union (Good := fun u => CloseMod (dualSet M.B) M.radius u)
      (by have := M.closeMod_prob_ge hε' hgrid; linarith) K
  have hinter := M.jointProb_inter_ge A Bc
  have hsub : A ∩ Bc ⊆ O.dlogEvent := by
    refine subset_trans ?_ (O.trigger_sub_dlog hsol)
    rintro ω ⟨hcl, hcm⟩; exact ⟨hcl, hcm⟩
  have hmono := jointProb_mono M hsub
  linarith

end QWEEG
