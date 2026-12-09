module

public import QWEEG.LatticeSampling

/-!
# QWEEG.RealDecoder — real-valued bounded-distance decoding, end to end

Regev / Ekerå–Gärtner post-processing in the **real-valued** setting: a sample `v ∈ E` (any real
inner-product space, e.g. `ℝ^{m+2}`) is `center + e` with `e ∼ D_{L+shift,s}` over a general lattice
(`LatticeSamplingModel`). It is decoded by a **bounded-distance (nearest-point) decoder** to a point
of the dual-coset set `D`, and the decoded point is read out to an integer vector.

* `bddDecode D δ v` : returns some `c ∈ D` with `‖v − c‖ ≤ δ` if one exists, else `none`.
* `bddDecode_some` : whenever `v` is `δ`-close to `D`, the decoder succeeds with such a `c`.
* `bddDecode_eq_of_close` — **decoder correctness**: if distinct points of `D` are `≥ λ` apart and
  `2δ < λ` (the decoding radius is below `λ/2`), then `‖v − c‖ ≤ δ`, `c ∈ D` ⇒ `bddDecode D δ v = some c`.
* `decodeRead`, `recoverReal` : read the decoded point out (`read : E → ℤ^{m+2}`) and recover `k`
  via `recoverVec` (structured `w_k = (0,…,0,1,−k)`).
* `LatticeSamplingModel.recover_prob_ge` (+ `_of_shift_mem`, `_of_mass_ge`) — **end to end**:
  under the decoding-radius condition `2·√n·s < λ` and `read center = w_k`,
  `Pr[recoverReal … (sample) = some k] ≥ 1 − 2⁻ⁿ·massRatio` (`≥ 1 − 2⁻ⁿ` for lattice shifts,
  `≥ 1 − 2⁻ⁿ/β` under `ρ_s(L+shift) ≥ β ρ_s(L)`).
* `LatticeSamplingModel.proxy_prob_ge_real` — via `prob_ge_of_decode`: with structured
  representatives the decoded readout satisfies the M4 `GoodSample` proxy w.p. `≥ 1 − 2⁻ⁿ·massRatio`
  (no separation needed).
* Integer coset points in `ℝ^{m+2}` (`intVec '' S`, readout `readRound` = coordinatewise rounding):
  separation `λ = 1` is **proved** (`one_le_norm_intVec_sub`), giving `recover_prob_ge_int` under
  `√n·s < 1/2` with a genuinely real-valued lattice error — replacing the toy `√(n+2)·s < 1`
  integer-error condition.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

/-! ## The bounded-distance decoder -/

open Classical in
/-- **Bounded-distance (nearest-point) decoder** at radius `δ` onto the coset set `D`. -/
noncomputable def bddDecode {E : Type*} [SeminormedAddCommGroup E] (D : Set E) (δ : ℝ) (v : E) :
    Option E :=
  if h : CloseToCoset D δ v then some (Classical.choose h) else none

/-- If `v` is `δ`-close to `D`, the decoder returns a point of `D` within `δ` of `v`. -/
theorem bddDecode_some {E : Type*} [SeminormedAddCommGroup E] {D : Set E} {δ : ℝ} {v : E}
    (h : CloseToCoset D δ v) : ∃ c ∈ D, ‖v - c‖ ≤ δ ∧ bddDecode D δ v = some c := by
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  simp [bddDecode, h]

/-- The decoder only ever returns points of `D` within `δ`. -/
theorem bddDecode_spec {E : Type*} [SeminormedAddCommGroup E] {D : Set E} {δ : ℝ} {v c : E}
    (h : bddDecode D δ v = some c) : c ∈ D ∧ ‖v - c‖ ≤ δ := by
  by_cases hc : CloseToCoset D δ v
  · obtain ⟨c₁, hc₁, hv₁, he⟩ := bddDecode_some hc
    rw [he, Option.some_inj] at h
    exact h ▸ ⟨hc₁, hv₁⟩
  · simp [bddDecode, hc] at h

/-- **Decoder correctness.** If distinct points of `D` are at least `lam` apart and the decoding
radius satisfies `2δ < lam`, every `v` within `δ` of `c ∈ D` decodes to exactly `c`. -/
theorem bddDecode_eq_of_close {E : Type*} [SeminormedAddCommGroup E] {D : Set E} {δ lam : ℝ}
    (hsep : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' → lam ≤ ‖c - c'‖) (hrad : 2 * δ < lam)
    {v c : E} (hc : c ∈ D) (hv : ‖v - c‖ ≤ δ) : bddDecode D δ v = some c := by
  obtain ⟨c₁, hc₁, hv₁, he⟩ := bddDecode_some ⟨c, hc, hv⟩
  rw [he, closeToCoset_unique (fun a ha b hb hab => lt_of_lt_of_le hrad (hsep a ha b hb hab))
    hc₁ hc hv₁ hv]

/-- Decode, then read the decoded coset point out as an integer vector. -/
noncomputable def decodeRead {E : Type*} [SeminormedAddCommGroup E] {m : ℕ} (D : Set E) (δ : ℝ)
    (read : E → Fin (m + 2) → ℤ) (v : E) : Option (Fin (m + 2) → ℤ) :=
  (bddDecode D δ v).map read

/-- Full real-valued recovery: decode, read out, then `recoverVec` (structured `w_k ↦ k`). -/
noncomputable def recoverReal {E : Type*} [SeminormedAddCommGroup E] {m : ℕ} (D : Set E) (δ : ℝ)
    (read : E → Fin (m + 2) → ℤ) (v : E) : Option ℤ :=
  (decodeRead D δ read v).bind (recoverVec m)

theorem recoverReal_of_decode {E : Type*} [SeminormedAddCommGroup E] {m : ℕ} {D : Set E} {δ : ℝ}
    {read : E → Fin (m + 2) → ℤ} {v c : E} {k : ℤ} (h : bddDecode D δ v = some c)
    (hk : read c = wVec m k) : recoverReal D δ read v = some k := by
  rw [recoverReal, decodeRead, h, Option.map_some, Option.bind_some, hk, recoverVec_wVec]

/-! ## Wiring into the general-lattice sampling model -/

namespace LatticeSamplingModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (M : LatticeSamplingModel E n)

theorem norm_sample_sub_center (z : Fin n → ℤ) :
    ‖M.sample z - M.center‖ = ‖M.L.φ z + M.shift‖ := by
  rw [sample, add_sub_cancel_left]

theorem prob_ge_of_subset {S : Set (Fin n → ℤ)} (h : M.typical ⊆ S) :
    1 - (1 / 2) ^ n * M.massRatio ≤ M.prob S :=
  M.typical_prob_ge.trans (M.L.cosetProb_mono M.s_pos.ne' _ h)

theorem prob_ge_of_subset_of_shift_mem {S : Set (Fin n → ℤ)} (h : M.typical ⊆ S)
    {y : Fin n → ℤ} (hy : M.shift = M.L.φ y) : 1 - (1 / 2) ^ n ≤ M.prob S := by
  have := M.prob_ge_of_subset h
  rwa [M.massRatio_eq_one_of_shift_mem hy, mul_one] at this

theorem prob_ge_of_subset_of_mass_ge {S : Set (Fin n → ℤ)} (h : M.typical ⊆ S)
    {β : ℝ} (hβ : 0 < β) (hmass : β * M.L.mass M.s 0 ≤ M.L.mass M.s M.shift) :
    1 - (1 / 2) ^ n / β ≤ M.prob S :=
  (M.L.cosetProb_not_far_ge_of_mass_ge M.s_pos M.shift hβ hmass).trans
    (M.L.cosetProb_mono M.s_pos.ne' _ h)

/-- On the typical set the decoder returns exactly the true center. -/
theorem decode_sample {lam : ℝ} (hsep : ∀ c ∈ M.dualCoset, ∀ c' ∈ M.dualCoset, c ≠ c' →
    lam ≤ ‖c - c'‖) (hrad : 2 * M.radius < lam) {z : Fin n → ℤ} (hz : z ∈ M.typical) :
    bddDecode M.dualCoset M.radius (M.sample z) = some M.center :=
  bddDecode_eq_of_close hsep hrad M.center_mem
    (by rw [norm_sample_sub_center]; exact M.L.norm_err_le_of_not_far M.s_pos hz)

/-- `Pr[the decoder returns the true center] ≥ 1 − 2⁻ⁿ·massRatio`. -/
theorem decode_prob_ge {lam : ℝ} (hsep : ∀ c ∈ M.dualCoset, ∀ c' ∈ M.dualCoset, c ≠ c' →
    lam ≤ ‖c - c'‖) (hrad : 2 * M.radius < lam) :
    1 - (1 / 2) ^ n * M.massRatio ≤
      M.prob {z | bddDecode M.dualCoset M.radius (M.sample z) = some M.center} :=
  M.prob_ge_of_subset fun _ hz => M.decode_sample hsep hrad hz

/-- **End-to-end recovery.** Under the decoding-radius condition `2·√n·s < lam` (`lam` = minimum
separation of the coset set) and `read center = w_k`, real-valued recovery returns `k` with
probability `≥ 1 − 2⁻ⁿ·ρ_s(L)/ρ_s(L+shift)`. -/
theorem recover_prob_ge {lam : ℝ} (hsep : ∀ c ∈ M.dualCoset, ∀ c' ∈ M.dualCoset, c ≠ c' →
    lam ≤ ‖c - c'‖) (hrad : 2 * M.radius < lam) {m : ℕ} {read : E → Fin (m + 2) → ℤ} {k : ℤ}
    (hk : read M.center = wVec m k) :
    1 - (1 / 2) ^ n * M.massRatio ≤
      M.prob {z | recoverReal M.dualCoset M.radius read (M.sample z) = some k} :=
  M.prob_ge_of_subset fun _ hz => recoverReal_of_decode (M.decode_sample hsep hrad hz) hk

/-- End-to-end recovery, centered or lattice shift: `≥ 1 − 2⁻ⁿ`. -/
theorem recover_prob_ge_of_shift_mem {lam : ℝ} (hsep : ∀ c ∈ M.dualCoset, ∀ c' ∈ M.dualCoset,
    c ≠ c' → lam ≤ ‖c - c'‖) (hrad : 2 * M.radius < lam) {m : ℕ} {read : E → Fin (m + 2) → ℤ}
    {k : ℤ} (hk : read M.center = wVec m k) {y : Fin n → ℤ} (hy : M.shift = M.L.φ y) :
    1 - (1 / 2) ^ n ≤ M.prob {z | recoverReal M.dualCoset M.radius read (M.sample z) = some k} :=
  M.prob_ge_of_subset_of_shift_mem
    (fun _ hz => recoverReal_of_decode (M.decode_sample hsep hrad hz) hk) hy

/-- End-to-end recovery under the shifted-mass hypothesis `ρ_s(L+shift) ≥ β·ρ_s(L)`:
`≥ 1 − 2⁻ⁿ/β`. -/
theorem recover_prob_ge_of_mass_ge {lam : ℝ} (hsep : ∀ c ∈ M.dualCoset, ∀ c' ∈ M.dualCoset,
    c ≠ c' → lam ≤ ‖c - c'‖) (hrad : 2 * M.radius < lam) {m : ℕ} {read : E → Fin (m + 2) → ℤ}
    {k : ℤ} (hk : read M.center = wVec m k) {β : ℝ} (hβ : 0 < β)
    (hmass : β * M.L.mass M.s 0 ≤ M.L.mass M.s M.shift) :
    1 - (1 / 2) ^ n / β ≤ M.prob {z | recoverReal M.dualCoset M.radius read (M.sample z) = some k} :=
  M.prob_ge_of_subset_of_mass_ge
    (fun _ hz => recoverReal_of_decode (M.decode_sample hsep hrad hz) hk) hβ hmass

/-- **`GoodSample` proxy, real-valued, via `prob_ge_of_decode`:** if every coset representative reads
out to a structured vector, the decoded readout satisfies `(modelOf m).GoodSample` with probability
`≥ 1 − 2⁻ⁿ·massRatio` (no separation needed). -/
theorem proxy_prob_ge_real {m : ℕ} {read : E → Fin (m + 2) → ℤ}
    (hD : ∀ c ∈ M.dualCoset, read c (xIdx m) = 1) :
    1 - (1 / 2) ^ n * M.massRatio ≤ M.prob {z | ∃ w,
      decodeRead M.dualCoset M.radius read (M.sample z) = some w ∧ (modelOf m).GoodSample w} :=
  M.prob_ge_of_decode (Good := fun v => ∃ w,
      decodeRead M.dualCoset M.radius read v = some w ∧ (modelOf m).GoodSample w) fun _ hv => by
    obtain ⟨c, hc, -, he⟩ := bddDecode_some hv
    exact ⟨read c, by rw [decodeRead, he, Option.map_some], hD c hc⟩

end LatticeSamplingModel

/-! ## Integer coset points in `ℝ^{m+2}`: separation `1` is proved -/

/-- Read out a real vector by coordinatewise nearest-integer rounding. -/
noncomputable def readRound {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : Fin m → ℤ :=
  roundVec v.ofLp

theorem readRound_intVec {m : ℕ} (c : Fin m → ℤ) : readRound (intVec c) = c := by
  funext i
  simp [readRound, roundVec, intVec]

theorem intVec_sub {m : ℕ} (c c' : Fin m → ℤ) : intVec (c - c') = intVec c - intVec c' := by
  unfold intVec; rw [← WithLp.toLp_sub]; congr 1; funext i; simp

/-- Distinct integer points of `ℝᵐ` are at Euclidean distance `≥ 1`. -/
theorem one_le_norm_intVec_sub {m : ℕ} {c c' : Fin m → ℤ} (h : c ≠ c') :
    1 ≤ ‖intVec c - intVec c'‖ := by
  rw [← intVec_sub]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hd : (c - c') i ≠ 0 := by simp [sub_ne_zero.mpr hi]
  have h1 : (1 : ℝ) ≤ (((c - c') i : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ ((c - c') i) ^ 2 := by
      have := Int.one_le_abs hd
      nlinarith [sq_abs ((c - c') i)]
    exact_mod_cast this
  have h2 : (((c - c') i : ℤ) : ℝ) ^ 2 ≤ sqNorm (c - c') :=
    Finset.single_le_sum (f := fun j => (((c - c') j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [← norm_intVec_sq] at h2
  nlinarith [norm_nonneg (intVec (c - c'))]

theorem intVec_injective {m : ℕ} : Function.Injective (intVec (n := m)) := by
  intro c c' h
  have := readRound_intVec c
  rw [h, readRound_intVec] at this
  exact this.symm

/-- Separation `1` for any set of integer coset points `intVec '' S`. -/
theorem intVec_image_sep {m : ℕ} (S : Set (Fin m → ℤ)) :
    ∀ c ∈ intVec '' S, ∀ c' ∈ intVec '' S, c ≠ c' → (1 : ℝ) ≤ ‖c - c'‖ := by
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hne
  exact one_le_norm_intVec_sub fun hab => hne (hab ▸ rfl)

/-- **End to end with integer coset points and a real-valued lattice error.** The coset points are
`intVec '' S ⊆ ℝ^{m+2}`, the true center is `w_k`, and the error is `D_{L+shift,s}` over any lattice
`L` (e.g. `B·ℤⁿ`). If `√n·s < 1/2`, rounding-based recovery returns `k` with probability
`≥ 1 − 2⁻ⁿ·massRatio`. This replaces the toy `√(n+2)·s < 1` integer-error regime. -/
theorem LatticeSamplingModel.recover_prob_ge_int {m n : ℕ}
    (M : LatticeSamplingModel (EuclideanSpace ℝ (Fin (m + 2))) n) (S : Set (Fin (m + 2) → ℤ))
    (hD : M.dualCoset = intVec '' S) {k : ℤ} (hc : M.center = intVec (wVec m k))
    (hrad : M.radius < 1 / 2) :
    1 - (1 / 2) ^ n * M.massRatio ≤
      M.prob {z | recoverReal M.dualCoset M.radius readRound (M.sample z) = some k} :=
  M.recover_prob_ge (lam := 1) (hD ▸ intVec_image_sep S) (by linarith)
    (by rw [hc, readRound_intVec])

theorem LatticeSamplingModel.recover_prob_ge_int_of_shift_mem {m n : ℕ}
    (M : LatticeSamplingModel (EuclideanSpace ℝ (Fin (m + 2))) n) (S : Set (Fin (m + 2) → ℤ))
    (hD : M.dualCoset = intVec '' S) {k : ℤ} (hc : M.center = intVec (wVec m k))
    (hrad : M.radius < 1 / 2) {y : Fin n → ℤ} (hy : M.shift = M.L.φ y) :
    1 - (1 / 2) ^ n ≤
      M.prob {z | recoverReal M.dualCoset M.radius readRound (M.sample z) = some k} :=
  M.recover_prob_ge_of_shift_mem (lam := 1) (hD ▸ intVec_image_sep S) (by linarith)
    (by rw [hc, readRound_intVec]) hy

end QWEEG
