module

public import QWEEG.Sampling

/-!
# QWEEG.Rounding — discharge of the rounding / decoding hypothesis `hdecode`

`proxy_of_sampling` (in `QWEEG.Sampling`) took an explicit hypothesis

  `hdecode : ∀ w, CloseToCoset M.dualCoset M.δ w → w (xIdx n) = 1`

("a sample close to the coset set rounds to a structured vector"). This file **proves** it from
two elementary, documented preconditions, and also proves the genuine real-valued rounding step:

* `round_eq_of_abs_sub_lt_half` : `|r - k| < 1/2 → round r = k` (nearest-integer rounding);
* `roundVec_eq_of_norm_sub_lt_half` : coordinatewise rounding of a real sample `v` within
  sup-distance `< 1/2` of an integer vector `c` returns exactly `c`;
* `closeToCoset_unique` : nearest-point decoding is **unique** when the coset set is
  `2δ`-separated (triangle inequality) — the packing-radius condition `δ < λ₁/2`;
* `hdecode_of_structured` : `hdecode` holds whenever (i) every coset representative is
  structured (`c (xIdx n) = 1`) and (ii) `δ < 1` (the packing condition for `ℤ`: distinct integers
  are at distance `≥ 1`);
* `proxy_of_sampling_structured` : `proxy_of_sampling` **without** `hdecode`.

Preconditions (i)/(ii) are unavoidable: without (i) nothing ties `D` to the `x`-coordinate, and
without a radius bound like (ii) no rounding argument can identify the representative.
No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

/-- **Nearest-integer rounding.** If `r` is within `< 1/2` of the integer `k`, `round r = k`. -/
theorem round_eq_of_abs_sub_lt_half {r : ℝ} {k : ℤ} (h : |r - k| < 1 / 2) : round r = k := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- Coordinatewise rounding of a real vector to an integer vector. -/
noncomputable def roundVec {m : ℕ} (v : Fin m → ℝ) : Fin m → ℤ := fun i => round (v i)

/-- **The rounding step.** A real sample within sup-distance `< 1/2` of an integer vector `c`
rounds (coordinatewise) to exactly `c`. -/
theorem roundVec_eq_of_norm_sub_lt_half {m : ℕ} {v : Fin m → ℝ} {c : Fin m → ℤ}
    (h : ‖v - (fun i => (c i : ℝ))‖ < 1 / 2) : roundVec v = c := by
  funext i
  apply round_eq_of_abs_sub_lt_half
  have hi := norm_le_pi_norm (v - (fun i => (c i : ℝ))) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at hi
  exact lt_of_le_of_lt hi h

/-- **Uniqueness of nearest-point decoding** under a separation (packing) condition: if distinct
points of `D` are more than `2δ` apart, a vector is within `δ` of at most one of them. -/
theorem closeToCoset_unique {V : Type*} [SeminormedAddCommGroup V] {D : Set V} {δ : ℝ}
    (hsep : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' → 2 * δ < ‖c - c'‖) {v c c' : V}
    (hc : c ∈ D) (hc' : c' ∈ D) (hvc : ‖v - c‖ ≤ δ) (hvc' : ‖v - c'‖ ≤ δ) : c = c' := by
  by_contra hne
  have h1 := hsep c hc c' hc' hne
  have h2 : ‖c - c'‖ ≤ ‖v - c‖ + ‖v - c'‖ := by
    calc ‖c - c'‖ = ‖(v - c') - (v - c)‖ := by congr 1; abel
      _ ≤ ‖v - c'‖ + ‖v - c‖ := norm_sub_le _ _
      _ = ‖v - c‖ + ‖v - c'‖ := add_comm _ _
  linarith

/-- On integer vectors, sup-distance `< 1` forces equality of a coordinate. -/
theorem int_coord_eq_of_norm_sub_lt_one {m : ℕ} {w c : Fin m → ℤ} (h : ‖w - c‖ < 1)
    (i : Fin m) : w i = c i := by
  have hi := norm_le_pi_norm (w - c) i
  rw [Pi.sub_apply, Int.norm_eq_abs] at hi
  have hlt : |((w i - c i : ℤ) : ℝ)| < 1 := lt_of_le_of_lt (by exact_mod_cast hi) h
  have : |w i - c i| < 1 := by exact_mod_cast hlt
  have := Int.abs_lt_one_iff.mp this
  omega

/-- **`hdecode`, proved.** If every coset representative is structured (`x`-exponent `1`) and the
radius is below the integer packing bound (`δ < 1`), every vector close to the coset set has
`x`-exponent `1`. -/
theorem hdecode_of_structured {n : ℕ} {D : Set (Fin (n + 2) → ℤ)} {δ : ℝ}
    (hD : ∀ c ∈ D, c (xIdx n) = 1) (hδ : δ < 1) :
    ∀ w, CloseToCoset D δ w → w (xIdx n) = 1 := by
  rintro w ⟨c, hc, hwc⟩
  rw [int_coord_eq_of_norm_sub_lt_one (lt_of_le_of_lt hwc hδ) (xIdx n)]
  exact hD c hc

/-- **`proxy_of_sampling` without the `hdecode` hypothesis**: the rounding gap is discharged by
`hdecode_of_structured`. -/
theorem proxy_of_sampling_structured {n : ℕ} {ι : Type*} (M : SamplingModel (Fin (n + 2) → ℤ) ι)
    (hD : ∀ c ∈ M.dualCoset, c (xIdx n) = 1) (hδ : M.δ < 1)
    (v : Fin (n + 2) → ℤ) (hv : M.sampled v) :
    (modelOf n).GoodSample v :=
  proxy_of_sampling M v hv (hdecode_of_structured hD hδ)

/-- **Real-sample version.** A real-valued sample within sup-distance `< 1/2` of a structured
integer representative rounds to a vector satisfying the M4 `GoodSample` proxy. -/
theorem goodSample_roundVec {n : ℕ} {v : Fin (n + 2) → ℝ} {c : Fin (n + 2) → ℤ}
    (hc : c (xIdx n) = 1) (h : ‖v - (fun i => (c i : ℝ))‖ < 1 / 2) :
    (modelOf n).GoodSample (roundVec v) := by
  show roundVec v (xIdx n) = 1
  rw [roundVec_eq_of_norm_sub_lt_half h]; exact hc

end QWEEG
