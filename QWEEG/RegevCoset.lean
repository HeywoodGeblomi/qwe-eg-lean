module

public import QWEEG.RealDecoder

/-!
# QWEEG.RegevCoset — the non-integer Regev/EG coset, instantiated

Discharges the two preconditions of `LatticeSamplingModel.recover_prob_ge` (`hsep` and `hk`) for
a **real-valued embedding of the DLP relation lattice**.

* `embed B t u = B·u + t ∈ ℝ^{m+2}`: the real embedding of an integer exponent vector `u`, under
  an invertible linear map `B` (e.g. the scaling `R·I` or a basis matrix) and an offset `t`.
* `readEmbed B t v = round(B⁻¹(v − t))`: the readout (inverse basis, then rounding).
  `readEmbed_embed : readEmbed B t (embed B t u) = u`.
* `embedSep B = ‖B⁻¹‖⁻¹`: the **explicit spacing**. `embedSep_le` proves that distinct embedded
  points are `≥ ‖B⁻¹‖⁻¹` apart. The `GLattice` analogue `GLattice.sep_le` gives `1/√K`
  from coercivity.
* `regevCoset a x g B t = embed B t '' relationLattice a x g`: the coset set. Its center is
  `embed B t (wVec m k)`, which lies in it iff `x = g^k` (`embed_wVec_mem`, `dlog_of_mem`, from T5).
* `regevModel`: the `LatticeSamplingModel` with that coset and center, built from `x = g^k`.
* `regev_recover` (+ `_of_shift_mem`, `_of_mass_ge`): **end to end**, under the only
  analytic condition `2·√n·s < ‖B⁻¹‖⁻¹`.
* `embed_recover_id`: the `B = id`, `t = 0` case recovers `recover_prob_ge_int`.

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

namespace QWEEG

open Real

variable {m : ℕ}

/-! ## Embedding, readout, spacing -/

/-- Real embedding `u ↦ B·u + t` of integer exponent vectors into `ℝᵐ`. -/
noncomputable def embed (B : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) (u : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  B (intVec u) + t

/-- Readout: inverse basis, then coordinatewise rounding. -/
noncomputable def readEmbed (B : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) : Fin m → ℤ :=
  readRound (B.symm (v - t))

/-- Explicit spacing of the embedded points: `‖B⁻¹‖⁻¹`. -/
noncomputable def embedSep (B : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖(B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖⁻¹

variable (B : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
  (t : EuclideanSpace ℝ (Fin m))

theorem readEmbed_embed (u : Fin m → ℤ) : readEmbed B t (embed B t u) = u := by
  rw [readEmbed, embed, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
    readRound_intVec]

theorem embed_injective : Function.Injective (embed B t) := fun u u' h => by
  have := congrArg (readEmbed B t) h
  rwa [readEmbed_embed, readEmbed_embed] at this

theorem embedSep_nonneg : 0 ≤ embedSep B := inv_nonneg.2 (norm_nonneg _)

theorem embed_sub (u u' : Fin m → ℤ) :
    embed B t u - embed B t u' = B (intVec u - intVec u') := by
  rw [embed, embed, add_sub_add_right_eq_sub, map_sub]

/-- **Spacing.** Distinct embedded integer points are at distance `≥ ‖B⁻¹‖⁻¹`. -/
theorem embedSep_le {u u' : Fin m → ℤ} (h : u ≠ u') :
    embedSep B ≤ ‖embed B t u - embed B t u'‖ := by
  have h1 := one_le_norm_intVec_sub h
  have h2 : ‖intVec u - intVec u'‖ ≤
      ‖(B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ *
        ‖embed B t u - embed B t u'‖ :=
    calc ‖intVec u - intVec u'‖
        = ‖(B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
            (embed B t u - embed B t u')‖ := by
          rw [embed_sub, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
  have hS0 := norm_nonneg (B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
  have hd := norm_nonneg (embed B t u - embed B t u')
  unfold embedSep
  generalize ‖(B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ = S at h2 hS0 ⊢
  generalize ‖embed B t u - embed B t u'‖ = d at h2 hd ⊢
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, inv_zero]; exact hd
  · calc S⁻¹ = S⁻¹ * 1 := (mul_one _).symm
      _ ≤ S⁻¹ * (S * d) := by gcongr; linarith
      _ = d := by rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]

/-- Spacing for any set of embedded points. -/
theorem embed_image_sep (S : Set (Fin m → ℤ)) :
    ∀ c ∈ embed B t '' S, ∀ c' ∈ embed B t '' S, c ≠ c' → embedSep B ≤ ‖c - c'‖ := by
  rintro _ ⟨u, -, rfl⟩ _ ⟨u', -, rfl⟩ hne
  exact embedSep_le B t fun h => hne (h ▸ rfl)

/-- **Spacing for a general `GLattice` coset** from coercivity: `1/√K ≤ ‖(φ u + t) − (φ u' + t)‖`. -/
theorem GLattice.sep_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L : GLattice E n) (t : E) {u u' : Fin n → ℤ} (h : u ≠ u') :
    (√L.K)⁻¹ ≤ ‖(L.φ u + t) - (L.φ u' + t)‖ := by
  rw [add_sub_add_right_eq_sub, ← map_sub]
  set d := ‖L.φ (u - u')‖
  have hd : 0 ≤ d := norm_nonneg _
  have h1 : (1 : ℝ) ≤ sqNorm (u - u') := by
    have := one_le_norm_intVec_sub h
    rw [← intVec_sub] at this
    rw [← norm_intVec_sq]; nlinarith
  have h2 : 1 ≤ L.K * d ^ 2 := h1.trans (L.coercive _)
  have hK : 0 < √L.K := Real.sqrt_pos.2 L.K_pos
  have h3 : 1 ≤ √L.K * d := by
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_one, Real.sqrt_mul L.K_pos.le, Real.sqrt_sq hd] at this
  calc (√L.K)⁻¹ = (√L.K)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (√L.K)⁻¹ * (√L.K * d) := by gcongr
    _ = d := by field_simp

/-- For `L = B·ℤⁿ`, the operator-norm spacing is at least the coercivity spacing `1/√K`. -/
theorem inv_sqrtK_le_embedSep [Nontrivial (EuclideanSpace ℝ (Fin m))] :
    (√(GLattice.ofEquiv B).K)⁻¹ ≤ embedSep B := by
  show (√(‖(B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ ^ 2 + 1))⁻¹ ≤
    ‖(B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖⁻¹
  have hS0 := norm_nonneg (B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
  generalize hS' : ‖(B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ = S at hS0 ⊢
  rcases hS0.eq_or_lt with hS | hS
  · exfalso
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin m))
    have h := (B.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).le_opNorm (B v)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, hS', ← hS,
      zero_mul] at h
    exact hv (norm_le_zero_iff.1 h)
  · apply inv_anti₀ hS
    calc S = √(S ^ 2) := (Real.sqrt_sq hS.le).symm
      _ ≤ √(S ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)

/-! ## The Regev / EG coset built from the relation lattice -/

variable {G : Type*} [CommGroup G]

/-- **The Regev/EG coset set**: the real embedding of the DLP relation lattice `L ⊆ ℤ^{m+2}`. -/
noncomputable def regevCoset (a : Fin m → G) (x g : G)
    (B : EuclideanSpace ℝ (Fin (m + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (t : EuclideanSpace ℝ (Fin (m + 2))) : Set (EuclideanSpace ℝ (Fin (m + 2))) :=
  embed B t '' relationLattice a x g

variable (B : EuclideanSpace ℝ (Fin (m + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
  (t : EuclideanSpace ℝ (Fin (m + 2))) (a : Fin m → G) (x g : G)

/-- The embedded structured relation lies in the coset when `x = g^k` (T5). -/
theorem embed_wVec_mem {k : ℤ} (hx : x = g ^ k) :
    embed B t (wVec m k) ∈ regevCoset a x g B t :=
  ⟨wVec m k, (T5_encoding_soundness a x g k).2 hx, rfl⟩

/-- Conversely, membership of the embedded `w_k` forces `x = g^k` (T5 + injectivity). -/
theorem dlog_of_mem {k : ℤ} (h : embed B t (wVec m k) ∈ regevCoset a x g B t) : x = g ^ k := by
  obtain ⟨u, hu, he⟩ := h
  rw [embed_injective B t he] at hu
  exact (T5_encoding_soundness a x g k).1 hu

/-- **The Regev/EG sampling model.** Error `D_{L+shift,s}` over any `GLattice` `L`, coset set the
embedded relation lattice, center the embedded `w_k` (a member by T5 since `x = g^k`). -/
noncomputable def regevModel {n : ℕ} (L : GLattice (EuclideanSpace ℝ (Fin (m + 2))) n)
    (shift : EuclideanSpace ℝ (Fin (m + 2))) {k : ℤ} (hx : x = g ^ k) (s : ℝ) (hs : 0 < s)
    (eps : ℝ) (heps : 0 < eps) : LatticeSamplingModel (EuclideanSpace ℝ (Fin (m + 2))) n :=
  ⟨L, shift, regevCoset a x g B t, embed B t (wVec m k), embed_wVec_mem B t a x g hx,
    s, hs, eps, heps⟩

/-- Any model whose center is the embedded `w_k` and whose coset set is `regevCoset` has
`x = g^k` (from `center_mem`). -/
theorem dlog_of_model {n : ℕ} (M : LatticeSamplingModel (EuclideanSpace ℝ (Fin (m + 2))) n)
    (hD : M.dualCoset = regevCoset a x g B t) {k : ℤ} (hc : M.center = embed B t (wVec m k)) :
    x = g ^ k := by
  have := M.center_mem
  rw [hD, hc] at this
  exact dlog_of_mem B t a x g this

/-! ## End to end -/

/-- **Both preconditions discharged** for any embedded coset `embed B t '' S` with center the
embedded `w_k`: separation `λ = ‖B⁻¹‖⁻¹` (proved) and readout `readEmbed` (proved). -/
theorem embed_recover {n : ℕ} (M : LatticeSamplingModel (EuclideanSpace ℝ (Fin (m + 2))) n)
    (S : Set (Fin (m + 2) → ℤ)) (hD : M.dualCoset = embed B t '' S) {k : ℤ}
    (hc : M.center = embed B t (wVec m k)) (hrad : 2 * M.radius < embedSep B) :
    1 - (1 / 2) ^ n * M.massRatio ≤
      M.prob {z | recoverReal M.dualCoset M.radius (readEmbed B t) (M.sample z) = some k} :=
  M.recover_prob_ge (by rw [hD]; exact embed_image_sep B t S) hrad
    (by rw [hc, readEmbed_embed])

/-- **End to end for the Regev/EG coset.** Only the radius condition `2·√n·s < ‖B⁻¹‖⁻¹`
remains (plus the mass ratio, `= 1` for lattice shifts). -/
theorem regev_recover {n : ℕ} (L : GLattice (EuclideanSpace ℝ (Fin (m + 2))) n)
    (shift : EuclideanSpace ℝ (Fin (m + 2))) {k : ℤ} (hx : x = g ^ k) {s : ℝ} (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) (hrad : 2 * (√(n : ℝ) * s) < embedSep B) :
    1 - (1 / 2) ^ n * (regevModel B t a x g L shift hx s hs eps heps).massRatio ≤
      (regevModel B t a x g L shift hx s hs eps heps).prob
        {z | recoverReal (regevCoset a x g B t) (√(n : ℝ) * s) (readEmbed B t)
          ((regevModel B t a x g L shift hx s hs eps heps).sample z) = some k} :=
  embed_recover B t _ _ rfl rfl hrad

/-- Regev/EG, centered or lattice shift: `≥ 1 − 2⁻ⁿ`. -/
theorem regev_recover_of_shift_mem {n : ℕ} (L : GLattice (EuclideanSpace ℝ (Fin (m + 2))) n)
    (shift : EuclideanSpace ℝ (Fin (m + 2))) {k : ℤ} (hx : x = g ^ k) {s : ℝ} (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) (hrad : 2 * (√(n : ℝ) * s) < embedSep B)
    {y : Fin n → ℤ} (hy : shift = L.φ y) :
    1 - (1 / 2) ^ n ≤
      (regevModel B t a x g L shift hx s hs eps heps).prob
        {z | recoverReal (regevCoset a x g B t) (√(n : ℝ) * s) (readEmbed B t)
          ((regevModel B t a x g L shift hx s hs eps heps).sample z) = some k} :=
  (regevModel B t a x g L shift hx s hs eps heps).recover_prob_ge_of_shift_mem
    (embed_image_sep B t _) hrad (readEmbed_embed B t _) hy

/-- Regev/EG under the shifted-mass hypothesis `ρ_s(L+shift) ≥ β·ρ_s(L)`: `≥ 1 − 2⁻ⁿ/β`. -/
theorem regev_recover_of_mass_ge {n : ℕ} (L : GLattice (EuclideanSpace ℝ (Fin (m + 2))) n)
    (shift : EuclideanSpace ℝ (Fin (m + 2))) {k : ℤ} (hx : x = g ^ k) {s : ℝ} (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) (hrad : 2 * (√(n : ℝ) * s) < embedSep B)
    {β : ℝ} (hβ : 0 < β) (hmass : β * L.mass s 0 ≤ L.mass s shift) :
    1 - (1 / 2) ^ n / β ≤
      (regevModel B t a x g L shift hx s hs eps heps).prob
        {z | recoverReal (regevCoset a x g B t) (√(n : ℝ) * s) (readEmbed B t)
          ((regevModel B t a x g L shift hx s hs eps heps).sample z) = some k} :=
  (regevModel B t a x g L shift hx s hs eps heps).recover_prob_ge_of_mass_ge
    (embed_image_sep B t _) hrad (readEmbed_embed B t _) hβ hmass

/-! ## `B = id`, `t = 0`: the integer instance falls out -/

theorem embed_refl (u : Fin m → ℤ) :
    embed (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))) 0 u = intVec u := by
  simp [embed]

theorem readEmbed_refl :
    readEmbed (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))) 0 = readRound := by
  funext v; simp [readEmbed]

theorem embedSep_refl :
    embedSep (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 2)))) = 1 := by
  simp [embedSep]

/-- **`recover_prob_ge_int` as the `B = id`, `t = 0` specialization of `embed_recover`.** -/
theorem embed_recover_id {n : ℕ} (M : LatticeSamplingModel (EuclideanSpace ℝ (Fin (m + 2))) n)
    (S : Set (Fin (m + 2) → ℤ)) (hD : M.dualCoset = intVec '' S) {k : ℤ}
    (hc : M.center = intVec (wVec m k)) (hrad : M.radius < 1 / 2) :
    1 - (1 / 2) ^ n * M.massRatio ≤
      M.prob {z | recoverReal M.dualCoset M.radius readRound (M.sample z) = some k} := by
  have h := embed_recover (ContinuousLinearEquiv.refl ℝ _) 0 M S
    (by rw [hD]; congr 1; funext u; exact (embed_refl u).symm) (k := k)
    (by rw [hc, embed_refl]) (by rw [embedSep_refl]; linarith)
  rwa [readEmbed_refl] at h

end QWEEG
