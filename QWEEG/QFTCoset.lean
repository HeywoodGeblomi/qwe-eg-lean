module

public import QWEEG.QFTRecover

/-!
# QWEEG.QFTCoset — the coset state over `L = B·ℤⁿ`, averaging over `ℤⁿ/L`, and the
`hdual`-free transfer

No `axiom`, no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QWEEG.QFT

open Finset ComplexConjugate

/-! ## Characters of the register via the `ZMod D` dot product -/

section Dot

variable {n D : ℕ} [NeZero D]

theorem stdAddChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod D) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- `ZMod D` dot product on the register. -/
def dotZ (a b : Fin n → ZMod D) : ZMod D := ∑ i, a i * b i

omit [NeZero D] in
theorem dotZ_add_left (a a' b : Fin n → ZMod D) : dotZ (a + a') b = dotZ a b + dotZ a' b := by
  simp only [dotZ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem prod_char_eq (a b : Fin n → ZMod D) :
    ∏ i, ZMod.stdAddChar (a i * b i) = ZMod.stdAddChar (dotZ a b) := by
  rw [dotZ, stdAddChar_sum]

theorem dftN_eq_dot (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    dftN Ψ u = ∑ v, ZMod.stdAddChar (-(dotZ v u)) * Ψ v := by
  rw [dftN_apply]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [dotZ, ← Finset.sum_neg_distrib, stdAddChar_sum]

/-- Full-register orthogonality: `∑ᵥ χ(η·v) = Dⁿ·[η = 0]`. -/
theorem sum_char_dot (η : Fin n → ZMod D) :
    ∑ v : Fin n → ZMod D, ZMod.stdAddChar (dotZ η v) = if η = 0 then (D : ℂ) ^ n else 0 := by
  have h := prod_ortho η 0
  simp only [Pi.zero_apply, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun v _ => (prod_char_eq η v).symm)

end Dot

/-! ## Subgroup enumerations and their annihilators -/

/-- An **enumerated subgroup** `Ξ = {ξ₀,…,ξ_{N−1}} ⊆ (ZMod D)ⁿ`: injective, nonempty, and closed
under translation by any of its elements (translation by `ξ j₀` permutes `Ξ`). For the lattice
`L = B·ℤⁿ` with `Dℤⁿ ⊆ L`, `Ξ = D·L* mod D` (one element per class of `L*/ℤⁿ`). -/
structure SubEnum (n D N : ℕ) where
  ξ : Fin N → Fin n → ZMod D
  pos : 0 < N
  inj : Function.Injective ξ
  trans : ∀ j₀, ∃ σ : Equiv.Perm (Fin N), ∀ j, ξ (σ j) = ξ j + ξ j₀

namespace SubEnum

variable {n D N : ℕ} [NeZero D] (S : SubEnum n D N)

/-- The annihilator `H = Ξ^⊥` (for the lattice: the register image of `L`). -/
def annih (y : Fin n → ZMod D) : Prop := ∀ j, dotZ (S.ξ j) y = 0

instance : DecidablePred S.annih := fun y => by unfold annih; infer_instance

/-- **Orthogonality on `Ξ`:** `∑_j χ(ξ_j·y) = N·[y ∈ Ξ^⊥]`. -/
theorem sum_char_annih (y : Fin n → ZMod D) :
    ∑ j, ZMod.stdAddChar (dotZ (S.ξ j) y) = if S.annih y then (N : ℂ) else 0 := by
  split_ifs with h
  · simp only [annih] at h
    simp [h]
  · simp only [annih, not_forall] at h
    obtain ⟨j₀, hj₀⟩ := h
    obtain ⟨σ, hσ⟩ := S.trans j₀
    set T := ∑ j, ZMod.stdAddChar (dotZ (S.ξ j) y) with hTdef
    have hT : T = ZMod.stdAddChar (dotZ (S.ξ j₀) y) * T := by
      calc T = ∑ j, ZMod.stdAddChar (dotZ (S.ξ (σ j)) y) :=
            (Equiv.sum_comp σ (fun j => ZMod.stdAddChar (dotZ (S.ξ j) y))).symm
        _ = ∑ j, ZMod.stdAddChar (dotZ (S.ξ j₀) y) * ZMod.stdAddChar (dotZ (S.ξ j) y) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hσ, dotZ_add_left, AddChar.map_add_eq_mul, mul_comm]
        _ = _ := by rw [← Finset.mul_sum]
    have hne : ZMod.stdAddChar (dotZ (S.ξ j₀) y) ≠ 1 := by
      intro h1
      apply hj₀
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := D))] at h1
      exact ZMod.injective_stdAddChar h1
    have h0 : (1 - ZMod.stdAddChar (dotZ (S.ξ j₀) y)) * T = 0 := by
      rw [sub_mul, one_mul, ← hT, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne
    · exact h

/-- The coset-restricted state `1_{v + Ξ^⊥} · Ψ`. -/
noncomputable def cut (v : Fin n → ZMod D) (Ψ : (Fin n → ZMod D) → ℂ) (x : Fin n → ZMod D) : ℂ :=
  if S.annih (x - v) then Ψ x else 0

/-- **Coset decomposition of the DFT (finite Poisson over `Ξ`):**
`dftN (1_{v+Ξ^⊥}Ψ)(u) = (1/N)·∑_j χ(−ξ_j·v)·dftN Ψ (u − ξ_j)`. -/
theorem dftN_cut (v : Fin n → ZMod D) (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    dftN (S.cut v Ψ) u =
      (1 / (N : ℂ)) * ∑ j, ZMod.stdAddChar (-(dotZ (S.ξ j) v)) * dftN Ψ (u - S.ξ j) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have hind : ∀ x, S.cut v Ψ x =
      (1 / (N : ℂ)) * (∑ j, ZMod.stdAddChar (dotZ (S.ξ j) (x - v))) * Ψ x := by
    intro x
    rw [S.sum_char_annih, cut]
    split_ifs
    · field_simp
    · simp
  have key : ∀ (x : Fin n → ZMod D) (j : Fin N),
      -(dotZ x u) + dotZ (S.ξ j) (x - v) = -(dotZ (S.ξ j) v) + -(dotZ x (u - S.ξ j)) := by
    intro x j
    simp only [dotZ, Pi.sub_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [dftN_eq_dot, hind]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hk := congrArg ZMod.stdAddChar (key x j)
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at hk
  linear_combination (1 / (N : ℂ)) * Ψ x * hk


/-! ### Averaging over the coset label `v` -/

/-- Unnormalized QFT intensity at `u`, summed over all coset labels `v`. -/
noncomputable def avgInt (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) : ℝ :=
  ∑ v : Fin n → ZMod D, ‖dftN (S.cut v Ψ) u‖ ^ 2

theorem sum_char_pair (j k : Fin N) :
    ∑ v : Fin n → ZMod D, ZMod.stdAddChar (-(dotZ (S.ξ j) v)) *
        conj (ZMod.stdAddChar (-(dotZ (S.ξ k) v))) = if j = k then (D : ℂ) ^ n else 0 := by
  have h : ∀ v : Fin n → ZMod D, ZMod.stdAddChar (-(dotZ (S.ξ j) v)) *
      conj (ZMod.stdAddChar (-(dotZ (S.ξ k) v))) = ZMod.stdAddChar (dotZ (S.ξ k - S.ξ j) v) := by
    intro v
    rw [← AddChar.map_neg_eq_conj, neg_neg, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [dotZ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  simp_rw [h]
  rw [sum_char_dot]
  by_cases hjk : j = k
  · subst hjk; simp
  · have : S.ξ k - S.ξ j ≠ 0 := fun h0 => hjk (S.inj (sub_eq_zero.mp h0)).symm
    simp [this, hjk]

/-- **Averaging identity (cross terms cancel by orthogonality on `Ξ`):**
`∑ᵥ |dftN(1_{v+Ξ^⊥}Ψ)(u)|² = (Dⁿ/N²)·∑_j |dftN Ψ(u − ξ_j)|²`. -/
theorem avgInt_eq (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) :
    S.avgInt Ψ u = (D : ℝ) ^ n / (N : ℝ) ^ 2 * ∑ j, ‖dftN Ψ (u - S.ξ j)‖ ^ 2 := by
  apply Complex.ofReal_injective
  set a : Fin N → (Fin n → ZMod D) → ℂ := fun j v => ZMod.stdAddChar (-(dotZ (S.ξ j) v))
  set F : Fin N → ℂ := fun j => dftN Ψ (u - S.ξ j)
  have hA : ∀ v, dftN (S.cut v Ψ) u * conj (dftN (S.cut v Ψ) u) =
      (1 / (N : ℂ)) ^ 2 * ∑ j, ∑ k, (F j * conj (F k)) * (a j v * conj (a k v)) := by
    intro v
    rw [S.dftN_cut, map_mul, map_sum, mul_mul_mul_comm, Finset.sum_mul_sum]
    simp only [map_mul, map_div₀, map_one, map_natCast]
    rw [sq]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    simp only [a, F]
    ring
  have hL : ((S.avgInt Ψ u : ℝ) : ℂ) =
      ∑ v, dftN (S.cut v Ψ) u * conj (dftN (S.cut v Ψ) u) := by
    rw [avgInt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Complex.mul_conj']
    push_cast; ring
  rw [hL]
  simp_rw [hA]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → ZMod D))) (t := Finset.univ)]
  simp_rw [← Finset.mul_sum]
  simp only [a, S.sum_char_pair, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.mul_conj']
  ring

/-- Shift-average of a law over `Ξ`: `(1/N)·∑_j p(u − ξ_j)`. -/
noncomputable def shiftAvg (p : (Fin n → ZMod D) → ℝ) (u : Fin n → ZMod D) : ℝ :=
  (1 / (N : ℝ)) * ∑ j, p (u - S.ξ j)

theorem sum_shift (f : (Fin n → ZMod D) → ℝ) (c : Fin n → ZMod D) :
    ∑ u, f (u - c) = ∑ u, f u :=
  Equiv.sum_comp (Equiv.subRight c) f

theorem shiftAvg_nonneg {p : (Fin n → ZMod D) → ℝ} (hp : ∀ u, 0 ≤ p u) (u : Fin n → ZMod D) :
    0 ≤ S.shiftAvg p u :=
  mul_nonneg (by have := S.pos; positivity) (Finset.sum_nonneg (fun j _ => hp _))

theorem shiftAvg_sum {p : (Fin n → ZMod D) → ℝ} (hp : ∑ u, p u = 1) :
    ∑ u, S.shiftAvg p u = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast S.pos.ne'
  simp only [shiftAvg]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [sum_shift, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  field_simp

/-- **TV contraction under the `Ξ`-shift average** (convexity of TV over the mixture). -/
theorem tvDist_shiftAvg_le (p q : (Fin n → ZMod D) → ℝ) :
    tvDist (S.shiftAvg p) (S.shiftAvg q) ≤ tvDist p q := by
  have hN : (0 : ℝ) < N := by exact_mod_cast S.pos
  unfold tvDist
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc ∑ u, |S.shiftAvg p u - S.shiftAvg q u|
      = ∑ u, (1 / (N : ℝ)) * |∑ j, (p (u - S.ξ j) - q (u - S.ξ j))| := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [shiftAvg, shiftAvg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    _ ≤ ∑ u, (1 / (N : ℝ)) * ∑ j, |p (u - S.ξ j) - q (u - S.ξ j)| :=
        Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
          (Finset.abs_sum_le_sum_abs _ _) (by positivity))
    _ = ∑ a, |p a - q a| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [sum_shift (fun a => |p a - q a|), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The **`v`-averaged QFT law** (oracle register traced out): normalized `∑ᵥ |dftN(cut v Ψ)|²`. -/
noncomputable def measAvg (Ψ : (Fin n → ZMod D) → ℂ) (u : Fin n → ZMod D) : ℝ :=
  S.avgInt Ψ u / ∑ u', S.avgInt Ψ u'

/-- **The averaged law is the `Ξ`-shift average of the plain QFT law:**
`measAvg Ψ = shiftAvg (measPn Ψ)`. -/
theorem measAvg_eq (Ψ : (Fin n → ZMod D) → ℂ) (hΨ : ∃ v, Ψ v ≠ 0) :
    S.measAvg Ψ = S.shiftAvg (measPn Ψ) := by
  funext u
  have hN : (0 : ℝ) < N := by exact_mod_cast S.pos
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  obtain ⟨u0, hu0⟩ := dftN_ne_of_ne Ψ hΨ
  have hZ : 0 < ∑ w, ‖dftN Ψ w‖ ^ 2 :=
    Finset.sum_pos' (fun w _ => by positivity) ⟨u0, Finset.mem_univ _, by positivity⟩
  have hden : ∑ u', S.avgInt Ψ u' =
      (D : ℝ) ^ n / (N : ℝ) ^ 2 * ((N : ℝ) * ∑ w, ‖dftN Ψ w‖ ^ 2) := by
    simp only [S.avgInt_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_shift (fun w => ‖dftN Ψ w‖ ^ 2), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [measAvg, hden, S.avgInt_eq, shiftAvg]
  simp only [measPn]
  rw [← Finset.sum_div]
  field_simp

end SubEnum

/-! ## The lattice instance: `Ξ = D·L* mod D` for `L = B·ℤⁿ` with `D·ℤⁿ ⊆ L` -/

section Lattice

open Real

variable {n D : ℕ} [NeZero D]

/-- Reduction of an integer vector into the register `(ZMod D)ⁿ`. -/
def modVec (a : Fin n → ℤ) : Fin n → ZMod D := fun i => (a i : ZMod D)

theorem modVec_add (a b : Fin n → ℤ) : modVec (D := D) (a + b) = modVec a + modVec b := by
  funext i; simp [modVec]

theorem modVec_sub (a b : Fin n → ℤ) : modVec (D := D) (a - b) = modVec a - modVec b := by
  funext i; simp [modVec]

theorem dotZ_modVec (a b : Fin n → ℤ) :
    dotZ (modVec (D := D) a) (modVec b) = ((∑ i, a i * b i : ℤ) : ZMod D) := by
  simp [dotZ, modVec]

theorem modVec_eq_zero_iff (a : Fin n → ℤ) :
    modVec (D := D) a = 0 ↔ ∃ c : Fin n → ℤ, a = (D : ℤ) • c := by
  constructor
  · intro h
    have hd : ∀ i, (D : ℤ) ∣ a i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose c hc using hd
    exact ⟨c, funext fun i => by simp [hc i]⟩
  · rintro ⟨c, rfl⟩
    funext i
    simp [modVec]

theorem intVec_zsmul (k : ℤ) (c : Fin n → ℤ) : intVec (k • c) = (k : ℝ) • intVec c := by
  ext i
  simp [intVec]

/-- **`D·L* ⊆ ℤⁿ`** (equivalently `D·ℤⁿ ⊆ L`): every dual point times `D` is an integer vector.
This is the explicit, much weaker replacement of `hdual` (`L* = ℤⁿ`). -/
def DualDiv (B : Euc n ≃L[ℝ] Euc n) (D : ℕ) : Prop :=
  ∀ w : Fin n → ℤ, ∃ a : Fin n → ℤ, (D : ℝ) • dualVec B w = intVec a

namespace DualDiv

variable {B : Euc n ≃L[ℝ] Euc n} (hD : DualDiv B D)

/-- The integer vector `D·B^{-T}w`. -/
noncomputable def idx (w : Fin n → ℤ) : Fin n → ℤ := (hD w).choose

theorem idx_spec (w : Fin n → ℤ) : (D : ℝ) • dualVec B w = intVec (hD.idx w) :=
  (hD w).choose_spec

theorem idx_add (w w' : Fin n → ℤ) : hD.idx (w + w') = hD.idx w + hD.idx w' := by
  apply intVec_injective
  rw [intVec_add, ← hD.idx_spec, ← hD.idx_spec, ← hD.idx_spec, dualVec_add, smul_add]

theorem idx_sub (w w' : Fin n → ℤ) : hD.idx (w - w') = hD.idx w - hD.idx w' := by
  rw [eq_sub_iff_add_eq, ← hD.idx_add, sub_add_cancel]

theorem idx_dualIdx (hB : IsIntegral B) (z : Fin n → ℤ) :
    hD.idx (hB.dualIdx z) = (D : ℤ) • z := by
  apply intVec_injective
  rw [← hD.idx_spec, hB.dualVec_dualIdx, intVec_zsmul]
  norm_cast

theorem modVec_idx_eq_zero_iff (hB : IsIntegral B) (w : Fin n → ℤ) :
    modVec (D := D) (hD.idx w) = 0 ↔ w ∈ LinearMap.range hB.dualIdx := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [modVec_eq_zero_iff, ← hB.dualVec_mem_int_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h := hD.idx_spec w
    rw [hc, intVec_zsmul] at h
    push_cast at h
    exact smul_right_injective (Euc n) hD0 h
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply intVec_injective
    rw [← hD.idx_spec, hz, intVec_zsmul]
    push_cast; rfl

theorem modVec_idx_eq_iff (hB : IsIntegral B) (w w' : Fin n → ℤ) :
    modVec (D := D) (hD.idx w) = modVec (hD.idx w') ↔ w - w' ∈ LinearMap.range hB.dualIdx := by
  rw [← hD.modVec_idx_eq_zero_iff hB, hD.idx_sub, modVec_sub, sub_eq_zero]

/-- `D·⟨B^{-T}w, y⟩ = ⟨D B^{-T} w, y⟩ ∈ ℤ`. -/
theorem inner_dual_int (w y : Fin n → ℤ) :
    (D : ℝ) * inner ℝ (dualVec B w) (intVec y) = ((∑ i, hD.idx w i * y i : ℤ) : ℝ) := by
  rw [← inner_intVec, ← hD.idx_spec, real_inner_smul_left]

end DualDiv

theorem inner_dualVec_B {B : Euc n ≃L[ℝ] Euc n} (w : Fin n → ℤ) (v : Euc n) :
    inner ℝ (dualVec B w) (B v) = inner ℝ (intVec w) v := by
  rw [dualVec, inner_dualMap, ContinuousLinearEquiv.symm_apply_apply]

variable {B : Euc n ≃L[ℝ] Euc n} (hD : DualDiv B D) (hB : IsIntegral B) {N : ℕ}
  {reps : Fin N → (Fin n → ℤ)}

theorem reps_eq_of_mem (hreps : ∀ w, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx) {j j' : Fin N}
    (h : reps j - reps j' ∈ LinearMap.range hB.dualIdx) : j = j' := by
  obtain ⟨k, _, hk⟩ := hreps (reps j)
  have e1 := hk j (by simp only [sub_self]; exact Submodule.zero_mem _)
  rw [e1, hk j' h]

/-- **The lattice enumeration `Ξ_L = {D·B^{-T}(reps j) mod D}`** — one register point per class of
`L*/ℤⁿ`; injective by irredundancy of `reps`, closed under translation by completeness. -/
noncomputable def latEnum (hreps : ∀ w, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx) :
    SubEnum n D N where
  ξ j := modVec (hD.idx (reps j))
  pos := by
    obtain ⟨j, _⟩ := (hreps 0).exists
    exact Fin.pos j
  inj := by
    intro j j' h
    exact reps_eq_of_mem hB hreps ((hD.modVec_idx_eq_iff hB _ _).mp h)
  trans := by
    intro j₀
    let f : Fin N → Fin N := fun j => (hreps (reps j + reps j₀)).choose
    have hf : ∀ j, reps j + reps j₀ - reps (f j) ∈ LinearMap.range hB.dualIdx :=
      fun j => (hreps (reps j + reps j₀)).choose_spec.1
    have hinj : Function.Injective f := by
      intro j j' h
      have h1 := hf j
      have h2 := hf j'
      rw [h] at h1
      apply reps_eq_of_mem hB hreps
      have h3 := Submodule.sub_mem _ h1 h2
      convert h3 using 1
      abel
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun j => ?_⟩
    show modVec (hD.idx (reps (f j))) = modVec (hD.idx (reps j)) + modVec (hD.idx (reps j₀))
    rw [← modVec_add, ← hD.idx_add]
    refine (hD.modVec_idx_eq_iff hB _ _).mpr ?_
    rw [← neg_sub]
    exact Submodule.neg_mem _ (hf j)

theorem latEnum_xi (hreps : ∀ w, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx) (j : Fin N) :
    (latEnum hD hB hreps).ξ j = modVec (hD.idx (reps j)) := rfl

/-- **The annihilator of `Ξ_L` is `L mod D`:** for `y ∈ ℤⁿ`,
`π(y) ∈ Ξ_L^⊥ ↔ y ∈ L = B·ℤⁿ` (uses `L** = L`, via the coordinates `⟨B^{-T}eᵢ, y⟩ = (B⁻¹y)ᵢ`). -/
theorem latEnum_annih_iff (hreps : ∀ w, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx)
    (y : Fin n → ℤ) :
    (latEnum hD hB hreps).annih (modVec y) ↔ ∃ z, intVec y = B (intVec z) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  simp only [SubEnum.annih, latEnum_xi, dotZ_modVec]
  constructor
  · intro h
    -- every `⟨B^{-T}w, y⟩` is an integer
    have hint : ∀ w : Fin n → ℤ, ∃ c : ℤ, inner ℝ (dualVec B w) (intVec y) = c := by
      intro w
      obtain ⟨j, hj, _⟩ := hreps w
      obtain ⟨z', hz'⟩ := hj
      have hw : w = reps j + hB.dualIdx z' := by rw [hz']; abel
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h j)
      refine ⟨c + ∑ i, z' i * y i, ?_⟩
      have e := hD.inner_dual_int w y
      rw [hw, hD.idx_add, hD.idx_dualIdx hB] at e
      have e2 : (∑ i, (hD.idx (reps j) + (D : ℤ) • z') i * y i : ℤ)
          = (D : ℤ) * (c + ∑ i, z' i * y i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, hc,
          mul_add, Finset.mul_sum, mul_assoc]
      rw [e2, ← hw] at e
      push_cast at e ⊢
      exact mul_left_cancel₀ hD0 e
    choose c hc using fun i : Fin n => hint (Pi.single i 1)
    refine ⟨c, ?_⟩
    have hsymm : B.symm (intVec y) = intVec c := by
      ext i
      rw [intVec_apply, coord_eq_inner, real_inner_comm, ← hc i, dualVec, inner_dualMap]
    rw [← hsymm, ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz⟩ j
    have e := hD.inner_dual_int (reps j) y
    rw [hz, inner_dualVec_B, inner_intVec] at e
    have e' : (∑ i, hD.idx (reps j) i * y i : ℤ) = (D : ℤ) * ∑ i, reps j i * z i := by
      exact_mod_cast e.symm
    rw [e']
    push_cast
    simp

/-- The **phase** `χ(−ξ_j·π v₀) = e^{−2πi⟨B^{-T}(reps j), v₀⟩}`. -/
theorem latEnum_phase (hreps : ∀ w, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx) (j : Fin N)
    (v₀ : Fin n → ℤ) :
    ZMod.stdAddChar (-(dotZ ((latEnum hD hB hreps).ξ j) (modVec v₀))) =
      Complex.exp (-(2 * π * Complex.I * (inner ℝ (dualVec B (reps j)) (intVec v₀) : ℝ))) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [latEnum_xi, dotZ_modVec, ← Int.cast_neg, ZMod.stdAddChar_coe]
  have e := hD.inner_dual_int (reps j) v₀
  have e' : inner ℝ (dualVec B (reps j)) (intVec v₀) = ((∑ i, hD.idx (reps j) i * v₀ i : ℤ) : ℝ) / D := by
    rw [← e]; field_simp
  rw [e']
  congr 1
  push_cast
  ring

end Lattice

/-! ## Piece 1: the periodized coset state over `L + v₀`, its collapse, and the `L*` form -/

section CosetState

open Real Classical

variable {n D : ℕ} [NeZero D]

/-- `y ∈ L + v₀` for `L = B·ℤⁿ`. -/
def InCoset (B : Euc n ≃L[ℝ] Euc n) (v₀ y : Fin n → ℤ) : Prop :=
  ∃ z, intVec y = B (intVec z) + intVec v₀

/-- The `n`-dimensional Gaussian `ρ_t(y) = exp(−π‖y‖²/t²)` on `ℤⁿ`. -/
noncomputable def gaussZ (t : ℝ) (y : Fin n → ℤ) : ℝ := Real.exp (-π * (∑ i, (y i : ℝ) ^ 2) / t ^ 2)

theorem gaussZ_pos (t : ℝ) (y : Fin n → ℤ) : 0 < gaussZ t y := Real.exp_pos _

theorem gaussZ_eq_prod (t : ℝ) (y : Fin n → ℤ) : gaussZ t y = ∏ i, gaussianWeight t (y i : ℝ) := by
  simp only [gaussZ, gaussianWeight, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]

theorem summable_gaussZ {t : ℝ} (ht : 0 < t) : Summable (gaussZ (n := n) t) := by
  have h := (tsum_pi_prod (fun (_ : Fin n) (k : ℤ) => ((gaussianWeight t (k : ℝ) : ℝ) : ℂ))
    (fun _ => (summable_gauss_norm ht).congr (fun k => by rw [Complex.norm_real]))).1
  refine h.congr (fun y => ?_)
  rw [gaussZ_eq_prod, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos (fun i _ => gaussianWeight_pos _ _))]

/-- **The periodized coset state** `Ψ_per(x) = ∑_{y ∈ L+v₀, y ≡ x (mod D)} ρ_t(y)` on `(ZMod D)ⁿ`
(`L + v₀ ⊆ ℤⁿ` since `B` is integral and `v₀ ∈ ℤⁿ`). -/
noncomputable def cosetPer (B : Euc n ≃L[ℝ] Euc n) (t : ℝ) (v₀ : Fin n → ℤ)
    (x : Fin n → ZMod D) : ℂ :=
  ((∑' y : Fin n → ℤ, (if InCoset B v₀ y ∧ modVec y = x then gaussZ t y else 0) : ℝ) : ℂ)

/-- `Ψ_per` of the previous run (the coset state for `L = ℤⁿ`) as a fiber sum over `ℤⁿ`. -/
theorem psiPer_fiber {t : ℝ} (ht : 0 < t) (x : Fin n → ZMod D) :
    psiPer t x = ((∑' y : Fin n → ℤ, (if modVec y = x then gaussZ t y else 0) : ℝ) : ℂ) := by
  set f : (Fin n → ℤ) → (Fin n → ℤ) := fun k i => (x i).valMinAbs + (D : ℤ) * k i with hf
  have hD : (D : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hinj : Function.Injective f := by
    intro a b hab
    funext i
    have := congrFun hab i
    simp only [f] at this
    exact mul_left_cancel₀ hD (by linarith)
  have hsupp : Function.support (fun y : Fin n → ℤ => (if modVec (D := D) y = x then gaussZ t y
      else 0)) ⊆ Set.range f := by
    intro y hy
    simp only [Function.mem_support] at hy
    split_ifs at hy with hyx
    · have hc : ∀ i, ∃ c : ℤ, y i = (x i).valMinAbs + (D : ℤ) * c := by
        intro i
        have h1 : (((x i).valMinAbs : ℤ) : ZMod D) = (y i : ZMod D) := by
          rw [ZMod.coe_valMinAbs]; exact (congrFun hyx i).symm
        obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
        exact ⟨c, by linarith⟩
      choose c hc using hc
      exact ⟨c, funext (fun i => (hc i).symm)⟩
    · exact absurd rfl hy
  rw [← hinj.tsum_eq hsupp]
  have hcast : ∀ k : Fin n → ℤ, modVec (D := D) (f k) = x := by
    intro k; funext i; simp [f, modVec]
  simp only [hcast, ↓reduceIte]
  rw [psiPer_eq_tsum ht, Complex.ofReal_tsum]
  refine tsum_congr (fun k => ?_)
  simp only [gaussZ, f]
  push_cast
  rfl

/-- **Collapse lemma (no `D·ℤⁿ ⊆ L` needed):** the register DFT of the coset state is the
modulated lattice sum `∑_{y∈L+v₀} ρ_t(y)·e^{−2πi⟨y, ũ/D⟩}`. -/
theorem dftN_cosetPer {B : Euc n ≃L[ℝ] Euc n} {t : ℝ} (ht : 0 < t) (v₀ : Fin n → ℤ)
    (u : Fin n → ZMod D) :
    dftN (cosetPer B t v₀) u = ∑' y : Fin n → ℤ, if InCoset B v₀ y then
      (gaussZ t y : ℂ) * Complex.exp (-(2 * π * Complex.I *
        (∑ i, (y i : ℂ) * ((u i).valMinAbs : ℂ)) / D)) else 0 := by
  set F : (Fin n → ZMod D) → (Fin n → ℤ) → ℂ := fun x y =>
    ZMod.stdAddChar (-(dotZ x u)) *
      (((if InCoset B v₀ y ∧ modVec y = x then gaussZ t y else 0 : ℝ)) : ℂ)
  have hsum : ∀ x, Summable (F x) := by
    intro x
    refine Summable.of_norm_bounded (summable_gaussZ ht) (fun y => ?_)
    simp only [F, norm_mul, norm_stdAddChar, one_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs
    · exact (abs_of_pos (gaussZ_pos t y)).le
    · simp [(gaussZ_pos t y).le]
  have h1 : dftN (cosetPer B t v₀) u = ∑ x, ∑' y, F x y := by
    rw [dftN_eq_dot]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [cosetPer, Complex.ofReal_tsum, ← tsum_mul_left]
  rw [h1, ← Summable.tsum_finsetSum (fun x _ => hsum x)]
  refine tsum_congr (fun y => ?_)
  have hu : u = modVec (D := D) (fun i => (u i).valMinAbs) := by
    funext i; simp [modVec, ZMod.coe_valMinAbs]
  by_cases hy : InCoset B v₀ y
  · simp only [F, hy, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (modVec y)]
    · simp only [↓reduceIte]
      rw [mul_comm]
      congr 1
      conv_lhs => rw [hu]
      rw [dotZ_modVec, ← Int.cast_neg, ZMod.stdAddChar_coe]
      congr 1
      push_cast
      ring
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [F, hy]

variable {B : Euc n ≃L[ℝ] Euc n} (hD : DualDiv B D) (hB : IsIntegral B) {N : ℕ}
  {reps : Fin N → (Fin n → ℤ)} (hreps : ∀ w, ∃! j, w - reps j ∈ LinearMap.range hB.dualIdx)

theorem inCoset_iff (v₀ y : Fin n → ℤ) :
    InCoset B v₀ y ↔ (latEnum hD hB hreps).annih (modVec y - modVec v₀) := by
  rw [← modVec_sub, latEnum_annih_iff hD hB hreps, InCoset]
  refine exists_congr (fun z => ?_)
  rw [intVec_sub, sub_eq_iff_eq_add]

/-- **Under `D·ℤⁿ ⊆ L`, the coset state is the `Ξ_L^⊥`-coset cut of the `ℤⁿ` state:**
`Ψ_per^{L+v₀} = 1_{π v₀ + L mod D} · Ψ_per^{ℤⁿ}`. -/
theorem cosetPer_eq_cut {t : ℝ} (ht : 0 < t) (v₀ : Fin n → ℤ) :
    cosetPer B t v₀ = (latEnum hD hB hreps).cut (modVec v₀) (psiPer t) := by
  funext x
  rw [cosetPer, SubEnum.cut, psiPer_fiber ht]
  split_ifs with h
  · congr 1
    refine tsum_congr (fun y => ?_)
    by_cases hy : modVec (D := D) y = x
    · have hc : InCoset B v₀ y := (inCoset_iff hD hB hreps v₀ y).mpr (by rw [hy]; exact h)
      simp [hy, hc]
    · simp [hy]
  · have hz : ∀ y : Fin n → ℤ, (if InCoset B v₀ y ∧ modVec y = x then gaussZ t y else 0) = 0 := by
      intro y
      split_ifs with hcy
      · exact absurd (by rw [← hcy.2]; exact (inCoset_iff hD hB hreps v₀ y).mp hcy.1) h
      · rfl
    simp [hz]

/-- **General-`B` Poisson form over `L*` (under `D·ℤⁿ ⊆ L`).** The register DFT of the coset
state is `tⁿ/|det B|` times a sum over the `|det B|` classes `B^{-T}(reps j) + ℤⁿ` of `L*/ℤⁿ` of
the phase `e^{−2πi⟨B^{-T}(reps j), v₀⟩}` times the dual Gaussian `ρ_{1/t}` summed over that class
(written in register coordinates: the class `j` sits at `ξ_j/D + ℤⁿ`, evaluated at `ũ/D`). -/
theorem dftN_cosetPer_dual {t : ℝ} (ht : 0 < t) (v₀ : Fin n → ℤ) (u : Fin n → ZMod D) :
    dftN (cosetPer B t v₀) u = ((t : ℂ) ^ n / (absDet B : ℂ)) *
      ∑ j, Complex.exp (-(2 * π * Complex.I * (inner ℝ (dualVec B (reps j)) (intVec v₀) : ℝ))) *
        ((∑' w : Fin n → ℤ, Real.exp (-π * t ^ 2 *
          ∑ i, ((w i : ℝ) - (((u - (latEnum hD hB hreps).ξ j) i).valMinAbs : ℝ) / D) ^ 2) : ℝ)
          : ℂ) := by
  rw [cosetPer_eq_cut hD hB hreps ht, SubEnum.dftN_cut]
  have hN : ((N : ℝ) : ℂ) = (absDet B : ℂ) := by rw [card_reps_eq_det hB hreps]
  push_cast at hN
  rw [← hN, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [latEnum_phase hD hB hreps j v₀, dftN_psiPer_lattice ht]
  ring


/-- `D·L* ⊆ ℤⁿ` in coordinates: `(B^{-T}w)ᵢ = (D·B^{-T}w)ᵢ / D`. -/
theorem dualVec_coord (w : Fin n → ℤ) (i : Fin n) :
    (dualVec B w).ofLp i = (hD.idx w i : ℝ) / D := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have h := congrArg (fun x : Euc n => x.ofLp i) (hD.idx_spec w)
  simp only [PiLp.smul_apply, smul_eq_mul, intVec_apply] at h
  rw [← h]; field_simp

/-- The bijection `Fin N × ℤⁿ ≃ ℤⁿ`, `(j, z) ↦ reps j + Bᵀz` (classes of `L*/ℤⁿ` times `ℤⁿ`). -/
noncomputable def classEquivZ : Fin N × (Fin n → ℤ) ≃ (Fin n → ℤ) :=
  Equiv.ofBijective (fun q => reps q.1 + hB.dualIdx q.2) (by
    constructor
    · rintro ⟨j, z⟩ ⟨j', z'⟩ h
      simp only at h
      have hj : j = j' := reps_eq_of_mem hB hreps ⟨z' - z, by
        rw [map_sub]; linear_combination -h⟩
      subst hj
      have hz : hB.dualIdx z = hB.dualIdx z' := add_left_cancel h
      rw [hB.dualIdx_injective hz]
    · intro w
      obtain ⟨j, ⟨z, hz⟩, _⟩ := hreps w
      exact ⟨(j, z), by simp only; rw [hz]; abel⟩)

include hD hB hreps in
/-- **General-`B` Poisson form, a single sum over `L*`.** Under `D·L* ⊆ ℤⁿ`:
`dftN Ψ_per^{L+v₀}(u) = (tⁿ/|det B|)·∑_{w∈ℤⁿ} e^{−2πi⟨B^{-T}w, v₀⟩}·ρ_{1/t}(B^{-T}w − ũ/D)`,
i.e. the modulated Poisson sum over the dual lattice `L* = B^{-T}ℤⁿ`. -/
theorem dftN_cosetPer_Lstar {t : ℝ} (ht : 0 < t) (v₀ : Fin n → ℤ) (u : Fin n → ZMod D) :
    dftN (cosetPer B t v₀) u = ((t : ℂ) ^ n / (absDet B : ℂ)) *
      ∑' w : Fin n → ℤ, Complex.exp (-(2 * π * Complex.I *
          (inner ℝ (dualVec B w) (intVec v₀) : ℝ))) *
        ((gaussianWeight (1 / t) ‖dualVec B w - liftReg u‖ : ℝ) : ℂ) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  set Φ : (Fin n → ℤ) → ℂ := fun w => Complex.exp (-(2 * π * Complex.I *
      (inner ℝ (dualVec B w) (intVec v₀) : ℝ))) *
    ((gaussianWeight (1 / t) ‖dualVec B w - liftReg u‖ : ℝ) : ℂ) with hΦ
  have hsumΦ : Summable Φ := by
    refine Summable.of_norm_bounded
      ((dualLat B).summable_mass (by positivity : (1 / t) ≠ 0) (-liftReg u)) (fun w => ?_)
    rw [hΦ, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (gaussianWeight_pos _ _), dualLat_phi, ← sub_eq_add_neg]
    have : (-(2 * π * Complex.I * (inner ℝ (dualVec B w) (intVec v₀) : ℝ) : ℂ)).re = 0 := by
      simp
    rw [this, Real.exp_zero, one_mul]
  rw [dftN_cosetPer_dual hD hB hreps ht]
  congr 1
  have hs1 : Summable (fun q => Φ (classEquivZ hB hreps q)) :=
    (classEquivZ hB hreps).summable_iff.mpr hsumΦ
  rw [← (classEquivZ hB hreps).tsum_eq Φ,
    Summable.tsum_prod' (f := fun q => Φ (classEquivZ hB hreps q)) hs1
      (fun j => hs1.comp_injective (Prod.mk_right_injective j)), tsum_fintype]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  -- the centered representative of `u − ξ_j` differs from `ũ − r_j` by `D·k`
  set r := hD.idx (reps j) with hr
  have hk : ∀ i, ∃ k : ℤ, (((u - (latEnum hD hB hreps).ξ j) i).valMinAbs : ℤ)
      = (u i).valMinAbs - r i - (D : ℤ) * k := by
    intro i
    have h1 : (((u i).valMinAbs - r i : ℤ) : ZMod D) =
        ((((u - (latEnum hD hB hreps).ξ j) i).valMinAbs : ℤ) : ZMod D) := by
      rw [ZMod.coe_valMinAbs, latEnum_xi]
      push_cast
      rw [← hr]
      rfl
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    exact ⟨-c, by linarith⟩
  choose k hk using hk
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  rw [← (Equiv.subRight k).tsum_eq]
  have hsub : ∀ w, (Equiv.subRight k) w = w - k := fun w => rfl
  refine tsum_congr (fun w => ?_)
  simp only [hsub, hΦ, classEquivZ, Equiv.ofBijective_apply]
  congr 1
  · -- phase: `⟨Bᵀz, v₀⟩ ∈ ℤ`
    rw [dualVec_add, hB.dualVec_dualIdx, inner_add_left, inner_intVec]
    push_cast
    rw [mul_add, neg_add, Complex.exp_add]
    have : Complex.exp (-(2 * π * Complex.I * ((∑ i, w i * v₀ i : ℤ) : ℂ))) = 1 := by
      rw [show -(2 * (π : ℂ) * Complex.I * ((∑ i, w i * v₀ i : ℤ) : ℂ)) =
          ((-(∑ i, w i * v₀ i) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    push_cast at this
    rw [this, mul_one]
  · -- Gaussian: `‖B^{-T}(reps j + Bᵀz) − ũ/D‖² = ∑ᵢ (wᵢ − (u−ξ_j)~ᵢ/D)²`
    congr 1
    rw [gaussianWeight, EuclideanSpace.real_norm_sq_eq]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [PiLp.sub_apply, dualVec_coord hD, hD.idx_add, hD.idx_dualIdx hB, ← hr]
    have hki : ((((u i - (latEnum hD hB hreps).ξ j i)).valMinAbs : ℤ) : ℝ)
        = ((u i).valMinAbs : ℝ) - (r i : ℝ) - (D : ℝ) * (k i : ℝ) := by exact_mod_cast hk i
    simp only [liftReg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hki]
    push_cast
    field_simp
    ring

end CosetState

/-! ## Piece 2: averaging over `v₀ ∈ ℤⁿ/L` and the explicit `δ` -/

section Average

variable {n D N : ℕ} [NeZero D] (S : SubEnum n D N)

/-- **Averaged cross-term bound (abstract `Ξ`).** Tracing out the coset label, the QFT law of the
`Ξ^⊥`-coset-cut truncated Gaussian is within `deltaQFT` of the `Ξ`-shift average of `pRef`:
the cross terms with `ξ_j ≠ ξ_k` cancel exactly (`avgInt_eq`), and the truncation and `ℤⁿ`-shift
cross terms contract under the mixture (`tvDist_shiftAvg_le`). -/
theorem tvDist_avg_ref {t : ℝ} (ht : 0 < t) :
    tvDist (S.measAvg (psiTrunc t)) (S.shiftAvg (pRef t)) ≤ deltaQFT n D t := by
  rw [S.measAvg_eq _ (psiTrunc_ne t)]
  exact (S.tvDist_shiftAvg_le _ _).trans (tvDist_qft_ref ht)

end Average

/-! ## Piece 3: the general-`B` model register law and the `hdual`-free transfer -/

section ModelB

open Real

variable {D : ℕ} [NeZero D] {n : ℕ} {M : DualCosetModel n} (hD : DualDiv M.B D)
  {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin n → ℤ)} (hreps : M.IsReps hB reps)

/-- **General-`B` register readout** of a latent pair `(w, z)`: the sample `B^{-T}w + z/D` times `D`
is the integer vector `D·B^{-T}w + z`; read it mod `D`. -/
noncomputable def regMapB (p : (Fin n → ℤ) × (Fin n → ℤ)) : Fin n → ZMod D :=
  modVec (hD.idx p.1 + p.2)

theorem modVec_idx_class (w : Fin n → ℤ) :
    modVec (D := D) (hD.idx w) = (latEnum hD hB hreps).ξ (M.classIdx hreps w) := by
  exact (hD.modVec_idx_eq_iff hB _ _).mpr ((M.classIdx_eq_iff hreps w _).mp rfl)

/-- With `D·L* ⊆ ℤⁿ`, `P = (1/D)·I`, `c = 0`, every model sample is the centered lift of its
general-`B` register readout plus an integer vector (no `hdual`). -/
theorem sample_eq_lift_addB (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    ∃ a : Fin n → ℤ, M.sample p = liftReg (regMapB hD p) + intVec a := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hcz : ∀ i, ∃ c : ℤ, (hD.idx p.1 + p.2) i =
      (((hD.idx p.1 + p.2) i : ZMod D)).valMinAbs + (D : ℤ) * c := by
    intro i
    have h1 : (((((hD.idx p.1 + p.2) i : ZMod D)).valMinAbs : ℤ) : ZMod D) =
        ((hD.idx p.1 + p.2) i : ZMod D) := ZMod.coe_valMinAbs _
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    exact ⟨c, by linarith⟩
  choose c hc' using hcz
  refine ⟨c, ?_⟩
  have hdv : dualVec M.B p.1 = (D : ℝ)⁻¹ • intVec (hD.idx p.1) := by
    rw [← hD.idx_spec, smul_smul, inv_mul_cancel₀ hD0, one_smul]
  have hφ : M.grid.φ p.2 = M.P (intVec p.2) := rfl
  rw [DualCosetModel.sample, hdv, hφ, hP, hc, add_zero, ← smul_add, ← intVec_add]
  ext i
  have hz : (((hD.idx p.1 + p.2) i : ℤ) : ℝ) =
      ((((hD.idx p.1 + p.2) i : ZMod D)).valMinAbs : ℝ) + (D : ℝ) * (c i : ℝ) := by
    exact_mod_cast hc' i
  have e1 : (intVec (hD.idx p.1 + p.2)).ofLp i = (((hD.idx p.1 + p.2) i : ℤ) : ℝ) := rfl
  have e2 : (liftReg (regMapB hD p) + intVec c).ofLp i =
      ((((hD.idx p.1 + p.2) i : ZMod D)).valMinAbs : ℝ) / D + (c i : ℝ) := rfl
  rw [PiLp.smul_apply, e1, e2, hz, smul_eq_mul]
  field_simp

/-- `Pr[z ∈ T] = D_{Λ+c,s}(T)`. -/
theorem prob_snd_eq (T : Set (Fin n → ℤ)) :
    M.prob {p | p.2 ∈ T} = M.grid.cosetProb M.s M.c T := by
  rw [M.prob_eq]
  change ∑' w, M.yW w * M.grid.cosetProb M.s M.c T = _
  rw [tsum_mul_right, M.tsum_yW, one_mul]

theorem cosetProb_reg {t : ℝ} (ht : 0 < t) (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (hs : M.s = dualWidthRho t) (v : Fin n → ZMod D) :
    M.grid.cosetProb M.s M.c {z | modVec (D := D) z = v} = pRef t v := by
  rw [← prob_snd_eq, ← regImage_eq ht hP hc hs v, DualCosetModel.prob]
  refine tsum_congr (fun p => ?_)
  have e : modVec (D := D) p.2 = regMap (D := D) p := rfl
  by_cases h : regMap (D := D) p = v
  · rw [Set.indicator_of_mem (show p ∈ {p : (Fin n → ℤ) × (Fin n → ℤ) | p.2 ∈
      {z | modVec (D := D) z = v}} from by simp only [Set.mem_ofPred_eq]; rw [e]; exact h), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [Set.indicator_of_notMem (show p ∉ {p : (Fin n → ℤ) × (Fin n → ℤ) | p.2 ∈
      {z | modVec (D := D) z = v}} from by simp only [Set.mem_ofPred_eq]; rw [e]; exact h), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The general-`B` model register law**: the class mixture
`p_M(u) = ∑_j classProb(B^{-T}reps j)·pRef t (u − ξ_j)`. -/
noncomputable def regLawB (t : ℝ) (u : Fin n → ZMod D) : ℝ :=
  ∑ j, M.classProb (dualVec M.B (reps j)) * pRef t (u - (latEnum hD hB hreps).ξ j)

/-- **Register image of `DualCosetModel` with general `B`:**
`Pr[regMapB(w,z) = u] = ∑_j classProb_j · pRef t (u − ξ_j)`. -/
theorem regImageB_eq {t : ℝ} (ht : 0 < t) (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (hs : M.s = dualWidthRho t) (u : Fin n → ZMod D) :
    ∑' p : (Fin n → ℤ) × (Fin n → ℤ), (if regMapB hD p = u then M.wt p else 0) =
      regLawB hD hreps t u := by
  classical
  set S := latEnum hD hB hreps
  have hpt : ∀ p : (Fin n → ℤ) × (Fin n → ℤ), (if regMapB hD p = u then M.wt p else 0) =
      ∑ j, {p : (Fin n → ℤ) × (Fin n → ℤ) | M.classIdx hreps p.1 = j ∧
        p.2 ∈ {z | modVec (D := D) z = u - S.ξ j}}.indicator M.wt p := by
    intro p
    rw [Finset.sum_eq_single (M.classIdx hreps p.1)]
    · have hiff : regMapB hD p = u ↔ modVec (D := D) p.2 = u - S.ξ (M.classIdx hreps p.1) := by
        rw [regMapB, modVec_add, modVec_idx_class hD hreps, eq_sub_iff_add_eq, add_comm]
      by_cases h : regMapB hD p = u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Set.indicator_of_mem]
        exact ⟨rfl, hiff.mp h⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Set.indicator_of_notMem]
        rintro ⟨_, h2⟩
        exact h (hiff.mpr h2)
    · intro j _ hj
      rw [Set.indicator_of_notMem]
      rintro ⟨h1, _⟩
      exact hj h1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [tsum_congr hpt, Summable.tsum_finsetSum (fun j _ => M.summable_wt.indicator _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change M.prob _ = _
  rw [M.prob_classIdx_inter hreps j, cosetProb_reg ht hP hc hs]

theorem regLawB_nonneg {t : ℝ} (ht : 0 < t) (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (hs : M.s = dualWidthRho t) (u : Fin n → ZMod D) : 0 ≤ regLawB hD hreps t u := by
  rw [← regImageB_eq hD hreps ht hP hc hs u]
  exact tsum_nonneg (fun p => by split_ifs; exacts [M.wt_nonneg p, le_rfl])

theorem regLawB_sum {t : ℝ} (ht : 0 < t) : ∑ u, regLawB hD hreps t u = 1 := by
  simp only [regLawB]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [SubEnum.sum_shift (fun u => pRef t u), pRef_sum ht, mul_one]
  exact M.classProb_sum hB hreps

/-- **Class-uniformity term:** under `L*`-smoothing (`hsm`, as in `classProb_uniform`),
`TV(p_M, shiftAvg pRef) ≤ ε/(1−ε)`. -/
theorem tvDist_regLawB_shiftAvg {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) :
    tvDist (regLawB hD hreps t) ((latEnum hD hB hreps).shiftAvg (pRef t)) ≤ ε / (1 - ε) := by
  set S := latEnum hD hB hreps
  have hε0 : 0 ≤ ε := hsm.nonneg M.σ_pos.ne'
  have hN : (0 : ℝ) < N := by exact_mod_cast S.pos
  have hdet : absDet M.B = N := (card_reps_eq_det hB hreps).symm
  have h1e : 0 < 1 - ε := by linarith
  have hcl : ∀ j, |M.classProb (dualVec M.B (reps j)) - 1 / N| ≤ 2 * ε / ((1 - ε) * N) := by
    intro j
    obtain ⟨hlo, hhi⟩ := M.classProb_uniform hB hreps hε hsm j
    rw [hdet] at hlo hhi
    rw [abs_sub_le_iff]
    constructor
    · have : (1 + ε) / (1 - ε) * (1 / (N : ℝ)) - 1 / N = 2 * ε / ((1 - ε) * N) := by
        field_simp; ring
      linarith
    · have e : 1 / (N : ℝ) - (1 - ε) / (1 + ε) * (1 / N) = 2 * ε / ((1 + ε) * N) := by
        field_simp; ring
      have hle : 2 * ε / ((1 + ε) * N) ≤ 2 * ε / ((1 - ε) * N) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith) hN.le)
      linarith
  unfold tvDist
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ∑ u, |regLawB hD hreps t u - S.shiftAvg (pRef t) u|
      = ∑ u, |∑ j, (M.classProb (dualVec M.B (reps j)) - 1 / N) * pRef t (u - S.ξ j)| := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [regLawB, SubEnum.shiftAvg, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ ≤ ∑ u, ∑ j, (2 * ε / ((1 - ε) * N)) * pRef t (u - S.ξ j) := by
        refine Finset.sum_le_sum (fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun j _ => ?_)))
        rw [abs_mul, abs_of_nonneg (pRef_nonneg ht _)]
        exact mul_le_mul_of_nonneg_right (hcl j) (pRef_nonneg ht _)
    _ = 2 * ε / ((1 - ε) * N) * N := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, SubEnum.sum_shift (fun u => pRef t u), pRef_sum ht, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = ε / (1 - ε) * 2 := by field_simp

/-- **The explicit `δ` for general `L`:** `δ_L(n, D, t, ε) = deltaQFT n D t + ε/(1−ε)`. -/
noncomputable def deltaCoset (n D : ℕ) (t ε : ℝ) : ℝ := deltaQFT n D t + ε / (1 - ε)

/-- **Single-sample bound for general `L`:** the `v₀`-averaged QFT law of the coset-cut truncated
Gaussian is within `δ_L` of the general-`B` model register law. -/
theorem tvDist_regLawB_measAvg {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : ε < 1)
    (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc n)) ε M.σ) :
    tvDist (regLawB hD hreps t) ((latEnum hD hB hreps).measAvg (psiTrunc t)) ≤
      deltaCoset n D t ε := by
  have h1 := tvDist_regLawB_shiftAvg hD hreps ht hε hsm
  have h2 := tvDist_avg_ref (latEnum hD hB hreps) ht
  rw [tvDist_comm] at h2
  rw [deltaCoset]
  linarith [tvDist_triangle (regLawB hD hreps t) ((latEnum hD hB hreps).shiftAvg (pRef t))
    ((latEnum hD hB hreps).measAvg (psiTrunc t))]

theorem measAvg_nonneg (S : SubEnum n D N) (Ψ : (Fin n → ZMod D) → ℂ) (hΨ : ∃ v, Ψ v ≠ 0)
    (u : Fin n → ZMod D) : 0 ≤ S.measAvg Ψ u := by
  rw [S.measAvg_eq Ψ hΨ]; exact S.shiftAvg_nonneg (measPn_nonneg Ψ) u

theorem measAvg_sum (S : SubEnum n D N) (Ψ : (Fin n → ZMod D) → ℂ) (hΨ : ∃ v, Ψ v ≠ 0) :
    ∑ u, S.measAvg Ψ u = 1 := by
  rw [S.measAvg_eq Ψ hΨ]; exact S.shiftAvg_sum (measPn_sum_one Ψ hΨ)

/-- **Register image of `K` i.i.d. model samples, general `B`.** -/
theorem jointProb_regB_eq {t : ℝ} (ht : 0 < t) (hP : ∀ x, M.P x = (D : ℝ)⁻¹ • x) (hc : M.c = 0)
    (hs : M.s = dualWidthRho t) {K : ℕ} (E : Finset (Fin K → Fin n → ZMod D)) :
    M.jointProb K {ω | (fun k => regMapB hD (ω k)) ∈ E} =
      ∑ u ∈ E, ∏ k, regLawB hD hreps t (u k) := by
  classical
  rw [DualCosetModel.jointProb, QWEEG.QFT.meas_pi_pushEvent]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun k _ => ?_
  rw [DualCosetModel.meas_apply, ENNReal.toReal_ofReal (M.prob_nonneg _), DualCosetModel.prob,
    ← regImageB_eq hD hreps ht hP hc hs]
  refine tsum_congr fun p => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

end ModelB

section RecoverB

variable {D : ℕ} [NeZero D] {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)}
  {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps}
  {a : Fin m → G} {x g : G} {K : ℕ}

/-- Under `ℤⁿ`-invariance of the post-processing (`hinv`) and `D·L* ⊆ ℤⁿ`, every model
configuration in the dlog event reads out, via `regMapB`, into `qftEvent` (no `hdual`). -/
theorem dlogEvent_sub_regB (O : ProbReductionOracle M hB reps hreps a x g K)
    (hD : DualDiv M.B D) (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    O.dlogEvent ⊆ {ω | (fun k => regMapB hD (ω k)) ∈ qftEvent (D := D) O} := by
  intro ω hω
  obtain ⟨k₀, hrec, hx⟩ := hω
  have hsa : ∀ k, ∃ z, M.sample (ω k) = liftReg (regMapB hD (ω k)) + intVec z :=
    fun k => sample_eq_lift_addB hD hP hc (ω k)
  choose z hz using hsa
  simp only [Set.mem_ofPred_eq, mem_qftEvent]
  refine ⟨k₀, ?_, hx⟩
  have hfun : (fun k => M.sample (ω k)) = fun k => liftReg (regMapB hD (ω k)) + intVec (z k) :=
    funext hz
  rw [hfun] at hrec
  unfold ProbReductionOracle.recover at hrec ⊢
  rw [hinv] at hrec
  exact hrec

/-- **`hdual`-free QFT-law recovery (product form), general integral `B`.**
`K` i.i.d. outcomes of the `v₀`-averaged QFT law of the coset state over `L = Bℤⁿ`
(`measAvg` of the `Ξ_L^⊥`-cut truncated Gaussian), post-processed on their centered lifts,
recover a valid discrete log with probability
`≥ ((1−ε)/(1+ε))^K·p_red·(1 − 2^{−(m+2)}(1+ε')/(1−ε'))^K − K·(deltaQFT + ε/(1−ε))`.
Replaces `hdual` (`L* = ℤⁿ`) by the explicit `hD : D·L* ⊆ ℤⁿ`. -/
theorem regev_qft_recover_coset (O : ProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1)
    {t : ℝ} (ht : 0 < t) (hD : DualDiv M.B D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, (latEnum hD hB hreps).measAvg (psiTrunc t) (u k) := by
  have h1 := regev_prob_recover O hsol hε hsm hε' hgrid hp
  have h2 := QWEEG.jointProb_mono M (dlogEvent_sub_regB O hD hP hc hinv)
  rw [jointProb_regB_eq hD hreps ht hP hc hs] at h2
  have h3 := qft_recover_transfer (regLawB hD hreps t)
    ((latEnum hD hB hreps).measAvg (psiTrunc t))
    (regLawB_nonneg hD hreps ht hP hc hs) (measAvg_nonneg _ _ (psiTrunc_ne t))
    (regLawB_sum hD hreps ht) (measAvg_sum _ _ (psiTrunc_ne t)) K
    (qftEvent (D := D) O) (h1.trans h2)
  have h4 := tvDist_regLawB_measAvg hD hreps ht hε hsm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- **`hdual`-free QFT-law recovery (union-bound form), general integral `B`.** -/
theorem regev_qft_recover_coset_union (O : ProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    {t : ℝ} (ht : 0 < t) (hD : DualDiv M.B D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, (latEnum hD hB hreps).measAvg (psiTrunc t) (u k) := by
  have h1 := regev_prob_recover_union O hsol hε hsm hε' hgrid
  have h2 := QWEEG.jointProb_mono M (dlogEvent_sub_regB O hD hP hc hinv)
  rw [jointProb_regB_eq hD hreps ht hP hc hs] at h2
  have h3 := qft_recover_transfer (regLawB hD hreps t)
    ((latEnum hD hB hreps).measAvg (psiTrunc t))
    (regLawB_nonneg hD hreps ht hP hc hs) (measAvg_nonneg _ _ (psiTrunc_ne t))
    (regLawB_sum hD hreps ht) (measAvg_sum _ _ (psiTrunc_ne t)) K
    (qftEvent (D := D) O) (h1.trans h2)
  have h4 := tvDist_regLawB_measAvg hD hreps ht hε hsm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

end RecoverB

/-! ## Deriving `DualDiv B D` from `|det B| ∣ D` (Cramer / adjugate) -/

section DetDiv

open Real

variable {n : ℕ} {B : Euc n ≃L[ℝ] Euc n} (hB : IsIntegral B)

/-- The integer determinant of the integral basis (`det Bᵀ = det B`). -/
theorem det_dualIdx_eq : LinearMap.det hB.dualIdx = hB.matT.det := by
  rw [IsIntegral.dualIdx, LinearMap.det_toLin']

/-- **`|det B|` as a natural number:** `(natAbs (det Bᵀ) : ℝ) = absDet B`. -/
theorem natAbs_det_eq_absDet :
    ((Int.natAbs (LinearMap.det hB.dualIdx) : ℕ) : ℝ) = absDet B := by
  rw [Nat.cast_natAbs, Int.cast_abs, hB.det_dualIdx, absDet]

/-- **Adjugate integrality (Cramer):** if `|det B| ∣ D` then `D·ℤⁿ ⊆ Bᵀℤⁿ`, i.e.
`D·w = Bᵀ z` with `z = ±(D/|det|)·adj(Bᵀ)·w` integral. -/
theorem smul_mem_range_dualIdx {D : ℕ} (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (w : Fin n → ℤ) : (D : ℤ) • w ∈ LinearMap.range hB.dualIdx := by
  obtain ⟨k, hk⟩ := hdet
  set d := hB.matT.det with hd
  rw [det_dualIdx_eq hB] at hk
  refine ⟨((Int.sign d * (k : ℤ)) • (hB.matT.adjugate.mulVec w)), ?_⟩
  rw [IsIntegral.dualIdx, Matrix.toLin'_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, ← hd, Matrix.smul_mulVec, Matrix.one_mulVec, hk]
  have h : Int.sign d * d = (Int.natAbs d : ℤ) := by
    rcases lt_trichotomy d 0 with h0 | h0 | h0
    · rw [Int.sign_eq_neg_one_of_neg h0, Int.ofNat_natAbs_of_nonpos h0.le]; ring
    · rw [h0]; simp
    · rw [Int.sign_eq_one_of_pos h0, Int.natAbs_of_nonneg h0.le]; ring
  rw [smul_smul]
  congr 1
  rw [← hd]
  push_cast at h ⊢
  linear_combination (k : ℤ) * h

/-- **`DualDiv B D` from `|det B| ∣ D`.** For an integral basis, `D·B^{-T}ℤⁿ ⊆ ℤⁿ` whenever the
integer determinant divides `D`. -/
theorem dualDiv_of_dvd {D : ℕ} (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D) :
    DualDiv B D := by
  intro w
  obtain ⟨z, hz⟩ := smul_mem_range_dualIdx hB hdet w
  refine ⟨z, ?_⟩
  have h1 := hB.dualVec_dualIdx z
  rw [hz, dualVec, intVec_zsmul, map_smul] at h1
  rw [← h1]
  simp [dualVec]

/-- **Convenience form:** `|det B| ∣ D` (as integers) gives `D = k·absDet B` over `ℝ`. -/
theorem exists_nat_mul_absDet {D : ℕ} (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D) :
    ∃ k : ℕ, (D : ℝ) = k * absDet B := by
  obtain ⟨k, hk⟩ := hdet
  exact ⟨k, by rw [hk, Nat.cast_mul, ← natAbs_det_eq_absDet hB, mul_comm]⟩

/-- Converse of the convenience form (`absDet B` is a natural number for an integral `B`). -/
theorem dvd_of_exists_nat_mul_absDet {D : ℕ} (h : ∃ k : ℕ, (D : ℝ) = k * absDet B) :
    Int.natAbs (LinearMap.det hB.dualIdx) ∣ D := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [← natAbs_det_eq_absDet hB, mul_comm] at hk
  exact_mod_cast hk

end DetDiv

section RecoverDet

variable {D : ℕ} [NeZero D] {G : Type*} [CommGroup G] {m : ℕ} {M : DualCosetModel (m + 2)}
  {hB : IsIntegral M.B} {N : ℕ} {reps : Fin N → (Fin (m + 2) → ℤ)} {hreps : M.IsReps hB reps}
  {a : Fin m → G} {x g : G} {K : ℕ}

/-- **Recovery with `|det B| ∣ D` in place of `DualDiv`** (product form). The register law is the
`v₀`-averaged QFT law of the coset state, with `Ξ_L` built from `dualDiv_of_dvd`. -/
theorem regev_qft_recover_det (O : ProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1)
    {t : ℝ} (ht : 0 < t) (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB hreps).measAvg (psiTrunc t) (u k) :=
  regev_qft_recover_coset O hsol hε hsm hε' hgrid hp ht (dualDiv_of_dvd hB hdet) hP hc hs hinv

/-- **Recovery with `|det B| ∣ D` (union-bound form).** -/
theorem regev_qft_recover_det_union (O : ProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    {t : ℝ} (ht : 0 < t) (hdet : Int.natAbs (LinearMap.det hB.dualIdx) ∣ D)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red - K * ((1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')))
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, (latEnum (dualDiv_of_dvd hB hdet) hB hreps).measAvg (psiTrunc t) (u k) :=
  regev_qft_recover_coset_union O hsol hε hsm hε' hgrid ht (dualDiv_of_dvd hB hdet) hP hc hs hinv

/-- The same with the divisibility phrased as `D = k·|det B|` over `ℝ`. -/
theorem regev_qft_recover_det_real (O : ProbReductionOracle M hB reps hreps a x g K)
    (hsol : ∃ k : ℤ, x = g ^ k)
    {ε : ℝ} (hε : ε < 1) (hsm : IsSmooth (ContinuousLinearEquiv.refl ℝ (Euc (m + 2))) ε M.σ)
    {ε' : ℝ} (hε' : ε' < 1) (hgrid : IsSmooth M.P ε' M.s)
    (hp : (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε')) ≤ 1)
    {t : ℝ} (ht : 0 < t) (hk : ∃ k : ℕ, (D : ℝ) = k * absDet M.B)
    (hP : ∀ v, M.P v = (D : ℝ)⁻¹ • v) (hc : M.c = 0) (hs : M.s = dualWidthRho t)
    (hinv : ∀ (v : Fin K → Euc (m + 2)) (z : Fin K → Fin (m + 2) → ℤ),
      O.reduce (fun k => v k + intVec (z k)) = O.reduce v) :
    ((1 - ε) / (1 + ε)) ^ K * O.p_red * (1 - (1 / 2) ^ (m + 2) * ((1 + ε') / (1 - ε'))) ^ K
        - K * deltaCoset (m + 2) D t ε
      ≤ ∑ u ∈ qftEvent (D := D) O,
          ∏ k, (latEnum (dualDiv_of_dvd hB (dvd_of_exists_nat_mul_absDet hB hk)) hB hreps).measAvg
            (psiTrunc t) (u k) :=
  regev_qft_recover_det O hsol hε hsm hε' hgrid hp ht (dvd_of_exists_nat_mul_absDet hB hk) hP hc hs hinv

end RecoverDet

end QWEEG.QFT
