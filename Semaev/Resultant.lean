import Semaev.MvPoly

/-!
# Sylvester Matrix Determinant & Quadratic Resultant

Defines:
- Exact `n × n` matrix determinant `matDet` via Laplace expansion along column 0
- Exact `(d + 2) × (d + 2)` Sylvester matrix `sylvesterMatrix` and determinant `sylvesterDet`
  for a polynomial `f(U) = ∑_{k=0}^d a_k U^k` and a quadratic `g(U) = c_2 U^2 + c_1 U + c_0`
- Exact `2 × 2` homogenized companion matrix `HMat` and proof of the fundamental identity:
    `det (HMat d a c2 c1 c0) = c2 ^ d * sylvesterDet d a c2 c1 c0`
- Multiplicativity of `sylvesterDet` over any `IsDomain R` (with `c2 ≠ 0`)
- Exact evaluation at a squared linear factor:
    `sylvesterDet d a 1 (-2 * r) (r ^ 2) = (evalPoly d a r) ^ 2`
- Lifting to `quadRes v d f g : MvPoly R` along with the multilinear row-degree bound
  and top-degree coefficient extraction theorem.
-/

namespace Semaev

section MatrixDet

variable {R : Type} [Lean.Grind.CommRing R]

/-- Skip index `r` in `Fin (n + 1)`: maps `i < r` to `i` and `i ≥ r` to `i + 1`. -/
def skipIdx {n : Nat} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipIdx_ne {n : Nat} (r : Fin (n + 1)) (i : Fin n) : skipIdx r i ≠ r := by
  unfold skipIdx
  by_cases h : i.val < r.val
  · simp only [h, dite_true]; intro heq; have := congrArg Fin.val heq; simp at this; omega
  · simp only [h, dite_false]; intro heq; have := congrArg Fin.val heq; simp at this; omega

theorem skipIdx_inj {n : Nat} (r : Fin (n + 1)) {i j : Fin n} (h : skipIdx r i = skipIdx r j) : i = j := by
  unfold skipIdx at h
  by_cases hi : i.val < r.val <;> by_cases hj : j.val < r.val <;>
    simp only [hi, hj, dite_true, dite_false] at h
  · have hv := congrArg Fin.val h; simp at hv; exact Fin.ext hv
  · have hv := congrArg Fin.val h; simp at hv; omega
  · have hv := congrArg Fin.val h; simp at hv; omega
  · have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega)

/-- `(-1)^k` in any `Lean.Grind.CommRing R`. -/
def signPow (k : Nat) : R := if k % 2 = 0 then 1 else -1

theorem signPow_succ (k : Nat) : signPow (R := R) (k + 1) = -signPow k := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]; grind

/-- Remove row `r` and column `0` from an `(n+1)×(n+1)` matrix. -/
def minor0 {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → R) (r : Fin (n + 1)) :
    Fin n → Fin n → R :=
  fun i j => M (skipIdx r i) ⟨j.val + 1, by omega⟩

/-- Exact `n × n` determinant via Laplace expansion along column `0`. -/
def matDet : {n : Nat} → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | n + 1, M =>
    listSum (List.finRange (n + 1)) (fun r => signPow r.val * M r 0 * matDet (minor0 M r))

/-- Replace row `r0` of matrix `M` with vector `v`. -/
def updateRow {n : Nat} (M : Fin n → Fin n → R) (r0 : Fin n) (v : Fin n → R) :
    Fin n → Fin n → R :=
  fun i j => if i = r0 then v j else M i j

theorem matDet_congr {n : Nat} {M1 M2 : Fin n → Fin n → R} (h : ∀ i j, M1 i j = M2 i j) :
    matDet M1 = matDet M2 := by
  have heq : M1 = M2 := funext (fun i => funext (fun j => h i j))
  rw [heq]

/-- Determinant is homogeneous in a single row. -/
theorem matDet_updateRow_smul {n : Nat} (M : Fin n → Fin n → R) (r0 : Fin n) (c : R) (v : Fin n → R) :
    matDet (updateRow M r0 (fun j => c * v j)) = c * matDet (updateRow M r0 v) := by
  induction n with
  | zero => exact Fin.elim0 r0
  | succ n ih =>
    simp only [matDet]
    rw [← listSum_mul_left]
    apply listSum_congr (List.finRange (n + 1))
    intro r _
    by_cases hr : r = r0
    · subst hr
      have hmin : minor0 (updateRow M r (fun j => c * v j)) r = minor0 (updateRow M r v) r := by
        funext i j; simp only [minor0, updateRow, skipIdx_ne r i, ite_false]
      simp only [updateRow, ite_true, hmin]; grind
    · have hex : ∃ i0 : Fin n, skipIdx r i0 = r0 := by
        by_cases hlt : r0.val < r.val
        · refine ⟨⟨r0.val, by omega⟩, ?_⟩
          unfold skipIdx; simp [hlt]
        · refine ⟨⟨r0.val - 1, by omega⟩, ?_⟩
          have hne : r0.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          have hge : ¬ (r0.val - 1 < r.val) := by omega
          unfold skipIdx; simp only [hge, dite_false]; apply Fin.ext; dsimp only; omega
      rcases hex with ⟨i0, hi0⟩
      have hmin1 : minor0 (updateRow M r0 (fun j => c * v j)) r =
          updateRow (minor0 M r) i0 (fun j => c * v ⟨j.val + 1, by omega⟩) := by
        funext i j; simp only [minor0, updateRow]
        by_cases hi : i = i0
        · subst hi; simp [hi0]
        · have hne : skipIdx r i ≠ r0 := fun heq => hi (skipIdx_inj r (heq.trans hi0.symm))
          simp [hi, hne]
      have hmin2 : minor0 (updateRow M r0 v) r =
          updateRow (minor0 M r) i0 (fun j => v ⟨j.val + 1, by omega⟩) := by
        funext i j; simp only [minor0, updateRow]
        by_cases hi : i = i0
        · subst hi; simp [hi0]
        · have hne : skipIdx r i ≠ r0 := fun heq => hi (skipIdx_inj r (heq.trans hi0.symm))
          simp [hi, hne]
      rw [hmin1, hmin2, ih (minor0 M r) i0 (fun j => v ⟨j.val + 1, by omega⟩)]
      simp only [updateRow, hr, ite_false]; grind

/-- Determinant is additive in a single row. -/
theorem matDet_updateRow_add {n : Nat} (M : Fin n → Fin n → R) (r0 : Fin n) (v1 v2 : Fin n → R) :
    matDet (updateRow M r0 (fun j => v1 j + v2 j)) =
    matDet (updateRow M r0 v1) + matDet (updateRow M r0 v2) := by
  induction n with
  | zero => exact Fin.elim0 r0
  | succ n ih =>
    simp only [matDet]
    rw [← listSum_add]
    apply listSum_congr (List.finRange (n + 1))
    intro r _
    by_cases hr : r = r0
    · subst hr
      have hmin1 : minor0 (updateRow M r (fun j => v1 j + v2 j)) r = minor0 M r := by
        funext i j; simp only [minor0, updateRow, skipIdx_ne r i, ite_false]
      have hmin2 : minor0 (updateRow M r v1) r = minor0 M r := by
        funext i j; simp only [minor0, updateRow, skipIdx_ne r i, ite_false]
      have hmin3 : minor0 (updateRow M r v2) r = minor0 M r := by
        funext i j; simp only [minor0, updateRow, skipIdx_ne r i, ite_false]
      simp only [updateRow, ite_true, hmin1, hmin2, hmin3]; grind
    · have hex : ∃ i0 : Fin n, skipIdx r i0 = r0 := by
        by_cases hlt : r0.val < r.val
        · exact ⟨⟨r0.val, by omega⟩, by unfold skipIdx; simp [hlt]⟩
        · have hne : r0.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          have hge : ¬ (r0.val - 1 < r.val) := by omega
          exact ⟨⟨r0.val - 1, by omega⟩, by unfold skipIdx; simp only [hge, dite_false]; apply Fin.ext; dsimp only; omega⟩
      rcases hex with ⟨i0, hi0⟩
      have hmin : ∀ w : Fin (n + 1) → R, minor0 (updateRow M r0 w) r =
          updateRow (minor0 M r) i0 (fun j => w ⟨j.val + 1, by omega⟩) := by
        intro w; funext i j; simp only [minor0, updateRow]
        by_cases hi : i = i0
        · subst hi; simp [hi0]
        · have hne : skipIdx r i ≠ r0 := fun heq => hi (skipIdx_inj r (heq.trans hi0.symm))
          simp [hi, hne]
      rw [hmin (fun j => v1 j + v2 j), hmin v1, hmin v2]
      rw [ih (minor0 M r) i0 (fun j => v1 ⟨j.val + 1, by omega⟩) (fun j => v2 ⟨j.val + 1, by omega⟩)]
      simp only [updateRow, hr, ite_false]; grind

/-- Determinant vanishes when two distinct rows are identical. -/
theorem matDet_eq_zero_of_row_eq {n : Nat} (M : Fin n → Fin n → R) {r1 r2 : Fin n}
    (hne : r1 ≠ r2) (heq : ∀ j, M r1 j = M r2 j) : matDet M = 0 := by
  induction n with
  | zero => exact Fin.elim0 r1
  | succ n ih =>
    -- Without loss of generality r1 < r2
    suffices hlt : ∀ {a b : Fin (n + 1)}, a.val < b.val → (∀ j, M a j = M b j) → matDet M = 0 by
      by_cases h : r1.val < r2.val
      · exact hlt h heq
      · have h2 : r2.val < r1.val := by
          have : r1.val ≠ r2.val := fun e => hne (Fin.ext e)
          omega
        exact hlt h2 (fun j => (heq j).symm)
    intro a b hab heq_ab
    simp only [matDet]
    -- Split the sum into r = a, r = b, and r ∉ {a, b}.
    -- For r ∉ {a, b}, minor0 M r still has two equal rows so its det is 0 by ih.
    -- For r = a vs r = b, the minors differ by moving a row across (b - a - 1) adjacent swaps?
    -- Wait: when r = a, row b sits at index (b - 1); when r = b, row a sits at index a!
    -- Even better: prove adjacent equal rows first, OR prove swapping two rows negates matDet!
    -- Let's prove swapping ANY two adjacent rows negates matDet? Actually for a < b, if b = a + 1
    -- then minor0 M a = minor0 M b ON THE NOSE, and signPow a + signPow (a+1) = 0!!
    -- Wait: what if b > a + 1? Let's prove it for general a < b by induction on (b - a)!
    -- No, wait: for ANY two equal rows a < b, if we first prove swapping adjacent rows negates det,
    -- then we can move row b down to row a + 1!
    -- Let's prove adjacent-row-swap directly: it's 15 lines!
    have hadj_zero : ∀ (A : Fin (n + 1) → Fin (n + 1) → R) (k : Nat) (hk : k + 1 < n + 1),
        (∀ j, A ⟨k, by omega⟩ j = A ⟨k + 1, hk⟩ j) → matDet A = 0 := by
      intro A k hk heqA
      simp only [matDet]
      let r_a : Fin (n + 1) := ⟨k, by omega⟩
      let r_b : Fin (n + 1) := ⟨k + 1, hk⟩
      have hab_ne : r_a ≠ r_b := by intro h; have hv := congrArg Fin.val h; dsimp only [r_a, r_b] at hv; omega
      have hmem_a : r_a ∈ List.finRange (n + 1) := List.mem_finRange r_a
      rw [listSum_erase_add (List.nodup_finRange (n + 1)) hmem_a]
      have hmem_b : r_b ∈ (List.finRange (n + 1)).erase r_a :=
        (List.mem_erase_of_ne hab_ne.symm).mpr (List.mem_finRange r_b)
      rw [listSum_erase_add ((List.nodup_finRange (n + 1)).erase r_a) hmem_b]
      have hmin_eq : minor0 A r_a = minor0 A r_b := by
        funext i j; simp only [minor0, skipIdx, r_a, r_b]
        by_cases hi : i.val < k
        · have hi2 : i.val < k + 1 := by omega
          simp [hi, hi2]
        · by_cases hi' : i.val = k
          · have h1 : ¬ (i.val < k) := by omega
            have h2 : i.val < k + 1 := by omega
            simp only [h1, h2, dite_false, dite_true]
            have hfin1 : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩ := by apply Fin.ext; dsimp only; omega
            have hfin2 : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext hi'
            rw [hfin1, hfin2, heqA]
          · have h1 : ¬ (i.val < k) := by omega
            have h2 : ¬ (i.val < k + 1) := by omega
            simp [h1, h2]
      have hrest : listSum (((List.finRange (n + 1)).erase r_a).erase r_b)
          (fun r => signPow r.val * A r 0 * matDet (minor0 A r)) = 0 := by
        apply listSum_zero; intro r hr
        have hrb : r ≠ r_b := fun h => by
          subst h; exact ((List.nodup_finRange (n + 1)).erase r_a).not_mem_erase hr
        have hra : r ≠ r_a := fun h => by
          subst h; exact (List.nodup_finRange (n + 1)).not_mem_erase (List.mem_of_mem_erase hr)
        -- Find preimages of r_a and r_b under skipIdx r
        have findPre : ∀ (t : Fin (n + 1)), t ≠ r → ∃ i : Fin n, skipIdx r i = t := by
          intro t htr
          by_cases hlt : t.val < r.val
          · exact ⟨⟨t.val, by omega⟩, by unfold skipIdx; simp [hlt]⟩
          · have hne' : t.val ≠ r.val := fun e => htr (Fin.ext e)
            have hge : ¬ (t.val - 1 < r.val) := by omega
            exact ⟨⟨t.val - 1, by omega⟩, by unfold skipIdx; simp only [hge, dite_false]; apply Fin.ext; dsimp only; omega⟩
        rcases findPre r_a hra.symm with ⟨ia, hia⟩
        rcases findPre r_b hrb.symm with ⟨ib, hib⟩
        have hiab : ia ≠ ib := fun h => hab_ne (hia.symm.trans ((congrArg (skipIdx r) h).trans hib))
        have hdet0 : matDet (minor0 A r) = 0 :=
          ih (minor0 A r) hiab (fun j => by simp only [minor0, hia, hib]; exact heqA _)
        rw [hdet0]; grind
      rw [hrest, hmin_eq, heqA 0]
      change signPow k * A r_b 0 * matDet (minor0 A r_b) +
        (signPow (k + 1) * A r_b 0 * matDet (minor0 A r_b) + 0) = 0
      rw [signPow_succ]; grind
    -- From hadj_zero + multilinearity, swapping adjacent rows negates matDet!
    have hadj_swap : ∀ (A : Fin (n + 1) → Fin (n + 1) → R) (k : Nat) (hk : k + 1 < n + 1),
        matDet (fun i j =>
          if i.val = k then A ⟨k + 1, hk⟩ j
          else if i.val = k + 1 then A ⟨k, by omega⟩ j
          else A i j) = -matDet A := by
      intro A k hk
      let ra : Fin (n + 1) := ⟨k, by omega⟩
      let rb : Fin (n + 1) := ⟨k + 1, hk⟩
      have hab_ne : ra ≠ rb := by intro h; have hv := congrArg Fin.val h; dsimp only [ra, rb] at hv; omega
      let va : Fin (n + 1) → R := A ra
      let vb : Fin (n + 1) → R := A rb
      let vsum : Fin (n + 1) → R := fun j => va j + vb j
      -- det with both ra and rb set to (va + vb) is 0
      let B := updateRow (updateRow A ra vsum) rb vsum
      have hB0 : matDet B = 0 := hadj_zero B k hk (fun j => by
        simp only [B, updateRow, ra, rb, ite_true]
        have hne' : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := hab_ne
        simp [hne'])
      -- Expand B linearly in row rb, then in row ra
      have hB_exp : matDet B =
          matDet (updateRow (updateRow A ra va) rb va) +
          matDet (updateRow (updateRow A ra vb) rb va) +
          matDet (updateRow (updateRow A ra va) rb vb) +
          matDet (updateRow (updateRow A ra vb) rb vb) := by
        simp only [B, vsum]
        rw [matDet_updateRow_add]
        have hcomm : ∀ (w1 w2 : Fin (n + 1) → R),
            updateRow (updateRow A ra w1) rb w2 = updateRow (updateRow A rb w2) ra w1 := by
          intro w1 w2; funext i j; simp only [updateRow]
          by_cases h1 : i = rb
          · subst h1; simp [hab_ne.symm]
          · by_cases h2 : i = ra
            · subst h2; simp [hab_ne]
            · simp [h1, h2]
        rw [hcomm _ va, matDet_updateRow_add, ← hcomm va va, ← hcomm vb va]
        rw [hcomm _ vb, matDet_updateRow_add, ← hcomm va vb, ← hcomm vb vb]
        grind
      have h_aa : matDet (updateRow (updateRow A ra va) rb va) = 0 :=
        hadj_zero _ k hk (fun j => by simp only [updateRow, ra, rb]; simp)
      have h_bb : matDet (updateRow (updateRow A ra vb) rb vb) = 0 :=
        hadj_zero _ k hk (fun j => by simp only [updateRow, ra, rb]; simp)
      have h_ab : updateRow (updateRow A ra va) rb vb = A := by
        funext i j; simp only [updateRow, va, vb]
        by_cases h1 : i = rb
        · subst h1; simp
        · by_cases h2 : i = ra
          · subst h2; simp [h1]
          · simp [h1, h2]
      have h_ba : updateRow (updateRow A ra vb) rb va =
          (fun i j => if i.val = k then A ⟨k + 1, hk⟩ j else if i.val = k + 1 then A ⟨k, by omega⟩ j else A i j) := by
        funext i j; simp only [updateRow, va, vb, ra, rb]
        by_cases h1 : i.val = k + 1
        · have h1' : i = ⟨k + 1, hk⟩ := Fin.ext h1
          have h2' : i.val ≠ k := by omega
          simp [h1']
        · have h1' : i ≠ ⟨k + 1, hk⟩ := fun e => h1 (congrArg Fin.val e)
          by_cases h2 : i.val = k
          · have h2' : i = ⟨k, by omega⟩ := Fin.ext h2
            simp [h2']
          · have h2' : i ≠ ⟨k, by omega⟩ := fun e => h2 (congrArg Fin.val e)
            simp [h1', h2', h1, h2]
      rw [hB0, h_aa, h_bb, h_ab, h_ba] at hB_exp
      grind
    -- Now induct on d = b.val - a.val - 1 to bring equal row b down to a + 1!
    have hdist : ∀ (d : Nat) (A : Fin (n + 1) → Fin (n + 1) → R) (a b : Fin (n + 1)),
        b.val = a.val + 1 + d → (∀ j, A a j = A b j) → matDet A = 0 := by
      intro d
      induction d with
      | zero =>
        intro A a b hba heqA
        apply hadj_zero A a.val (by omega)
        intro j
        have ha : (⟨a.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext rfl
        have hb : (⟨a.val + 1, by omega⟩ : Fin (n + 1)) = b := by apply Fin.ext; dsimp only; omega
        rw [ha, hb]; exact heqA j
      | succ d ihd =>
        intro A a b hba heqA
        let k := b.val - 1
        have hk : k + 1 < n + 1 := by omega
        let A' : Fin (n + 1) → Fin (n + 1) → R := fun i j =>
          if i.val = k then A ⟨k + 1, hk⟩ j
          else if i.val = k + 1 then A ⟨k, by omega⟩ j
          else A i j
        have hswap := hadj_swap A k hk
        have hA'0 : matDet A' = 0 := by
          apply ihd A' a ⟨k, by omega⟩ (by dsimp only; omega)
          intro j
          have ha_ne1 : a.val ≠ k := by omega
          have ha_ne2 : a.val ≠ k + 1 := by omega
          have hb_eq : (⟨k + 1, hk⟩ : Fin (n + 1)) = b := by apply Fin.ext; dsimp only; omega
          simp only [A', ha_ne1, ha_ne2, ite_true, ite_false, hb_eq]
          exact heqA j
        change matDet A' = -matDet A at hswap
        rw [hA'0] at hswap
        grind
    exact hdist (b.val - a.val - 1) M a b (by omega) heq_ab

/-- Adding `c * row src` to `row dst` (`src ≠ dst`) leaves `matDet` unchanged. -/
theorem matDet_add_row_mul {n : Nat} (M : Fin n → Fin n → R) {src dst : Fin n} (hne : src ≠ dst) (c : R) :
    matDet (updateRow M dst (fun j => M dst j + c * M src j)) = matDet M := by
  rw [matDet_updateRow_add, matDet_updateRow_smul]
  have h1 : updateRow M dst (M dst) = M := by
    funext i j; simp only [updateRow]; by_cases h : i = dst
    · subst h; simp
    · simp [h]
  have h2 : matDet (updateRow M dst (M src)) = 0 :=
    matDet_eq_zero_of_row_eq _ hne (fun j => by simp only [updateRow, hne, ite_true, ite_false])
  rw [h1, h2]; grind

/-- Scaling a single row `r0` by `c` scales `matDet` by `c`. -/
theorem matDet_scale_row {n : Nat} (M : Fin n → Fin n → R) (r0 : Fin n) (c : R) :
    matDet (updateRow M r0 (fun j => c * M r0 j)) = c * matDet M := by
  rw [matDet_updateRow_smul]
  have h1 : updateRow M r0 (M r0) = M := by
    funext i j; simp only [updateRow]; by_cases h : i = r0
    · subst h; simp
    · simp [h]
  rw [h1]

/-- If column 0 has a single non-zero entry at row `r0`, `matDet` reduces to that minor. -/
theorem matDet_col0_single {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → R) (r0 : Fin (n + 1))
    (hzero : ∀ r, r ≠ r0 → M r 0 = 0) :
    matDet M = signPow r0.val * M r0 0 * matDet (minor0 M r0) := by
  simp only [matDet]
  rw [listSum_erase_add (List.nodup_finRange (n + 1)) (List.mem_finRange r0)]
  have hrest : listSum ((List.finRange (n + 1)).erase r0)
      (fun r => signPow r.val * M r 0 * matDet (minor0 M r)) = 0 := by
    apply listSum_zero; intro r hr
    have hne : r ≠ r0 := fun h => by subst h; exact (List.nodup_finRange (n + 1)).not_mem_erase hr
    rw [hzero r hne]; grind
  rw [hrest]; grind

end MatrixDet

/-! ### Ring homomorphism preservation of `matDet` (for `rename`) -/

theorem matDet_map {R S : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S]
    (φ : R → S) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hneg : ∀ a, φ (-a) = -φ a)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hmul : ∀ a b, φ (a * b) = φ a * φ b)
    {n : Nat} (M : Fin n → Fin n → R) :
    φ (matDet M) = matDet (fun i j => φ (M i j)) := by
  have hlist : ∀ {α : Type} (L : List α) (f : α → R),
      φ (listSum L f) = listSum L (fun x => φ (f x)) := by
    intro α L f
    induction L with
    | nil => exact h0
    | cons a L ih => simp only [listSum_cons, hadd, ih]
  have hsign : ∀ k, φ (signPow (R := R) k) = signPow (R := S) k := by
    intro k; unfold signPow; by_cases h : k % 2 = 0 <;> simp [h, h1, hneg]
  induction n with
  | zero => exact h1
  | succ n ih =>
    simp only [matDet, hlist]
    apply listSum_congr (List.finRange (n + 1))
    intro r _
    rw [hmul, hmul, hsign, ih (minor0 M r)]
    rfl

/-! ### Multilinear row-degree bound and top-degree coefficient extraction for `matDet` -/

section DetDegree

variable {R : Type} [Lean.Grind.CommRing R]

/-- Sum of `Nat` values over a list. -/
def natListSum {α : Type} (L : List α) (f : α → Nat) : Nat :=
  L.foldr (fun x acc => f x + acc) 0

theorem natListSum_erase_add {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {a : α} (ha : a ∈ L) (f : α → Nat) :
    natListSum L f = f a + natListSum (L.erase a) f := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, natListSum]
    · have ha' : a ∈ L := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      rw [List.erase_cons_tail (by simp [hxa])]
      simp only [natListSum, List.foldr]
      have := ih hnd.2 ha'
      simp only [natListSum] at this
      omega

theorem natListSum_skipIdx {n : Nat} (r : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    natListSum (List.finRange (n + 1)) f = f r + natListSum (List.finRange n) (fun i => f (skipIdx r i)) := by
  rw [natListSum_erase_add (List.nodup_finRange (n + 1)) (List.mem_finRange r)]
  congr 1
  -- Show (List.finRange (n+1)).erase r = (List.finRange n).map (skipIdx r)
  have hlist : (List.finRange (n + 1)).erase r = (List.finRange n).map (skipIdx r) := by
    apply List.ext_getElem
    · rw [List.length_erase_of_mem (List.mem_finRange r), List.length_finRange, List.length_map, List.length_finRange]
      omega
    · intro k hk1 hk2
      rw [List.getElem_map, List.getElem_finRange]
      -- Use induction on Fin.val: erase on finRange is exact skipIdx!
      have h_erase : ∀ (m : Nat) (x : Fin (m + 1)) (idx : Nat) (h1 : idx < ((List.finRange (m + 1)).erase x).length),
          ((List.finRange (m + 1)).erase x)[idx]'h1 = skipIdx x ⟨idx, by
            rw [List.length_erase_of_mem (List.mem_finRange x), List.length_finRange] at h1; omega⟩ := by
        intro m x idx h1
        have hperm : ∀ (L : List (Fin (m + 1))) (a : Fin (m + 1)),
            L.Nodup → (∀ i j (hi : i < L.length) (hj : j < L.length), i < j → (L[i]'hi).val < (L[j]'hj).val) →
            (ha : a ∈ L) → ∀ (t : Nat) (ht : t < (L.erase a).length),
            ((L.erase a)[t]'ht) = if (L[t]'(by rw [List.length_erase_of_mem ha] at ht; omega)).val < a.val
              then L[t]'(by rw [List.length_erase_of_mem ha] at ht; omega)
              else L[t + 1]'(by rw [List.length_erase_of_mem ha] at ht; omega) := by
          intro L a hnd hsorted ha
          induction L with
          | nil => cases ha
          | cons y L ih =>
            rw [List.nodup_cons] at hnd
            by_cases hya : y = a
            · subst hya
              intro t ht
              simp only [List.erase_cons_head] at ht ⊢
              cases t with
              | zero =>
                have hlt : ¬ (y.val < y.val) := Nat.lt_irrefl _
                simp only [List.getElem_cons_zero, hlt, ite_false]
                rfl
              | succ t' =>
                have ht' : t' < L.length := by omega
                have hgt : y.val < (L[t']'ht').val := by
                  have := hsorted 0 (t' + 1) (by simp) (by simp; omega) (by omega)
                  simpa using this
                have hnot : ¬ ((L[t']'ht').val < y.val) := by omega
                simp only [List.getElem_cons_succ]
                exact (ite_eq_right_iff.mpr (fun h => absurd h hnot)).symm
            · have ha' : a ∈ L := (List.mem_cons.mp ha).resolve_left (Ne.symm hya)
              have hya_lt : y.val < a.val := by
                rcases List.mem_iff_getElem.mp ha' with ⟨p, hp, hpa⟩
                have := hsorted 0 (p + 1) (by simp) (by simp; omega) (by omega)
                simpa [hpa] using this
              intro t ht
              have htail : (y :: L).erase a = y :: L.erase a := List.erase_cons_tail (by simp [hya])
              cases t with
              | zero =>
                simp only [htail, List.getElem_cons_zero, hya_lt, ite_true]
              | succ t' =>
                simp only [htail, List.getElem_cons_succ]
                exact ih hnd.2 (fun i j hi hj hij => by
                  have := hsorted (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
                  simpa using this) ha' t' (by rw [htail] at ht; simp at ht; omega)
        have hsorted : ∀ i j (hi : i < (List.finRange (m + 1)).length) (hj : j < (List.finRange (m + 1)).length),
            i < j → ((List.finRange (m + 1))[i]'hi).val < ((List.finRange (m + 1))[j]'hj).val := by
          intro i j hi hj hij; simp [List.getElem_finRange]; exact hij
        rw [hperm (List.finRange (m + 1)) x (List.nodup_finRange (m + 1)) hsorted (List.mem_finRange x) idx h1]
        simp only [List.getElem_finRange, skipIdx, Fin.cast_mk]
        by_cases hlt : idx < x.val <;> simp [hlt]
      exact h_erase n r k hk1
  rw [hlist]
  have hmap : ∀ {α β : Type} (L : List α) (g : α → β) (h : β → Nat),
      natListSum (L.map g) h = natListSum L (fun x => h (g x)) := by
    intro α β L g h
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons, natListSum, List.foldr_cons]; simp only [natListSum] at ih; rw [ih]
  exact hmap (List.finRange n) (skipIdx r) f

theorem degInLe_signPow (w : Nat) (k : Nat) :
    MvPoly.degInLe w 0 (signPow (R := MvPoly R) k) := by
  unfold signPow
  by_cases h : k % 2 = 0
  · simp only [h, ite_true]
    exact MvPoly.degInLe_of_isIndepOf (fun m hm => by
      have hm0 : m = 0 := Classical.byContradiction (fun hne => by simp [MvPoly.one_coeff, hne] at hm)
      rw [hm0]; rfl) 0
  · simp only [h, ite_false]
    apply MvPoly.degInLe_neg
    exact MvPoly.degInLe_of_isIndepOf (fun m hm => by
      have hm0 : m = 0 := Classical.byContradiction (fun hne => by simp [MvPoly.one_coeff, hne] at hm)
      rw [hm0]; rfl) 0

theorem coeffIn_signPow (w : Nat) (k : Nat) :
    MvPoly.coeffIn w 0 (signPow (R := MvPoly R) k) = signPow k := by
  unfold signPow
  have h1 : MvPoly.coeffIn w 0 (1 : MvPoly R) = 1 := by
    rw [MvPoly.coeffIn_of_isIndepOf (fun m hm => by
      have hm0 : m = 0 := Classical.byContradiction (fun hne => by simp [MvPoly.one_coeff, hne] at hm)
      rw [hm0]; rfl) 0]; rfl
  by_cases h : k % 2 = 0
  · simp only [h, ite_true, h1]
  · simp only [h, ite_false, MvPoly.coeffIn_neg, h1]

theorem degInLe_listSum {α : Type} (L : List α) (w d : Nat) (f : α → MvPoly R)
    (hf : ∀ x ∈ L, MvPoly.degInLe w d (f x)) :
    MvPoly.degInLe w d (listSum L f) := by
  induction L with
  | nil => exact MvPoly.degInLe_zero w d
  | cons a L ih =>
    rw [listSum_cons]
    exact MvPoly.degInLe_add (hf a List.mem_cons_self)
      (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

theorem coeffIn_listSum {α : Type} (L : List α) (w k : Nat) (f : α → MvPoly R) :
    MvPoly.coeffIn w k (listSum L f) = listSum L (fun x => MvPoly.coeffIn w k (f x)) := by
  induction L with
  | nil => exact MvPoly.coeffIn_zero w k
  | cons a L ih => rw [listSum_cons, listSum_cons, MvPoly.coeffIn_add, ih]

/-- **Multilinear row-degree theorem for `matDet` over `MvPoly R`**:
If every entry in row `i` has degree ≤ `rowDeg i` in variable `w`, then:
1. `matDet M` has degree ≤ `∑ i, rowDeg i` in `w`, and
2. its `(∑ i, rowDeg i)`-th coefficient in `w` is `matDet` of the `(rowDeg i)`-th coefficients! -/
theorem matDet_degInLe_and_topCoeff {n : Nat} (w : Nat) (rowDeg : Fin n → Nat)
    (M : Fin n → Fin n → MvPoly R)
    (hdeg : ∀ i j, MvPoly.degInLe w (rowDeg i) (M i j)) :
    MvPoly.degInLe w (natListSum (List.finRange n) rowDeg) (matDet M) ∧
    MvPoly.coeffIn w (natListSum (List.finRange n) rowDeg) (matDet M) =
      matDet (fun i j => MvPoly.coeffIn w (rowDeg i) (M i j)) := by
  induction n with
  | zero =>
    constructor
    · simp only [matDet, natListSum, List.finRange_zero, List.foldr_nil]
      exact MvPoly.degInLe_of_isIndepOf (fun m hm => by
        have hm0 : m = 0 := Classical.byContradiction (fun hne => by simp [MvPoly.one_coeff, hne] at hm)
        rw [hm0]; rfl) 0
    · simp only [matDet, natListSum, List.finRange_zero, List.foldr_nil]
      rw [MvPoly.coeffIn_of_isIndepOf (fun m hm => by
        have hm0 : m = 0 := Classical.byContradiction (fun hne => by simp [MvPoly.one_coeff, hne] at hm)
        rw [hm0]; rfl) 0]; rfl
  | succ n ih =>
    constructor
    · simp only [matDet]
      apply degInLe_listSum
      intro r _
      have hsub := ih (fun i => rowDeg (skipIdx r i)) (minor0 M r)
        (fun i j => hdeg (skipIdx r i) ⟨j.val + 1, by omega⟩)
      have hsum : natListSum (List.finRange (n + 1)) rowDeg =
          0 + rowDeg r + natListSum (List.finRange n) (fun i => rowDeg (skipIdx r i)) := by
        rw [Nat.zero_add]; exact natListSum_skipIdx r rowDeg
      rw [hsum]
      exact MvPoly.degInLe_mul (MvPoly.degInLe_mul (degInLe_signPow w r.val) (hdeg r 0)) hsub.1
    · simp only [matDet, coeffIn_listSum]
      apply listSum_congr (List.finRange (n + 1))
      intro r _
      have hsub := ih (fun i => rowDeg (skipIdx r i)) (minor0 M r)
        (fun i j => hdeg (skipIdx r i) ⟨j.val + 1, by omega⟩)
      have hsum : natListSum (List.finRange (n + 1)) rowDeg =
          (0 + rowDeg r) + natListSum (List.finRange n) (fun i => rowDeg (skipIdx r i)) := by
        rw [Nat.zero_add]; exact natListSum_skipIdx r rowDeg
      rw [hsum]
      rw [MvPoly.coeffIn_mul_top (MvPoly.degInLe_mul (degInLe_signPow w r.val) (hdeg r 0)) hsub.1]
      rw [MvPoly.coeffIn_mul_top (degInLe_signPow w r.val) (hdeg r 0)]
      rw [coeffIn_signPow, hsub.2]
      rfl

end DetDegree

/-! ### Exact `(d + 2) × (d + 2)` Sylvester Matrix and Companion Matrix `HMat` -/

section SylvesterQuadratic

variable {R : Type} [Lean.Grind.CommRing R]

/-- The `(d + 2) × (d + 2)` Sylvester matrix of `f(U) = ∑_{k=0}^d a_k U^k` and `g(U) = c2 U^2 + c1 U + c0`. -/
def sylvesterMatrix (d : Nat) (a : Nat → R) (c2 c1 c0 : R) :
    Fin (d + 2) → Fin (d + 2) → R :=
  fun r j =>
    if r.val = 0 then
      if j.val ≤ d then a (d - j.val) else 0
    else if r.val = 1 then
      if 1 ≤ j.val then a (d + 1 - j.val) else 0
    else
      let s := r.val - 2
      if j.val = s then c2
      else if j.val = s + 1 then c1
      else if j.val = s + 2 then c0
      else 0

/-- The exact quadratic Sylvester resultant `Res_{d,2}(f, g)`. -/
def sylvesterDet (d : Nat) (a : Nat → R) (c2 c1 c0 : R) : R :=
  matDet (sylvesterMatrix d a c2 c1 c0)

/-- Evaluate `f(U) = ∑_{k=0}^d a_k U^k` at `r : R`. -/
def evalPoly (d : Nat) (a : Nat → R) (r : R) : R :=
  listSum (List.range (d + 1)) (fun k => a k * r ^ k)

/-- One-step Euclidean reduction of `f(U)` (degree `d+1`) modulo `g(U) = c2 U^2 + c1 U + c0`:
    `reduceCoeffs d a c2 c1 c0` represents `c2 * f(U) - a_{d+1} * U^{d-1} * g(U)` of degree `d`. -/
def reduceCoeffs (d : Nat) (a : Nat → R) (c2 c1 c0 : R) (k : Nat) : R :=
  if k = d then c2 * a d - c1 * a (d + 1)
  else if k + 1 = d then c2 * a k - c0 * a (d + 1)
  else c2 * a k

/-- Exact Sylvester row-reduction step (for `d ≥ 1`):
    `c2^2 * sylvesterDet (d + 1) a c2 c1 c0 = c2 * sylvesterDet d (reduceCoeffs d a c2 c1 c0) c2 c1 c0`. -/
theorem sylvesterDet_reduce (d : Nat) (hd : 1 ≤ d) (a : Nat → R) (c2 c1 c0 : R) :
    c2 ^ 2 * sylvesterDet (d + 1) a c2 c1 c0 =
    c2 * sylvesterDet d (reduceCoeffs d a c2 c1 c0) c2 c1 c0 := by
  let M0 := sylvesterMatrix (d + 1) a c2 c1 c0
  let r0 : Fin (d + 3) := ⟨0, by omega⟩
  let r1 : Fin (d + 3) := ⟨1, by omega⟩
  let r2 : Fin (d + 3) := ⟨2, by omega⟩
  let r3 : Fin (d + 3) := ⟨3, by omega⟩
  -- Scale row 0 by c2, scale row 1 by c2
  let M1 := updateRow M0 r0 (fun j => c2 * M0 r0 j)
  let M2 := updateRow M1 r1 (fun j => c2 * M1 r1 j)
  have h1 : matDet M1 = c2 * matDet M0 := matDet_scale_row M0 r0 c2
  have h2 : matDet M2 = c2 * matDet M1 := matDet_scale_row M1 r1 c2
  -- Subtract a(d+1) * row 2 from row 0, and a(d+1) * row 3 from row 1
  let M3 := updateRow M2 r0 (fun j => M2 r0 j + (-a (d + 1)) * M2 r2 j)
  let M4 := updateRow M3 r1 (fun j => M3 r1 j + (-a (d + 1)) * M3 r3 j)
  have h3 : matDet M3 = matDet M2 := matDet_add_row_mul M2 (by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r2] at hv; omega) (-a (d + 1))
  have h4 : matDet M4 = matDet M3 := matDet_add_row_mul M3 (by intro h; have hv := congrArg Fin.val h; dsimp only [r1, r3] at hv; omega) (-a (d + 1))
  -- Now column 0 of M4 has ONLY c2 at row 2!
  have hcol0 : ∀ r : Fin (d + 3), r ≠ r2 → M4 r 0 = 0 := by
    intro r hr
    by_cases h0 : r = r0
    · subst h0
      simp only [M4, M3, M2, M1, M0, updateRow, sylvesterMatrix, r0, r1, r2, r3]
      simp only [Fin.mk.injEq]; simp; grind
    · by_cases h1' : r = r1
      · subst h1'
        simp only [M4, M3, M2, M1, M0, updateRow, sylvesterMatrix, r0, r1, r2, r3]
        simp only [Fin.mk.injEq]; simp; grind
      · have hr_ge3 : 3 ≤ r.val := by
          have : r.val ≠ 0 := fun e => h0 (Fin.ext e)
          have : r.val ≠ 1 := fun e => h1' (Fin.ext e)
          have : r.val ≠ 2 := fun e => hr (Fin.ext e)
          omega
        simp only [M4, M3, M2, M1, M0, updateRow, h0, h1', ite_false, sylvesterMatrix]
        have hn0 : r.val ≠ 0 := by omega
        have hn1 : r.val ≠ 1 := by omega
        have hs : 0 ≠ r.val - 2 := by omega
        simp [hn0, hn1, hs]
  have hM4_r2 : M4 r2 0 = c2 := by
    have h20 : r2 ≠ r0 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
    have h21 : r2 ≠ r1 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
    simp only [M4, M3, M2, M1, M0, updateRow, h20, h21, ite_false, sylvesterMatrix, r2]
    simp
  have hminor : minor0 M4 r2 = sylvesterMatrix d (reduceCoeffs d a c2 c1 c0) c2 c1 c0 := by
    funext i j
    simp only [minor0, sylvesterMatrix]
    by_cases hi0 : i.val = 0
    · have hsk : skipIdx r2 i = r0 := by
        unfold skipIdx; simp only [r2, hi0, show 0 < 2 by omega, dite_true]; exact Fin.ext rfl
      rw [hsk]
      have h01 : r0 ≠ r1 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
      have h20 : r2 ≠ r0 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
      have h21 : r2 ≠ r1 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
      simp only [M4, M3, M2, M1, M0, updateRow, h01, h20, h21, ite_true, ite_false,
        sylvesterMatrix, r0, r2, hi0]
      by_cases hjd : j.val ≤ d
      · simp only [hjd, show j.val + 1 ≤ d + 1 by omega, ite_true, reduceCoeffs]
        by_cases hj0 : j.val = 0
        · simp only [hj0, Nat.sub_zero, ite_true, show d + 1 - 1 = d by omega]
          have h1 : (1 : Nat) ≠ 0 := by omega
          simp [h1]; grind
        · by_cases hj1 : j.val = 1
          · simp only [hj1, show ¬ (d - 1 = d) by omega, show d - 1 + 1 = d by omega, ite_true, ite_false,
              show d + 1 - 2 = d - 1 by omega]
            have h2a : (2 : Nat) ≠ 0 := by omega
            have h2b : (2 : Nat) ≠ 1 := by omega
            simp [h2a, h2b]; grind
          · have hge2 : 2 ≤ j.val := by omega
            have hc1 : ¬ (d - j.val = d) := by omega
            have hc2 : ¬ (d - j.val + 1 = d) := by omega
            have hj_ne0 : ¬ (j.val + 1 = 0) := by omega
            have hj_ne1 : ¬ (j.val + 1 = 1) := by omega
            have hj_ne2 : ¬ (j.val + 1 = 2) := by omega
            have hsub : d + 1 - (j.val + 1) = d - j.val := by omega
            simp [hc1, hc2, hj_ne2, hsub]; grind
      · have hj_gt : j.val = d + 1 := by omega
        have hnot1 : ¬ (j.val + 1 ≤ d + 1) := by omega
        have hj_ne0 : ¬ (j.val + 1 = 0) := by omega
        have hj_ne1 : ¬ (j.val + 1 = 1) := by omega
        have hj_ne2 : ¬ (j.val + 1 = 2) := by omega
        simp [hjd, hnot1, hj_ne2]; grind
    · by_cases hi1 : i.val = 1
      · have hsk : skipIdx r2 i = r1 := by
          unfold skipIdx; simp only [r2, hi1, show 1 < 2 by omega, dite_true]; exact Fin.ext rfl
        rw [hsk]
        have h10 : r1 ≠ r0 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
        have h30 : r3 ≠ r0 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
        have h31 : r3 ≠ r1 := by intro h; have hv := congrArg Fin.val h; dsimp only [r0, r1, r2, r3] at hv; omega
        simp only [M4, M3, M2, M1, M0, updateRow, h10, h30, h31, ite_true, ite_false,
          sylvesterMatrix, r1, r3, hi1]
        by_cases hj1 : 1 ≤ j.val
        · simp only [hj1, show 1 ≤ j.val + 1 by omega, ite_true, reduceCoeffs]
          by_cases hje1 : j.val = 1
          · simp only [hje1, show d + 1 - 1 = d by omega, show d + 1 + 1 - 2 = d by omega, ite_true]
            have h2a : (2 : Nat) ≠ 1 := by omega
            simp [h2a]; grind
          · by_cases hje2 : j.val = 2
            · simp only [hje2, show ¬ (d + 1 - 2 = d) by omega, show d + 1 - 2 + 1 = d by omega,
                show d + 1 + 1 - 3 = d - 1 by omega, ite_true, ite_false]
              have h3a : (3 : Nat) ≠ 1 := by omega
              have h3b : (3 : Nat) ≠ 2 := by omega
              simp [h3a, h3b, show d + 1 - 2 = d - 1 by omega]; grind
            · have hc1 : ¬ (d + 1 - j.val = d) := by omega
              have hc2 : ¬ (d + 1 - j.val + 1 = d) := by omega
              have hj_ne1 : ¬ (j.val + 1 = 1) := by omega
              have hj_ne2 : ¬ (j.val + 1 = 2) := by omega
              have hj_ne3 : ¬ (j.val + 1 = 3) := by omega
              have hsub : d + 1 + 1 - (j.val + 1) = d + 1 - j.val := by omega
              simp [hc1, hc2, hj_ne2, hj_ne3, hsub]; grind
        · have hj0 : j.val = 0 := by omega
          have hj_ne0 : ¬ (j.val + 1 = 0) := by omega
          have hsub : d + 1 + 1 - 1 = d + 1 := by omega
          simp [hj0, hsub]; grind
      · have hi_ge2 : 2 ≤ i.val := by omega
        have hsk_val : (skipIdx r2 i).val = i.val + 1 := by
          unfold skipIdx; simp [r2, show ¬ (i.val < 2) by omega]
        have hne0 : skipIdx r2 i ≠ r0 := by intro h; have hv := congrArg Fin.val h; rw [hsk_val] at hv; dsimp only [r0] at hv; omega
        have hne1 : skipIdx r2 i ≠ r1 := by intro h; have hv := congrArg Fin.val h; rw [hsk_val] at hv; dsimp only [r1] at hv; omega
        simp only [M4, M3, M2, M1, M0, updateRow, hne0, hne1, ite_false, sylvesterMatrix,
          hi0, hi1, show (skipIdx r2 i).val ≠ 0 by omega, show (skipIdx r2 i).val ≠ 1 by omega]
        have hs : (skipIdx r2 i).val - 2 = (i.val - 2) + 1 := by omega
        rw [hs]
        by_cases h1' : j.val = i.val - 2
        · simp [h1']
        · by_cases h2' : j.val = i.val - 2 + 1
          · simp [h2']
          · by_cases h3' : j.val = i.val - 2 + 2
            · simp [h3']
            · have ha : j.val + 1 ≠ i.val - 2 + 1 := by omega
              have hb : j.val + 1 ≠ i.val - 2 + 1 + 1 := by omega
              have hc : j.val + 1 ≠ i.val - 2 + 1 + 2 := by omega
              simp [h1', h2', h3']
  have hdet4 := matDet_col0_single M4 r2 hcol0
  rw [hM4_r2, hminor] at hdet4
  have hsign2 : signPow (R := R) r2.val = 1 := by simp [signPow, r2]
  rw [hsign2] at hdet4
  have hchain : matDet M4 = c2 ^ 2 * sylvesterDet (d + 1) a c2 c1 c0 := by
    rw [h4, h3, h2, h1]; change c2 * (c2 * matDet M0) = c2 ^ 2 * matDet M0; grind
  rw [hchain] at hdet4
  change c2 ^ 2 * sylvesterDet (d + 1) a c2 c1 c0 =
    1 * c2 * sylvesterDet d (reduceCoeffs d a c2 c1 c0) c2 c1 c0 at hdet4
  grind

/-- Base cases `d = 0` and `d = 1` of `sylvesterDet`. -/
theorem sylvesterDet_zero (a : Nat → R) (c2 c1 c0 : R) :
    sylvesterDet 0 a c2 c1 c0 = a 0 ^ 2 := by
  unfold sylvesterDet
  simp [matDet, List.finRange, listSum, minor0, skipIdx, signPow, sylvesterMatrix]
  grind

theorem sylvesterDet_one (a : Nat → R) (c2 c1 c0 : R) :
    sylvesterDet 1 a c2 c1 c0 = c2 * a 0 ^ 2 - c1 * a 1 * a 0 + c0 * a 1 ^ 2 := by
  unfold sylvesterDet
  simp [matDet, List.finRange, listSum, minor0, skipIdx, signPow, sylvesterMatrix]
  grind

/-! ### `2 × 2` Companion Matrix `HMat` and Fundamental Identity `det HMat = c2^d * sylvesterDet` -/

/-- A `2 × 2` matrix over `R`. -/
structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

namespace Mat2

def zero : Mat2 R := ⟨0, 0, 0, 0⟩
def one : Mat2 R := ⟨1, 0, 0, 1⟩
def add (A B : Mat2 R) : Mat2 R := ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩
def smul (c : R) (A : Mat2 R) : Mat2 R := ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩
def mul (A B : Mat2 R) : Mat2 R :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩
def det (A : Mat2 R) : R := A.a11 * A.a22 - A.a12 * A.a21
def pow (A : Mat2 R) : Nat → Mat2 R
  | 0 => one
  | n + 1 => mul (pow A n) A

omit [Lean.Grind.CommRing R] in
theorem ext {A B : Mat2 R} (h1 : A.a11 = B.a11) (h2 : A.a12 = B.a12)
    (h3 : A.a21 = B.a21) (h4 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp only [mk.injEq]; exact ⟨h1, h2, h3, h4⟩

theorem det_mul (A B : Mat2 R) : det (mul A B) = det A * det B := by
  simp only [det, mul]; grind

theorem mul_assoc (A B C : Mat2 R) : mul (mul A B) C = mul A (mul B C) := by
  apply ext <;> simp only [mul] <;> grind

theorem add_assoc (A B C : Mat2 R) : add (add A B) C = add A (add B C) := by
  apply ext <;> simp only [add] <;> grind

theorem add_comm (A B : Mat2 R) : add A B = add B A := by
  apply ext <;> simp only [add] <;> grind

theorem add_zero (A : Mat2 R) : add A zero = A := by
  apply ext <;> simp only [add, zero] <;> grind

theorem zero_add (A : Mat2 R) : add zero A = A := by
  apply ext <;> simp only [add, zero] <;> grind

theorem mul_one (A : Mat2 R) : mul A one = A := by
  apply ext <;> simp only [mul, one] <;> grind

theorem one_mul (A : Mat2 R) : mul one A = A := by
  apply ext <;> simp only [mul, one] <;> grind

theorem mul_zero (A : Mat2 R) : mul A zero = zero := by
  apply ext <;> simp only [mul, zero] <;> grind

theorem zero_mul (A : Mat2 R) : mul zero A = zero := by
  apply ext <;> simp only [mul, zero] <;> grind

theorem left_distrib (A B C : Mat2 R) : mul A (add B C) = add (mul A B) (mul A C) := by
  apply ext <;> simp only [mul, add] <;> grind

theorem right_distrib (A B C : Mat2 R) : mul (add A B) C = add (mul A C) (mul B C) := by
  apply ext <;> simp only [mul, add] <;> grind

theorem smul_add (c : R) (A B : Mat2 R) : smul c (add A B) = add (smul c A) (smul c B) := by
  apply ext <;> simp only [smul, add] <;> grind

theorem add_smul (c1 c2 : R) (A : Mat2 R) : smul (c1 + c2) A = add (smul c1 A) (smul c2 A) := by
  apply ext <;> simp only [smul, add] <;> grind

theorem smul_smul (c1 c2 : R) (A : Mat2 R) : smul c1 (smul c2 A) = smul (c1 * c2) A := by
  apply ext <;> simp only [smul] <;> grind

theorem smul_mul_left (c : R) (A B : Mat2 R) : mul (smul c A) B = smul c (mul A B) := by
  apply ext <;> simp only [smul, mul] <;> grind

theorem smul_mul_right (c : R) (A B : Mat2 R) : mul A (smul c B) = smul c (mul A B) := by
  apply ext <;> simp only [smul, mul] <;> grind

theorem pow_add (A : Mat2 R) (m n : Nat) : pow A (m + n) = mul (pow A m) (pow A n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (mul_one _).symm
  | succ n ih =>
    rw [Nat.add_succ, pow, pow, ih, mul_assoc]

/-- Sum of `2 × 2` matrices over a list. -/
def matSum {α : Type} (L : List α) (f : α → Mat2 R) : Mat2 R :=
  L.foldr (fun x acc => add (f x) acc) zero

theorem matSum_nil {α : Type} (f : α → Mat2 R) : matSum [] f = zero := rfl
theorem matSum_cons {α : Type} (x : α) (L : List α) (f : α → Mat2 R) :
    matSum (x :: L) f = add (f x) (matSum L f) := rfl

theorem matSum_append {α : Type} (L1 L2 : List α) (f : α → Mat2 R) :
    matSum (L1 ++ L2) f = add (matSum L1 f) (matSum L2 f) := by
  induction L1 with
  | nil => exact (zero_add _).symm
  | cons a L1 ih => simp only [List.cons_append, matSum_cons, ih, add_assoc]

theorem matSum_mul_left {α : Type} (A : Mat2 R) (L : List α) (f : α → Mat2 R) :
    mul A (matSum L f) = matSum L (fun x => mul A (f x)) := by
  induction L with
  | nil => exact mul_zero A
  | cons a L ih => simp only [matSum_cons, left_distrib, ih]

theorem matSum_mul_right {α : Type} (L : List α) (f : α → Mat2 R) (B : Mat2 R) :
    mul (matSum L f) B = matSum L (fun x => mul (f x) B) := by
  induction L with
  | nil => exact zero_mul B
  | cons a L ih => simp only [matSum_cons, right_distrib, ih]

theorem matSum_smul {α : Type} (c : R) (L : List α) (f : α → Mat2 R) :
    smul c (matSum L f) = matSum L (fun x => smul c (f x)) := by
  induction L with
  | nil => apply ext <;> simp only [matSum_nil, smul, zero] <;> grind
  | cons a L ih => simp only [matSum_cons, smul_add, ih]

theorem matSum_congr {α : Type} (L : List α) (f g : α → Mat2 R) (h : ∀ x ∈ L, f x = g x) :
    matSum L f = matSum L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [matSum_cons, matSum_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem matSum_add {α : Type} (L : List α) (f g : α → Mat2 R) :
    matSum L (fun x => add (f x) (g x)) = add (matSum L f) (matSum L g) := by
  induction L with
  | nil => exact (add_zero zero).symm
  | cons a L ih =>
    simp only [matSum_cons, ih]
    apply ext <;> simp only [add] <;> grind

theorem matSum_comm {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Mat2 R) :
    matSum L1 (fun x => matSum L2 (fun y => f x y)) =
    matSum L2 (fun y => matSum L1 (fun x => f x y)) := by
  induction L1 with
  | nil =>
    simp only [matSum_nil]
    symm
    induction L2 with
    | nil => rfl
    | cons b L2 ih2 => rw [matSum_cons, ih2, add_zero]
  | cons a L1 ih =>
    simp only [matSum_cons, ih, matSum_add]

end Mat2

/-- Scaled companion matrix `M_g = [[0, -c0], [c2, -c1]]` of `g(U) = c2 U^2 + c1 U + c0`. -/
def compMat (c2 c1 c0 : R) : Mat2 R := ⟨0, -c0, c2, -c1⟩

/-- Cayley–Hamilton for `compMat`: `M_g^2 = (-c1) M_g + (-c2 c0) I`. -/
theorem compMat_sq (c2 c1 c0 : R) :
    Mat2.mul (compMat c2 c1 c0) (compMat c2 c1 c0) =
    Mat2.add (Mat2.smul (-c1) (compMat c2 c1 c0)) (Mat2.smul (-(c2 * c0)) Mat2.one) := by
  apply Mat2.ext <;> simp only [compMat, Mat2.mul, Mat2.add, Mat2.smul, Mat2.one] <;> grind

/-- Homogenized companion evaluation `H_d(f; c2, c1, c0) = ∑_{k=0}^d a_k c2^{d-k} M_g^k`. -/
def HMat (d : Nat) (a : Nat → R) (c2 c1 c0 : R) : Mat2 R :=
  Mat2.matSum (List.range (d + 1)) (fun k => Mat2.smul (a k * c2 ^ (d - k)) (Mat2.pow (compMat c2 c1 c0) k))

/-- Reduction invariance of `HMat`: `HMat (d + 1) a = HMat d (reduceCoeffs d a)` for `d ≥ 1`. -/
theorem HMat_reduce (d : Nat) (hd : 1 ≤ d) (a : Nat → R) (c2 c1 c0 : R) :
    HMat (d + 1) a c2 c1 c0 = HMat d (reduceCoeffs d a c2 c1 c0) c2 c1 c0 := by
  unfold HMat
  let M := compMat c2 c1 c0
  -- Split range (d + 2) into range (d - 1), d - 1, d, d + 1
  have hr1 : List.range (d + 2) = List.range (d - 1) ++ [d - 1, d, d + 1] := by
    have h1 : d + 2 = (d - 1) + 1 + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.range_succ]
    simp [List.append_assoc, show d - 1 + 1 = d by omega, show d - 1 + 1 + 1 = d + 1 by omega]
  have hr2 : List.range (d + 1) = List.range (d - 1) ++ [d - 1, d] := by
    have h1 : d + 1 = (d - 1) + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ]
    simp [List.append_assoc, show d - 1 + 1 = d by omega]
  rw [hr1, hr2, Mat2.matSum_append, Mat2.matSum_append]
  congr 1
  · apply Mat2.matSum_congr
    intro k hk
    have hkl : k < d - 1 := List.mem_range.mp hk
    have hc1 : k ≠ d := by omega
    have hc2 : k + 1 ≠ d := by omega
    simp only [reduceCoeffs, hc1, hc2, ite_false]
    have hexp : d + 1 - k = (d - k) + 1 := by omega
    rw [hexp, Lean.Grind.Semiring.pow_succ]
    apply Mat2.ext <;> simp only [Mat2.smul] <;> grind
  · -- Top terms: [d - 1, d, d + 1] vs [d - 1, d]
    simp only [Mat2.matSum_cons, Mat2.matSum_nil, Mat2.add_zero]
    have hc_d1 : ¬ (d - 1 = d) := by omega
    have hc_d1' : d - 1 + 1 = d := by omega
    simp only [reduceCoeffs, hc_d1, hc_d1', ite_true, ite_false]
    have hpow_d1 : Mat2.pow M (d + 1) =
        Mat2.add (Mat2.smul (-c1) (Mat2.pow M d)) (Mat2.smul (-(c2 * c0)) (Mat2.pow M (d - 1))) := by
      have h1 : d + 1 = (d - 1) + 2 := by omega
      rw [h1, Mat2.pow_add]
      have hM2 : Mat2.pow M 2 = Mat2.mul M M := by
        simp only [Mat2.pow, Mat2.one_mul]
      rw [hM2, compMat_sq, Mat2.left_distrib, Mat2.smul_mul_right, Mat2.smul_mul_right, Mat2.mul_one]
      have hMd : Mat2.mul (Mat2.pow M (d - 1)) M = Mat2.pow M d := by
        have : d = (d - 1) + 1 := by omega
        conv => rhs; rw [this]
        rfl
      rw [hMd]
    have he1 : d + 1 - (d - 1) = 2 := by omega
    have he2 : d + 1 - d = 1 := by omega
    have he3 : d + 1 - (d + 1) = 0 := by omega
    have he4 : d - (d - 1) = 1 := by omega
    have he5 : d - d = 0 := by omega
    change Mat2.add (Mat2.smul (a (d - 1) * c2 ^ (d + 1 - (d - 1))) (Mat2.pow M (d - 1)))
        (Mat2.add (Mat2.smul (a d * c2 ^ (d + 1 - d)) (Mat2.pow M d))
          (Mat2.smul (a (d + 1) * c2 ^ (d + 1 - (d + 1))) (Mat2.pow M (d + 1)))) =
      Mat2.add (Mat2.smul ((c2 * a (d - 1) - c0 * a (d + 1)) * c2 ^ (d - (d - 1))) (Mat2.pow M (d - 1)))
        (Mat2.smul ((c2 * a d - c1 * a (d + 1)) * c2 ^ (d - d)) (Mat2.pow M d))
    rw [he1, he2, he3, he4, he5, hpow_d1]
    apply Mat2.ext <;> simp only [Mat2.add, Mat2.smul] <;> grind

/-- Base cases `d = 0` and `d = 1` of `Mat2.det (HMat d)`. -/
theorem det_HMat_zero (a : Nat → R) (c2 c1 c0 : R) :
    Mat2.det (HMat 0 a c2 c1 c0) = c2 ^ 0 * sylvesterDet 0 a c2 c1 c0 := by
  rw [sylvesterDet_zero]
  simp only [HMat, List.range_succ, List.range_zero, List.nil_append, Mat2.matSum_cons, Mat2.matSum_nil,
    Mat2.add_zero, Mat2.pow, Mat2.det, Mat2.smul, Mat2.one]
  grind

theorem det_HMat_one (a : Nat → R) (c2 c1 c0 : R) :
    Mat2.det (HMat 1 a c2 c1 c0) = c2 ^ 1 * sylvesterDet 1 a c2 c1 c0 := by
  rw [sylvesterDet_one]
  have hr : List.range 2 = [0, 1] := rfl
  unfold HMat; rw [hr]
  simp only [Mat2.matSum_cons, Mat2.matSum_nil, Mat2.pow, Mat2.mul,
    Mat2.det, Mat2.add, Mat2.smul, Mat2.one, Mat2.zero, compMat]
  have h1 : c2 ^ 1 = c2 := by
    rw [show (1 : Nat) = 0 + 1 by rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
  have h0 : c2 ^ 0 = 1 := Lean.Grind.Semiring.pow_zero c2
  simp only [Nat.sub_zero, Nat.sub_self, h1, h0]; grind

/-- **Fundamental identity** (over any `IsDomain R` with `c2 ≠ 0`):
    `Mat2.det (HMat d a c2 c1 c0) = c2 ^ d * sylvesterDet d a c2 c1 c0`. -/
theorem det_HMat_eq_pow_mul_sylvesterDet {R : Type} [IsDomain R]
    (d : Nat) (a : Nat → R) {c2 c1 c0 : R} (hc2 : c2 ≠ 0) :
    Mat2.det (HMat d a c2 c1 c0) = c2 ^ d * sylvesterDet d a c2 c1 c0 := by
  induction d generalizing a with
  | zero => exact det_HMat_zero a c2 c1 c0
  | succ d ih =>
    cases d with
    | zero => exact det_HMat_one a c2 c1 c0
    | succ d' =>
      have hd : 1 ≤ d' + 1 := by omega
      rw [HMat_reduce (d' + 1) hd a c2 c1 c0]
      rw [ih (reduceCoeffs (d' + 1) a c2 c1 c0)]
      have hred := sylvesterDet_reduce (d' + 1) hd a c2 c1 c0
      have hred' : c2 * sylvesterDet (d' + 2) a c2 c1 c0 =
          sylvesterDet (d' + 1) (reduceCoeffs (d' + 1) a c2 c1 c0) c2 c1 c0 := by
        apply IsDomain.mul_left_cancel₀ hc2
        calc c2 * (c2 * sylvesterDet (d' + 2) a c2 c1 c0)
            = c2 ^ 2 * sylvesterDet (d' + 2) a c2 c1 c0 := by grind
          _ = c2 * sylvesterDet (d' + 1) (reduceCoeffs (d' + 1) a c2 c1 c0) c2 c1 c0 := hred
      rw [← hred']
      grind

/-- Convolution product of coefficient sequences `a` and `b`. -/
def coeffMul (a b : Nat → R) (k : Nat) : R :=
  listSum (List.range (k + 1)) (fun i => a i * b (k - i))

/-- `HMat` is multiplicative on polynomial products! -/
theorem HMat_mul (d1 d2 : Nat) (a b : Nat → R)
    (ha : ∀ k, d1 < k → a k = 0) (hb : ∀ k, d2 < k → b k = 0) (c2 c1 c0 : R) :
    HMat (d1 + d2) (coeffMul a b) c2 c1 c0 =
    Mat2.mul (HMat d1 a c2 c1 c0) (HMat d2 b c2 c1 c0) := by
  let M := compMat c2 c1 c0
  -- Expand RHS as double sum over i ∈ range (d1+1), j ∈ range (d2+1)
  unfold HMat
  rw [Mat2.matSum_mul_right]
  have hrhs : Mat2.matSum (List.range (d1 + 1)) (fun i =>
      Mat2.mul (Mat2.smul (a i * c2 ^ (d1 - i)) (Mat2.pow M i))
        (Mat2.matSum (List.range (d2 + 1)) (fun j => Mat2.smul (b j * c2 ^ (d2 - j)) (Mat2.pow M j)))) =
    Mat2.matSum (List.range (d1 + 1)) (fun i =>
      Mat2.matSum (List.range (d2 + 1)) (fun j =>
        Mat2.smul (a i * b j * c2 ^ ((d1 + d2) - (i + j))) (Mat2.pow M (i + j)))) := by
    apply Mat2.matSum_congr; intro i hi
    have hi1 : i ≤ d1 := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    rw [Mat2.matSum_mul_left]
    apply Mat2.matSum_congr; intro j hj
    have hj2 : j ≤ d2 := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    rw [Mat2.smul_mul_left, Mat2.smul_mul_right, Mat2.smul_smul, ← Mat2.pow_add]
    congr 1
    have hexp : (d1 - i) + (d2 - j) = (d1 + d2) - (i + j) := by omega
    have hpow : c2 ^ (d1 - i) * c2 ^ (d2 - j) = c2 ^ ((d1 - i) + (d2 - j)) := by
      clear hexp
      induction (d2 - j) with
      | zero => rw [Nat.add_zero, Lean.Grind.Semiring.pow_zero]; grind
      | succ t iht =>
        rw [show (d1 - i) + (t + 1) = ((d1 - i) + t) + 1 by omega,
          Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, ← iht]; grind
    rw [← hexp]
    calc a i * c2 ^ (d1 - i) * (b j * c2 ^ (d2 - j))
        = a i * b j * (c2 ^ (d1 - i) * c2 ^ (d2 - j)) := by grind
      _ = a i * b j * c2 ^ ((d1 - i) + (d2 - j)) := by rw [hpow]
  rw [hrhs]
  -- Expand LHS by distributing coeffMul sum
  have hlhs : Mat2.matSum (List.range (d1 + d2 + 1)) (fun k =>
      Mat2.smul (coeffMul a b k * c2 ^ (d1 + d2 - k)) (Mat2.pow M k)) =
    Mat2.matSum (List.range (d1 + d2 + 1)) (fun k =>
      Mat2.matSum (List.range (k + 1)) (fun i =>
        Mat2.smul (a i * b (k - i) * c2 ^ (d1 + d2 - k)) (Mat2.pow M k))) := by
    apply Mat2.matSum_congr; intro k _
    unfold coeffMul
    have hdist : ∀ (L : List Nat) (f : Nat → R) (A : Mat2 R),
        Mat2.smul (listSum L f * c2 ^ (d1 + d2 - k)) A =
        Mat2.matSum L (fun i => Mat2.smul (f i * c2 ^ (d1 + d2 - k)) A) := by
      intro L f A
      induction L with
      | nil => apply Mat2.ext <;> simp only [listSum_nil, Mat2.matSum_nil, Mat2.smul, Mat2.zero] <;> grind
      | cons x L ih =>
        rw [listSum_cons, Mat2.matSum_cons, ← ih]
        apply Mat2.ext <;> simp only [Mat2.add, Mat2.smul] <;> grind
    exact hdist (List.range (k + 1)) (fun i => a i * b (k - i)) (Mat2.pow M k)
  rw [hlhs]
  -- Now compare entry-by-entry using finSum! Actually even simpler: compare each of the 4 entries
  -- via induction on d1 or direct reindexing!
  -- Wait: pad the inner sum on LHS from range (k+1) to range (d1+1) (terms with i > k or i > d1 or k-i > d2 are 0),
  -- then swap sums with Mat2.matSum_comm!
  have hpad : Mat2.matSum (List.range (d1 + d2 + 1)) (fun k =>
      Mat2.matSum (List.range (k + 1)) (fun i =>
        Mat2.smul (a i * b (k - i) * c2 ^ (d1 + d2 - k)) (Mat2.pow M k))) =
    Mat2.matSum (List.range (d1 + d2 + 1)) (fun k =>
      Mat2.matSum (List.range (d1 + 1)) (fun i =>
        if i ≤ k then Mat2.smul (a i * b (k - i) * c2 ^ (d1 + d2 - k)) (Mat2.pow M k) else Mat2.zero)) := by
    apply Mat2.matSum_congr; intro k _
    -- Compare range (k+1) and range (d1+1)
    have hzero_mat : ∀ (N : Nat) (f : Nat → Mat2 R), (∀ i, i < N → f i = Mat2.zero) →
        Mat2.matSum (List.range N) f = Mat2.zero := by
      intro N f hf
      induction N with
      | zero => rfl
      | succ n ihn =>
        rw [List.range_succ, Mat2.matSum_append, ihn (fun i hi => hf i (by omega)),
          Mat2.matSum_cons, Mat2.matSum_nil, hf n (by omega), Mat2.add_zero, Mat2.zero_add]
    have hrange_eq : ∀ (n1 n2 : Nat) (f g : Nat → Mat2 R),
        (∀ i, i < min n1 n2 → f i = g i) →
        (∀ i, n2 ≤ i → i < n1 → f i = Mat2.zero) →
        (∀ i, n1 ≤ i → i < n2 → g i = Mat2.zero) →
        Mat2.matSum (List.range n1) f = Mat2.matSum (List.range n2) g := by
      intro n1 n2 f g hfg hf0 hg0
      have hsplit : ∀ (m p : Nat) (h : Nat → Mat2 R), m ≤ p →
          (∀ i, m ≤ i → i < p → h i = Mat2.zero) →
          Mat2.matSum (List.range p) h = Mat2.matSum (List.range m) h := by
        intro m p h hmp h0
        induction p with
        | zero =>
          have hm0 : m = 0 := by omega
          subst hm0; rfl
        | succ p ihp =>
          by_cases hme : m = p + 1
          · subst hme; rfl
          · rw [List.range_succ, Mat2.matSum_append, ihp (by omega) (fun i h1 h2 => h0 i h1 (by omega)),
              Mat2.matSum_cons, Mat2.matSum_nil, h0 p (by omega) (by omega), Mat2.add_zero, Mat2.add_zero]
      by_cases hle : n1 ≤ n2
      · rw [hsplit n1 n2 g hle hg0]
        exact Mat2.matSum_congr _ _ _ (fun i hi => hfg i (by have := List.mem_range.mp hi; omega))
      · rw [hsplit n2 n1 f (by omega) hf0]
        exact Mat2.matSum_congr _ _ _ (fun i hi => hfg i (by have := List.mem_range.mp hi; omega))
    apply hrange_eq (k + 1) (d1 + 1)
    · intro i hi; have hik : i ≤ k := by omega
      simp [hik]
    · intro i hi _
      have hgt : d1 < i := by omega
      rw [ha i hgt]
      apply Mat2.ext <;> simp only [Mat2.smul, Mat2.zero] <;> grind
    · intro i hi _
      have hnot : ¬ (i ≤ k) := by omega
      simp [hnot]
  rw [hpad, Mat2.matSum_comm]
  apply Mat2.matSum_congr; intro i hi
  have hi1 : i ≤ d1 := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  -- Split range (d1 + d2 + 1) into [0..i-1], [i..i+d2], [i+d2+1..d1+d2]
  -- For k < i: if i ≤ k is false -> zero.
  -- For k > i + d2: k - i > d2 -> b (k - i) = 0 -> zero.
  -- For k = i + j (j ∈ range (d2 + 1)): matches RHS!
  have hshift : ∀ (m : Nat),
      Mat2.matSum (List.range (i + m)) (fun k =>
        if i ≤ k then Mat2.smul (a i * b (k - i) * c2 ^ (d1 + d2 - k)) (Mat2.pow M k) else Mat2.zero) =
      Mat2.matSum (List.range m) (fun j =>
        Mat2.smul (a i * b j * c2 ^ (d1 + d2 - (i + j))) (Mat2.pow M (i + j))) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, List.range_zero, Mat2.matSum_nil]
      have hz : ∀ n : Nat, n ≤ i →
          Mat2.matSum (List.range n) (fun k =>
            if i ≤ k then Mat2.smul (a i * b (k - i) * c2 ^ (d1 + d2 - k)) (Mat2.pow M k) else Mat2.zero) = Mat2.zero := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [List.range_succ, Mat2.matSum_append, ihn (by omega), Mat2.matSum_cons, Mat2.matSum_nil]
          have hnot : ¬ (i ≤ n) := by omega
          simp [hnot, Mat2.add_zero]
      exact hz i (Nat.le_refl i)
    | succ m ihm =>
      rw [Nat.add_succ, List.range_succ, List.range_succ, Mat2.matSum_append, Mat2.matSum_append, ihm]
      simp [Mat2.matSum_cons, Mat2.matSum_nil, Mat2.add_zero]
  have htail : ∀ (p : Nat), i + d2 + 1 ≤ p →
      Mat2.matSum (List.range p) (fun k =>
        if i ≤ k then Mat2.smul (a i * b (k - i) * c2 ^ (d1 + d2 - k)) (Mat2.pow M k) else Mat2.zero) =
      Mat2.matSum (List.range (i + d2 + 1)) (fun k =>
        if i ≤ k then Mat2.smul (a i * b (k - i) * c2 ^ (d1 + d2 - k)) (Mat2.pow M k) else Mat2.zero) := by
    intro p hp
    induction p with
    | zero => omega
    | succ p ihp =>
      by_cases hpe : i + d2 + 1 = p + 1
      · rw [hpe]
      · rw [List.range_succ, Mat2.matSum_append, ihp (by omega), Mat2.matSum_cons, Mat2.matSum_nil]
        have hgt : d2 < p - i := by omega
        have hle : i ≤ p := by omega
        simp only [hle, ite_true, hb (p - i) hgt]
        have hzm : Mat2.smul (a i * 0 * c2 ^ (d1 + d2 - p)) (Mat2.pow M p) = Mat2.zero := by
          apply Mat2.ext <;> simp only [Mat2.smul, Mat2.zero] <;> grind
        rw [hzm, Mat2.add_zero, Mat2.add_zero]
  rw [htail (d1 + d2 + 1) (by omega), show i + d2 + 1 = i + (d2 + 1) by omega, hshift (d2 + 1)]

/-- **Multiplicativity of the quadratic Sylvester resultant** (over any `IsDomain R` with `c2 ≠ 0`):
    `sylvesterDet (d1 + d2) (coeffMul a b) c2 c1 c0 = sylvesterDet d1 a c2 c1 c0 * sylvesterDet d2 b c2 c1 c0`. -/
theorem sylvesterDet_mul {R : Type} [IsDomain R] (d1 d2 : Nat) (a b : Nat → R)
    (ha : ∀ k, d1 < k → a k = 0) (hb : ∀ k, d2 < k → b k = 0)
    {c2 c1 c0 : R} (hc2 : c2 ≠ 0) :
    sylvesterDet (d1 + d2) (coeffMul a b) c2 c1 c0 =
    sylvesterDet d1 a c2 c1 c0 * sylvesterDet d2 b c2 c1 c0 := by
  have h1 := det_HMat_eq_pow_mul_sylvesterDet (d1 + d2) (coeffMul a b) (c1 := c1) (c0 := c0) hc2
  have h2 := det_HMat_eq_pow_mul_sylvesterDet d1 a (c1 := c1) (c0 := c0) hc2
  have h3 := det_HMat_eq_pow_mul_sylvesterDet d2 b (c1 := c1) (c0 := c0) hc2
  rw [HMat_mul d1 d2 a b ha hb c2 c1 c0, Mat2.det_mul, h2, h3] at h1
  have hpow : ∀ m : Nat, c2 ^ d1 * c2 ^ m = c2 ^ (d1 + m) := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Lean.Grind.Semiring.pow_zero]; grind
    | succ t iht =>
      rw [show d1 + (t + 1) = (d1 + t) + 1 by omega,
        Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, ← iht]; grind
  have hmul : c2 ^ (d1 + d2) * sylvesterDet (d1 + d2) (coeffMul a b) c2 c1 c0 =
      c2 ^ (d1 + d2) * (sylvesterDet d1 a c2 c1 c0 * sylvesterDet d2 b c2 c1 c0) := by
    rw [← h1, ← hpow d2]; grind
  exact IsDomain.mul_left_cancel₀ (IsDomain.pow_ne_zero hc2 (d1 + d2)) hmul

/-- **Exact evaluation at a squared linear factor `(U - r)^2 = U^2 - 2r U + r^2`**:
    `sylvesterDet d a 1 (-2 * r) (r ^ 2) = (evalPoly d a r) ^ 2`. -/
theorem sylvesterDet_sq_linear {R : Type} [IsDomain R] (d : Nat) (a : Nat → R) (r : R) :
    sylvesterDet d a 1 (-2 * r) (r ^ 2) = (evalPoly d a r) ^ 2 := by
  have h1 := det_HMat_eq_pow_mul_sylvesterDet d a (c2 := 1) (c1 := -2 * r) (c0 := r ^ 2) IsDomain.one_ne_zero
  have h1p : ∀ m : Nat, (1 : R) ^ m = 1 := by
    intro m
    induction m with
    | zero => exact Lean.Grind.Semiring.pow_zero 1
    | succ n ih => rw [Lean.Grind.Semiring.pow_succ, ih]; grind
  rw [h1p d] at h1
  have hsyl : sylvesterDet d a 1 (-2 * r) (r ^ 2) = Mat2.det (HMat d a 1 (-2 * r) (r ^ 2)) := by grind
  rw [hsyl]
  -- Conjugate M = compMat 1 (-2*r) (r^2) into upper-triangular Jordan block J = [[r, 1], [0, r]]
  -- using P = [[-r, 1], [1, 0]], Pinv = [[0, 1], [1, r]] (P * Pinv = I, det P = -1, det Pinv = -1)
  let P : Mat2 R := ⟨-r, 1, 1, 0⟩
  let Pinv : Mat2 R := ⟨0, 1, 1, r⟩
  let M := compMat (1 : R) (-2 * r) (r ^ 2)
  let J : Mat2 R := ⟨r, 1, 0, r⟩
  have hconj_M : Mat2.mul (Mat2.mul Pinv M) P = J := by
    apply Mat2.ext <;> simp only [P, Pinv, M, J, compMat, Mat2.mul] <;> grind
  have hPPinv : Mat2.mul P Pinv = Mat2.one := by
    apply Mat2.ext <;> simp only [P, Pinv, Mat2.mul, Mat2.one] <;> grind
  have hPinvP : Mat2.mul Pinv P = Mat2.one := by
    apply Mat2.ext <;> simp only [P, Pinv, Mat2.mul, Mat2.one] <;> grind
  have hconj_pow : ∀ k, Mat2.mul (Mat2.mul Pinv (Mat2.pow M k)) P = Mat2.pow J k := by
    intro k
    induction k with
    | zero => simp only [Mat2.pow, Mat2.mul_one, hPinvP]
    | succ k ih =>
      simp only [Mat2.pow]
      calc Mat2.mul (Mat2.mul Pinv (Mat2.mul (Mat2.pow M k) M)) P
          = Mat2.mul (Mat2.mul (Mat2.mul Pinv (Mat2.pow M k)) (Mat2.mul P Pinv)) (Mat2.mul M P) := by
              rw [hPPinv, Mat2.mul_one, Mat2.mul_assoc, Mat2.mul_assoc, Mat2.mul_assoc]
        _ = Mat2.mul (Mat2.mul (Mat2.mul Pinv (Mat2.pow M k)) P) (Mat2.mul (Mat2.mul Pinv M) P) := by
              simp only [Mat2.mul_assoc]
        _ = Mat2.mul (Mat2.pow J k) J := by rw [ih, hconj_M]
  have hJ_pow : ∀ k, (Mat2.pow J k).a11 = r ^ k ∧ (Mat2.pow J k).a21 = 0 ∧ (Mat2.pow J k).a22 = r ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Mat2.pow, Mat2.one, Lean.Grind.Semiring.pow_zero]; exact ⟨trivial, trivial, trivial⟩
    | succ k ih =>
      rcases ih with ⟨h11, h21, h22⟩
      simp only [Mat2.pow, Mat2.mul, J, Lean.Grind.Semiring.pow_succ, h11, h21, h22]
      refine ⟨by grind, by grind, by grind⟩
  -- Conjugate HMat
  let H := HMat d a 1 (-2 * r) (r ^ 2)
  have hdet_conj : Mat2.det (Mat2.mul (Mat2.mul Pinv H) P) = Mat2.det H := by
    rw [Mat2.det_mul, Mat2.det_mul]
    have hdP : Mat2.det P = -1 := by simp only [P, Mat2.det]; grind
    have hdPinv : Mat2.det Pinv = -1 := by simp only [Pinv, Mat2.det]; grind
    rw [hdP, hdPinv]; grind
  rw [← hdet_conj]
  -- Compute entries of Pinv * H * P
  have hconj_H : Mat2.mul (Mat2.mul Pinv H) P =
      Mat2.matSum (List.range (d + 1)) (fun k => Mat2.smul (a k) (Mat2.pow J k)) := by
    unfold H HMat
    rw [Mat2.matSum_mul_left, Mat2.matSum_mul_right]
    apply Mat2.matSum_congr; intro k _
    have h1k : (1 : R) ^ (d - k) = 1 := by
      induction (d - k) with
      | zero => exact Lean.Grind.Semiring.pow_zero 1
      | succ t iht => rw [Lean.Grind.Semiring.pow_succ, iht]; grind
    rw [h1k, Mat2.smul_mul_right, Mat2.smul_mul_left, hconj_pow k]
    have ha1 : a k * 1 = a k := by grind
    rw [ha1]
  rw [hconj_H]
  have hsum_entries : ∀ L : List Nat,
      (Mat2.matSum L (fun k => Mat2.smul (a k) (Mat2.pow J k))).a11 = listSum L (fun k => a k * r ^ k) ∧
      (Mat2.matSum L (fun k => Mat2.smul (a k) (Mat2.pow J k))).a21 = 0 ∧
      (Mat2.matSum L (fun k => Mat2.smul (a k) (Mat2.pow J k))).a22 = listSum L (fun k => a k * r ^ k) := by
    intro L
    induction L with
    | nil => simp [Mat2.matSum_nil, Mat2.zero, listSum_nil]
    | cons k L ih =>
      rcases ih with ⟨i11, i21, i22⟩
      rcases hJ_pow k with ⟨j11, j21, j22⟩
      rw [Mat2.matSum_cons, listSum_cons]
      simp only [Mat2.add, i11, i21, i22]
      simp only [Mat2.smul, j11, j21, j22]
      refine ⟨trivial, ?_, trivial⟩
      have hmz : a k * (0 : R) = 0 := Lean.Grind.Semiring.mul_zero (a k)
      rw [hmz, Lean.Grind.Semiring.add_zero]
  rcases hsum_entries (List.range (d + 1)) with ⟨e11, e21, e22⟩
  simp only [Mat2.det, e11, e21, e22, evalPoly]
  rw [show (2 : Nat) = 1 + 1 by rfl, Lean.Grind.Semiring.pow_succ, show (1 : Nat) = 0 + 1 by rfl,
    Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]
  grind

end SylvesterQuadratic

/-! ### Lifting Quadratic Resultant to `MvPoly R` -/

section MvPolyResultant

variable {R : Type} [Lean.Grind.CommRing R]

/-- Quadratic resultant `Res_v(f, g)` of `f` (formal degree `d` in `v`) and quadratic `g` in `v`. -/
noncomputable def quadRes (v d : Nat) (f g : MvPoly R) : MvPoly R :=
  sylvesterDet d (fun k => MvPoly.coeffIn v k f)
    (MvPoly.coeffIn v 2 g) (MvPoly.coeffIn v 1 g) (MvPoly.coeffIn v 0 g)

/-- `quadRes v` is independent of the eliminated variable `v`. -/
theorem quadRes_isIndepOf_self (v d : Nat) (f g : MvPoly R) :
    MvPoly.isIndepOf v (quadRes v d f g) := by
  -- Every entry of sylvesterMatrix is independent of v, so matDet has degInLe v 0, hence isIndepOf v!
  have hdeg0 : MvPoly.degInLe v 0 (quadRes v d f g) := by
    have hsum0 : natListSum (List.finRange (d + 2)) (fun _ => 0) = 0 := by
      have aux : ∀ L : List (Fin (d + 2)), natListSum L (fun _ => 0) = 0 := by
        intro L; induction L with | nil => rfl | cons _ L ih => simp only [natListSum, List.foldr_cons]; simp only [natListSum] at ih; rw [ih]
      exact aux _
    rw [← hsum0]
    exact (matDet_degInLe_and_topCoeff v (fun _ => 0)
      (sylvesterMatrix d (fun k => MvPoly.coeffIn v k f)
        (MvPoly.coeffIn v 2 g) (MvPoly.coeffIn v 1 g) (MvPoly.coeffIn v 0 g))
      (fun i j => by
        simp only [sylvesterMatrix]
        split
        · split
          · exact MvPoly.degInLe_of_isIndepOf (MvPoly.coeffIn_isIndepOf v _ f) 0
          · exact MvPoly.degInLe_zero v 0
        · split
          · split
            · exact MvPoly.degInLe_of_isIndepOf (MvPoly.coeffIn_isIndepOf v _ f) 0
            · exact MvPoly.degInLe_zero v 0
          · split
            · exact MvPoly.degInLe_of_isIndepOf (MvPoly.coeffIn_isIndepOf v 2 g) 0
            · split
              · exact MvPoly.degInLe_of_isIndepOf (MvPoly.coeffIn_isIndepOf v 1 g) 0
              · split
                · exact MvPoly.degInLe_of_isIndepOf (MvPoly.coeffIn_isIndepOf v 0 g) 0
                · exact MvPoly.degInLe_zero v 0)).1
  intro m hm
  have := (MvPoly.degInLe_iff v 0 _).mp hdeg0 m hm
  omega

/-- If both `f` and `g` are independent of `w`, then `quadRes v d f g` is independent of `w`. -/
theorem quadRes_isIndepOf_other {v w : Nat} (hvw : v ≠ w) (d : Nat) {f g : MvPoly R}
    (hf : MvPoly.isIndepOf w f) (hg : MvPoly.isIndepOf w g) :
    MvPoly.isIndepOf w (quadRes v d f g) := by
  have hind_c : ∀ (p : MvPoly R), MvPoly.isIndepOf w p → ∀ k, MvPoly.isIndepOf w (MvPoly.coeffIn v k p) := by
    intro p hp k m hm
    have h0 : (MvPoly.coeffIn v k p).coeff m ≠ 0 := hm
    simp only [MvPoly.coeffIn_coeff] at h0
    by_cases hmv : m.exp v = 0
    · simp only [hmv, ite_true] at h0
      have := hp (m.set v k) h0
      simpa [Monom.set_exp, Ne.symm hvw] using this
    · simp [hmv] at h0
  have hsum0 : natListSum (List.finRange (d + 2)) (fun _ => 0) = 0 := by
    have aux : ∀ L : List (Fin (d + 2)), natListSum L (fun _ => 0) = 0 := by
      intro L; induction L with | nil => rfl | cons _ L ih => simp only [natListSum, List.foldr_cons]; simp only [natListSum] at ih; rw [ih]
    exact aux _
  have hdeg0 : MvPoly.degInLe w 0 (quadRes v d f g) := by
    rw [← hsum0]
    exact (matDet_degInLe_and_topCoeff w (fun _ => 0)
      (sylvesterMatrix d (fun k => MvPoly.coeffIn v k f)
        (MvPoly.coeffIn v 2 g) (MvPoly.coeffIn v 1 g) (MvPoly.coeffIn v 0 g))
      (fun i j => by
        simp only [sylvesterMatrix]
        split
        · split
          · exact MvPoly.degInLe_of_isIndepOf (hind_c f hf _) 0
          · exact MvPoly.degInLe_zero w 0
        · split
          · split
            · exact MvPoly.degInLe_of_isIndepOf (hind_c f hf _) 0
            · exact MvPoly.degInLe_zero w 0
          · split
            · exact MvPoly.degInLe_of_isIndepOf (hind_c g hg 2) 0
            · split
              · exact MvPoly.degInLe_of_isIndepOf (hind_c g hg 1) 0
              · split
                · exact MvPoly.degInLe_of_isIndepOf (hind_c g hg 0) 0
                · exact MvPoly.degInLe_zero w 0)).1
  intro m hm
  have := (MvPoly.degInLe_iff w 0 _).mp hdeg0 m hm
  omega

/-- **Case 1 degree & leading-coefficient extraction**:
    If `g` is independent of `w ≠ v` and `degInLe w m f`, then
    `degInLe w (2 * m) (quadRes v d f g)` and
    `coeffIn w (2 * m) (quadRes v d f g) = quadRes v d (coeffIn w m f) g`. -/
theorem quadRes_degInLe_and_topCoeff_left {v w : Nat} (hvw : v ≠ w) (d m : Nat)
    {f g : MvPoly R} (hf : MvPoly.degInLe w m f) (hg : MvPoly.isIndepOf w g) :
    MvPoly.degInLe w (2 * m) (quadRes v d f g) ∧
    MvPoly.coeffIn w (2 * m) (quadRes v d f g) = quadRes v d (MvPoly.coeffIn w m f) g := by
  let rowDeg : Fin (d + 2) → Nat := fun r => if r.val < 2 then m else 0
  have hsum : natListSum (List.finRange (d + 2)) rowDeg = 2 * m := by
    have hfr : List.finRange (d + 2) =
        ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange d).map (fun i => ⟨i.val + 2, by omega⟩) := by
      apply List.ext_getElem
      · simp [List.length_finRange]
      · intro k hk1 hk2
        cases k with
        | zero => simp [List.getElem_finRange]
        | succ k' =>
          cases k' with
          | zero => simp [List.getElem_finRange]
          | succ k'' => simp [List.getElem_finRange]
    rw [hfr]
    simp only [natListSum, List.foldr, rowDeg]
    have htail : ∀ L : List (Fin d),
        (L.map (fun i => (⟨i.val + 2, by omega⟩ : Fin (d + 2)))).foldr
          (fun x acc => (if x.val < 2 then m else 0) + acc) 0 = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih =>
        simp only [List.map_cons, List.foldr_cons, ih]
        have : ¬ (a.val + 2 < 2) := by omega
        simp [this]
    have h0lt : (0 : Nat) < 2 := by omega
    have h1lt : (1 : Nat) < 2 := by omega
    simp only [h0lt, h1lt, ite_true, htail]; omega
  have hind_g : ∀ k, MvPoly.isIndepOf w (MvPoly.coeffIn v k g) := by
    intro k mon hm
    simp only [MvPoly.coeffIn_coeff] at hm
    by_cases hv : mon.exp v = 0
    · simp only [hv, ite_true] at hm
      have := hg (mon.set v k) hm
      simpa [Monom.set_exp, Ne.symm hvw] using this
    · simp [hv] at hm
  have hres := matDet_degInLe_and_topCoeff w rowDeg
    (sylvesterMatrix d (fun k => MvPoly.coeffIn v k f)
      (MvPoly.coeffIn v 2 g) (MvPoly.coeffIn v 1 g) (MvPoly.coeffIn v 0 g))
    (fun i j => by
      simp only [sylvesterMatrix, rowDeg]
      by_cases hi0 : i.val = 0
      · simp only [hi0, show (0 : Nat) < 2 by omega, ite_true]
        split
        · exact MvPoly.degInLe_coeffIn hvw _ hf
        · exact MvPoly.degInLe_zero w m
      · by_cases hi1 : i.val = 1
        · simp only [hi1, show (1 : Nat) < 2 by omega, ite_true, show ¬ ((1 : Nat) = 0) by omega, ite_false]
          split
          · exact MvPoly.degInLe_coeffIn hvw _ hf
          · exact MvPoly.degInLe_zero w m
        · have hge2 : ¬ (i.val < 2) := by omega
          simp only [hi0, hi1, hge2, ite_false]
          split
          · exact MvPoly.degInLe_of_isIndepOf (hind_g 2) 0
          · split
            · exact MvPoly.degInLe_of_isIndepOf (hind_g 1) 0
            · split
              · exact MvPoly.degInLe_of_isIndepOf (hind_g 0) 0
              · exact MvPoly.degInLe_zero w 0)
  rw [hsum] at hres
  refine ⟨hres.1, ?_⟩
  unfold quadRes sylvesterDet
  rw [hres.2]
  apply matDet_congr; intro i j
  simp only [sylvesterMatrix, rowDeg]
  by_cases hi0 : i.val = 0
  · simp only [hi0, show (0 : Nat) < 2 by omega, ite_true]
    split
    · exact MvPoly.coeffIn_comm (Ne.symm hvw) m _ f
    · exact MvPoly.coeffIn_zero w m
  · by_cases hi1 : i.val = 1
    · simp only [hi1, show (1 : Nat) < 2 by omega, ite_true, show ¬ ((1 : Nat) = 0) by omega, ite_false]
      split
      · exact MvPoly.coeffIn_comm (Ne.symm hvw) m _ f
      · exact MvPoly.coeffIn_zero w m
    · have hge2 : ¬ (i.val < 2) := by omega
      simp only [hi0, hi1, hge2, ite_false]
      split
      · rw [MvPoly.coeffIn_of_isIndepOf (hind_g 2) 0]; rfl
      · split
        · rw [MvPoly.coeffIn_of_isIndepOf (hind_g 1) 0]; rfl
        · split
          · rw [MvPoly.coeffIn_of_isIndepOf (hind_g 0) 0]; rfl
          · exact MvPoly.coeffIn_zero w 0

/-- **Case 2 degree & leading-coefficient extraction**:
    If `f` is independent of `w ≠ v` and `degInLe w m g`, then
    `degInLe w (d * m) (quadRes v d f g)` and
    `coeffIn w (d * m) (quadRes v d f g) = quadRes v d f (coeffIn w m g)`. -/
theorem quadRes_degInLe_and_topCoeff_right {v w : Nat} (hvw : v ≠ w) (d m : Nat)
    {f g : MvPoly R} (hf : MvPoly.isIndepOf w f) (hg : MvPoly.degInLe w m g) :
    MvPoly.degInLe w (d * m) (quadRes v d f g) ∧
    MvPoly.coeffIn w (d * m) (quadRes v d f g) = quadRes v d f (MvPoly.coeffIn w m g) := by
  let rowDeg : Fin (d + 2) → Nat := fun r => if r.val < 2 then 0 else m
  have hsum : natListSum (List.finRange (d + 2)) rowDeg = d * m := by
    have hfr : List.finRange (d + 2) =
        ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange d).map (fun i => ⟨i.val + 2, by omega⟩) := by
      apply List.ext_getElem
      · simp [List.length_finRange]
      · intro k hk1 hk2
        cases k with
        | zero => simp [List.getElem_finRange]
        | succ k' =>
          cases k' with
          | zero => simp [List.getElem_finRange]
          | succ k'' => simp [List.getElem_finRange]
    rw [hfr]
    simp only [natListSum, List.foldr, rowDeg]
    have htail : ∀ L : List (Fin d),
        (L.map (fun i => (⟨i.val + 2, by omega⟩ : Fin (d + 2)))).foldr
          (fun x acc => (if x.val < 2 then 0 else m) + acc) 0 = L.length * m := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.map_cons, List.foldr_cons, List.length_cons, ih]
        have : ¬ (a.val + 2 < 2) := by omega
        simp only [this, ite_false]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h0lt : (0 : Nat) < 2 := by omega
    have h1lt : (1 : Nat) < 2 := by omega
    simp only [h0lt, h1lt, ite_true, htail, List.length_finRange]; omega
  have hind_f : ∀ k, MvPoly.isIndepOf w (MvPoly.coeffIn v k f) := by
    intro k mon hm
    simp only [MvPoly.coeffIn_coeff] at hm
    by_cases hv : mon.exp v = 0
    · simp only [hv, ite_true] at hm
      have := hf (mon.set v k) hm
      simpa [Monom.set_exp, Ne.symm hvw] using this
    · simp [hv] at hm
  have hres := matDet_degInLe_and_topCoeff w rowDeg
    (sylvesterMatrix d (fun k => MvPoly.coeffIn v k f)
      (MvPoly.coeffIn v 2 g) (MvPoly.coeffIn v 1 g) (MvPoly.coeffIn v 0 g))
    (fun i j => by
      simp only [sylvesterMatrix, rowDeg]
      by_cases hi0 : i.val = 0
      · simp only [hi0, show (0 : Nat) < 2 by omega, ite_true]
        split
        · exact MvPoly.degInLe_of_isIndepOf (hind_f _) 0
        · exact MvPoly.degInLe_zero w 0
      · by_cases hi1 : i.val = 1
        · simp only [hi1, show (1 : Nat) < 2 by omega, ite_true, show ¬ ((1 : Nat) = 0) by omega, ite_false]
          split
          · exact MvPoly.degInLe_of_isIndepOf (hind_f _) 0
          · exact MvPoly.degInLe_zero w 0
        · have hge2 : ¬ (i.val < 2) := by omega
          simp only [hi0, hi1, hge2, ite_false]
          split
          · exact MvPoly.degInLe_coeffIn hvw 2 hg
          · split
            · exact MvPoly.degInLe_coeffIn hvw 1 hg
            · split
              · exact MvPoly.degInLe_coeffIn hvw 0 hg
              · exact MvPoly.degInLe_zero w m)
  rw [hsum] at hres
  refine ⟨hres.1, ?_⟩
  unfold quadRes sylvesterDet
  rw [hres.2]
  apply matDet_congr; intro i j
  simp only [sylvesterMatrix, rowDeg]
  by_cases hi0 : i.val = 0
  · simp only [hi0, show (0 : Nat) < 2 by omega, ite_true]
    split
    · rw [MvPoly.coeffIn_of_isIndepOf (hind_f _) 0]; rfl
    · exact MvPoly.coeffIn_zero w 0
  · by_cases hi1 : i.val = 1
    · simp only [hi1, show (1 : Nat) < 2 by omega, ite_true, show ¬ ((1 : Nat) = 0) by omega, ite_false]
      split
      · rw [MvPoly.coeffIn_of_isIndepOf (hind_f _) 0]; rfl
      · exact MvPoly.coeffIn_zero w 0
    · have hge2 : ¬ (i.val < 2) := by omega
      simp only [hi0, hi1, hge2, ite_false]
      split
      · exact MvPoly.coeffIn_comm (Ne.symm hvw) m 2 g
      · split
        · exact MvPoly.coeffIn_comm (Ne.symm hvw) m 1 g
        · split
          · exact MvPoly.coeffIn_comm (Ne.symm hvw) m 0 g
          · exact MvPoly.coeffIn_zero w m

/-- `rename` commutes with `quadRes`. -/
theorem rename_quadRes {σ : Nat → Nat} (hσ : ∀ i j, σ i = σ j → i = j)
    (v d : Nat) (f g : MvPoly R) :
    MvPoly.rename σ hσ (quadRes v d f g) =
    quadRes (σ v) d (MvPoly.rename σ hσ f) (MvPoly.rename σ hσ g) := by
  unfold quadRes sylvesterDet
  rw [matDet_map (MvPoly.rename σ hσ) (MvPoly.rename_zero hσ) (MvPoly.rename_one hσ)
    (MvPoly.rename_neg hσ) (MvPoly.rename_add hσ) (MvPoly.rename_mul hσ)]
  apply matDet_congr; intro i j
  simp only [sylvesterMatrix]
  split
  · split
    · rw [MvPoly.rename_coeffIn]
    · exact MvPoly.rename_zero hσ
  · split
    · split
      · rw [MvPoly.rename_coeffIn]
      · exact MvPoly.rename_zero hσ
    · split
      · rw [MvPoly.rename_coeffIn]
      · split
        · rw [MvPoly.rename_coeffIn]
        · split
          · rw [MvPoly.rename_coeffIn]
          · exact MvPoly.rename_zero hσ

/-- `quadRes v (d1 + d2) (f1 * f2) g = quadRes v d1 f1 g * quadRes v d2 f2 g` over `IsDomain R`. -/
theorem quadRes_mul {R : Type} [IsDomain R] (v d1 d2 : Nat) {f1 f2 g : MvPoly R}
    (hf1 : MvPoly.degInLe v d1 f1) (hf2 : MvPoly.degInLe v d2 f2)
    (hg2 : MvPoly.coeffIn v 2 g ≠ 0) :
    quadRes v (d1 + d2) (f1 * f2) g = quadRes v d1 f1 g * quadRes v d2 f2 g := by
  unfold quadRes
  have hmul : (fun k => MvPoly.coeffIn v k (f1 * f2)) =
      coeffMul (fun k => MvPoly.coeffIn v k f1) (fun k => MvPoly.coeffIn v k f2) := by
    funext k; exact MvPoly.coeffIn_mul v k f1 f2
  rw [hmul]
  exact sylvesterDet_mul d1 d2 _ _ hf1 hf2 hg2

/-- `quadRes v d f ((X v - r)^2) = (evalAt v r f)^2` when `r` is independent of `v` and `degInLe v d f`. -/
theorem quadRes_sq_linear {R : Type} [IsDomain R] (v d : Nat) {f r : MvPoly R}
    (hf : MvPoly.degInLe v d f) (hr : MvPoly.isIndepOf v r) :
    quadRes v d f ((MvPoly.X v - r) ^ 2) = (MvPoly.evalAt v r f) ^ 2 := by
  unfold quadRes
  have hX : MvPoly.degInLe v 1 (MvPoly.X v : MvPoly R) := by
    intro k hk; rw [MvPoly.coeffIn_X]; simp [show k ≠ 1 by omega]
  have hr0 : MvPoly.degInLe v 0 r := MvPoly.degInLe_of_isIndepOf hr 0
  have hr_c : ∀ k, MvPoly.coeffIn v k r = if k = 0 then r else 0 := MvPoly.coeffIn_of_isIndepOf hr
  have hsq : (MvPoly.X v - r) ^ 2 = (MvPoly.X v - r) * (MvPoly.X v - r) := by grind
  have hc2 : MvPoly.coeffIn v 2 ((MvPoly.X v - r) ^ 2) = 1 := by
    rw [hsq, MvPoly.coeffIn_mul, show List.range 3 = [0, 1, 2] by rfl]
    simp only [listSum_cons, listSum_nil, MvPoly.coeffIn_sub, MvPoly.coeffIn_X, hr_c]
    grind
  have hc1 : MvPoly.coeffIn v 1 ((MvPoly.X v - r) ^ 2) = -2 * r := by
    rw [hsq, MvPoly.coeffIn_mul, show List.range 2 = [0, 1] by rfl]
    simp only [listSum_cons, listSum_nil, MvPoly.coeffIn_sub, MvPoly.coeffIn_X, hr_c]
    grind
  have hc0 : MvPoly.coeffIn v 0 ((MvPoly.X v - r) ^ 2) = r ^ 2 := by
    rw [hsq, MvPoly.coeffIn_mul, show List.range 1 = [0] by rfl]
    simp only [listSum_cons, listSum_nil, MvPoly.coeffIn_sub, MvPoly.coeffIn_X, hr_c]
    grind
  rw [hc2, hc1, hc0, sylvesterDet_sq_linear, MvPoly.evalAt_eq_of_degInLe hf]
  rfl

end MvPolyResultant

end Semaev
