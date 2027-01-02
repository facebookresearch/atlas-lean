/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.LinearAlgebra.Matrix.RankMinors

/-!
# Non-negative integer solution of linear equations belongs to NP

The verifier reads a binary-encoded list of natural numbers and checks each equation
by accumulating its positive and negative contributions separately. For a feasible system
with at least one equation, choose a solution with the fewest coordinates at or above a
bound on the absolute values of the minors. A dependence among the corresponding columns
would give an integral kernel vector along which one more coordinate could fall below the bound.
Cramer's rule then bounds the remaining coordinates in terms of the input, giving a certificate
of polynomial bit length. An empty system uses an empty certificate for every dimension.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations

open IntegerProgramming (toInt dot)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem dot_eq_parts (a : List (ℕ × ℕ)) (y : List ℕ) :
    dot a (y.map fun n : ℕ => (n : ℤ)) =
      (((List.zipWith (fun c n => c.1 * n) a y).sum : ℕ) : ℤ) -
        (((List.zipWith (fun c n => c.2 * n) a y).sum : ℕ) : ℤ) := by
  induction a generalizing y with
  | nil => simp [dot]
  | cons c a ih =>
    cases y with
    | nil => simp [dot]
    | cons n y =>
      change toInt c * (n : ℤ) + dot a (y.map fun w : ℕ => (w : ℤ)) =
        ((c.1 * n + (List.zipWith (fun d w => d.1 * w) a y).sum : ℕ) : ℤ) -
          ((c.2 * n + (List.zipWith (fun d w => d.2 * w) a y).sum : ℕ) : ℤ)
      simp only [Nat.cast_add, Nat.cast_mul]
      rw [ih]
      unfold toInt
      ring

private def check (z : NonnegativeIntegerSolutionLinearEquationsInstance × List ℕ) : Bool :=
  let (i, y) := z
  i.2.isEmpty || (decide (y.length = i.1) && i.2.all fun p =>
    decide (p.1.length = i.1) && decide (dot p.1 (y.map fun n : ℕ => (n : ℤ)) = toInt p.2))

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip

private theorem polyCheck : PolyRaw check := by
  unfold check
  -- Move the negative contributions to the opposite sides before comparing natural numbers.
  simp only [dot_eq_parts, toInt, sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, Nat.cast_inj,
    ← List.map_uncurry_zip_eq_zipWith]
  fun_prop

private theorem check_iff (i : NonnegativeIntegerSolutionLinearEquationsInstance) (y : List ℕ) :
    check (i, y) = true ↔ i.2 = [] ∨ y.length = i.1 ∧ WellFormed i ∧
      ∀ p ∈ i.2, dot p.1 (y.map fun n : ℕ => (n : ℤ)) = toInt p.2 := by
  simp only [check, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, imp_and, forall_and, WellFormed]

/-! ### A bound on the integer solution -/

open Matrix
open scoped BigOperators

private theorem natAbs_sum_le {ι : Type} [Fintype ι] (f : ι → ℤ) :
    (∑ i, f i).natAbs ≤ ∑ i, (f i).natAbs := by
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_sum, Int.natCast_natAbs] using
    (Finset.abs_sum_le_sum_abs f Finset.univ)

private theorem det_bound {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (C : ℕ)
    (h : ∀ i j, (M i j).natAbs ≤ C) : M.det.natAbs ≤ r.factorial * C ^ r := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) * ∏ i, M (σ i) i).natAbs :=
      natAbs_sum_le _
    _ ≤ ∑ _ : Equiv.Perm (Fin r), C ^ r := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul, show (Equiv.Perm.sign σ : ℤ).natAbs = 1 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hu | hu <;> simp [hu], one_mul]
      have hp (s : Finset (Fin r)) : (∏ i ∈ s, M (σ i) i).natAbs ≤ C ^ s.card := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Int.natAbs_mul, Finset.card_insert_of_notMem hi, pow_succ']
          exact Nat.mul_le_mul (h _ _) ih
      simpa using hp Finset.univ
    _ = _ := by simp [Fintype.card_perm]

-- Extend a vector by zero along an injection of its coordinate set.
private noncomputable def extendVec {ι κ : Type} [Fintype ι] (e : ι → κ)
    (v : ι → ℤ) (j : κ) : ℤ := by
  classical
  exact ∑ i, if e i = j then v i else 0

private theorem extendVec_at {ι κ : Type} [Fintype ι] {e : ι → κ} (he : Function.Injective e)
    (v : ι → ℤ) (i : ι) : extendVec e v (e i) = v i := by
  classical
  simp [extendVec, he.eq_iff]

private theorem extendVec_off {ι κ : Type} [Fintype ι] {e : ι → κ} (v : ι → ℤ)
    {j : κ} (hj : j ∉ Set.range e) : extendVec e v j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  simp [show e i ≠ j from fun h => hj ⟨i, h⟩]

private theorem mulVec_extend {ρ ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ρ κ ℤ) (e : ι → κ) (v : ι → ℤ) :
    A *ᵥ extendVec e v = A.submatrix id e *ᵥ v := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, extendVec, Finset.mul_sum, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem kernel_of_selected_rows {ρ κ : Type} [Fintype κ]
    (A : Matrix ρ κ ℤ) (v : κ → ℤ) {r : ℕ} (rows : Fin r → ρ) (cols : Fin r → κ)
    (hdet : (A.submatrix rows cols).det ≠ 0)
    (hrank : (A.map (Int.castRingHom ℚ)).rank = r)
    (h : A.submatrix rows id *ᵥ v = 0) : A *ᵥ v = 0 := by
  classical
  let E := A.map (Int.castRingHom ℚ)
  let B := E.submatrix rows id
  have hd : (B.submatrix id cols).det ≠ 0 := by
    change ((A.submatrix rows cols).map (Int.castRingHom ℚ)).det ≠ 0
    have he := ((Int.castRingHom ℚ).map_det (A.submatrix rows cols)).symm
    apply he.trans_ne
    change ((A.submatrix rows cols).det : ℚ) ≠ 0
    exact_mod_cast hdet
  have hb : B.rank = r := by
    refine le_antisymm ?_ (Matrix.le_rank_of_det_submatrix_ne_zero B id cols hd)
    simpa using B.rank_le_card_height
  have hk : LinearMap.ker E.mulVecLin = LinearMap.ker B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      exact LinearMap.mem_ker.mpr (funext fun i => congrFun (LinearMap.mem_ker.mp hv) (rows i))
    · have hE := E.mulVecLin.finrank_range_add_finrank_ker
      have hB := B.mulVecLin.finrank_range_add_finrank_ker
      change E.rank + _ = _ at hE
      change B.rank + _ = _ at hB
      change E.rank = r at hrank
      omega
  let w : κ → ℚ := fun j => v j
  have hw : B.mulVecLin w = 0 := by
    funext i
    have hi := congrFun h i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply] at hi ⊢
    change (∑ j, (A (rows i) j : ℚ) * (v j : ℚ)) = 0
    exact_mod_cast hi
  have hwk : w ∈ LinearMap.ker B.mulVecLin := LinearMap.mem_ker.mpr hw
  rw [← hk] at hwk
  have he := LinearMap.mem_ker.mp hwk
  funext i
  have hi := congrFun he i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
  change (∑ j, (A i j : ℚ) * (v j : ℚ)) = 0 at hi
  exact_mod_cast hi

private theorem abs_mulVec_le {ρ κ : Type} [Fintype κ]
    (A : Matrix ρ κ ℤ) (v : κ → ℤ) (C D : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ C) (hv : ∀ j, (v j).natAbs ≤ D) (i : ρ) :
    ((A *ᵥ v) i).natAbs ≤ Fintype.card κ * (C * D) := by
  change (∑ j, A i j * v j).natAbs ≤ _
  calc
    _ ≤ ∑ j, (A i j * v j).natAbs :=
      natAbs_sum_le _
    _ ≤ ∑ _ : κ, C * D := Finset.sum_le_sum fun j _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hA _ _) (hv _)
    _ = _ := by simp

private theorem minor_bound {r n s t : ℕ} (hrs : r ≤ n) (hns : n ≤ s)
    (M : Matrix (Fin r) (Fin r) ℤ) (h : ∀ i j, (M i j).natAbs ≤ 2 ^ t) :
    M.det.natAbs ≤ 2 ^ ((s + t) * s) := by
  have hr := hrs.trans hns
  calc
    _ ≤ r.factorial * (2 ^ t) ^ r := det_bound M _ h
    _ ≤ (2 ^ s) ^ r * (2 ^ t) ^ r := by
      gcongr
      exact (Nat.factorial_le_pow _).trans
        (Nat.pow_le_pow_left (hr.trans Nat.lt_two_pow_self.le) _)
    _ = 2 ^ ((s + t) * r) := by rw [← mul_pow, ← pow_add, ← pow_mul]
    _ ≤ _ := by gcongr

private theorem lower_large_count {n : ℕ} {D : ℕ} {y v : Fin n → ℤ}
    (hy : ∀ j, 0 ≤ y j)
    (hv : ∀ j, (v j).natAbs ≤ D)
    (hsupp : ∀ j, y j < (D : ℤ) → v j = 0)
    {i : Fin n} (hi : 0 < v i) :
    ∃ t : ℕ, (∀ j, 0 ≤ y j - (t : ℤ) * v j) ∧
      (Finset.univ.filter (fun j => (D : ℤ) ≤ y j - (t : ℤ) * v j)).card <
        (Finset.univ.filter (fun j => (D : ℤ) ≤ y j)).card := by
  classical
  -- The first crossing is taken only over coordinates on which the direction is nonzero.
  have hex' : ∃ k : ℕ, ∃ j, v j ≠ 0 ∧ y j - ((k : ℤ) + 1) * v j < (D : ℤ) := by
    refine ⟨(y i).toNat, i, ne_of_gt hi, ?_⟩
    rw [Int.toNat_of_nonneg (hy i)]
    have hyi := hy i
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ v i by omega)
      (show 0 ≤ y i + 1 by omega)
    linarith [show (0 : ℤ) ≤ D by positivity]
  let k' := Nat.find hex'
  obtain ⟨j₀, hjne, hjlt⟩ := Nat.find_spec hex'
  have hprev (j : Fin n) (hj : v j ≠ 0) : (D : ℤ) ≤ y j - (k' : ℤ) * v j := by
    by_contra! hlt
    by_cases hk : k' = 0
    · exact hj (hsupp _ (by simpa [hk] using hlt))
    · have hlt' : k' - 1 < Nat.find hex' := by change k' - 1 < k'; omega
      apply Nat.find_min hex' hlt'
      refine ⟨j, hj, ?_⟩
      have he : ((k' - 1 : ℕ) : ℤ) + 1 = k' := by omega
      rwa [he]
  refine ⟨k' + 1, fun j => ?_, ?_⟩
  · by_cases hj : v j = 0
    · simpa [hj] using hy j
    · have hjb := hv j
      have hle : v j ≤ (D : ℤ) := by omega
      push_cast
      rw [add_mul, one_mul, ← sub_sub]
      exact sub_nonneg.mpr (hle.trans (hprev j hj))
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra! hlt
      exact (not_le.mpr hlt) (by simpa [hsupp j hlt] using hj)
    · intro he
      have hjlarge : (D : ℤ) ≤ y j₀ := le_of_not_gt fun h => hjne (hsupp _ h)
      have hjmem : j₀ ∈ Finset.univ.filter (fun j => (D : ℤ) ≤ y j) := by simp [hjlarge]
      rw [← he] at hjmem
      exact (not_le.mpr hjlt) (by simpa using hjmem)

set_option maxHeartbeats 800000 in
-- The proof constructs a maximal minor and applies Cramer's rule twice.
private theorem small_matrix_solution {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (hn : n ≤ s) (hs : 1 ≤ s)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ s) (hb : ∀ i, (b i).natAbs ≤ 2 ^ s)
    (hex : ∃ y : Fin n → ℤ, (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b) :
    ∃ y : Fin n → ℤ, (∀ j, 0 ≤ y j ∧ (y j).natAbs ≤ 2 ^ ((2 * s * s + 3 * s + 1) * s)) ∧
      A *ᵥ y = b := by
  classical
  let D : ℕ := 2 ^ (2 * s * s)
  let large (y : Fin n → ℤ) := Finset.univ.filter (fun j => (D : ℤ) ≤ y j)
  have hmin : ∃ k, ∃ y, (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧ (large y).card = k := by
    obtain ⟨y, hy, hey⟩ := hex
    exact ⟨_, y, hy, hey, rfl⟩
  obtain ⟨y, hy, hey, hcard⟩ := Nat.find_spec hmin
  let J := large y
  let A' := A.submatrix id (Subtype.val : J → Fin n)
  let E := A'.map (Int.castRingHom ℚ)
  let r := E.rank
  obtain ⟨rows, cols, hd⟩ := Matrix.exists_isUnit_det_submatrix_of_rank_eq E (rfl : E.rank = r)
  let M := A'.submatrix rows cols
  have hd' : M.det ≠ 0 := by
    have h := hd.ne_zero
    change (M.map (Int.castRingHom ℚ)).det ≠ 0 at h
    intro hzero
    apply h
    exact ((Int.castRingHom ℚ).map_det M).symm.trans (by simp [hzero])
  have hr : r ≤ n := by
    have hh := E.rank_le_card_width
    change r ≤ Fintype.card J at hh
    exact hh.trans (by simpa using Finset.card_le_univ J)
  have hM : ∀ i j, (M i j).natAbs ≤ 2 ^ s := fun i j => hA _ _
  have hdet : M.det.natAbs ≤ D := by
    convert minor_bound hr hn M hM using 2
    ring
  have hsurj : Function.Surjective cols := by
    intro i
    by_contra! hi
    let c : Fin r → ℤ := M.cramer (fun k => A' (rows k) i)
    let v : J → ℤ := fun j => (if i = j then M.det else 0) - extendVec cols c j
    have hvc (j : Fin r) : v (cols j) = -c j := by
      have hne : i ≠ cols j := fun h => hi j h.symm
      simp [v, hne, extendVec_at cols.injective]
    have hvo (j : J) (hj : j ∉ Set.range cols) :
        v j = if i = j then M.det else 0 := by
      simp [v, extendVec_off c hj]
    have hvi : v i = M.det := by
      simp only [hvo i (by simpa [Set.mem_range] using hi), ite_true]
    have hvb (j : J) : (v j).natAbs ≤ D := by
      by_cases hj : j ∈ Set.range cols
      · obtain ⟨k, rfl⟩ := hj
        rw [hvc, Int.natAbs_neg]
        change (M.updateCol k (fun l => A' (rows l) i)).det.natAbs ≤ D
        rw [show D = 2 ^ ((s + s) * s) by dsimp [D]; ring_nf]
        exact minor_bound hr hn _ fun l t => by
          by_cases he : t = k
          · subst t
            rw [Matrix.updateCol_self]
            exact hA (rows l) i.val
          · rw [Matrix.updateCol_ne he]
            exact hM l t
      · rw [hvo _ hj]
        split <;> simp [hdet]
    have hvk : A'.submatrix rows id *ᵥ v = 0 := by
      change A'.submatrix rows id *ᵥ ((fun j => if i = j then M.det else 0) -
        extendVec cols c) = 0
      rw [Matrix.mulVec_sub, mulVec_extend, sub_eq_zero]
      funext k
      have hk := congrFun (Matrix.mulVec_cramer M (fun l => A' (rows l) i)) k
      change _ = (M *ᵥ c) k
      rw [hk]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    have hker := kernel_of_selected_rows A' v rows cols hd' (rfl : E.rank = r) hvk
    let w := extendVec (Subtype.val : J → Fin n) v
    have hwker : A *ᵥ w = 0 := by
      rw [show w = extendVec (Subtype.val : J → Fin n) v from rfl, mulVec_extend]
      exact hker
    have hwi : w i.val = M.det := (extendVec_at Subtype.val_injective v i).trans hvi
    have hwb (j : Fin n) : (w j).natAbs ≤ D := by
      by_cases hj : j ∈ J
      · have he : w j = v ⟨j, hj⟩ := extendVec_at Subtype.val_injective v ⟨j, hj⟩
        rw [he]
        exact hvb ⟨j, hj⟩
      · have hz : w j = 0 := extendVec_off _ (by simpa using hj)
        simp [hz]
    have hwz (j : Fin n) (hj : y j < (D : ℤ)) : w j = 0 :=
      extendVec_off _ (by simpa [J, large] using not_le.mpr hj)
    have hstep : ∃ u : Fin n → ℤ, A *ᵥ u = 0 ∧ (∀ j, (u j).natAbs ≤ D) ∧
        (∀ j, y j < (D : ℤ) → u j = 0) ∧ 0 < u i.val := by
      by_cases hsign : 0 < w i.val
      · exact ⟨w, hwker, hwb, hwz, hsign⟩
      · refine ⟨-w, by rw [Matrix.mulVec_neg, hwker, neg_zero], fun j => by simpa using hwb j,
          fun j hj => by simp [hwz j hj], ?_⟩
        change 0 < -w i.val
        omega
    obtain ⟨u, huk, hub, huz, hui⟩ := hstep
    obtain ⟨t, hnonneg, hlt⟩ := lower_large_count hy hub huz hui
    let z : Fin n → ℤ := y - (t : ℤ) • u
    have hz : A *ᵥ z = b := by
      rw [show z = y - (t : ℤ) • u from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, huk,
        smul_zero, sub_zero, hey]
    exact Nat.find_min hmin (hlt.trans_eq hcard) ⟨z, hnonneg, hz, rfl⟩
  let small : Fin n → ℤ := fun j => if j ∈ J then 0 else y j
  let big : Fin r → ℤ := fun k => y (cols k).val
  have hsmall : ∀ j, (small j).natAbs ≤ D := by
    intro j
    by_cases hj : j ∈ J
    · simp [small, hj]
    · have hlt : y j < (D : ℤ) := by simpa [J, large] using hj
      have := hy j
      simp only [small, hj, ite_false]
      omega
  have hsplit : y = small + extendVec (Subtype.val ∘ cols) big := by
    funext j
    by_cases hj : j ∈ J
    · obtain ⟨k, hk⟩ := hsurj ⟨j, hj⟩
      have h₁ : (Subtype.val ∘ cols) k = j := congrArg Subtype.val hk
      have he := extendVec_at (Subtype.val_injective.comp cols.injective) big k
      rw [h₁] at he
      simp [small, hj, he, big, hk]
    · have he : j ∉ Set.range (Subtype.val ∘ cols) := by
        rintro ⟨k, rfl⟩
        exact hj (cols k).property
      simp [small, hj, extendVec_off _ he]
  let res : Fin r → ℤ := fun k => b (rows k) - (A *ᵥ small) (rows k)
  have hres : M *ᵥ big = res := by
    rw [hsplit, Matrix.mulVec_add, mulVec_extend] at hey
    funext k
    have h := congrFun hey (rows k)
    change (A *ᵥ small) (rows k) + (M *ᵥ big) k = b (rows k) at h
    dsimp [res]
    omega
  let T := 2 * s * s + 2 * s + 1
  have hTb : ∀ k, (res k).natAbs ≤ 2 ^ T := by
    intro k
    have hs2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    have H := (abs_mulVec_le A small (2 ^ s) D hA hsmall (rows k))
    rw [Fintype.card_fin] at H
    have h₁ : 2 ^ s ≤ 2 ^ (2 * s * s + 2 * s) := by gcongr; omega
    have h₂ : n * (2 ^ s * D) ≤ 2 ^ (2 * s * s + 2 * s) := by
      calc
        _ ≤ 2 ^ s * (2 ^ s * D) := Nat.mul_le_mul_right _ (hn.trans hs2)
        _ = _ := by dsimp [D]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hbrow := hb (rows k)
    have h₃ := Int.natAbs_sub_le (b (rows k)) ((A *ᵥ small) (rows k))
    dsimp [res, T]
    rw [pow_succ]
    omega
  have hT : s ≤ T := by dsimp [T]; omega
  have hbig (j : Fin r) : (big j).natAbs ≤ 2 ^ ((s + T) * s) := by
    have hcr : M.cramer res j = M.det * big j := by
      rw [← hres]
      simp only [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hh : (M.cramer res j).natAbs ≤ 2 ^ ((s + T) * s) := by
      rw [Matrix.cramer_apply]
      apply minor_bound hr hn
      intro k l
      by_cases hl : l = j
      · subst l
        rw [Matrix.updateCol_self]
        exact hTb k
      · rw [Matrix.updateCol_ne hl]
        exact (hM k l).trans (Nat.pow_le_pow_right (by decide) hT)
    rw [hcr, Int.natAbs_mul] at hh
    have hpos : 1 ≤ M.det.natAbs := Int.natAbs_pos.mpr hd'
    simpa using (Nat.mul_le_mul_right (big j).natAbs hpos).trans hh
  refine ⟨y, fun j => ⟨hy j, ?_⟩, hey⟩
  have hExp : s + T = 2 * s * s + 3 * s + 1 := by dsimp [T]; omega
  rw [← hExp]
  by_cases hj : j ∈ J
  · obtain ⟨k, hk⟩ := hsurj ⟨j, hj⟩
    simpa [big, hk] using hbig k
  · have hle := hsmall j
    rw [show small j = y j by simp [small, hj]] at hle
    exact hle.trans (Nat.pow_le_pow_right (by decide) (by
      dsimp [T]
      have h := Nat.mul_le_mul_right s (show 2 * s ≤ s + (2 * s * s + 2 * s + 1) by omega)
      simpa [D, Nat.mul_assoc] using h))


/-! ### From decoded systems to short certificates -/

private theorem int_of_pair_bound {p : ℕ × ℕ} {s : ℕ} (hp : (bitEncode p).length ≤ s) :
    (toInt p).natAbs ≤ 2 ^ s := by
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.length_bitEncode] at hp
  have h₁ := Nat.size_le.mp (show p.1.size ≤ s by omega)
  have h₂ := Nat.size_le.mp (show p.2.size ≤ s by omega)
  unfold toInt
  omega

private theorem dot_ofFn {n : ℕ} (a : Fin n → ℕ × ℕ) (y : Fin n → ℕ) :
    dot (List.ofFn a) ((List.ofFn y).map fun w : ℕ => (w : ℤ)) =
      ∑ j, toInt (a j) * (y j : ℤ) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    change _ + dot (List.ofFn (a ∘ Fin.succ))
      ((List.ofFn (y ∘ Fin.succ)).map fun w : ℕ => (w : ℤ)) = _
    rw [ih]
    rfl

private def certSize (s : ℕ) : ℕ := (2 * s * s + 3 * s + 1) * s + 1

private theorem bounded_certificate {i : NonnegativeIntegerSolutionLinearEquationsInstance}
    (hne : i.2 ≠ []) (hw : WellFormed i)
    (hf : NonnegativeIntegerSolutionLinearEquationsFeasible i) :
    ∃ y : List ℕ, y.length = i.1 ∧
      (∀ p ∈ i.2, dot p.1 (y.map fun n : ℕ => (n : ℤ)) = toInt p.2) ∧
      (bitEncode y).length ≤ (bitEncode i).length * (2 * certSize (bitEncode i).length + 1) := by
  obtain ⟨ys, hy, heq⟩ := hf
  let s := (bitEncode i).length
  let row (k : Fin i.2.length) := i.2.get k
  have hmem (k : Fin i.2.length) : row k ∈ i.2 := List.get_mem _ _
  have hrow (k : Fin i.2.length) : (row k).1.length = i.1 := hw _ (hmem k)
  let coeff (k : Fin i.2.length) (j : Fin i.1) : ℕ × ℕ :=
    (row k).1.get (Fin.cast (hrow k).symm j)
  have hcoeff (k : Fin i.2.length) : List.ofFn (coeff k) = (row k).1 := by
    apply List.ext_getElem
    · simpa using (hrow k).symm
    · intro j hj hj'
      simp [coeff]
  let A : Matrix (Fin i.2.length) (Fin i.1) ℤ := fun k j => toInt (coeff k j)
  let b : Fin i.2.length → ℤ := fun k => toInt (row k).2
  have hs : 1 ≤ s := by
    dsimp only [s]
    rw [PolyRaw.length_encode_prod]
    omega
  have hsize {p : List (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ i.2) : (bitEncode p).length ≤ s :=
    (PolyRaw.length_encode_mem_le hp).trans (PolyRaw.length_encode_snd_le i)
  have hn : i.1 ≤ s := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil i.2 hne
    rw [← hw p hp]
    exact (PolyRaw.length_le_encode_list p.1).trans
      ((PolyRaw.length_encode_fst_le p).trans (hsize hp))
  have hA : ∀ k j, (A k j).natAbs ≤ 2 ^ s := by
    intro k j
    have hm : coeff k j ∈ (row k).1 := List.get_mem _ _
    exact int_of_pair_bound ((PolyRaw.length_encode_mem_le hm).trans
      ((PolyRaw.length_encode_fst_le (row k)).trans (hsize (hmem k))))
  have hb : ∀ k, (b k).natAbs ≤ 2 ^ s := fun k =>
    int_of_pair_bound ((PolyRaw.length_encode_snd_le (row k)).trans (hsize (hmem k)))
  have hex : ∃ z : Fin i.1 → ℤ, (∀ j, 0 ≤ z j) ∧ A *ᵥ z = b := by
    let y (j : Fin i.1) : ℕ := ys.get (Fin.cast hy.symm j)
    have hy' : List.ofFn y = ys := by
      apply List.ext_getElem
      · simpa using hy.symm
      · intro j hj hj'
        simp [y]
    refine ⟨fun j => y j, fun j => by positivity, ?_⟩
    funext k
    change (∑ j, toInt (coeff k j) * (y j : ℤ)) = toInt (row k).2
    rw [← dot_ofFn, hcoeff, hy']
    exact heq _ (hmem k)
  obtain ⟨z, hz, hzb⟩ := small_matrix_solution A b hn hs hA hb hex
  let y := List.ofFn fun j => (z j).toNat
  have hylen : y.length = i.1 := by simp [y]
  refine ⟨y, hylen, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    let k : Fin i.2.length := ⟨j, hj⟩
    change dot (row k).1 (y.map fun n : ℕ => (n : ℤ)) = toInt (row k).2
    change dot (row k).1 ((List.ofFn fun j => (z j).toNat).map fun n : ℕ => (n : ℤ)) = _
    rw [← hcoeff k, dot_ofFn]
    have he (j : Fin i.1) : ((z j).toNat : ℤ) = z j := Int.toNat_of_nonneg (hz j).1
    simp only [he]
    exact congrFun hzb k
  · apply (PolyRaw.length_encode_list_le y (certSize s) ?_).trans
      (Nat.mul_le_mul_right _ (hylen.le.trans hn))
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le, certSize, pow_succ]
    have h := (hz j).2
    have hp : 0 < 2 ^ ((2 * s * s + 3 * s + 1) * s) := by positivity
    omega

/-- **NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem nonnegativeIntegerSolutionLinearEquations_mem_NP :
    nonnegativeIntegerSolutionLinearEquationsDec ∈ Cslib.Complexity.NP := by
  classical
  let S : Polynomial ℕ := Polynomial.X
  let q := S * (2 * ((2 * S * S + 3 * S + 1) * S + 1) + 1)
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ NonnegativeIntegerSolutionLinearEquationsFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod (polyCanonical_list hc) hc)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list hd) hd)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck ?_ q ?_
  · intro x
    unfold nonnegativeIntegerSolutionLinearEquationsDec
    cases bitDecode (α := NonnegativeIntegerSolutionLinearEquationsInstance) x <;> simp
  · intro i y h
    rcases (check_iff i y).mp h with he | ⟨hlen, hw, hdot⟩
    · exact ⟨by simp [WellFormed, he], List.replicate i.1 0, by simp, by simp [he]⟩
    · exact ⟨hw, y, hlen, hdot⟩
  · rintro i ⟨hw, hf⟩
    by_cases he : i.2 = []
    · exact ⟨[], (check_iff i []).mpr (Or.inl he), Nat.zero_le _⟩
    obtain ⟨y, hy, hdot, hsize⟩ := bounded_certificate he hw hf
    exact ⟨y, (check_iff i y).mpr (Or.inr ⟨hy, hw, hdot⟩), by simpa [q, S, certSize] using hsize⟩

end MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations
