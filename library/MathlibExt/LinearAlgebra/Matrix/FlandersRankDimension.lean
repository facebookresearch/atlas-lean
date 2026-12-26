/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dimension of a subspace of matrices of bounded rank

Record the positions that can be the first nonzero entry of an element of the subspace.
A matching of these positions selects a minor whose determinant, as a polynomial in the
coefficients of the chosen matrices, has a nonzero squarefree coefficient of top degree.
The combinatorial Nullstellensatz gives a nonzero evaluation on the zero-one grid, even over
the field of two elements. Coloring the rectangle by cyclic diagonals now bounds the number
of pivot positions, and hence the dimension.
-/

open Matrix Finset Function

namespace RankSpace

private abbrev Rect (K : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) K

private def weight {m n : ℕ} (i : Fin m) (j : Fin n) : ℕ := (i : ℕ) * n + (j : ℕ)

private def Leads {K : Type*} [Field K] {m n : ℕ} (A : Rect K m n) (i : Fin m) (j : Fin n) : Prop :=
  A i j ≠ 0 ∧ ∀ (a : Fin m) (b : Fin n), weight a b < weight i j → A a b = 0

private noncomputable def pivotSet {K : Type*} [Field K] {m n : ℕ} (V : Submodule K (Rect K m n)) :
    Finset (Fin m × Fin n) := by
  classical
  exact univ.filter fun u ↦ ∃ A ∈ V, Leads A u.1 u.2

private noncomputable def pencil {K : Type*} [Field K] {k : ℕ} (T : Fin k → Rect K k k) :
    Rect (MvPolynomial (Fin k) K) k k :=
  Matrix.of fun i j ↦ ∑ a, MvPolynomial.C (T a i j) * MvPolynomial.X a

private noncomputable def squareExp (k : ℕ) : Fin k →₀ ℕ := ∑ i, Finsupp.single i 1

private lemma exists_lead {K : Type*} [Field K] {m n : ℕ} {A : Rect K m n} (hA : A ≠ 0) :
    ∃ i j, Leads A i j := by
  classical
  let P (t : ℕ) := ∃ i j, weight i j = t ∧ A i j ≠ 0
  have ex : ∃ t, P t := by
    by_contra! h
    apply hA
    ext i j
    by_contra hn
    exact h (weight i j) ⟨i, j, rfl, hn⟩
  obtain ⟨i, j, hw, hne⟩ := Nat.find_spec ex
  refine ⟨i, j, hne, fun a b hab ↦ ?_⟩
  by_contra ho
  have hm := Nat.find_min' ex (show P (weight a b) from ⟨a, b, rfl, ho⟩)
  omega

private lemma finrank_le_pivots {K : Type*} [Field K] {m n : ℕ} (V : Submodule K (Rect K m n)) :
    Module.finrank K V ≤ (pivotSet V).card := by
  classical
  let f : V →ₗ[K] (pivotSet V → K) :=
    { toFun := fun A p ↦ A.val p.val.1 p.val.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro A hA
    by_contra h
    have hv : A.val ≠ 0 := fun hz ↦ h (Subtype.ext hz)
    obtain ⟨i, j, hp⟩ := exists_lead hv
    have hi : (i, j) ∈ pivotSet V := by
      simp only [pivotSet, mem_filter, mem_univ, true_and]
      exact ⟨A.val, A.property, hp⟩
    exact hp.1 (congrFun hA ⟨(i, j), hi⟩)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hf

private lemma size_le_of_minor {K : Type*} [Field K] {m n k : ℕ} (A : Rect K m n)
    (I : Fin k → Fin m) (J : Fin k → Fin n) (h : (A.submatrix I J).det ≠ 0) : k ≤ A.rank := by
  simpa only [Fintype.card_fin] using
    (Matrix.rank_of_det_ne_zero h).ge.trans (A.rank_submatrix_le I J)

/- If each matching in a rectangle has at most `r` cells of `S`, then `S` has at most
`r * max m n` cells. -/
private theorem card_le_of_matchings {m n r : ℕ} (S : Finset (Fin m × Fin n))
    (h : ∀ {k : ℕ} (I : Fin k → Fin m) (J : Fin k → Fin n), Function.Injective I →
      Function.Injective J → (∀ i, (I i, J i) ∈ S) → k ≤ r) : S.card ≤ r * max m n := by
  classical
  let color (p : Fin m × Fin n) := (p.1.val + p.2.val) % max m n
  have row_lt (a : Fin m) := a.isLt.trans_le (le_max_left m n)
  have col_lt (b : Fin n) := b.isLt.trans_le (le_max_right m n)
  suffices S.card ≤ r * (range (max m n)).card by simpa only [card_range] using this
  refine card_le_mul_card_image_of_maps_to (f := color) ?_ r ?_
  · intro p _
    exact mem_range.mpr (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) (row_lt p.1)))
  · intro c _
    let T := S.filter fun p ↦ color p = c
    let e := T.equivFin.symm
    let I (i : Fin T.card) := (e i).val.1
    let J (i : Fin T.card) := (e i).val.2
    have he (i : Fin T.card) : (e i).val ∈ S ∧ color (e i).val = c :=
      mem_filter.mp (e i).property
    have hsum (i j : Fin T.card) : Nat.ModEq (max m n)
        ((I i).val + (J i).val) ((I j).val + (J j).val) := (he i).2.trans (he j).2.symm
    refine h I J ?_ ?_ (fun i ↦ (he i).1)
    · intro i j hij
      apply e.injective
      apply Subtype.ext
      refine Prod.ext hij (Fin.ext ?_)
      have hij' := hsum i j
      rw [hij] at hij'
      exact (Nat.ModEq.add_left_cancel' _ hij').eq_of_lt_of_lt (col_lt _) (col_lt _)
    · intro i j hij
      apply e.injective
      apply Subtype.ext
      refine Prod.ext (Fin.ext ?_) hij
      have hij' := hsum i j
      rw [hij] at hij'
      exact (Nat.ModEq.add_right_cancel' _ hij').eq_of_lt_of_lt (row_lt _) (row_lt _)

/- A nonzero product of entries from distinct leading rows and columns must use each
matrix at its own leading entry. -/
private theorem off_match {K : Type*} [Field K] {m n k : ℕ} (I : Fin k → Fin m) (J : Fin k → Fin n)
    (hI : Injective I) (hJ : Injective J) (A : Fin k → Rect K m n)
    (hp : ∀ i, Leads (A i) (I i) (J i)) (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin k)
    (hf : Bijective f) (hne : σ ≠ 1 ∨ f ≠ id) : (∏ j, A (f j) (I (σ j)) (J j)) = 0 := by
  classical
  by_contra hn
  have hle (j : Fin k) : weight (I (f j)) (J (f j)) ≤ weight (I (σ j)) (J j) := by
    apply le_of_not_gt
    intro hlt
    exact hn (Finset.prod_eq_zero (mem_univ j) ((hp (f j)).2 _ _ hlt))
  have hsum : (∑ j, weight (I (f j)) (J (f j))) = ∑ j, weight (I (σ j)) (J j) := by
    calc
      _ = ∑ j, weight (I j) (J j) :=
        (Equiv.ofBijective f hf).sum_comp (fun j ↦ weight (I j) (J j))
      _ = _ := by
        simp only [weight, sum_add_distrib]
        rw [Equiv.sum_comp σ (fun j ↦ (I j : ℕ) * n)]
  have hpairs (j : Fin k) : (I (f j), J (f j)) = (I (σ j), J j) := by
    have hw := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum j (mem_univ j)
    apply finProdFinEquiv.injective
    apply Fin.ext
    change (J (f j) : ℕ) + n * (I (f j) : ℕ) = (J j : ℕ) + n * (I (σ j) : ℕ)
    simpa only [weight, Nat.add_comm, Nat.mul_comm] using hw
  have hfid (j : Fin k) : f j = j := hJ (congrArg Prod.snd (hpairs j))
  have hσ : σ = 1 := Equiv.ext fun j ↦ (hI (congrArg Prod.fst (hpairs j))).symm.trans (hfid j)
  exact hne.elim (· hσ) (· (funext hfid))

open MvPolynomial

private theorem bijective_of_squareExp {k : ℕ} (f : Fin k → Fin k)
    (h : (∑ j, Finsupp.single (f j) 1) = squareExp k) : Function.Bijective f := by
  apply Function.Surjective.bijective_of_finite
  intro i
  by_contra! hmiss
  have hi := DFunLike.congr_fun h i
  simp [squareExp, Finsupp.finsetSum_apply, Finsupp.single_apply, hmiss] at hi

private theorem assignment_monomial {K : Type*} [Field K] {k : ℕ}
    (f : Fin k → Fin k) (c : Fin k → K) (s : Finset (Fin k)) :
    (∏ j ∈ s, C (c j) * X (f j)) =
      monomial (∑ j ∈ s, Finsupp.single (f j) 1) (∏ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, prod_insert hj, ih, C_mul_X_eq_monomial,
      monomial_mul_monomial]

/- The squarefree coefficient of the determinant of a pencil when every matching other
than the identity contributes zero. -/
private theorem coeff_pencil {K : Type*} [Field K] {k : ℕ} (T : Fin k → Rect K k k)
    (hkill : ∀ (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin k), Function.Bijective f →
      (σ ≠ 1 ∨ f ≠ id) → (∏ j, T (f j) (σ j) j) = 0) :
    (pencil T).det.coeff (squareExp k) = ∏ i, T i i i := by
  classical
  have hsigned (z : ℤ) (p : MvPolynomial (Fin k) K) :
      ((z : MvPolynomial (Fin k) K) * p).coeff (squareExp k) = z * p.coeff (squareExp k) := by
    simpa only [map_intCast] using coeff_C_mul (squareExp k) (z : K) p
  have hzero (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin k) (h : σ ≠ 1 ∨ f ≠ id) :
      (if squareExp k = (∑ j, Finsupp.single (f j) 1) then ∏ j, T (f j) (σ j) j else 0) = 0 := by
    split_ifs with he
    · exact hkill σ f (bijective_of_squareExp f he.symm) h
    · rfl
  simp only [Matrix.det_apply', coeff_sum, hsigned, pencil, Matrix.of_apply,
    Fintype.prod_sum, assignment_monomial, coeff_monomial]
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin k)) (mem_univ _) ?_]
  · rw [Finset.sum_eq_single_of_mem (id : Fin k → Fin k) (mem_univ _) ?_]
    · simp [squareExp]
    · exact fun f _ hf ↦ hzero 1 f (Or.inr hf)
  · intro σ _ hσ
    rw [Finset.sum_eq_zero (fun f _ ↦ hzero σ f (Or.inl hσ)), mul_zero]

/- A nonzero coefficient of the product of all variables in the pencil determinant
ensures that some sum of a subset of the matrices has nonzero determinant. -/
private theorem exists_eval_minor {K : Type*} [Field K] {k : ℕ} (T : Fin k → Rect K k k)
    (hc : (pencil T).det.coeff (squareExp k) ≠ 0) :
    ∃ w : Fin k → K, (∀ i, w i = 0 ∨ w i = 1) ∧ (∑ i, w i • T i).det ≠ 0 := by
  classical
  have hentry (i j : Fin k) : ((pencil T) i j).totalDegree ≤ 1 := by
    simp only [pencil, Matrix.of_apply]
    apply totalDegree_finsetSum_le
    intro a _
    simpa using totalDegree_mul (C (T a i j)) (X a : MvPolynomial (Fin k) K)
  have hupper : (pencil T).det.totalDegree ≤ k := by
    rw [Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro σ _
    rw [Units.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    simpa using Finset.sum_le_sum (s := univ) (fun i _ ↦ hentry (σ i) i)
  have hdeg : (pencil T).det.totalDegree = (squareExp k).degree := by
    apply le_antisymm
    · simpa [squareExp, Finsupp.degree_single] using hupper
    · exact le_of_not_gt fun h ↦ hc (coeff_eq_zero_of_totalDegree_lt h)
  obtain ⟨w, hw, hdet⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero
    _ (squareExp k) hc hdeg (fun _ ↦ ({0, 1} : Finset K)) (by
      intro i
      simp [squareExp, Finsupp.finsetSum_apply, Finsupp.single_apply])
  refine ⟨w, fun i ↦ by simpa using hw i, ?_⟩
  have hmap : (MvPolynomial.eval w).mapMatrix (pencil T) = ∑ i, w i • T i := by
    ext i j
    change MvPolynomial.eval w (pencil T i j) = _
    simp [pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rwa [RingHom.map_det, hmap] at hdet

private lemma matching_rank {K : Type*} [Field K] {m n k r : ℕ}
    (V : Submodule K (Rect K m n)) (hV : ∀ A ∈ V, A.rank ≤ r)
    (I : Fin k → Fin m) (J : Fin k → Fin n) (hI : Injective I) (hJ : Injective J)
    (hp : ∀ i, (I i, J i) ∈ pivotSet V) : k ≤ r := by
  classical
  have witnesses (i : Fin k) : ∃ A ∈ V, Leads A (I i) (J i) := by
    simpa only [pivotSet, mem_filter, mem_univ, true_and] using hp i
  choose A hAV hA using witnesses
  let T (i : Fin k) := (A i).submatrix I J
  have hc := coeff_pencil T (off_match I J hI hJ A hA)
  have hn : (pencil T).det.coeff (squareExp k) ≠ 0 := by
    rw [hc]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hA i).1
  obtain ⟨w, _, hw⟩ := exists_eval_minor T hn
  let M := ∑ i, w i • A i
  have hM : M ∈ V := V.sum_mem fun i _ ↦ V.smul_mem _ (hAV i)
  have he : M.submatrix I J = ∑ i, w i • T i := by
    ext i j
    simp only [M, T, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  exact (size_le_of_minor M I J (he ▸ hw)).trans (hV M hM)

end RankSpace

open RankSpace in
/-- **Flanders's dimension bound for matrix spaces.** Let $V$ be a linear subspace of
$m$-by-$n$ matrices over a field $K$. If every matrix in $V$ has rank at most $r$, then
$\dim_K V\le r\max(m,n)$. There is no restriction on the size or characteristic of the field.

Source: C. de Seguins Pazzis, *The Flanders theorem over division rings*, Linear Algebra Appl.
493 (2016), 313–322 ([DOI](https://doi.org/10.1016/j.laa.2015.11.022)), read in
[arXiv:1504.01986v1](https://arxiv.org/pdf/1504.01986v1#page=3): Theorem 2, p. 3, for the
dimension bound, specialised to linear subspaces over the field $K$ itself (division ring
$K$, $d=1$) (not read; unverified); Theorem 1, p. 2, and its remark on transposition, for the
case $m<n$. The discussion on pp. 2–3 credits Flanders for the classical theorem and Meshulam
for its extension to all fields. The source's theorems assume $r\le\min(m,n)$; this statement
has no such restriction.
-/
public theorem Matrix.finrank_le_of_forall_rank_le {K : Type*} [Field K] {m n r : ℕ}
    (V : Submodule K (Matrix (Fin m) (Fin n) K)) (hV : ∀ A ∈ V, A.rank ≤ r) :
    Module.finrank K V ≤ r * max m n :=
  (finrank_le_pivots V).trans (card_le_of_matchings _ (matching_rank V hV))
