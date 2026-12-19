/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Triangularization
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn

/-!
# Characteristic polynomial of a compound matrix

For an upper triangular matrix, every nonzero off-diagonal minor strictly increases the sum of
the selected indices. A permutation cannot increase this weight around a cycle, so the
characteristic polynomial of the compound is the product of the factors from its principal minors.
Triangularization and Cauchy–Binet carry the result to arbitrary complex matrices.
-/

open Matrix Polynomial Finset

namespace CompoundSpectrum

private abbrev Subsets (n k : ℕ) := Set.powersetCard (Fin n) k

private def weight {n k : ℕ} (s : Subsets n k) : ℕ := ∑ i ∈ s.val, i.val

private noncomputable def products {n : ℕ} (μ : Fin n → ℂ) (k : ℕ) : ℂ[X] :=
  ∏ s : Subsets n k, (X - C (∏ i ∈ s.val, μ i))

private lemma triangular_model {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, T.IsUpperTriangular ∧ A.charpoly = T.charpoly ∧
      (Matrix.compound k A).charpoly = (Matrix.compound k T).charpoly := by
  classical
  obtain ⟨P, T, hP, hT, hA⟩ :=
    MathlibExt.LinearAlgebra.TriangularizationWanted.exists_upperTriangular_similar_of_splits
      A (IsAlgClosed.splits _)
  have hinv : P⁻¹ * P = 1 := P.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  refine ⟨T, hT, ?_, ?_⟩
  · rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  · rw [hA, Matrix.compound_mul, Matrix.compound_mul, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.compound_mul, hinv, Matrix.compound_one, Matrix.one_mul]

/- If each nonzero off-diagonal entry strictly increases the weight from row to column,
then the characteristic polynomial is the product of the diagonal factors. -/
private theorem weight_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (w : ι → ℕ)
    (h : ∀ i j, i ≠ j → M i j ≠ 0 → w i < w j) :
    M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (M i i)) := by
  let e := Fintype.equivFin ι
  let key (i : ι) : ℕ ×ₗ Fin (Fintype.card ι) := toLex (w i, e i)
  let _ := LinearOrder.lift' key fun _ _ heq ↦
    e.injective (congrArg (fun p ↦ (ofLex p).2) heq)
  apply Matrix.charpoly_of_isUpperTriangular
  intro i j hji
  by_contra hij
  have hw := h i j (ne_of_gt hji) hij
  exact (not_lt_of_gt hji) (Prod.Lex.left _ _ hw)

open Set.powersetCard

/- A nonzero off-diagonal minor of an upper triangular matrix strictly increases weight. -/
private theorem minor_weight {n k : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (s t : Subsets n k) (h : s ≠ t) (hne : Matrix.compound k T s t ≠ 0) :
    weight s < weight t := by
  classical
  let r := ofFinEmbEquiv.symm s
  let c := ofFinEmbEquiv.symm t
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k), ∀ i, T (r (σ i)) (c i) ≠ 0 := by
    by_contra! hall
    apply hne
    rw [Matrix.compound_apply, Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i, hi⟩ := hall σ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, smul_zero]
  have hle (i : Fin k) : r (σ i) ≤ c i := le_of_not_gt fun hi ↦ hσ i (hT hi)
  have hlt : ∃ i, r (σ i) < c i := by
    by_contra! hall
    apply h
    symm
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [s.prop, t.prop])
    intro x hx
    obtain ⟨i, hi⟩ := (orderIsoOfFin t).surjective ⟨x, hx⟩
    have hc : c i = x := congrArg Subtype.val hi
    rw [← hc, ← le_antisymm (hle i) (hall i)]
    exact (orderIsoOfFin s (σ i)).property
  have hw (u : Subsets n k) : weight u = ∑ i, (ofFinEmbEquiv.symm u i).val := by
    rw [weight, ← Finset.sum_coe_sort]
    exact ((orderIsoOfFin u).toEquiv.sum_comp (fun x : u.val ↦ x.val.val)).symm
  obtain ⟨i, hi⟩ := hlt
  calc
    weight s = ∑ j, (r (σ j)).val := (hw s).trans (Equiv.sum_comp σ fun j ↦ (r j).val).symm
    _ < ∑ j, (c j).val := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, mem_univ _, hi⟩
    _ = weight t := (hw t).symm

/- A principal minor of an upper triangular matrix is the product of its selected diagonal. -/
private theorem minor_diag {n k : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (s : Subsets n k) : Matrix.compound k T s s = ∏ i ∈ s.val, T i i := by
  let r := ofFinEmbEquiv.symm s
  have hsub : (T.submatrix r r).IsUpperTriangular := fun _ _ hij ↦ hT (r.strictMono hij)
  rw [Matrix.compound_apply, Matrix.det_of_isUpperTriangular hsub,
    ← Finset.prod_coe_sort s.val (fun i ↦ T i i)]
  exact (orderIsoOfFin s).toEquiv.prod_comp (fun x : s.val ↦ T x.val x.val)

/- Relabelling the roots preserves the polynomial of `k`-fold products, with multiplicity. -/
private theorem products_congr {n : ℕ} (a b : Fin n → ℂ) (k : ℕ)
    (h : (∏ i, (X - C (a i))) = ∏ i, (X - C (b i))) : products a k = products b k := by
  classical
  have roots_eq (f : Fin n → ℂ) :
      (∏ i, (X - C (f i))).roots = univ.val.map f := by
    rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (f i))]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
  have labels := congrArg Polynomial.roots h
  rw [roots_eq, roots_eq] at labels
  -- Match indices within each fiber, so repeated roots are not identified.
  let fiber (z : ℂ) : {i // a i = z} ≃ {i // b i = z} := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_subtype, Fin.univ_val_map, Multiset.coe_count, List.count_ofFn] using
      congrArg (Multiset.count z) labels)
  let e := Equiv.ofFiberEquiv fiber
  have he (i : Fin n) : b (e i) = a i := Equiv.ofFiberEquiv_map fiber i
  have inj : Function.Injective (Set.powersetCard.map k e.toEmbedding) := by
    intro s t hst
    exact Subtype.ext (Finset.map_injective e.toEmbedding (congrArg Subtype.val hst))
  unfold products
  refine Fintype.prod_bijective _ inj.bijective_of_finite _ _ fun s ↦ ?_
  simp only [Set.powersetCard.val_map, Finset.prod_map, Equiv.coe_toEmbedding, he]

end CompoundSpectrum

open CompoundSpectrum in
/-- **Eigenvalue products of a compound matrix, with multiplicity.**
Suppose a complex square matrix $A$ has eigenvalues $\lambda_1,\ldots,\lambda_n$ listed with
algebraic multiplicity. Its degree-$k$ compound has characteristic polynomial equal to the
product of $X-\prod_{i\in S}\lambda_i$ over all $k$-element index sets $S$. Distinct subsets
contribute separate factors even when their products coincide. The matrix need not be
diagonalizable.

Source: E. Bar-Shalom, O. Dalin and M. Margaliot, *Compound matrices in systems and control
theory: a tutorial*, Math. Control Signals Systems 35 (2023), no. 3, 467–521
(https://doi.org/10.1007/s00498-023-00351-8), read in
[arXiv:2204.00676v1, Prop. 1, Eq. (7), p. 6](https://arxiv.org/pdf/2204.00676v1#page=6), states
the eigenvalue products for $1\le k\le n$. The polynomial formulation and the boundary cases
$k=0$ and $k>n$ are derived here. -/
public theorem Matrix.charpoly_compound_of_charpoly_eq_prod {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ) (k : ℕ)
    (hμ : A.charpoly = ∏ i, (X - C (μ i))) :
    (Matrix.compound k A).charpoly =
      ∏ s : Set.powersetCard (Fin n) k, (X - C (∏ i ∈ s.val, μ i)) := by
  obtain ⟨T, hT, hAT, hAk⟩ := triangular_model A k
  have hchar := Matrix.charpoly_of_isUpperTriangular T hT
  have hlabels : (∏ i, (X - C (T i i))) = ∏ i, (X - C (μ i)) :=
    hchar.symm.trans (hAT.symm.trans hμ)
  calc
    _ = (Matrix.compound k T).charpoly := hAk
    _ = ∏ s, (X - C (Matrix.compound k T s s)) :=
      weight_charpoly _ weight fun s t hst hne ↦ minor_weight T hT s t hst hne
    _ = products (fun i ↦ T i i) k := by simp only [products, minor_diag T hT]
    _ = _ := products_congr (fun i ↦ T i i) μ k hlabels
