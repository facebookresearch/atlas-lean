/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Pairwise
import MathlibExt.LinearAlgebra.Eigenspace.DistinctEigenbasis

/-!
# Separating compound eigenvalues by a bounded integer shift

For pairwise distinct eigenvalues, two distinct $k$-element index subsets give distinct monic
degree-$k$ polynomials in the shift. Their leading terms cancel. Counting their possible
collisions over unordered
pairs leaves an integer shift where all shifted subset products differ. In the stated range
of compound degrees this same condition forces the shifted matrix to be invertible.
-/

namespace CompoundShift

open Polynomial

variable {n k : ℕ}

/- The product of the linear factors `X - C (v i)` indexed by the `k`-element subset `s`. -/
private noncomputable def shiftPoly (v : Fin n → ℂ) (s : Set.powersetCard (Fin n) k) : ℂ[X] :=
  ∏ i ∈ s.val, (X - C (v i))

variable {v : Fin n → ℂ} {s t : Set.powersetCard (Fin n) k}

/- Injective labels give distinct shift polynomials for distinct `k`-element subsets. -/
private theorem shiftPoly_ne (hv : Function.Injective v) (hst : s ≠ t) :
    shiftPoly v s ≠ shiftPoly v t := by
  obtain ⟨i, his, hit⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp hst
  have heval (u : Set.powersetCard (Fin n) k) : (shiftPoly v u).eval (v i) = 0 ↔ i ∈ u.val := by
    simp only [shiftPoly, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨j, hj, hij⟩
      exact (hv hij).symm ▸ hj
    · exact fun hi ↦ ⟨i, hi, rfl⟩
  intro h
  have hz := (heval s).mpr his
  rw [h] at hz
  exact hit ((heval t).mp hz)

/- For injective labels and distinct subsets the difference is a nonzero polynomial. -/
private theorem shiftPoly_sub_ne_zero (hv : Function.Injective v) (hst : s ≠ t) :
    shiftPoly v s - shiftPoly v t ≠ 0 :=
  sub_ne_zero.mpr (shiftPoly_ne hv hst)

/- For `2 ≤ k`, cancellation of the leading terms bounds the degree of the difference;
this does not require injective labels or distinct subsets. -/
private theorem natDegree_shiftPoly_sub_le (v : Fin n → ℂ) (s t : Set.powersetCard (Fin n) k)
    (hk : 2 ≤ k) : (shiftPoly v s - shiftPoly v t).natDegree ≤ k - 1 := by
  have hm (u : Set.powersetCard (Fin n) k) : (shiftPoly v u).IsMonicOfDegree k :=
    ⟨(natDegree_finsetProd_X_sub_C_eq_card u.val v).trans u.prop, monic_prod_X_sub_C v u.val⟩
  have hk' : 0 < k := lt_of_lt_of_le (Nat.zero_lt_succ 1) hk
  exact (Nat.le_sub_one_iff_lt hk').mpr (IsMonicOfDegree.natDegree_sub_lt hk'.ne' (hm s) (hm t))

/- For `2 ≤ k`, the difference has at most `k - 1` distinct complex roots in Mathlib's
`roots` multiset (which is empty for the zero polynomial). -/
private theorem card_roots_shiftPoly_sub_le (v : Fin n → ℂ) (s t : Set.powersetCard (Fin n) k)
    (hk : 2 ≤ k) : (shiftPoly v s - shiftPoly v t).roots.toFinset.card ≤ k - 1 :=
  (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_shiftPoly_sub_le v s t hk))

/- For injective labels, two distinct `k`-element subsets with `2 ≤ k` give equal evaluations
at at most `k - 1` natural shifts in the inclusive interval from `0` to `B`. -/
private theorem card_bad_pair_le (hv : Function.Injective v) (hst : s ≠ t) (hk : 2 ≤ k) (B : ℕ) :
    ((Finset.range (B + 1)).filter fun m : ℕ ↦
      (shiftPoly v s).eval (m : ℂ) = (shiftPoly v t).eval (m : ℂ)).card ≤ k - 1 := by
  refine le_trans ?_ (card_roots_shiftPoly_sub_le v s t hk)
  apply Finset.card_le_card_of_injOn (fun m : ℕ ↦ (m : ℂ))
  · intro m hm
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (shiftPoly_sub_ne_zero hv hst)).mpr
    rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hm).2
  · exact Nat.cast_injective.injOn

end CompoundShift

namespace CompoundShift

/- If each pair of distinct inputs collides at most `d` times among the candidate shifts,
then one of those shifts separates all inputs simultaneously. -/
private theorem exists_avoiding {α : Type*} [Fintype α] (f : ℕ → α → ℂ) (d : ℕ)
    (hcoll : ∀ a b : α, a ≠ b →
      ((Finset.range (d * (Fintype.card α).choose 2 + 1)).filter fun j ↦ f j a = f j b).card ≤ d) :
    ∃ t ≤ d * (Fintype.card α).choose 2, Function.Injective (f t) := by
  classical
  let B := d * (Fintype.card α).choose 2
  let times := Finset.range (B + 1)
  let pairs := (Finset.univ : Finset α).powersetCard 2
  let bad (p : Finset α) := times.filter fun j ↦ ¬ Set.InjOn (f j) (p : Set α)
  have bad_pair (a b : α) (hab : a ≠ b) :
      bad {a, b} = times.filter (fun j ↦ f j a = f j b) := by
    ext j
    simp [bad, hab]
  have hbudget : (pairs.biUnion bad).card ≤ B := by
    calc
      _ ≤ pairs.card * d := by
        apply Finset.card_biUnion_le_card_mul
        intro p hp
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
        rw [bad_pair a b hab]
        exact hcoll a b hab
      _ = B := by simp [pairs, B, Nat.mul_comm]
  have hlt : (pairs.biUnion bad).card < times.card := by
    simpa only [times, Finset.card_range] using Nat.lt_succ_of_le hbudget
  obtain ⟨t, ht, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, Nat.le_of_lt_succ (Finset.mem_range.mp ht), ?_⟩
  intro a b heq
  by_contra hab
  apply hgood
  refine Finset.mem_biUnion.mpr ⟨{a, b}, ?_, ?_⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
  · rw [bad_pair a b hab]
    exact Finset.mem_filter.mpr ⟨ht, heq⟩

end CompoundShift

namespace CompoundShift

/- If the products on distinct `k`-element subsets are distinct, and `2 ≤ k < n`,
then every coordinate is nonzero. -/
private theorem ne_zero_of_pairwise_subset_prod_ne {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (v : Fin n → ℂ)
    (hprod : Pairwise fun s t : Set.powersetCard (Fin n) k ↦ s.val.prod v ≠ t.val.prod v)
    (i : Fin n) : v i ≠ 0 := by
  classical
  intro hzero
  obtain ⟨s, his, hs⟩ := Finset.exists_superset_card_eq (s := {i}) (n := k)
    (by rw [Finset.card_singleton]; omega) (by simpa only [Fintype.card_fin] using hkn.le)
  have hi : i ∈ s := Finset.singleton_subset_iff.mp his
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i}) (t := s)
    (by rw [Finset.card_singleton, hs]; omega)
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := s) (t := Finset.univ)
    (by simpa only [hs, Finset.card_univ, Fintype.card_fin] using hkn)
  -- Swap out `j`, not `i`, so both products still contain the same zero factor.
  let t := insert l (s.erase j)
  have ht : t.card = k := by
    change (insert l (s.erase j)).card = k
    rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.erase_subset j s) hl),
      Finset.card_erase_add_one hj, hs]
  have hji' : j ≠ i := fun h ↦ hji (Finset.mem_singleton.mpr h)
  have hit : i ∈ t := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hji'.symm, hi⟩)
  have hst : Set.powersetCard.ofCard hs ≠ Set.powersetCard.ofCard ht := by
    intro h
    have heq : s = t := congrArg Subtype.val h
    have hlt : l ∈ t := Finset.mem_insert_self _ _
    exact hl (heq.symm ▸ hlt)
  exact hprod hst ((Finset.prod_eq_zero (f := v) hi hzero).trans
    (Finset.prod_eq_zero (f := v) hit hzero).symm)

end CompoundShift

namespace CompoundShift

open Set.powersetCard
open scoped BigOperators

/- The degree-`k` compound of a diagonal matrix is diagonal, with each diagonal entry
  the product of the original entries on the corresponding `k`-element subset. -/
private theorem compound_diagonal {R : Type*} [CommRing R] {n k : ℕ} (v : Fin n → R) :
    Matrix.compound k (Matrix.diagonal v) =
      Matrix.diagonal (fun S : Set.powersetCard (Fin n) k ↦ ∏ i ∈ S.val, v i) := by
  ext s t
  rw [Matrix.compound_apply]
  by_cases h : s = t
  · subst t
    rw [Matrix.diagonal_apply_eq, Matrix.submatrix_diagonal v _ (ofFinEmbEquiv.symm s).injective,
      Matrix.det_diagonal]
    let e := (s.val.orderEmbOfFin s.prop).toEmbedding
    calc
      _ = ∏ i ∈ Finset.univ.map e, v i := (Finset.prod_map Finset.univ e v).symm
      _ = _ := congrArg (fun u : Finset (Fin n) ↦ ∏ i ∈ u, v i)
        (Finset.map_orderEmbOfFin_univ s.val s.prop)
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i, his, hit⟩ := (exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨r, hr⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr his
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro c
    rw [Matrix.submatrix_apply]
    apply Matrix.diagonal_apply_ne
    intro heq
    exact hit ((mem_range_ofFinEmbEquiv_symm_iff_mem t i).mp ⟨c, heq.symm.trans hr⟩)

end CompoundShift

namespace Matrix

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

private theorem sub_smul_one_eq_basis_conj_diagonal (A : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (b : Module.Basis (Fin n) K (Fin n → K))
    (hb : ∀ i, A *ᵥ b i = v i • b i) (t : K) :
    A - t • 1 = (Pi.basisFun K (Fin n)).toMatrix b * diagonal (fun i ↦ v i - t) *
      b.toMatrix (Pi.basisFun K (Fin n)) := by
  classical
  have hact (i : Fin n) : (A - t • 1) *ᵥ b i = (v i - t) • b i := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hb, sub_smul]
  have hD : LinearMap.toMatrix b b (A - t • 1).mulVecLin = diagonal (fun i ↦ v i - t) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply, mulVecLin_apply, hact, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self_apply, diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [smul_eq_mul]
    · simp [hij, Ne.symm hij]
  rw [← hD, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact (LinearMap.toMatrix'_toLin' _).symm

private theorem roots_prod_linear_nodup {ι : Type*} [Fintype ι] (p : ι → K)
    (hp : Function.Injective p) : (∏ i, (X - C (p i))).roots.Nodup := by
  let e : ι ↪ K := ⟨p, hp⟩
  have hprod : (∏ i, (X - C (p i))) = ∏ x ∈ Finset.univ.map e, (X - C x) :=
    (Finset.prod_map Finset.univ e (fun x ↦ X - C x)).symm
  rw [hprod, roots_prod_X_sub_C]
  exact (Finset.univ.map e).nodup

-- An eigenbasis diagonalizes every shift, and the compound of each basis change is invertible.
private theorem exists_eigenvalues_compound_sub_smul_one (A : Matrix (Fin n) (Fin n) K)
    (hA : Fintype.card (Module.End.Eigenvalues A.mulVecLin) = n) :
    ∃ v : Fin n → K, Function.Injective v ∧
      (∀ t : K, (∀ i, v i ≠ t) → IsUnit (A - t • 1)) ∧
      ∀ (k : ℕ) (t : K),
        let p := fun s : Set.powersetCard (Fin n) k ↦ ∏ i ∈ s.val, (v i - t)
        Function.Injective p → (compound k (A - t • 1)).charpoly.roots.Nodup := by
  classical
  obtain ⟨b₀, hb₀⟩ := Module.End.exists_eigenbasis_of_card_eigenvalues_eq_finrank A.mulVecLin
    (by simpa only [Module.finrank_fin_fun] using hA)
  let e : (Module.End.Eigenvalues A.mulVecLin) ≃ Fin n := Fintype.equivFinOfCardEq hA
  let v : Fin n → K := fun i ↦ (e.symm i : K)
  let b := b₀.reindex e
  have hb (i : Fin n) : A *ᵥ b i = v i • b i := by
    simpa only [b, Module.Basis.reindex_apply, v, mulVecLin_apply] using
      (hb₀ (e.symm i)).apply_eq_smul
  let P := (Pi.basisFun K (Fin n)).toMatrix b
  let Q := b.toMatrix (Pi.basisFun K (Fin n))
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b _
  have hshift (t : K) : A - t • 1 = P * diagonal (fun i ↦ v i - t) * Q :=
    sub_smul_one_eq_basis_conj_diagonal A v b hb t
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro t ht
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hshift, det_mul_comm, ← mul_assoc,
      hQP, one_mul, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (ht i)
  · intro k t
    let p := fun s : Set.powersetCard (Fin n) k ↦ ∏ i ∈ s.val, (v i - t)
    have hcQP : compound k Q * compound k P = 1 := by
      rw [← compound_mul, hQP, compound_one]
    have hchar : (compound k (A - t • 1)).charpoly = ∏ s, (X - C (p s)) := by
      rw [hshift, compound_mul, compound_mul, charpoly_mul_comm, ← mul_assoc, hcQP, one_mul,
        CompoundShift.compound_diagonal, charpoly_diagonal]
    change Function.Injective p → (compound k (A - t • 1)).charpoly.roots.Nodup
    intro hp
    rw [hchar]
    exact roots_prod_linear_nodup p hp

end Matrix

namespace CompoundShift

private lemma subset_card {n k : ℕ} : Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
  simp

private lemma eval_product_sign {n k : ℕ} (v : Fin n → ℂ) (s : Set.powersetCard (Fin n) k)
    (t : ℂ) :
    (∏ i ∈ s.val, (v i - t)) = (-1 : ℂ) ^ k * ∏ i ∈ s.val, (t - v i) := by
  calc
    _ = ∏ i ∈ s.val, ((-1 : ℂ) * (t - v i)) := by
      apply Finset.prod_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, s.prop]

private lemma products_injective_of_eval_injective {n k : ℕ} (v : Fin n → ℂ) (t : ℂ)
    (h : Function.Injective (fun s : Set.powersetCard (Fin n) k ↦ ∏ i ∈ s.val, (t - v i))) :
    Function.Injective (fun s : Set.powersetCard (Fin n) k ↦ ∏ i ∈ s.val, (v i - t)) := by
  intro a b hab
  change (∏ i ∈ a.val, (v i - t)) = ∏ i ∈ b.val, (v i - t) at hab
  rw [eval_product_sign, eval_product_sign] at hab
  exact h (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hab)

end CompoundShift

namespace CompoundShift

private theorem card_eigenvalues_of_nodup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.charpoly.roots.Nodup) : Fintype.card (Module.End.Eigenvalues A.mulVecLin) = n := by
  classical
  let e : Module.End.Eigenvalues A.mulVecLin ≃ ↑A.charpoly.roots.toFinset :=
    Equiv.subtypeEquivRight fun z ↦ by
      change Module.End.HasEigenvalue A.mulVecLin z ↔ z ∈ A.charpoly.roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero,
        Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
  calc
    _ = Fintype.card ↑A.charpoly.roots.toFinset := Fintype.card_congr e
    _ = A.charpoly.roots.toFinset.card := Fintype.card_coe _
    _ = A.charpoly.roots.card := Multiset.toFinset_card_of_nodup hA
    _ = A.charpoly.natDegree := IsAlgClosed.card_roots_eq_natDegree
    _ = n := by simp

end CompoundShift

open scoped BigOperators
open Matrix Polynomial
namespace CompoundShift

/-- **A bounded integer shift separates the eigenvalues of a compound matrix.**

Let $A$ be a complex $n\times n$ matrix with $n$ distinct eigenvalues, and let $2\le k<n$.
There exists an integer $t$ between $0$ and $(k-1)\binom{\binom nk}{2}$, inclusive, such that
$A-tI$ is invertible and the characteristic polynomial of its $k$th compound matrix has no
repeated root. The compound matrix is indexed by the $k$-element subsets of the original
indices; its entries are the corresponding $k\times k$ minors. No normality is assumed.

Source: A. Jamiołkowski and G. Pastuszak, *Generalized Shemesh criterion, common invariant
subspaces and irreducible completely positive superoperators*, Linear and Multilinear Algebra
63 (2015), no. 2, 314–325, [DOI](https://doi.org/10.1080/03081087.2013.865734), read in
[arXiv:1306.0083v1, Proposition 3.2, pp. 11–12](https://arxiv.org/pdf/1306.0083v1#page=11).
Jamiołkowski and Pastuszak attribute the separation within this same bound to A. George and
Kh. D. Ikramov [7, Lemma 2.4], and deduce that the shifted matrix is invertible. The earlier
paper was not consulted. -/
public theorem exists_bounded_shift_simple_compound {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.charpoly.roots.Nodup) (hk : 2 ≤ k) (hkn : k < n) :
    ∃ t : ℕ, t ≤ (k - 1) * (n.choose k).choose 2 ∧ IsUnit (A - (t : ℂ) • 1) ∧
      (Matrix.compound k (A - (t : ℂ) • 1)).charpoly.roots.Nodup := by
  classical
  obtain ⟨v, hv, hinv, hspec⟩ := Matrix.exists_eigenvalues_compound_sub_smul_one A
    (card_eigenvalues_of_nodup A hA)
  let f (j : ℕ) (S : Set.powersetCard (Fin n) k) := (shiftPoly v S).eval (j : ℂ)
  obtain ⟨t, ht, hf⟩ := exists_avoiding f (k - 1) (fun _ _ hST ↦ card_bad_pair_le hv hST hk _)
  have hp := products_injective_of_eval_injective v (t : ℂ) (by
    simpa only [f, shiftPoly, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using hf)
  have hne (i : Fin n) : v i ≠ (t : ℂ) := by
    apply sub_ne_zero.mp
    exact ne_zero_of_pairwise_subset_prod_ne hk hkn (fun j ↦ v j - (t : ℂ))
      (fun _ _ hab ↦ fun heq ↦ hab (hp heq)) i
  exact ⟨t, by simpa only [subset_card] using ht, hinv _ hne, hspec k t hp⟩

end CompoundShift
