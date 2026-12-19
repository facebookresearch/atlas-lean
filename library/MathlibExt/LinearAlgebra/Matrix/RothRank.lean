/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.LinearAlgebra.Matrix.RankManifold

/-! # Roth's rank criterion for the two-unknown matrix equation

Projection of the kernel of the upper triangular block matrix onto the kernel of its lower
block is onto precisely when there is no loss of nullity relative to the block diagonal.
This condition says that the off-diagonal block carries that kernel into the range of the
upper diagonal block. Splittings of the two range maps then produce the two unknowns.
-/

public section

open Module LinearMap

namespace Matrix
namespace RothRank

variable {K : Type*} [Field K]

private lemma sectionOnRange {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] (a : U →ₗ[K] V) : ∃ g : V →ₗ[K] U, ∀ y ∈ LinearMap.range a, a (g y) = y := by
  obtain ⟨s, hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, fun y hy ↦ ?_⟩
  have h₁ := LinearMap.congr_fun hg (⟨y, hy⟩ : LinearMap.range a)
  have h₂ := congrArg Subtype.val (LinearMap.congr_fun hs (⟨y, hy⟩ : LinearMap.range a))
  change g y = s ⟨y, hy⟩ at h₁; rw [h₁]; exact h₂

private lemma solve {U V W Z : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (a : U →ₗ[K] V) (b : W →ₗ[K] Z) (c : W →ₗ[K] V)
    (h : ∀ w, b w = 0 → c w ∈ LinearMap.range a) :
    ∃ (f : W →ₗ[K] U) (g : Z →ₗ[K] V), a.comp f - g.comp b = c := by
  obtain ⟨s, hs⟩ := sectionOnRange a
  obtain ⟨t, ht⟩ := sectionOnRange b
  refine ⟨s ∘ₗ c ∘ₗ (LinearMap.id - t ∘ₗ b), -(c ∘ₗ t), ?_⟩
  ext1 w
  change a (s (c (w - t (b w)))) - -(c (t (b w))) = c w
  rw [hs _ (h _ (by rw [map_sub, ht _ ⟨w, rfl⟩, sub_self])), map_sub]; abel

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable (A : Matrix m n K) (B : Matrix p q K) (C : Matrix m q K)

private abbrev block := fromBlocks A C 0 B

omit [Fintype m] [Fintype p] in
private lemma parts (w : n ⊕ q → K) : w ∈ ker (block A B C).mulVecLin ↔
    A *ᵥ (w ∘ Sum.inl) + C *ᵥ (w ∘ Sum.inr) = 0 ∧ B *ᵥ (w ∘ Sum.inr) = 0 := by
  change (block A B C *ᵥ w = 0) ↔ _
  rw [block, fromBlocks_mulVec, zero_mulVec, zero_add]
  constructor
  · intro h; exact ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩
  · rintro ⟨h, k⟩; rw [h, k]; funext i; cases i <;> rfl

private def project : ker (block A B C).mulVecLin →ₗ[K] ker B.mulVecLin where
  toFun w := ⟨w.val ∘ Sum.inr, ((parts A B C _).mp w.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def kerEquiv : ker (project A B C) ≃ₗ[K] ker A.mulVecLin where
  toFun w := ⟨w.val.val ∘ Sum.inl, by
    have h : w.val.val ∘ Sum.inr = 0 := congrArg Subtype.val w.property
    have eq := ((parts A B C _).mp w.val.property).1
    change A *ᵥ (w.val.val ∘ Sum.inl) = 0
    simpa only [h, mulVec_zero, add_zero] using eq⟩
  invFun u := ⟨⟨Sum.elim u.val 0, (parts A B C _).mpr (by
    change A *ᵥ u.val + C *ᵥ 0 = 0 ∧ B *ᵥ 0 = 0
    simp [show A *ᵥ u.val = 0 from u.property])⟩, rfl⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext; funext i
    cases i with
    | inl i => rfl
    | inr j => exact (congrFun (congrArg Subtype.val w.property) j).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype m] [Fintype p] in
private lemma onto_of_rank (hr : (block A B C).rank = A.rank + B.rank) :
    Function.Surjective (project A B C) := by
  have hM := (block A B C).mulVecLin.finrank_range_add_finrank_ker
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  have hπ := (project A B C).finrank_range_add_finrank_ker
  change (block A B C).rank + _ = _ at hM
  change A.rank + _ = _ at hA
  change B.rank + _ = _ at hB
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hM hA hB
  rw [(kerEquiv A B C).finrank_eq] at hπ
  apply LinearMap.range_eq_top.mp; apply Submodule.eq_top_of_finrank_eq; omega

end RothRank

/-- **Roth's rank criterion for the two-unknown matrix equation.**
Let $A$ and $B$ be rectangular matrices over a field, and let $C$ have the row indices of $A$
and the column indices of $B$. The equation $AX-YB=C$ has a solution in two independently
chosen matrices if and only if the upper triangular block matrix with diagonal blocks $A,B$
and upper-right block $C$ has rank $\operatorname{rank}A+\operatorname{rank}B$.
There is no invertibility assumption on either diagonal block.

Source: A. Dmytryshyn, V. Futorny, T. Klymchuk and V. V. Sergeichuk, *Generalization of Roth's
solvability criteria to systems of matrix equations*, Linear Algebra and its Applications 527
(2017), 294–302, doi:10.1016/j.laa.2017.04.011, §1, opening paragraph, p. 2 of arXiv:1704.04670v1
(https://arxiv.org/pdf/1704.04670v1), for Roth's criterion in terms of equivalence to the
block diagonal matrix. The explicit rank-sum formulation, including empty blocks, is derived
here. -/
theorem exists_mul_sub_mul_eq_iff_rank_fromBlocks {K m n p q : Type*} [Field K] [Finite m]
    [Fintype n] [Fintype p] [Fintype q] (A : Matrix m n K) (B : Matrix p q K) (C : Matrix m q K) :
    (∃ (X : Matrix n q K) (Y : Matrix m p K), A * X - Y * B = C) ↔
      (fromBlocks A C 0 B).rank = A.rank + B.rank := by
  classical
  let := Fintype.ofFinite m
  constructor
  · rintro ⟨X, Y, rfl⟩
    let L := fromBlocks (1 : Matrix m m K) (-Y) 0 (1 : Matrix p p K)
    let R := fromBlocks (1 : Matrix n n K) X 0 (1 : Matrix q q K)
    have h : fromBlocks A (A * X - Y * B) 0 B = L * fromBlocks A 0 0 B * R := by
      simp [L, R, fromBlocks_multiply, sub_eq_add_neg, add_comm]
    have hl : IsUnit L.det := by simp [L]
    have hr : IsUnit R.det := by simp [R]
    rw [h, rank_mul_eq_left_of_isUnit_det _ _ hr, rank_mul_eq_right_of_isUnit_det _ _ hl,
      rank_fromBlocks_zero₁₂_zero₂₁]
  · intro hr
    have onto := RothRank.onto_of_rank A B C hr
    have h (w : q → K) (hw : B.mulVecLin w = 0) : C.mulVecLin w ∈ LinearMap.range A.mulVecLin := by
      obtain ⟨v, hv⟩ := onto ⟨w, hw⟩
      have he : v.val ∘ Sum.inr = w := congrArg Subtype.val hv
      have eq := ((RothRank.parts A B C _).mp v.property).1
      rw [he] at eq
      refine ⟨-(v.val ∘ Sum.inl), ?_⟩; rw [map_neg]; change -(A *ᵥ _) = _
      exact neg_eq_iff_add_eq_zero.mpr eq
    obtain ⟨f, g, eq⟩ := RothRank.solve A.mulVecLin B.mulVecLin C.mulVecLin h
    refine ⟨f.toMatrix', g.toMatrix', ?_⟩
    simpa only [map_sub, LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] using
      congrArg LinearMap.toMatrix' eq

end Matrix
