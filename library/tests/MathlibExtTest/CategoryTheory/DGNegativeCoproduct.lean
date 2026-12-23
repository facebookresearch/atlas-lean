/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGCoproductFunctor
import MathlibExt.CategoryTheory.DGNegativeCoproduct

/-!
# Tests for the negative-cyclic complex of a disjoint coproduct

Check that the two inclusions induce independent split monomorphisms, that the codiagonal functor
induces the sum map, and that a DG category with no objects has zero negative-cyclic complex.
-/

open CategoryTheory Limits
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {A B : DGCat k} (S : NegativeTraceSystem k)

section

variable (P : DGCoproductModel A B)

-- The map induced by the left inclusion has a left component only.
example : (S.map P.inl).map ≫ (dg_negative_coproduct k A B S P).iso.hom ≫ biprod.fst = 𝟙 _ := by
  rw [← Category.assoc, (dg_negative_coproduct k A B S P).inl_eq, biprod.inl_fst]

example : (S.map P.inl).map ≫ (dg_negative_coproduct k A B S P).iso.hom ≫ biprod.snd = 0 := by
  rw [← Category.assoc, (dg_negative_coproduct k A B S P).inl_eq, biprod.inl_snd]

example : IsSplitMono (S.map P.inr).map :=
  .mk' ⟨(dg_negative_coproduct k A B S P).iso.hom ≫ biprod.snd, by
    rw [← Category.assoc, (dg_negative_coproduct k A B S P).inr_eq, biprod.inr_snd]⟩

end

-- The codiagonal functor adds the two components.
example (P : DGCoproductModel A A) :
    (S.map (dg_category_coproduct_functor k A A A P (𝟙 A) (𝟙 A)).functor).map =
      (dg_negative_coproduct k A A S P).iso.hom ≫ (biprod.fst + biprod.snd) := by
  rw [(dg_negative_coproduct k A A S P).map_eq, (dg_category_coproduct_functor k A A A P _ _).inl_eq,
    (dg_category_coproduct_functor k A A A P _ _).inr_eq, S.map_id, biprod.desc_eq]
  simp

-- Without objects, both inclusions of `A` in its own coproduct are the identity, so the two
-- injections of the biproduct agree and the complex vanishes.
example [IsEmpty A] : IsZero (S.negative A).complex := by
  let P : DGCoproductModel A A :=
    { category := A
      objects := Equiv.equivOfIsEmpty _ _
      inl := 𝟙 A
      inr := 𝟙 A
      inl_object := isEmptyElim
      inr_object := isEmptyElim
      inl_fullyFaithful := isEmptyElim
      inr_fullyFaithful := isEmptyElim
      cross_zero := isEmptyElim }
  let N := dg_negative_coproduct k A A S P
  have h : (biprod.inl : (S.negative A).complex ⟶ _ ⊞ (S.negative A).complex) = biprod.inr :=
    N.inl_eq.symm.trans N.inr_eq
  rw [IsZero.iff_id_eq_zero, ← biprod.inl_fst, h, biprod.inr_fst]
