/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.CoreComponents
public import MathlibExt.AlgebraicTopology.Quasicategory.EdgeEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Isomorphisms induced by paths in functor cores

The evaluation map on the product induces a functor on the product of
homotopy categories. An isomorphism in the parameter yields a natural
isomorphism on the other factor.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicTopology.QuasicategoricalModels

open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open SSet.Truncated.HomotopyCategory.BinaryProduct

variable {X Y : SSet.{u}}

/-- The two native inverse triangles on an edge give an inverse structure
with the prescribed endpoints. -/
public lemma IsEquivalenceEdge.nonempty_invStruct {x y : X _⦋0⦌} {e : X.Edge x y}
    (h : IsEquivalenceEdge X e.edge) : Nonempty e.InvStruct := by
  obtain ⟨g, a, b, h₂, h₀, h₁, k₂, k₀, k₁⟩ := h
  have eq (t : X _⦋2⦌) : X.δ 0 (X.δ 2 t) = X.δ 1 (X.δ 0 t) :=
    X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t
  have h := eq a
  have k := eq b
  rw [h₂, h₀, e.tgt_eq] at h
  rw [k₂, k₀, e.src_eq] at k
  rw [e.src_eq] at h₁
  rw [e.tgt_eq] at k₁
  exact ⟨⟨.mk g h.symm k, .mk a h₂ h₀ h₁, .mk b k₂ k₀ k₁⟩⟩

private lemma iso_of_path {x y : (core X) _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    Nonempty (SSet.HomotopyCategory.mk x.val ≅ SSet.HomotopyCategory.mk y.val) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b he =>
    obtain ⟨e⟩ := he
    let t := e.map (coreSubcomplex X).ι
    have ht : IsEquivalenceEdge X t.edge := by
      have h := e.edge.property 0 1 (by decide)
      have hi : edgeInclusion (n := ⦋1⦌) 0 1 (by decide) = 𝟙 _ := by
        ext i
        fin_cases i <;> rfl
      rw [hi, op_id, X.map_id] at h
      exact h
    exact ⟨@asIso _ _ _ _ (SSet.HomotopyCategory.homMk t)
      (ht.nonempty_invStruct (e := t)).some.isEquivalence⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ih.map Iso.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩

private lemma eval_functor (f : X ⟶ Y) :
    (curriedInverse ((truncation 2).obj X) ((truncation 2).obj (mapping X Y))).flip.obj
      (SSet.HomotopyCategory.mk (mappingZero _ _ f)) ⋙
        mapHomotopyCategory (MonoidalClosed.uncurry (𝟙 (mapping X Y))) =
      mapHomotopyCategory f := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ => rfl) ?_
  intro x y e
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Maps in one component of the maximal functor core induce naturally
isomorphic functors on homotopy categories. -/
public theorem iso_of_functorClass_eq {f g : X ⟶ Y} (h : functorClass f = functorClass g) :
    Nonempty (mapHomotopyCategory f ≅ mapHomotopyCategory g) := by
  obtain ⟨i⟩ := iso_of_path h
  rw [← eval_functor f, ← eval_functor g]
  exact ⟨CategoryTheory.Functor.isoWhiskerRight ((curriedInverse _ _).flip.mapIso i) _⟩

end MathlibExt.AlgebraicTopology.QuasicategoricalModels
