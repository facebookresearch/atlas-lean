/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import Mathlib.Topology.Homotopy.Equiv
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.CylinderHomotopy

/-!
# Realization of simplicial cylinder endpoints

The inclusion at zero of any simplicial set into its cylinder induces a homotopy equivalence
on geometric realizations. Realized horn inclusions lift against maps with the homotopy
lifting property. By singular adjunction the same holds for realized anodyne extensions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Simplicial

universe v

namespace MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

private theorem homotopic_of_lifts {X Y : TopCat.{v}} (i : X ⟶ Y) (r : Y ⟶ X)
    (h : i ≫ r = 𝟙 X) [HasLiftingProperty i (TopCat.pathEndpoints Y)] :
    (i.hom.comp r.hom).Homotopic (ContinuousMap.id Y) := by
  let a : X ⟶ TopCat.pathObject Y := i ≫ TopCat.ofHom ContinuousMap.const'
  have sq : CommSq a i (TopCat.pathEndpoints Y) (prod.lift (r ≫ i) (𝟙 Y)) := by
    constructor
    apply prod.hom_ext
    · simp only [Category.assoc, TopCat.pathEndpoints, prod.lift_fst]
      rw [← Category.assoc i r, h, Category.id_comp]
      rfl
    · simp only [Category.assoc, TopCat.pathEndpoints, prod.lift_snd, Category.comp_id]
      rfl
  have e₀ : sq.lift ≫ TopCat.pathEvalZero Y = r ≫ i := by
    simpa only [TopCat.pathEndpoints, Category.assoc, prod.lift_fst] using
      sq.fac_right_assoc (prod.fst : Y ⨯ Y ⟶ Y)
  have e₁ : sq.lift ≫ TopCat.pathEvalOne Y = 𝟙 Y := by
    simpa only [TopCat.pathEndpoints, Category.assoc, prod.lift_snd] using
      sq.fac_right_assoc (prod.snd : Y ⨯ Y ⟶ Y)
  refine ⟨{ toFun := fun z => sq.lift z.2 (TopCat.I.homeomorph.symm z.1)
            continuous_toFun := continuous_eval.comp ((sq.lift.hom.continuous.comp
              continuous_snd).prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_fst))
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro y
    rw [show TopCat.I.homeomorph.{v}.symm 0 = 0 from
      TopCat.I.homeomorph.injective (by simp)]
    exact ConcreteCategory.congr_hom e₀ y
  · intro y
    rw [show TopCat.I.homeomorph.{v}.symm 1 = 1 from
      TopCat.I.homeomorph.injective (by simp)]
    exact ConcreteCategory.congr_hom e₁ y

private theorem anodyneZero (D : SSet.{v}) : SSet.anodyneExtensions (SSet.ι₀ (X := D)) := by
  let a : 𝟙_ SSet.{v} ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h : SSet.Subcomplex.range a = SSet.horn 1 0 := by
    ext m x
    rw [SSet.mem_horn_iff]
    constructor
    · rintro ⟨z, rfl⟩ H
      have hh := Set.eq_univ_iff_forall.mp H 1
      rcases hh with ⟨b, hb⟩ | hb
      · exact zero_ne_one (α := Fin 2) hb
      · exact one_ne_zero (α := Fin 2) hb
    · intro hx
      refine ⟨PUnit.unit, ?_⟩
      apply SSet.stdSimplex.objEquiv.injective
      ext t : 3
      change (0 : Fin 2) = SSet.stdSimplex.asOrderHom x t
      by_contra ht
      apply hx
      rw [Set.eq_univ_iff_forall]
      intro y
      by_cases hy : y = 0
      · exact Or.inr hy
      · have he : ∀ b c : Fin 2, 0 ≠ b → c ≠ 0 → b = c := by decide
        exact Or.inl ⟨t, he _ _ ht hy⟩
  have : Mono a := ⟨fun _ _ _ => CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩
  have ha : SSet.anodyneExtensions a := by
    rw [← SSet.Subcomplex.toRange_ι a, SSet.anodyneExtensions.cancel_left_of_respectsIso, h]
    exact SSet.anodyneExtensions.horn_ι _
  change SSet.anodyneExtensions ((ρ_ D).inv ≫ D ◁ a)
  rw [SSet.anodyneExtensions.cancel_left_of_respectsIso]
  exact ha.whiskerLeft _

public theorem cylinder_equiv (D : SSet.{v}) :
    ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj D) (SSet.toTop.obj (D ⊗ Δ[1])),
      e.toFun = (SSet.toTop.map SSet.ι₀).hom := by
  let p := SSet.toTop.map (CartesianMonoidalCategory.fst D (Δ[1] : SSet.{v}))
  have h : SSet.toTop.map SSet.ι₀ ≫ p = 𝟙 _ := by
    unfold p
    rw [← SSet.toTop.map_comp, SSet.ι₀_fst, SSet.toTop.map_id]
  have := SSet.Realization.anodyneLift (anodyneZero D)
    (TopCat.pathEndpoints (SSet.toTop.obj (D ⊗ Δ[1]))) (TopCat.pathEndpoints_hasLiftingProperty _)
  refine ⟨⟨_, p.hom, ?_, homotopic_of_lifts _ p h⟩, rfl⟩
  rw [show p.hom.comp (SSet.toTop.map SSet.ι₀).hom = ContinuousMap.id (SSet.toTop.obj D) from
    ContinuousMap.ext (fun x ↦ ConcreteCategory.congr_hom h x)]

end MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
