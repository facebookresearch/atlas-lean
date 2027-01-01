/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.HornLifting
public import Mathlib.Topology.Homotopy.Basic
public import MathlibExt.Topology.Homotopy.MappingPathFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Realizing simplicial homotopies

Adjunction carries anodyne extensions to maps with the left lifting property against
Hurewicz fibrations. Lifting against the path endpoint pair realizes simplicial homotopies
without assuming that realization preserves products.
-/

@[expose] public noncomputable section

universe u

namespace SSet.Realization

open CategoryTheory TopCat MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

/-- The realization of an anodyne extension lifts against every Hurewicz fibration. -/
theorem anodyneLift {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SSet.anodyneExtensions f)
    {A B : TopCat.{u}} (p : A ⟶ B)
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (TopCat.ι₀ (X := W)) p) :
    HasLiftingProperty (SSet.toTop.map f) p := by
  apply (sSetTopAdj.hasLiftingProperty_iff f p).mpr
  apply hf
  change SSet.modelCategoryQuillen.J.rlp (TopCat.toSSet.map p)
  intro T U j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact (sSetTopAdj.hasLiftingProperty_iff _ p).mp (SSet.HornRealization.realizedHornLifts i p hp)

private theorem fixed_zero (X : SSet.{u}) :
    (X ◁ (SSet.horn 1 0).ι) ≫ fst X Δ[1] ≫ SSet.ι₀ = X ◁ (SSet.horn 1 0).ι := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.ext
  intro j
  have avoid : ∀ b, SSet.stdSimplex.asOrderHom z.2.val b ≠ 1 := by
    intro b hb
    apply z.2.property
    rw [Set.eq_univ_iff_forall]
    intro v
    fin_cases v
    · exact Or.inr rfl
    · exact Or.inl ⟨b, hb⟩
  change 0 = SSet.stdSimplex.asOrderHom z.2.val j
  have hj := avoid j
  generalize he : SSet.stdSimplex.asOrderHom z.2.val j = b at hj ⊢
  fin_cases b <;> simp_all

private theorem homotopic_of_agree {X Y : SSet.{u}} {j : X ⟶ Y} (hj : SSet.anodyneExtensions j)
    {B : TopCat.{u}} (a b : SSet.toTop.obj Y ⟶ B)
    (hab : SSet.toTop.map j ≫ a = SSet.toTop.map j ≫ b) :
    a.hom.Homotopic b.hom := by
  let c : SSet.toTop.obj X ⟶ pathObject B :=
    TopCat.ofHom (ContinuousMap.const'.comp (SSet.toTop.map j ≫ a).hom)
  have sq : CommSq c (SSet.toTop.map j) (pathEndpoints B) (Limits.prod.lift a b) := by
    constructor
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, pathEndpoints, Limits.prod.lift_fst]
      rfl
    · simp only [Category.assoc, pathEndpoints, Limits.prod.lift_snd]
      exact hab
  have hp := anodyneLift hj (pathEndpoints B) (pathEndpoints_hasLiftingProperty B)
  refine ⟨{ toFun := fun z => sq.lift z.2 (TopCat.I.homeomorph.symm z.1)
            continuous_toFun := continuous_eval.comp
              ((sq.lift.hom.continuous.comp continuous_snd).prodMk
              (TopCat.I.homeomorph.symm.continuous.comp continuous_fst))
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · have e := sq.fac_right_assoc (Limits.prod.fst : B ⨯ B ⟶ B)
    simp only [pathEndpoints, Limits.prod.lift_fst] at e
    exact ConcreteCategory.congr_hom e
  · have e := sq.fac_right_assoc (Limits.prod.snd : B ⨯ B ⟶ B)
    simp only [pathEndpoints, Limits.prod.lift_snd] at e
    exact ConcreteCategory.congr_hom e

/-- The realizations of the two ends of a simplicial homotopy are homotopic. -/
theorem realizingHomotopic {X Y : SSet.{u}} (f g : X ⟶ Y) (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) :
    (SSet.toTop.map f).hom.Homotopic (SSet.toTop.map g).hom := by
  let j := X ◁ (SSet.horn 1 0).ι
  let k := fst X (Δ[1] : SSet.{u}) ≫ f
  have e : j ≫ k = j ≫ h := by
    change j ≫ fst X _ ≫ f = _
    rw [← h₀, ← Category.assoc, ← Category.assoc, Category.assoc j (fst X _) SSet.ι₀, fixed_zero]
  have H := homotopic_of_agree ((SSet.anodyneExtensions.horn_ι (n := 1) 0).whiskerLeft X)
    (SSet.toTop.map k) (SSet.toTop.map h) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg SSet.toTop.map e)
  have hk : SSet.ι₁ ≫ k = f := by simp [k]
  rw [← hk, ← h₁, SSet.toTop.map_comp SSet.ι₁ k, SSet.toTop.map_comp SSet.ι₁ h]
  exact H.comp (ContinuousMap.Homotopic.refl (SSet.toTop.map (SSet.ι₁ (X := X))).hom)

end SSet.Realization
