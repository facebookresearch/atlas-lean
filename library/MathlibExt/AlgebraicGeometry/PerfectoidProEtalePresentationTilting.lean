/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidRationalModelTilting
public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltingSites

/-!
# The tilt of a pro-étale presentation

A cofiltered presentation of a map of affine untilts by étale maps with étale tilts gives a
presentation of the tilted map, on adic spectra and with the universal property among complete
uniform Tate Huber pairs.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidProEtalePresentationTilting.Internal

open CategoryTheory TopologicalSpace Topology
open MathlibExt.RingTheory.CompleteHuberPairModels
open IntegralTiltModels AffineUntiltingGeometry PerfectoidUntiltingSites
open PerfectoidRationalModelTilting.Internal PerfectoidTestUntilt.Internal

variable {p : ℕ} [hp : Fact p.Prime]

attribute [local instance] PerfectoidUntiltingSites.ProEtalePresentation.category
  PerfectoidUntiltingSites.ProEtalePresentation.cofiltered

/-- Tilting identifies the compatible families of points of a diagram and of its tilt. -/
private def compatiblePointsHomeomorph {I : Type} [SmallCategory I] (D : I ⥤ AffineUntilting p) :
    PerfectoidUntiltingSites.CompatiblePoints p D ≃ₜ
      PerfectoidLocalModels.CompatiblePoints p (D ⋙ tiltFunctor p) where
  toFun x := ⟨fun i ↦ (D.obj i).points.homeomorph (x.1 i), fun {i j} h ↦
    (homeomorph_spa (D.map h) (x.1 i)).symm.trans
      (congrArg (D.obj j).points.homeomorph (x.2 h))⟩
  invFun y := ⟨fun i ↦ (D.obj i).points.homeomorph.symm (y.1 i), fun {i j} h ↦
    (D.obj j).points.homeomorph.injective ((homeomorph_spa (D.map h) _).trans
      ((congrArg (D.map h).tilted.spa ((D.obj i).points.homeomorph.apply_symm_apply (y.1 i))).trans
        ((y.2 h).trans ((D.obj j).points.homeomorph.apply_symm_apply (y.1 j)).symm)))⟩
  left_inv x := Subtype.ext (funext fun i ↦ (D.obj i).points.homeomorph.symm_apply_apply (x.1 i))
  right_inv y := Subtype.ext (funext fun i ↦ (D.obj i).points.homeomorph.apply_symm_apply (y.1 i))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (D.obj i).points.homeomorph.continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (D.obj i).points.homeomorph.symm.continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)

/-- The universal property of the ring of a pro-étale presentation passes to tilts. -/
private theorem ring_universal_tilt {P Q : AffineUntilting p} {f : P ⟶ Q}
    (S : PerfectoidUntiltingSites.ProEtalePresentation p f) (C : HuberPair)
    (g : ∀ i, RingMap (S.diagram.obj i).tilt.pair.toHuberPair C)
    (hg : ∀ {i j} (h : i ⟶ j), (g i).hom.comp (S.diagram.map h).tilted.hom = (g j).hom) :
    ∃! k : RingMap P.tilt.pair.toHuberPair C,
      ∀ i, k.hom.comp (S.cone.app i).tilted.hom = (g i).hom := by
  -- the common map from the tilt of the base
  have hbase : ∀ {i j} (h : i ⟶ j), S.diagram.map h ≫ S.base.app j = S.base.app i := by
    intro i j h
    have := S.base.naturality h
    rw [this]
    exact Category.comp_id _
  have hbase' : ∀ {i j} (_ : i ⟶ j), (g i).hom.comp (S.base.app i).tilted.hom =
      (g j).hom.comp (S.base.app j).tilted.hom := by
    intro i j h
    rw [← hg h, ← hbase h]
    rfl
  obtain ⟨i₀⟩ : Nonempty S.index := IsCofiltered.nonempty
  have hall : ∀ i, (g i).hom.comp (S.base.app i).tilted.hom =
      (g i₀).hom.comp (S.base.app i₀).tilted.hom := by
    intro i
    obtain ⟨k, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs i i₀
    rw [← hbase' a, ← hbase' b]
  let f₀ : RingMap Q.tilt.pair.toHuberPair C := ringMapComp (g i₀) (S.base.app i₀).tilted
  obtain ⟨U⟩ := nonempty_testUntilt Q C f₀
  choose k hk hrel using fun i ↦ U.exists_untilt (S.base.app i) (g i) (hall i)
  have hcompat : ∀ {i j} (h : i ⟶ j),
      (k i).hom.comp (S.diagram.map h).original.hom = (k j).hom := by
    intro i j h
    have h1 := U.natural (S.diagram.map h) (hrel i)
    have h2 : ringMapComp (g i) (S.diagram.map h).tilted = g j := RingMap.ext _ _ (hg h)
    rw [h2] at h1
    exact congrArg RingMap.hom (U.untilt_unique h1 (hrel j))
  obtain ⟨K, hK, hK'⟩ := S.ring_universal U.D k hcompat
  have hcone : ∀ i, f.original.hom =
      (S.cone.app i).original.hom.comp (S.base.app i).original.hom := by
    intro i
    conv_lhs => rw [← S.triangle i]
    rfl
  have hcone' : ∀ i, f.tilted.hom =
      (S.cone.app i).tilted.hom.comp (S.base.app i).tilted.hom := by
    intro i
    conv_lhs => rw [← S.triangle i]
    rfl
  obtain ⟨G, hG, hGK⟩ := U.exists_tilt f K (by
    rw [hcone i₀, ← RingHom.comp_assoc, hK, hk])
  have huniq : ∀ (G' : RingMap P.tilt.pair.toHuberPair C) (K' : RingMap P.pair.toHuberPair U.D),
      U.Rel G' K' → (∀ i, G'.hom.comp (S.cone.app i).tilted.hom = (g i).hom) →
        ∀ i, K'.hom.comp (S.cone.app i).original.hom = (k i).hom := by
    intro G' K' h hG' i
    have h1 := U.natural (S.cone.app i) h
    have h2 : ringMapComp G' (S.cone.app i).tilted = g i := RingMap.ext _ _ (hG' i)
    rw [h2] at h1
    exact congrArg RingMap.hom (U.untilt_unique h1 (hrel i))
  refine ⟨G, fun i ↦ ?_, fun G' hG' ↦ ?_⟩
  · have h1 := U.natural (S.cone.app i) hGK
    have h2 : ringMapComp K (S.cone.app i).original = k i := RingMap.ext _ _ (hK i)
    rw [h2] at h1
    exact congrArg RingMap.hom (U.tilt_unique h1 (hrel i))
  · obtain ⟨K', -, hK2⟩ := U.exists_untilt f G' (by
      rw [hcone' i₀, ← RingHom.comp_assoc, hG']
      rfl)
    rw [hK' K' (huniq G' K' hK2 hG')] at hK2
    exact U.tilt_unique hK2 hGK

/-- The tilt of a pro-étale presentation all of whose étale maps have étale tilts. -/
@[no_expose] def tiltPresentation {P Q : AffineUntilting p} {f : P ⟶ Q}
    (S : PerfectoidUntiltingSites.ProEtalePresentation p f)
    (hS : ∀ i, PerfectoidLocalModels.IsEtale p (S.base.app i).tilted) :
    PerfectoidLocalModels.ProEtalePresentation p f.tilted :=
  { index := S.index
    category := S.category
    cofiltered := S.cofiltered
    diagram := S.diagram ⋙ tiltFunctor p
    base :=
      { app := fun i ↦ (S.base.app i).tilted
        naturality := fun i j h ↦ congrArg Hom.tilted (S.base.naturality h) }
    etale := hS
    projection :=
      { app := fun i ↦ (S.cone.app i).tilted
        naturality := fun i j h ↦ congrArg Hom.tilted (S.cone.naturality h) }
    base_square := fun i ↦ congrArg Hom.tilted (S.triangle i)
    points := P.points.homeomorph.symm.trans
      (S.point.trans (compatiblePointsHomeomorph S.diagram))
    points_projection := fun x i ↦ by
      obtain ⟨v, rfl⟩ := P.points.homeomorph.surjective x
      have h1 : ((compatiblePointsHomeomorph S.diagram)
          (S.point (P.points.homeomorph.symm (P.points.homeomorph v)))).1 i =
            (S.diagram.obj i).points.homeomorph
              ((S.point (P.points.homeomorph.symm (P.points.homeomorph v))).1 i) := rfl
      have h2 : (S.point (P.points.homeomorph.symm (P.points.homeomorph v))).1 i =
          (S.cone.app i).original.spa v := by
        rw [Homeomorph.symm_apply_apply, S.point_normalized]
      exact h1.trans ((congrArg _ h2).trans (homeomorph_spa (S.cone.app i) v))
    ring_universal := fun C g hg ↦ ring_universal_tilt S C g hg }

end MathlibExt.AlgebraicGeometry.PerfectoidProEtalePresentationTilting.Internal
