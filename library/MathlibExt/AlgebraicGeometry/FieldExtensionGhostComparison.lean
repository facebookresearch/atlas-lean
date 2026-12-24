/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BasicLogGeometricGhosts
meta import Batteries.Tactic.Lint.Misc

/-!
# Change of geometric field in a characteristic stalk

After pulling an étale neighborhood back to a separably closed field, its point under a lift
admits a section. This section is an open immersion, so the lift from the larger field
factors through it. Thus extension of lifts is a bijection, and the induced isomorphism on
characteristic stalks respects germs.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.BasicLogGhostNormalizations

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open EtaleLogSchemes EtaleLogDiagrams GeometricLogGhosts BasicLogGeometricGhosts LogStructures

private theorem fieldLiftBijective {S : Scheme.{0}} {K L : Type}
    [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]
    (f : K →+* L) (x : Spec (.of K) ⟶ S) (y : Spec (.of L) ⟶ S)
    (h : Spec.map (CommRingCat.ofHom f) ≫ x = y) (U : S.Etale) :
    Function.Bijective (fieldLift f x y h U) := by
  let d := Spec.map (CommRingCat.ofHom f)
  constructor
  · have : Epi d := Flat.epi_of_flat_of_surjective d
    intro a b hab
    apply Over.OverMorphism.ext
    exact (cancel_epi d).1 (congrArg (fun c : (point y).fiber.obj U ↦ c.left) hab)
  · intro b
    let p := pullback.snd U.hom x
    let t : Spec (.of L) ⟶ pullback U.hom x :=
      pullback.lift b.left d ((Over.w b).trans h.symm)
    obtain ⟨s, hs, hs₀⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p (𝟙 _) (t default)
      (Subsingleton.elim _ _)
    -- A section of an étale morphism is open because its diagonal is open.
    have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion.{0} @Etale := by
      apply MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
      intro A B g hg
      exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g))
    have : IsOpenImmersion s := MorphismProperty.of_postcomp (W := @IsOpenImmersion)
      (W' := @Etale) s p (by dsimp [p]; infer_instance) (by rw [hs]; infer_instance)
    have hr : Set.range t ⊆ Set.range s := by
      rintro _ ⟨z, rfl⟩
      exact ⟨default, hs₀.trans (congrArg (fun w ↦ t w) (Subsingleton.elim _ z))⟩
    let i := IsOpenImmersion.lift s t hr
    have hi : i ≫ s = t := IsOpenImmersion.lift_fac s t hr
    have hid : i = d := calc
      i = i ≫ (s ≫ p) := by rw [hs, Category.comp_id]
      _ = t ≫ p := (Category.assoc i s p).symm.trans (congrArg (· ≫ p) hi)
      _ = d := pullback.lift_snd ..
    refine ⟨Over.homMk (s ≫ pullback.fst U.hom x) ?_, ?_⟩
    · change (s ≫ pullback.fst U.hom x) ≫ U.hom = x
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (s ≫ p) ≫ x = x
      rw [hs, Category.id_comp]
    · apply Over.OverMorphism.ext
      change d ≫ s ≫ pullback.fst U.hom x = b.left
      have hds : d ≫ s = t := hid ▸ hi
      exact (Category.assoc d s (pullback.fst U.hom x)).symm.trans
        ((congrArg (· ≫ pullback.fst U.hom x) hds).trans
          (pullback.lift_fst b.left d ((Over.w b).trans h.symm)))

private def fieldFiberIso {S : Scheme.{0}} {K L : Type}
    [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]
    (f : K →+* L) (x : Spec (.of K) ⟶ S) (y : Spec (.of L) ⟶ S)
    (h : Spec.map (CommRingCat.ofHom f) ≫ x = y) : (point x).fiber ≅ (point y).fiber :=
  NatIso.ofComponents (fun U ↦ (Equiv.ofBijective _ (fieldLiftBijective f x y h U)).toIso)
    (by
      intro U V j
      apply ConcreteCategory.hom_ext
      intro a
      apply Over.OverMorphism.ext
      exact (Category.assoc _ _ _).symm)

-- [InverseImageTheory.{0}] is retained only to match BasicLogGhostNormalizationsWanted.lean.
set_option linter.concreteInstances false in
/-- Generic geometric field-extension integration, fixed on every native
small-étale lift and log-section generator. -/
@[nolint unusedArguments]
public def fieldExtensionGhostComparison [InverseImageTheory.{0}]
    (Y : LogScheme.{0}) (K L : Type) [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]
    (f : K →+* L) (x : Spec (.of K) ⟶ Y.scheme) (y : Spec (.of L) ⟶ Y.scheme)
    (h : Spec.map (CommRingCat.ofHom f) ≫ x = y) : FieldGhostComparison Y f x y h := by
  let e := fieldFiberIso f x y h
  let j : point y ≅ point x :=
    { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩
      hom_inv_id := GrothendieckTopology.Point.hom_ext e.inv_hom_id
      inv_hom_id := GrothendieckTopology.Point.hom_ext e.hom_inv_id }
  let F := characteristic Y.scheme.smallEtaleTopology Y.log
  refine ⟨⟨j.hom.sheafFiber.app F, j.inv.sheafFiber.app F, ?_, ?_⟩, ?_⟩
  · exact NatTrans.congr_app (by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      j.inv_hom_id, GrothendieckTopology.Point.Hom.sheafFiber_id] :
      j.hom.sheafFiber ≫ j.inv.sheafFiber = 𝟙 _) F
  · exact NatTrans.congr_app (by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      j.hom_inv_id, GrothendieckTopology.Point.Hom.sheafFiber_id] :
      j.inv.sheafFiber ≫ j.hom.sheafFiber = 𝟙 _) F
  · intro U a m
    have hg : (point x).toPresheafFiber U a F.obj ≫ j.hom.sheafFiber.app F =
        (point y).toPresheafFiber U (fieldLift f x y h U a) F.obj := by
      change (point x).toPresheafFiber U a F.obj ≫ j.hom.presheafFiber.app F.obj =
        (point y).toPresheafFiber U (j.hom.hom.app U a) F.obj
      simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
        GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
    exact ConcreteCategory.congr_hom hg ((characteristicMap _ Y.log).hom.app (op U) m)

end WantedExt.AlgebraicGeometry.BasicLogGhostNormalizations
