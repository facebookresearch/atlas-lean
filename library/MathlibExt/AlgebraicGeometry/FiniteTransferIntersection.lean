/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
import MathlibExt.AlgebraicGeometry.GenericIntersectionTor
import MathlibExt.AlgebraicGeometry.TransferImageSupports
import MathlibExt.AlgebraicGeometry.NisnevichTransferModels
import MathlibExt.AlgebraicGeometry.MotivicStandardSchemes

/-!
# Intersection of finite correspondences

The projection pairs the two outer coordinates of the triple product. The pullback
over the middle scheme gives finiteness over the source, hence finiteness of this
projection. Each component contributes its generic Tor bounds and its image support.
-/

set_option backward.isDefEq.respectTransparency false

public noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
open MathlibExt.AlgebraicGeometry.FiniteTransferProductModels
open MathlibExt.AlgebraicGeometry.NisnevichTransferModels
open MathlibExt.AlgebraicGeometry.MotivicStandardSchemes

/-- The actual Tor/residue-degree kernel has bounded finite-length generic Tor and finite image
supports. -/
def finite_correspondence_intersection (k : Type) [Field k]
    (U X Y : SmoothScheme k) (g : Generator U X) (h : Generator X Y) : CompositionGeometry g h :=
  open CategoryTheory.Limits AlgebraicGeometry in by
  let f := pullback.snd U.scheme.hom X.scheme.hom
  let d := pullback.fst X.scheme.hom Y.scheme.hom
  let l := pullback.fst (leftInclusion g) (rightInclusion h) ≫ leftInclusion g
  let r := pullback.snd (leftInclusion g) (rightInclusion h) ≫ rightInclusion h
  let u := l ≫ pullback.fst f d ≫ pullback.fst U.scheme.hom X.scheme.hom
  let y := r ≫ pullback.snd f d ≫ pullback.snd X.scheme.hom Y.scheme.hom
  have base : u ≫ U.scheme.hom = y ≫ Y.scheme.hom := by
    have eq : l = r := pullback.condition
    simp only [u, y, eq, Category.assoc]
    rw [pullback.condition (f := U.scheme.hom) (g := X.scheme.hom),
      ← pullback.condition (f := X.scheme.hom) (g := Y.scheme.hom),
      pullback.condition_assoc (f := f) (g := d)]
  let m : compositionScheme g h ⟶ productScheme U Y := pullback.lift u y base
  have hm : m ≫ pullback.fst U.scheme.hom Y.scheme.hom = u := pullback.lift_fst _ _ _
  have : IsFinite (m ≫ pullback.fst U.scheme.hom Y.scheme.hom) := by
    let a : compositionScheme g h ⟶ g.presentation.scheme :=
      pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _
    let b := g.presentation.inclusion ≫ pullback.fst U.scheme.hom X.scheme.hom
    have ha : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite)
      (composition_isPullback g h).flip h.presentation.finite
    have hb : IsFinite b := g.presentation.finite
    have hu : u = a ≫ b := by
      simp only [u, l, a, b, f, d, Category.assoc, leftInclusion, pullback.condition_assoc]
    rw [hm, hu]
    infer_instance
  let P : CompositionProjection g h :=
    { map := m
      fst_eq := hm
      snd_eq := pullback.lift_snd _ _ _
      finite := IsFinite.of_comp m (pullback.fst U.scheme.hom Y.scheme.hom) }
  have : IsClosedImmersion (leftInclusion (Y := Y) g) := by
    unfold leftInclusion
    infer_instance
  have : IsClosedImmersion (rightInclusion (U := U) h) := by
    unfold rightInclusion
    infer_instance
  let s : tripleScheme U X Y ⟶ Spec (.of k) := pullback.fst f d ≫ f ≫ X.scheme.hom
  have : Smooth s := by unfold s f d; infer_instance
  choose image himage using exists_composition_image g h P
  exact
    { projection := P
      noetherian := composition_isNoetherian g h
      tor := fun z ↦ Classical.choice (nonempty_localTorBounds s (leftInclusion g)
        (rightInclusion h) z)
      image := image
      image_eq := himage }
