/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import MathlibExt.AlgebraicGeometry.IdealSheaf.GenericFibreClosure

/-!
# Flat base change of scheme-theoretic images

Factor the morphism through its image before base change. The first leg stays
schematically dominant, so only the closed immersion contributes to the kernel.
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The scheme-theoretic image of a quasi-compact morphism `g` commutes with flat
base change along `f`. The base change morphism need not be quasi-compact. -/
public theorem ker_pullback_fst_of_flat {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
    [Flat f] [QuasiCompact g] : (pullback.fst f g).ker = g.ker.comap f := by
  let p := pullback.snd f g.imageι
  have : Flat p := by unfold p; infer_instance
  have h : IsPullback (pullback.fst p g.toImage ≫ pullback.fst f g.imageι)
      (pullback.snd p g.toImage) f g := by
    have h' := (IsPullback.of_hasPullback p g.toImage).paste_horiz
      (IsPullback.of_hasPullback f g.imageι)
    rwa [toImage_imageι] at h'
  rw [← ker_comp_of_isIso h.isoPullback.hom (pullback.fst f g), h.isoPullback_hom_fst,
    ker_comp, (pullback.fst p g.toImage).ker_eq_bot, IdealSheafData.map_bot]
  rfl

end AlgebraicGeometry.Scheme.Hom
