/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientDGOrdinary
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Evaluating the ordinary comparison on the small étale site of `Spec ℤ`

On the zero-differential complex of constant integers, evaluating the map for minus the identity
at the scalar `-1` recovers the identity, including in negative cochain degrees.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CochainComplex.HomComplex
open MathlibExt.AlgebraicGeometry.GeneralEtaleCoefficientModels
open MathlibExt.AlgebraicGeometry.GeneralEtaleDerivedEnhancements
open MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

private abbrev base := Spec (CommRingCat.of ℤ)

private def integers : CoefficientSheaves ℤ base :=
  let restrict := ModuleCat.restrictScalars.{1} (Int.castRingHom LargeInt)
  (sheafCompose base.smallEtaleTopology restrict).obj
    ((constantSheaf base.smallEtaleTopology (ModuleCat.{1} LargeInt)).obj
      (ModuleCat.of LargeInt LargeInt))

private def K : CoefficientComplexes ℤ base :=
  CochainComplex.of (fun _ => integers) (fun _ => 0) (fun _ => by simp)

private abbrev comparison := native_coefficient_dg_ordinary ℤ base

example (i : ℤ) :
    let φ := comparison.ordinary.homEquiv (-𝟙 K) ≫
      eqToHom (congrArg (fun E => E.Hom K K) comparison.enrichment_normalization)
    ((φ.f 0).hom (comparison.unit_zero.inv.hom (-1)) : Cochain K K 0).v i i (add_zero i) =
      𝟙 (K.X i) := by
  let linear := coefficientLinear ℤ base
  calc
    _ = ((-1 : LargeInt) • Cochain.ofHom (-𝟙 K)).v i i (add_zero i) :=
      congrArg (fun z : Cochain K K 0 => z.v i i (add_zero i))
        (comparison.unit_normalization K K (-𝟙 K) (-1))
    _ = _ := by simp
