/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.StalkCriterion

/-!
# Testing comparison with the identity replacement

At a point where the given complex has K-projective stalk, use the
identity as the local comparison and the identity on graded terms.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

universe u

example {X Y : Scheme.{u}} (i : X ⟶ Y) (x : X) (P : Cochains Y)
    [CochainComplex.IsKProjective (((stalk (i x)).mapHomologicalComplex _).obj P)] :
    StalkComparison i P P (fun _ => 𝟙 _) x := by
  refine ⟨_, 𝟙 _, inferInstance, inferInstance, ?_⟩
  intro j
  simp
  infer_instance
