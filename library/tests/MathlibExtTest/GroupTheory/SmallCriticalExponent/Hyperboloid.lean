/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Hyperboloid

open MathlibExt.Hyperbolic MathlibExt.OrbitPotential

example : IsFreeGroup Unit := by
  have : IsIsometricSMul Unit (Hyperboloid 0) := ⟨fun _ => isometry_id⟩
  apply isFreeGroup_of_summable (G := Unit) (Hyperboloid.origin 0)
  exact Summable.of_finite
