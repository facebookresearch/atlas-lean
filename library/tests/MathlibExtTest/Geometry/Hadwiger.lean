/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hadwiger

namespace MathlibExt.Geometry.HadwigerWanted.ConvexGeometry

-- The nonempty convention allows constant valuations, even in dimension zero.
example (c : ℝ) : (fun _ : ConvexBody (E 0) => c) ∈ valuations 0 :=
  ⟨continuous_const, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

example : Module.finrank ℝ (valuations 0) = 1 := hadwiger 0

-- The dimension formula also entails finite dimensionality, without an instance hypothesis.
example (n : ℕ) : FiniteDimensional ℝ (valuations n) :=
  Module.finite_of_finrank_eq_succ (hadwiger n)

end MathlibExt.Geometry.HadwigerWanted.ConvexGeometry
