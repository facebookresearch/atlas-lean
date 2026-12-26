/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.SimplePole

/-!
# The leading term at the second cusp of level eleven
-/

open MathlibExt.PartitionCongruences UpperHalfPlane Filter CongruenceSubgroup
open scoped Manifold Topology

example (f : ℍ → ℂ) (hd : MDiff f)
    (hg : ∀ γ ∈ Gamma0 11, ∀ z : ℍ, f (γ • z) = f z)
    (hi : Tendsto f atImInfty (𝓝 0))
    (ho : Tendsto (fun z ↦ seriesParam z * f (frickeArg 11 z)) atImInfty (𝓝 1)) : False :=
  one_ne_zero (simple_limit hg hd hi ho)
