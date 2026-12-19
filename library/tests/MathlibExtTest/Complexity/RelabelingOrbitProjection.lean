/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RelabelingOrbitProjection
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics Finset
open scoped BigOperators

example {G X : Type*} [Group G] [Fintype G] [Fintype X] [Nonempty X] [MulAction G X]
    (f h : X → ℝ) (inv : ∀ (g : G) x, h (g • x) = h x) :
    (𝔼 x, (f x - h x)^2) = (𝔼 x, (f x - 𝔼 g : G, f (g • x))^2) ↔
      h = fun x => 𝔼 g : G, f (g • x) :=
  ((relabeling_orbit_projection (G := G) f).2.1 h inv).2
