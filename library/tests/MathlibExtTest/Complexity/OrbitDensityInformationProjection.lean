/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrbitDensityInformationProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {G X : Type*} [Group G] [Fintype G] [Fintype X] [Nonempty X] [MulAction G X]
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (mass : (𝔼 x, p x) = 1) :
    let m := fun x => 𝔼 g : G, p (g • x)
    (𝔼 x, p x*(log (p x)-log (m x))) ≤ (𝔼 x, p x*log (p x)) := by
  intro m
  have h := orbit_density_information_projection (G := G) p hp mass
  have le := (h.2.2 (fun _ => 1) ⟨by simp,by simp,by simp⟩).2.1
  simpa [m] using le
