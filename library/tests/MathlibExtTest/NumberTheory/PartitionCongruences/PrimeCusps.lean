/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PrimeCusps

/-!
# The zero branch and the two-cusp test at level eleven
-/

open MathlibExt.PartitionCongruences UpperHalfPlane Filter ModularGroup ModularForm
open CongruenceSubgroup
open scoped MatrixGroups Manifold Topology

example (z : ℍ) : frickeArg 11 z = frickeGL 11 • z :=
  fricke_matrix (by decide) z

example (z : ℍ) : frickeArg 11 (heckeUpperMatrix 11 0 • z) = S • z := by
  simpa using fricke_branch (p := 11) (by decide) 0 z

example (f : ℍ → ℂ) (hd : MDiff f)
    (hg : ∀ γ ∈ Gamma0 11, ∀ z : ℍ, f (γ • z) = f z)
    (hi : Tendsto f atImInfty (𝓝 0))
    (ho : Tendsto (fun z ↦ f (frickeArg 11 z)) atImInfty (𝓝 1)) : False := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [zero_of_two_cusps hg hd hi ho] at ho
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ho : (0 : ℂ) = 1)
