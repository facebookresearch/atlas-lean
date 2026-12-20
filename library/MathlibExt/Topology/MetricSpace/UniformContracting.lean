/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Uniform contraction families

For a nonempty closed subset `C` of a Banach space and a subset `Λ` of a second Banach space,
a family `K : Λ → C → C` uses the induced distance on `C`. The one-step bound itself needs
only the distance on the state space, not completeness or any structure on the parameters.
-/

@[expose] public section

open scoped NNReal

/-- A nonnegative real `θ` is a **uniform one-step contraction bound** for a family `K` of
self-maps of an extended metric space if `θ < 1` and every `K i` is Lipschitz with the same
constant `θ`. The strict bound is required even when the index type is empty.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§9.4, Theorem 9.11, (9.40), printed p. 268) (not read; unverified)][teschl2012ode]. -/
def UniformContractingWith {ι X : Type*} [EMetricSpace X] (θ : ℝ≥0) (K : ι → X → X) : Prop :=
  θ < 1 ∧ ∀ i, LipschitzWith θ (K i)
