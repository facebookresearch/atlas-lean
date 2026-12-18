/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QuantileProjection

/-!
# Tests for the quantile projection of a return-distribution function

* **Componentwise.** Each component of the projection is the quantile projection of that
  component.
* **Deterministic returns (boundary).** A deterministic return table, whose components are Dirac
  masses, is fixed by the projection, for every `N ≥ 1`.
* **No state–action pair (boundary).** With no states the projection is the unique
  return-distribution function.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.QuantileProjectionTest

open Cslib.Algorithms.Lean.MarkovDecision MathlibExt.Probability.QuantileProjection

example (η : ReturnDistribution Bool (Fin 3)) (s : Bool) (a : Fin 3) :
    η.quantileProjection 4 s a = quantileProj 4 (η s a) :=
  rfl

example (N : ℕ) [NeZero N] (r : ℕ → Bool → ℝ) :
    (ReturnDistribution.deterministic r).quantileProjection N =
      ReturnDistribution.deterministic r := by
  funext s a
  exact quantileProj_dirac rfl

example (η μ : ReturnDistribution Empty Unit) : η.quantileProjection 1 = μ :=
  funext fun s ↦ s.elim

end Cslib.Algorithms.Lean.MarkovDecision.QuantileProjectionTest
