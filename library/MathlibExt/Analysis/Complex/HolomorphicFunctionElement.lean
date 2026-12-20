/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Holomorphic function elements

A function element for analytic continuation specifies both a disc and a function on that disc.
-/

@[expose] public section

namespace MetaMathlibExt

/-- `IsHolomorphicFunctionElement U D f` means that $U$ is open in $\mathbb C$ and $(f,D)$ is
a function element in $U$: the open disc $D$ has positive radius, lies in $U$, and the map
$f : D \to \mathbb C$ is complex differentiable at every point of $D$. The witness `F` for
`DifferentiableOn` agrees with `f` on `D` and has no conditions outside `D`.

Source: [R. B. Ash and W. P. Novinger, *Complex Variables* (2nd ed., Definitions 4.9.6, first
paragraph, p. 41; Definitions 1.2.2, p. 3; Definition 1.3.1, p. 4; §1.4, Convention,
p. 6) (not read; unverified)][ashNovinger2004complex]. -/
def IsHolomorphicFunctionElement (U D : Set ℂ) (f : D → ℂ) : Prop :=
  IsOpen U ∧ D ⊆ U ∧ (∃ (c : ℂ) (r : ℝ), 0 < r ∧ D = Metric.ball c r) ∧
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ ∀ z : D, F z = f z

end MetaMathlibExt

end
