/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic

/-!
# Lyapunov stability relative to a set of initial states

For an autonomous equation `x' = f(x)` on a real normed space, stability of a point with respect to
the solutions on `[0, ∞)` that start in a given set. A model whose states form a subset of the
space, such as a simplex of population fractions, takes that subset as the set of initial states.

## Main definitions

* `IsForwardIntegralCurve f z`: `z` is an integral curve of `f` on `[0, ∞)`.
* `IsLyapunovStableIn f D e`: solutions that start in `D` close to `e` stay close to `e`.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Solution on the nonnegative half-line.** The curve `z` is an integral curve of the autonomous
vector field `f` on `[0, ∞)`; the derivative at time `0` is taken from the right. -/
def IsForwardIntegralCurve (f : E → E) (z : ℝ → E) : Prop :=
  IsIntegralCurveOn z (fun _ => f) (Set.Ici 0)

/-- **Lyapunov stability relative to a set.** For every `ε > 0` there is `δ > 0` such that every
solution of `x' = f(x)` on `[0, ∞)` that starts in `D` at distance less than `δ` from `e` stays at
distance less than `ε` from `e`. The definition requires neither that `e` lies in `D` nor that `e`
is an equilibrium. -/
def IsLyapunovStableIn (f : E → E) (D : Set E) (e : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → E, IsForwardIntegralCurve f z → z 0 ∈ D → dist (z 0) e < δ →
    ∀ t, 0 ≤ t → dist (z t) e < ε

end MathlibExt.Analysis.ODE
