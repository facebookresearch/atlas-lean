/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local Lipschitz control in the state of a scalar field, uniform in time

For a scalar field `f : ℝ → ℝ → ℝ` with time–state domain `U ⊆ ℝ × ℝ`, this file defines

* `IsLocallyLipschitzInState f U`: every compact `K ⊆ U` has a constant `L ≥ 0` with
  `|f t u - f t v| ≤ L * |u - v|` whenever `(t, u)` and `(t, v)` lie in `K`.

## Implementation notes

The plane `ℝ²` is written as `ℝ × ℝ`, whose product topology is that of the Euclidean plane, so
its compact subsets are the same; the field is curried, `f t x`, and only its values on `U` matter.
A compact `K ⊆ U` may be `U` itself when `U` is compact. Only two states at the same time are
compared, so nothing is asked of the dependence of `f` on time.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Local Lipschitz control in the scalar state, uniform in time.** For a real scalar field
$f(t, x)$ with time–state domain $U \subseteq \mathbb{R}^2$, whose values outside $U$ play no
role, $f$ has local Lipschitz control in the state, uniform in time, when every compact
$K \subseteq U$ has a real constant $L_K \ge 0$ with

$$|f(t, u) - f(t, v)| \le L_K\, |u - v| \quad \text{whenever } (t, u), (t, v) \in K.$$

Only two states at the same time are compared, and the constant may depend on $K$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§1.5, (1.69),
p. 27)][teschl2012ode], where the supremum of these difference quotients over each compact subset
of $f$'s domain is asked to be finite; here the domain is a set of pairs in
$\mathbb{R} \times \mathbb{R}$ and the supremum is replaced by a constant bounding them. -/
def IsLocallyLipschitzInState (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ L : ℝ, 0 ≤ L ∧
    ∀ t u v, (t, u) ∈ K → (t, v) ∈ K → |f t u - f t v| ≤ L * |u - v|

end MathlibExt.Analysis.ODE
