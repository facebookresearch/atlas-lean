/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Extended-real subharmonic functions on an open plane set

A function $u$ on an open set $U \subseteq \mathbb{C}$ with values in $[-\infty, \infty)$ is
subharmonic if it is upper semicontinuous and lies below every harmonic majorant on closed discs
in $U$.

## Main definitions

* `MathlibExt.Analysis.Complex.IsSubharmonicOn`: subharmonicity of an extended-real function.

## Implementation notes

The function is `u : ℂ → EReal`, and only its values on `U` are used. Its values on `U` lie in
$[-\infty, \infty)$: `u z ≠ ⊤` for `z ∈ U`. As in `Complex.IsContinuousSubharmonicOn`, the
definition includes that `U` is open, and upper semicontinuity is `UpperSemicontinuousOn u U`, which
on an open set is the limit superior condition at each point. Discs, harmonicity and continuity
follow it too: a closed disc `Metric.closedBall c R` with `0 < R`, a function harmonic on the open
disc (`InnerProductSpace.HarmonicOnNhd`) and continuous on the closed disc. A function that is
continuous subharmonic in the sense of `Complex.IsContinuousSubharmonicOn`, viewed in `EReal`, is
subharmonic in this sense.
Main's `MathlibExt.Analysis.ScottishBook184Wanted.IsSubharmonic` is another variant: it takes real
functions on the whole plane `ℝ × ℝ` and asks for the sub-mean-value inequality on every circle,
reading a nonintegrable circle average as `0`, so the two definitions do not duplicate each other.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§7.4.1, the
  definition of upper semicontinuity and Definition 7.4.1, pp. 187–188)
  (not read; unverified)][lebl2026gcca]
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex

/-- **Extended-real subharmonic comparison on an open plane set.** Let $U \subseteq \mathbb{C}$ be
open. A function $u : U \to [-\infty, \infty)$ is subharmonic if it is upper semicontinuous and
satisfies the following comparison. For each closed disc $\overline{D} \subseteq U$ and each real
function $h$ continuous on $\overline{D}$ and harmonic on $D$, the inequality $u \le h$ on
$\partial D$ implies $u \le h$ on $D$. At every $z \in U$, the limit superior of $u$ along points
approaching $z$ must be at most $u(z)$. The value $-\infty$ is allowed; $+\infty$ is not.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§7.4.1, the
definition of upper semicontinuity and Definition 7.4.1, pp. 187–188)
(not read; unverified)][lebl2026gcca]. -/
def IsSubharmonicOn (u : ℂ → EReal) (U : Set ℂ) : Prop :=
  IsOpen U ∧ (∀ z ∈ U, u z ≠ ⊤) ∧ UpperSemicontinuousOn u U ∧
    ∀ (c : ℂ) (R : ℝ) (h : ℂ → ℝ), 0 < R →
      Metric.closedBall c R ⊆ U →
      InnerProductSpace.HarmonicOnNhd h (Metric.ball c R) →
      ContinuousOn h (Metric.closedBall c R) →
      (∀ ζ ∈ Metric.sphere c R, u ζ ≤ h ζ) →
      ∀ z ∈ Metric.ball c R, u z ≤ h z

end MathlibExt.Analysis.Complex
