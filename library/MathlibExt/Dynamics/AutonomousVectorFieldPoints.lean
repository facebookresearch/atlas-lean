/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fixed and regular points of an autonomous vector field

A point of the domain of a vector field on $\mathbb{R}^n$ is fixed, an equilibrium, where the
field vanishes, and regular where it does not.

## Main definitions

* `MathlibExt.Dynamics.AutonomousVectorField.IsFixedPoint`: the field vanishes at the point.
* `MathlibExt.Dynamics.AutonomousVectorField.IsRegularPoint`: the point is not fixed.

## Implementation notes

The domain is a set `M` of `EuclideanSpace ℝ (Fin n)`, a point of it is an element `p : M`, and
the field is a map on the whole space, as in Mathlib's `ContDiffOn`. Neither definition uses that
`M` is open or that the field is continuously differentiable. For `n = 2` the space is
`MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.Plane`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, p. 190 (not read;
  unverified); §7.3, p. 221 (not read; unverified))][teschl2012ode]
-/

@[expose] public section

namespace MathlibExt.Dynamics.AutonomousVectorField

variable {n : ℕ}

/-- **Fixed and regular points of an autonomous vector field.** Let $M \subseteq \mathbb{R}^n$ be
open and let $f$ be a $C^1$ vector field on $M$. A point $p \in M$ is *fixed*, or an equilibrium,
if $f(p) = 0$, and *regular* if $f(p) \ne 0$, that is, if it is not fixed. The definition applies
to every set $M \subseteq \mathbb{R}^n$ and every map $f : \mathbb{R}^n \to \mathbb{R}^n$, of which
only the values on $M$ matter: it uses neither that $M$ is open nor that $f$ is $C^1$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, p. 190, the
definition preceding Lemma 6.2 (not read; unverified); §7.3, p. 221 (not read;
unverified))][teschl2012ode]. -/
def IsFixedPoint (M : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : M) : Prop :=
  f p = 0

-- A regular point is a point of `M` that is not fixed; the docstring of `IsFixedPoint` states it.
@[nolint docBlame]
def IsRegularPoint (M : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : M) : Prop :=
  ¬ IsFixedPoint M f p

end MathlibExt.Dynamics.AutonomousVectorField
