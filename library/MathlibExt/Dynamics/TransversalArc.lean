/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PoincareBendixson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Restrict
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Transversal arcs for a planar vector field

A transversal arc for a vector field `f` on an open set `M` of the plane is a smooth embedded arc in
`M`, parametrized by an open interval, that `f` crosses at every point: the velocity of the arc and
the value of `f` are linearly independent along the whole arc. The arc is ordered by its parameter.

## Main definitions

* `MathlibExt.Dynamics.TransversalArc`: a transversal arc for a vector field `f` in a set `M` of
  the plane, given by its parameter interval and its parametrization.
* `MathlibExt.Dynamics.TransversalArc.Precedes`: the order along a transversal arc induced by the
  interval parameter.

## Basic properties

* `TransversalArc.precedes_apply_iff`: for parameters `r` and `r'` of the interval, `s r` comes
  before `s r'` exactly when `r ≤ r'`.

## Implementation notes

The plane is `MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.Plane`, the Euclidean space
`EuclideanSpace ℝ (Fin 2)`, whose coordinates `v 0` and `v 1` are the two components of a vector
`v`. The vector field is a function `f` on the whole plane; only its values on the arc enter the
definition, and neither the openness of `M` nor the regularity of `f` is used by it. An open
interval is a nonempty open order-connected set of real numbers, bounded or not. Smoothness is
`ContDiffOn ℝ ∞`, and being homeomorphic onto the image is `Topology.IsEmbedding` of the
restriction of the parametrization to the interval, the image carrying the subspace topology.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.3, pp. 220–221)
  (not read; unverified)][teschl2012ode]
-/

@[expose] public section

open Set Topology
open scoped ContDiff
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

namespace MathlibExt.Dynamics

/-- **Transversal arcs for a planar vector field.** Let $M \subseteq \mathbb R^2$ be open and let
$f : M \to \mathbb R^2$ be a $C^1$ vector field. A *transversal arc* is the image $\Sigma \subset M$
of a smooth parametrization $s = (s_1, s_2)$ of an open interval $I$, homeomorphic onto its image
and with nonvanishing velocity, such that for every parameter value $r$ the field
$f = (f_1, f_2)$ satisfies

$$s'_1(r) f_2(s(r)) - s'_2(r) f_1(s(r)) \ne 0.$$

The order along $\Sigma$ is the one induced by the interval parameter. Here the arc is given by
$I$ and $s$, and $\Sigma = s(I)$; the field is a function on the whole plane, of which only the
values on $\Sigma$ matter.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.3,
pp. 220–221) (not read; unverified)][teschl2012ode]. -/
structure TransversalArc (M : Set Plane) (f : Plane → Plane) where
  /-- The parameter interval. -/
  I : Set ℝ
  isOpen_I : IsOpen I
  ordConnected_I : I.OrdConnected
  nonempty_I : I.Nonempty
  /-- The parametrization of the arc. -/
  s : ℝ → Plane
  contDiffOn_s : ContDiffOn ℝ ∞ s I
  isEmbedding_s : IsEmbedding (I.domRestrict s)
  deriv_s_ne_zero : ∀ r ∈ I, deriv s r ≠ 0
  image_s_subset : s '' I ⊆ M
  transversal : ∀ r ∈ I, deriv s r 0 * f (s r) 1 - deriv s r 1 * f (s r) 0 ≠ 0

namespace TransversalArc

variable {M : Set Plane} {f : Plane → Plane}

/-- **Order along a transversal arc.** Let $\Sigma = s(I)$ be a transversal arc parametrized by
$s$ on the open interval $I$. A point $x$ comes before a point $y$ along $\Sigma$ when $x = s(r)$
and $y = s(r')$ for parameters $r \le r'$ in $I$; this is the order on $\Sigma$ induced by the
interval parameter. -/
def Precedes (γ : TransversalArc M f) (x y : Plane) : Prop :=
  ∃ r ∈ γ.I, ∃ r' ∈ γ.I, γ.s r = x ∧ γ.s r' = y ∧ r ≤ r'

-- The parametrization of a transversal arc is injective on its interval.
theorem injOn_s (γ : TransversalArc M f) : InjOn γ.s γ.I := by
  intro r hr r' hr' h
  have := γ.isEmbedding_s.injective (a₁ := ⟨r, hr⟩) (a₂ := ⟨r', hr'⟩) (by simpa using h)
  exact congrArg Subtype.val this

-- For parameters `r` and `r'` of the interval, `s r` comes before `s r'` exactly when `r ≤ r'`.
theorem precedes_apply_iff (γ : TransversalArc M f) {r r' : ℝ} (hr : r ∈ γ.I) (hr' : r' ∈ γ.I) :
    γ.Precedes (γ.s r) (γ.s r') ↔ r ≤ r' := by
  constructor
  · rintro ⟨a, ha, b, hb, hra, hrb, hab⟩
    rw [γ.injOn_s ha hr hra, γ.injOn_s hb hr' hrb] at hab
    exact hab
  · exact fun h => ⟨r, hr, r', hr', rfl, rfl, h⟩

end TransversalArc

end MathlibExt.Dynamics
