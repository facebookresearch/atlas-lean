/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Inner and outer sign conditions for an odd damping function

For the planar equations `x' = y - f x`, `y' = -x`, the sign and symmetry assumptions of the
periodic-orbit test ask that `f` be odd, negative just to the right of `0` up to a first zero `α`,
positive beyond a zero `β ≥ α`, and bounded away from `0` at `+∞` in the sense of the lower limit.
The extra assumption for uniqueness takes `β = α` and asks `f` to be increasing beyond `α`.

## Main definitions

* `MathlibExt.Dynamics.SatisfiesSignConditions`: the sign and symmetry assumptions.
* `MathlibExt.Dynamics.SatisfiesMonotonicityCondition`: those assumptions with `β = α`, together
  with the extra monotonicity assumption for uniqueness.

## Basic properties

* `SatisfiesMonotonicityCondition.satisfiesSignConditions`: the assumptions for uniqueness include
  the sign and symmetry assumptions.

## Implementation notes

The lower limit `liminf_{x → +∞} f x` is taken in the extended reals `EReal`, so it exists for
every `f`; it is positive exactly when `f x` stays above some positive constant for all large `x`.
Being increasing on `x > α` is read as being non-decreasing there (`MonotoneOn f (Set.Ioi α)`).
The equations ask `f` to be continuously differentiable; the conditions themselves do not use it,
and the definitions do not include it.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, p. 188; §7.2,
  p. 216) (not read; unverified)][teschl2012ode]
-/

@[expose] public section

open Filter

namespace MathlibExt.Dynamics

/-- **Inner and outer sign conditions.** Consider the planar equations $x' = y - f(x)$ and
$y' = -x$, with $f : \mathbb R \to \mathbb R$ continuously differentiable. The sign and symmetry
assumptions for the periodic-orbit test are: $f$ is odd, $f(-x) = -f(x)$; for some
$0 < \alpha \le \beta$, $f(\alpha) = f(\beta) = 0$, $f(x) < 0$ on $0 < x < \alpha$, and $f(x) > 0$
on $x > \beta$; and $\liminf_{x \to +\infty} f(x) > 0$, the lower limit being taken in the extended
reals. The extra monotonicity assumption for uniqueness is that $f$ is increasing on $x > \alpha$,
with $\beta = \alpha$; here increasing is read as non-decreasing. Without that assumption no
monotonicity or sign on $(\alpha, \beta)$ is imposed. This definition is the sign and symmetry
assumptions; it does not ask $f$ to be continuously differentiable.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, p. 188;
§7.2, p. 216) (not read; unverified)][teschl2012ode]. -/
def SatisfiesSignConditions (f : ℝ → ℝ) : Prop :=
  (∀ x, f (-x) = -f x) ∧
    (∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ f α = 0 ∧ f β = 0 ∧ (∀ x, 0 < x → x < α → f x < 0) ∧
      ∀ x, β < x → 0 < f x) ∧
    0 < liminf (fun x => (f x : EReal)) atTop

-- The sign and symmetry assumptions with `β = α`, together with the extra monotonicity assumption
-- for uniqueness: `f` is increasing (non-decreasing) on `x > α`.
@[nolint docBlame]
def SatisfiesMonotonicityCondition (f : ℝ → ℝ) : Prop :=
  (∀ x, f (-x) = -f x) ∧
    (∃ α : ℝ, 0 < α ∧ f α = 0 ∧ (∀ x, 0 < x → x < α → f x < 0) ∧ (∀ x, α < x → 0 < f x) ∧
      MonotoneOn f (Set.Ioi α)) ∧
    0 < liminf (fun x => (f x : EReal)) atTop

-- The assumptions for uniqueness include the sign and symmetry assumptions, with `β = α`.
theorem SatisfiesMonotonicityCondition.satisfiesSignConditions {f : ℝ → ℝ}
    (h : SatisfiesMonotonicityCondition f) : SatisfiesSignConditions f := by
  obtain ⟨hodd, ⟨α, hα, hfα, hneg, hpos, -⟩, hlim⟩ := h
  exact ⟨hodd, ⟨α, α, hα, le_rfl, hfα, hfα, hneg, hpos⟩, hlim⟩

end MathlibExt.Dynamics
