/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Lower and upper semianalytic functions

Let `X` be a Polish space and `D ⊆ X` an analytic set. A function `f : D → [-∞, ∞]` is lower
semianalytic if each strict sublevel set `{x ∈ D | f x < c}` with `c` real is analytic as a subset
of `X`, and upper semianalytic if each strict superlevel set `{x ∈ D | c < f x}` is.

## Main definitions

* `MeasureTheory.LowerSemianalytic`: every strict sublevel set at a real level is analytic.
* `MeasureTheory.UpperSemianalytic`: every strict superlevel set at a real level is analytic.

## References

* D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
  Academic Press, 1978, Section 7.7, Definition 7.21.
* B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models",
  *The Annals of Applied Probability* 25(2):823–859, 2015, Section 1.1.
-/

@[expose] public section

namespace MeasureTheory

/-- **Lower semianalytic function.** Let `X` be a Polish space and `D ⊆ X` an analytic set. A
function `f : D → EReal`, with values in `[-∞, ∞]`, is lower semianalytic if for every real `c`
the strict sublevel set `{x ∈ D | f x < c}` is analytic as a subset of `X`: its image under the
inclusion of `D` in `X` is an `AnalyticSet`, that is, empty or a continuous image of `ℕ → ℕ`.

The hypotheses `_hX` (`X` is Polish) and `_hD` (`D` is analytic) are the setting of the
definition; its value does not use them, because `AnalyticSet` is defined in every topological
space.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978, Section 7.7, Definition 7.21, there for an analytic subset of a Borel
space. -/
def LowerSemianalytic {X : Type*} [TopologicalSpace X] [_hX : PolishSpace X] {D : Set X}
    (_hD : AnalyticSet D) (f : D → EReal) : Prop :=
  ∀ c : ℝ, AnalyticSet (Subtype.val '' {x : D | f x < (c : EReal)})

/-- **Upper semianalytic function.** Let `X` be a Polish space and `D ⊆ X` an analytic set. A
function `f : D → EReal`, with values in `[-∞, ∞]`, is upper semianalytic if for every real `c`
the strict superlevel set `{x ∈ D | c < f x}` is analytic as a subset of `X`: its image under the
inclusion of `D` in `X` is an `AnalyticSet`, that is, empty or a continuous image of `ℕ → ℕ`.

The hypotheses `_hX` (`X` is Polish) and `_hD` (`D` is analytic) are the setting of the
definition; its value does not use them, because `AnalyticSet` is defined in every topological
space.

Source: B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models",
*The Annals of Applied Probability* 25(2):823–859, 2015, Section 1.1, there for functions on a
whole Polish space. The definition on an analytic subset `D`, the superlevel counterpart of
Definition 7.21 of D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete
Time Case*, Academic Press, 1978, is formulated here. -/
def UpperSemianalytic {X : Type*} [TopologicalSpace X] [_hX : PolishSpace X] {D : Set X}
    (_hD : AnalyticSet D) (f : D → EReal) : Prop :=
  ∀ c : ℝ, AnalyticSet (Subtype.val '' {x : D | (c : EReal) < f x})

end MeasureTheory
