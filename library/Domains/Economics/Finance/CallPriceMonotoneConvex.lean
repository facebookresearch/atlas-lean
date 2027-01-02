/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.OptionPayoffs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import MathlibExt.Analysis.Convex.FinsetSum

/-!
# Call prices are decreasing and convex in strike

Under a common positive pricing functional (nonnegative state prices `ψ`), the call
price `C(K) = ∑ ω, ψ ω * europeanCallPayoff (S ω) K` is decreasing (antitone) and
convex in the strike `K`: each summand is a nonnegative multiple of the convex payoff
`K ↦ europeanCallPayoff (S ω) K`. The payoff is the landed
`OptionPayoffs.europeanCallPayoff`.

## Main results

* `callPrice`: the state-price-weighted call price at a strike.
* `antitone_callPrice`: the call price decreases in strike.
* `convexOn_callPrice`: the call price is convex in strike.

## References

* J. C. Hull, *Options, Futures, and Other Derivatives*, Chapter 10 (properties of
  stock options: call prices decrease and are convex in the strike price).
-/

@[expose] public section

namespace MathlibExt.Probability.Finance.CallPriceMonotoneConvex

open Finset
open MathlibExt.Analysis.Convex.FinsetSum
open MathlibExt.Probability.Finance.OptionPayoffs

/-- Call price at strike `K` under the state prices `ψ` and terminal underlying values `S`:
`C(K) = ∑ ω, ψ ω * europeanCallPayoff (S ω) K` (source clause: "call price =
state-price-weighted call payoff"). `ψ ω` is the state price of state `ω`; `S ω` is the
terminal underlying value in state `ω`. The payoff is the landed
`OptionPayoffs.europeanCallPayoff`, not a re-encoding of `max (S - K) 0`. -/
noncomputable def callPrice {Ω : Type*} [Fintype Ω] (ψ S : Ω → ℝ) (K : ℝ) : ℝ :=
  ∑ ω, ψ ω * europeanCallPayoff (S ω) K

/-- **Call prices decrease in strike.** With nonnegative state prices, a higher strike gives
a weakly lower call price (Atlas roadmap FI11.T04, monotonicity half). -/
theorem antitone_callPrice {Ω : Type*} [Fintype Ω] {ψ S : Ω → ℝ}
    (hψ : ∀ ω, 0 ≤ ψ ω) :
    Antitone (callPrice ψ S) := by
  intro a b hab
  simp only [callPrice, europeanCallPayoff]
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hψ ω)
  apply max_le_max
  · exact sub_le_sub_left hab _
  · exact le_rfl

/-- **Call prices are convex in strike.** With nonnegative state prices, the call price is a
convex function of the strike on the whole real line (Atlas roadmap FI11.T04, convexity
half). Reuse: each summand is a nonnegative multiple of `K ↦ europeanCallPayoff (S ω) K`,
the max of an affine function and `0` (`ConvexOn.sup`, after unfolding
`europeanCallPayoff`); the sum of convex functions is convex. Do not
reprove `ConvexOn.sup`, `ConvexOn.smul`, or `ConvexOn.add`. -/
theorem convexOn_callPrice {Ω : Type*} [Fintype Ω] {ψ S : Ω → ℝ}
    (hψ : ∀ ω, 0 ≤ ψ ω) :
    ConvexOn ℝ Set.univ (callPrice ψ S) := by
  refine convexOn_finset_sum convex_univ Finset.univ fun ω _ => ConvexOn.smul (hψ ω) ?_
  exact ((convexOn_const (S ω) convex_univ).sub (concaveOn_id convex_univ)).sup
    (convexOn_const 0 convex_univ)

end MathlibExt.Probability.Finance.CallPriceMonotoneConvex
