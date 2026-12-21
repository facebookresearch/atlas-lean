/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesianGame

/-!
# Conditional utility times the type marginal

In a finite Bayesian game with positive type marginals, conditional utility times the
marginal mass is the joint-prior-weighted utility sum over the profiles with that type.
-/

public section

open scoped BigOperators

namespace MathlibExt.GameTheory.BayesianGame

/-- **Recovering the unnormalized interim utility.** In a finite Bayesian game, multiply the
conditional expected utility of player `i` at type `t` under plan `s` by the positive marginal
probability of `t`. The result sums the utility weighted by the joint prior over all profiles
with `θ i = t`. -/
theorem condInterim_mul_marginal_eq_sum {ι : Type*} {Θ X : ι → Type*} [DecidableEq ι]
    [Fintype ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (X i)]
    (B : BayesianGame ι Θ X) (s : ∀ i, Θ i → X i) (i : ι) (t : Θ i) :
    B.condInterim s i t * B.marginal i t =
      ∑ θ ∈ Finset.univ.filter (fun θ : ∀ j, Θ j ↦ θ i = t),
        B.prior θ * B.utility i θ (fun j ↦ s j (θ j)) := by
  rw [B.condInterim_eq, div_mul_cancel₀ _ (ne_of_gt (B.marginal_pos i t))]
  rfl

end MathlibExt.GameTheory.BayesianGame
