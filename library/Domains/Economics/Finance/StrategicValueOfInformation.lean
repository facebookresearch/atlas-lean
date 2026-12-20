/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.TwoStateOfferPayoffs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Information can harm a seller when the buyer responds to it

A buyer who does not know the state may offer a fixed price of $3/2$ for an asset worth
$\theta$ to the seller and $\theta+1$ to the buyer, where $\theta$ is either $0$ or $2$ with
equal probability. The buyer offers and the seller accepts in the unique sequential
equilibrium without seller information. When the seller's observation of $\theta$ is common
knowledge, she would accept only in state $0$, and the buyer makes no offer in the unique
sequential equilibrium. The seller's expected wealth decreases from $3/2$ to $1$. The seller's
acceptance strategy is optimal conditional on an offer even when there is no offer in equilibrium.

The comparison changes the buyer's equilibrium behavior, so it does not satisfy the fixed
decision problem behind `MathlibExt.Economics.Finance.ValueOfInformation.evpi_nonneg`.
In that single-agent comparison, the informed agent can still use a fixed action, which is
sufficient, not necessary, for nonnegative value of information.

## References

* ATLAS roadmap, *Information can harm a seller when the buyer responds to it*, the opening
  two-state example and its off-path belief convention. No external source is followed.
-/

public section

namespace MathlibExt.Economics.Finance.ValueOfInformation

open Set

local notation "I" => Icc (0 : ℝ) 1

/-- **Information can harm a seller when the buyer responds to it.** The seller initially owns
an asset worth $\theta\in\{0,2\}$ to her and $\theta+1$ to the buyer, with equal state
probabilities. The buyer has no signal and offers at price $3/2$ with probability `q`, the same
in both states. For every positive offer probability `r` in $[0,1]$, the uninformed seller's
Bayes posterior probability of state $2$ given an offer is $(r/2)/(r/2+r/2)=1/2$; the same
belief is used off path at `q = 0`, as it is constant under positive trembles.

Each probability lies in $[0,1]$. Sequential rationality here means that the buyer maximizes
expected payoff given the seller's acceptance probabilities, and the seller maximizes
conditional wealth given an offer, even off path. With an uninformed seller who accepts with
probability `a`, the unique equilibrium has `q = 1` and `a = 1`. When it is common knowledge
that the seller knows the state, the unique equilibrium has `q = 0`, low-state acceptance
`a₀ = 1`, and high-state acceptance `a₂ = 0`. Keeping the asset when there is no trade gives
prior expected seller wealth $3/2$ in the first equilibrium and $1$ in the second, so free
information strictly harms the seller in this example.

Source: ATLAS roadmap, *Information can harm a seller when the buyer responds to it*, opening
 two-state example. -/
theorem seller_information_can_harm :
    (∀ r ∈ Ioc (0 : ℝ) 1, (r / 2) / (r / 2 + r / 2) = 1 / 2) ∧
    (∀ q ∈ I, ∀ a ∈ I,
      (IsMaxOn (fun x => x * buyerOfferGain a a) I q ∧
        IsMaxOn (fun x => sellerTradeWealth (1 / 2) x x) I a) ↔ q = 1 ∧ a = 1) ∧
    (∀ q ∈ I, ∀ a₀ ∈ I, ∀ a₂ ∈ I,
      (IsMaxOn (fun x => x * buyerOfferGain a₀ a₂) I q ∧
        IsMaxOn (fun x => sellerTradeWealth 0 x 0) I a₀ ∧
        IsMaxOn (fun x => sellerTradeWealth 1 0 x) I a₂) ↔ q = 0 ∧ a₀ = 1 ∧ a₂ = 0) ∧
    sellerTradeWealth (1 / 2) (1 * 1) (1 * 1) = 3 / 2 ∧
    sellerTradeWealth (1 / 2) (0 * 1) (0 * 0) = 1 ∧ (1 : ℝ) < 3 / 2 := by
  have hzero : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have hone : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [div_eq_iff (by linarith [hr.1])]
    linarith
  · intro q hq a ha
    simp only [isMaxOn_iff, buyerOfferGain_eq, sellerTradeWealth_eq]
    constructor
    · rintro ⟨hbuyer, hseller⟩
      have ha' : a = 1 := le_antisymm ha.2 (by linarith [hseller 1 hone])
      subst a
      exact ⟨le_antisymm hq.2 (by linarith [hbuyer 1 hone]), rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun x hx => by linarith [hx.2], fun x hx => by linarith [hx.2]⟩
  · intro q hq a₀ ha₀ a₂ ha₂
    simp only [isMaxOn_iff, buyerOfferGain_eq, sellerTradeWealth_eq]
    constructor
    · rintro ⟨hbuyer, hlow, hhigh⟩
      have ha₀' : a₀ = 1 := le_antisymm ha₀.2 (by linarith [hlow 1 hone])
      have ha₂' : a₂ = 0 := le_antisymm (by linarith [hhigh 0 hzero]) ha₂.1
      subst a₀ a₂
      exact ⟨le_antisymm (by linarith [hbuyer 0 hzero]) hq.1, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨fun x hx => by linarith [hx.1], fun x hx => by linarith [hx.2],
        fun x hx => by linarith [hx.1]⟩
  · norm_num [sellerTradeWealth_eq]

end MathlibExt.Economics.Finance.ValueOfInformation
