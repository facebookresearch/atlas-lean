/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.HousingMarket

/-!
# Improvements for an agent in a housing market

In a Shapley–Scarf housing market, a profile of preferences is an improvement for an agent $i$
when it keeps $i$'s preference and, for every other agent $j$, keeps $j$'s ranking of the houses
other than $i$'s and never moves $i$'s house below a house acceptable to $j$ that it was above.

## Main definitions

* `HousingMarket.IsImprovementFor`: a profile of strict total orders on the houses is an
  improvement for an agent with respect to the market's preferences.

Two undocumented lemmas, with comments: the market's own preferences are an improvement for every
agent, and an improvement keeps the other houses' acceptability.

## Implementation notes

* As in `HousingMarket`, houses form their own type, and the endowment identifies each agent with
  the house it owns, so the source's object $i$ is the house $e(i)$ of agent $i$.
* Preferences are strict total orders on all houses, as in `HousingMarket`. The source states the
  definition for weak preferences: the indifference part of its second clause is vacuous here.
  Its third clause concerns pairs of houses acceptable to $j$; here it concerns all pairs of
  houses other than $e(i)$, so every improvement here is one in the source's sense.
* The improved market is the market with the same endowment and the new preferences,
  `{ M with pref := pref' }`.

## References

* P. Biró, F. Klijn, X. Klimentova and A. Viana, *Shapley–Scarf housing markets: respecting
  improvement, integer programming, and kidney exchange*, arXiv:2102.00167v1 (January 2021), the
  version read, with its numbering: Section 2 (p. 6, acceptability) and Section 3 (p. 13, the
  definition of an improvement). Published in Mathematics of Operations Research 49 (2024),
  1938–1972 (not read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching

namespace HousingMarket

variable {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)

/-- **Improvements for an agent in a housing market.** Consider a Shapley–Scarf housing market
with a finite nonempty set $A$ of agents, a set $H$ of houses, the endowment $e : A \to H$, a
bijection that gives each agent the house it owns, and for each agent $j$ a strict total order
$\succ_j$ on $H$, its preference. A house $k$ is acceptable to $j$ under $\succ_j$ if $k = e(j)$
or $k \succ_j e(j)$. For another profile $\tilde\succ = (\tilde\succ_j)_{j \in A}$ of strict
total orders on $H$ and an agent $i \in A$, $\tilde\succ$ is an improvement for $i$ with respect
to $\succ$ if:

1. $\tilde\succ_i = \succ_i$;
2. for every agent $j \ne i$ and every house $k$ acceptable to $j$ under $\succ_j$,
   $e(i) \succ_j k$ implies $e(i) \mathrel{\tilde\succ_j} k$;
3. for every agent $j \ne i$ and all houses $k, l \ne e(i)$, $k \succ_j l$ if and only if
   $k \mathrel{\tilde\succ_j} l$.

Source: introduced here, for the definition of an improvement in Section 3 (p. 13) of
P. Biró, F. Klijn, X. Klimentova and A. Viana, *Shapley–Scarf housing markets: respecting
improvement, integer programming, and kidney exchange*, arXiv:2102.00167v1 (January 2021, the
version read; published in Mathematics of Operations Research 49 (2024), 1938–1972, not read),
which is stated there for at least two agents with weak preferences, with its third clause for
the pairs of houses acceptable to $j$; here preferences are strict total orders on all houses, so
the indifference part of its second clause is vacuous, and the third clause is required for all
pairs of houses other than $e(i)$. -/
def IsImprovementFor (pref' : A → Order.StrictTotalOrder H) (i : A) : Prop :=
  pref' i = M.pref i ∧
    (∀ j, j ≠ i → ∀ k, (k = M.endowment j ∨ (M.pref j).lt k (M.endowment j)) →
      (M.pref j).lt (M.endowment i) k → (pref' j).lt (M.endowment i) k) ∧
    ∀ j, j ≠ i → ∀ k l, k ≠ M.endowment i → l ≠ M.endowment i →
      ((M.pref j).lt k l ↔ (pref' j).lt k l)

-- The market's own preferences are an improvement for every agent: they change no preference.
theorem isImprovementFor_self (i : A) : M.IsImprovementFor M.pref i :=
  ⟨rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ _ => Iff.rfl⟩

variable {M}

-- Under an improvement for `i`, a house other than `i`'s is acceptable to another agent `j` after
-- the change exactly when it was before.
theorem IsImprovementFor.acceptable_iff {pref' : A → Order.StrictTotalOrder H} {i : A}
    (h : M.IsImprovementFor pref' i) {j : A} (hj : j ≠ i) {k : H} (hk : k ≠ M.endowment i) :
    (k = M.endowment j ∨ (pref' j).lt k (M.endowment j)) ↔
      (k = M.endowment j ∨ (M.pref j).lt k (M.endowment j)) := by
  have hji : M.endowment j ≠ M.endowment i := fun e => hj (M.endowment.injective e)
  rw [h.2.2 j hj k (M.endowment j) hk hji]

end HousingMarket

end MathlibExt.GameTheory.Matching
