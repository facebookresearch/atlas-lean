/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CriticalBid
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-!
# Welfare-maximizing knapsack auctions with critical payments are truthful on nonnegative bids

There are $n$ bidders with public weights $w_i$ and a public capacity $C$; a set $S$ of bidders is
feasible when $\sum_{j \in S} w_j \le C$ (`IsFeasible`). A welfare-maximizing choice rule picks,
at every profile $b$ of nonnegative real bids, a feasible set with the largest total bid
(`IsWelfareMaximizer`), with any rule among optimal sets. Such a rule exists when $C \ge 0$
(`exists_isWelfareMaximizer`). Bidder $i$ is served at $b$ when it belongs to the chosen set
(`served`).

Every such rule is monotone in each bidder's own bid (`mem_of_le`): a bidder served at the bid
$z \ge 0$ is served at every $z' \ge z$, the other bids fixed and nonnegative, even if a different
optimal set is chosen at $z'$. Raising the bid from $z$ to $z'$ adds $z' - z$ to the total bid of
every set that contains the bidder and leaves the others unchanged, so for $z' > z$ a set without
the bidder that is optimal at $z'$ would beat the set chosen at $z$ already at $z$.

The critical-bid rules of `CriticalBid` then apply (`truthful`): when each winner pays the infimum
of its nonnegative winning bids and each loser pays zero, the auction is dominant-strategy incentive
compatible (`DSIC`), individually rational and normalized, and its payments are Myerson's.

**Reading.** With capacity $1$, two bidders of weight $1$ and a rule that serves the rival on
ties, a rival bid of $8$ makes the other bidder win exactly at the bids above $8$, and pay $8$
when it wins. Its critical bid $8$ is a real infimum that is not a winning bid.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.WelfareKnapsack

open Finset CriticalBid

variable {n : ℕ}

/-- **Feasible sets of bidders.** For weights $w : \{0, \dots, n-1\} \to \mathbb{R}$ and a capacity
$C$, a set $S$ of bidders is feasible when $\sum_{j \in S} w_j \le C$.

Source: in substance, T. Roughgarden, CS364A: Algorithmic Game Theory, lecture notes, Stanford
(2013). -/
def IsFeasible (w : Fin n → ℝ) (C : ℝ) (S : Finset (Fin n)) : Prop :=
  ∑ j ∈ S, w j ≤ C

/-- **Welfare-maximizing choice rules.** A rule $S$ that sends each bid profile to a set of bidders
maximizes welfare for the weights $w$ and the capacity $C$ when, at every profile $b$ of nonnegative
bids, $S(b)$ is feasible and $\sum_{j \in T} b_j \le \sum_{j \in S(b)} b_j$ for every feasible set
$T$. Its values at profiles with a negative bid are not constrained, and no rule among optimal sets
is fixed.

Source: in substance, T. Roughgarden, CS364A: Algorithmic Game Theory, lecture notes, Stanford
(2013). -/
def IsWelfareMaximizer (w : Fin n → ℝ) (C : ℝ) (S : (Fin n → ℝ) → Finset (Fin n)) : Prop :=
  ∀ b, (∀ j, 0 ≤ b j) →
    IsFeasible w C (S b) ∧ ∀ T, IsFeasible w C T → ∑ j ∈ T, b j ≤ ∑ j ∈ S b, b j

/-- **Service.** For a choice rule $S$, bidder $i$ is served at the profile $b$ when $i \in S(b)$.

Source: introduced here, as notation. -/
def served (S : (Fin n → ℝ) → Finset (Fin n)) (b : Fin n → ℝ) (i : Fin n) : Bool :=
  decide (i ∈ S b)

/-- **For weights $w$ and a capacity $C \ge 0$, a welfare-maximizing choice rule exists.** At every
profile the maximum is attained, since there are finitely many sets and the empty set is feasible.

Source: in substance, T. Roughgarden, CS364A: Algorithmic Game Theory, lecture notes, Stanford
(2013). -/
theorem exists_isWelfareMaximizer (w : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ S, IsWelfareMaximizer w C S := by
  have h : ∀ b : Fin n → ℝ, ∃ S, IsFeasible w C S ∧
      ∀ T, IsFeasible w C T → ∑ j ∈ T, b j ≤ ∑ j ∈ S, b j := by
    intro b
    classical
    obtain ⟨S, hS, hmax⟩ := (univ.powerset.filter (IsFeasible w C)).exists_max_image
      (fun S => ∑ j ∈ S, b j) ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [IsFeasible, hC]⟩⟩
    exact ⟨S, (mem_filter.1 hS).2, fun T hT =>
      hmax T (mem_filter.2 ⟨mem_powerset.2 (subset_univ T), hT⟩)⟩
  choose S hS using h
  exact ⟨S, fun b _ => hS b⟩

-- Raising bidder `i`'s bid by `d` raises the welfare of every set that contains `i` by `d`.
private theorem sum_update_eq_add (b : Fin n → ℝ) (i : Fin n) (z z' : ℝ) {T : Finset (Fin n)}
    (hi : i ∈ T) : ∑ j ∈ T, Function.update b i z' j =
      ∑ j ∈ T, Function.update b i z j + (z' - z) := by
  rw [Finset.sum_update_of_mem hi, Finset.sum_update_of_mem hi]
  ring

/-- **For a welfare-maximizing choice rule with weights $w$ and capacity $C$, nonnegative other bids
and own bids $0 \le z \le z'$, a bidder that is served at $z$ is served at $z'$.** The sets chosen
at $z$ and $z'$ may differ, and no property of the weights or of the capacity is used.

Source: in substance, T. Roughgarden, CS364A: Algorithmic Game Theory, lecture notes, Stanford
(2013). -/
theorem mem_of_le {w : Fin n → ℝ} {C : ℝ} {S : (Fin n → ℝ) → Finset (Fin n)}
    (hS : IsWelfareMaximizer w C S) {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) (i : Fin n) {z z' : ℝ}
    (hz : 0 ≤ z) (hzz : z ≤ z') (hi : i ∈ S (Function.update b i z)) :
    i ∈ S (Function.update b i z') := by
  rcases hzz.eq_or_lt with rfl | hlt
  · exact hi
  have hnn : ∀ t, 0 ≤ t → ∀ j, 0 ≤ Function.update b i t j := fun t ht j => by
    by_cases hj : j = i
    · subst hj
      simpa using ht
    · simpa [Function.update_of_ne hj] using hb j
  by_contra hnot
  obtain ⟨hF, hopt⟩ := hS (Function.update b i z) (hnn z hz)
  obtain ⟨hF', hopt'⟩ := hS (Function.update b i z') (hnn z' (hz.trans hzz))
  have h1 := hopt _ hF'
  have h2 := hopt' _ hF
  rw [Finset.sum_update_of_notMem hnot, ← Finset.sum_update_of_notMem hnot b z'] at h1
  rw [sum_update_eq_add b i z z' hi] at h2
  linarith

/-- **For a welfare-maximizing choice rule with weights $w$ and capacity $C$, the auction that
serves the chosen set, in which each winner pays its critical bid and each loser pays zero, is
dominant-strategy incentive compatible, individually rational and normalized, and its payments are
Myerson's.** Here the critical bid of bidder $i$ is the infimum of its nonnegative winning bids, the
other bids fixed. Precisely:

1. for nonnegative values, bids and other bids, bidding the value maximizes the quasilinear utility;
2. at a profile of nonnegative bids, each bid covers its payment, and the bid $0$ pays $0$;
3. at a profile of nonnegative bids, each payment equals Myerson's payment for the bidder's curve
   of service in its own bid.

Source: in substance, T. Roughgarden, CS364A: Algorithmic Game Theory, lecture notes, Stanford
(2013). -/
theorem truthful {w : Fin n → ℝ} {C : ℝ} {S : (Fin n → ℝ) → Finset (Fin n)}
    (hS : IsWelfareMaximizer w C S) :
    DSIC (fun b i => if served S b i then 1 else 0)
        (fun b i => payment (winningReports (served S) i b) (b i)) ∧
      (∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) → ∀ i,
        0 ≤ b i * (if served S b i then 1 else 0) - payment (winningReports (served S) i b) (b i) ∧
          payment (winningReports (served S) i (Function.update b i 0)) 0 = 0) ∧
      (∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) → ∀ i,
        myersonPayment (fun z => if served S (Function.update b i z) i then 1 else 0) (b i) =
          payment (winningReports (served S) i b) (b i)) := by
  have hm : ∀ (i : Fin n) (b : Fin n → ℝ), (∀ j, 0 ≤ b j) →
      MonotoneOn (fun t => served S (Function.update b i t) i) (Set.Ici 0) := by
    intro i b hb s hs t _ hst
    by_cases hsi : i ∈ S (Function.update b i s)
    · have := mem_of_le hS hb i hs hst hsi
      simp [served, this]
    · simp [served, hsi]
  exact ⟨dsic (served S) hm,
    fun b hb i => profile_individuallyRational_normalized (served S) b hb i,
    fun b hb i => profile_myersonPayment_eq (served S) b hb i (hm i b hb)⟩

end MathlibExt.GameTheory.MechanismDesign.WelfareKnapsack
