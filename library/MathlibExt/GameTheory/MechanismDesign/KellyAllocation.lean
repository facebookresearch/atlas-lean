/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
public import MathlibExt.GameTheory.PotentialGame
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section

/-! # Kelly's proportional allocation mechanism

Users bid for a single resource of positive capacity. The common price is total bids divided
by capacity. Each user receives its bid's share of capacity, or zero if all bids vanish.
A price taker evaluates deviations at a fixed positive price, whereas a price anticipator
uses the price induced by the deviating bid. Admissibility of the utilities is stated
separately from the allocation model. A price-taking equilibrium is socially optimal
without an admissibility hypothesis; no existence or uniqueness is asserted here.

## References

* F. P. Kelly, “Charging and rate control for elastic traffic”, *European Transactions on
  Telecommunications* 8(1) (1997), 33–37; revised §4 in the correction by R. Johari and F. P. Kelly.
* R. Johari and J. N. Tsitsiklis, “Efficiency Loss in a Network Resource Allocation Game”,
  *Mathematics of Operations Research* 29(3) (2004), 407–435, DOI `10.1287/moor.1040.0091`,
  §2, equations (1)–(4); §2.1, equations (5)–(7) and Theorem 1 (optimality direction);
  §2.2, equations (13)–(14), including the zero-bid convention.
-/

namespace MathlibExt.GameTheory.MechanismDesign.Kelly

open Finset
open scoped NNReal

/-- An admissible utility is concave, strictly increasing, and differentiable on nonnegative rates.
Differentiability at zero is relative to that domain. -/
def IsAdmissibleUtility (u : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧ DifferentiableOn ℝ u (Set.Ici 0)

open Set in
/-- **Admissibility in Kelly's mechanism.** A real utility is admissible exactly when it is
concave, strictly increasing and continuous on $[0, \infty)$, continuously differentiable on
$(0, \infty)$ and has a finite right derivative at zero. Here we derive this characterization
from the definition using differentiability on the closed ray, and conversely.

Source: [R. Johari, *The price of anarchy and the design of scalable resource allocation
mechanisms* (author's version, §1.1, Assumption 1)][johari2007price] (not read; unverified). -/
theorem isAdmissibleUtility_iff {u : ℝ → ℝ} :
    IsAdmissibleUtility u ↔ ConcaveOn ℝ (Ici 0) u ∧ StrictMonoOn u (Ici 0) ∧
      ContinuousOn u (Ici 0) ∧ ContDiffOn ℝ 1 u (Ioi 0) ∧
      ∃ d : ℝ, HasDerivWithinAt u d (Ici 0) 0 := by
  constructor
  · rintro ⟨hc, hm, hd⟩
    refine ⟨hc, hm, hd.continuousOn, ?_, _, (hd 0 self_mem_Ici).hasDerivWithinAt⟩
    suffices ContDiffOn ℝ 1 u (Ici 0) from this.mono Ioi_subset_Ici_self
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).2 ⟨hd, ?_⟩
    -- By Darboux the derivative has interval image, so its antitonicity rules out jumps.
    have := ordConnected_Ici.image_derivWithin hd
    have ha : Antitone (imageFactorization (derivWithin u (Ici 0)) (Ici 0)) :=
      fun x y hxy ↦ hc.antitoneOn_derivWithin hd x.2 y.2 hxy
    have hcont := ha.dual_left.continuous_of_surjective imageFactorization_surjective
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hcont)
  · rintro ⟨hc, hm, _, hd, d, h0⟩
    refine ⟨hc, hm, fun x hx ↦ ?_⟩
    rcases (mem_Ici.mp hx).eq_or_lt with rfl | hx'
    · exact h0.differentiableWithinAt
    · exact ((hd.differentiableOn_one x hx').differentiableAt
        (Ioi_mem_nhds hx')).differentiableWithinAt

/-- A single divisible resource with positive capacity and utilities for its users.
Admissibility is a separate condition on those utilities. -/
structure Model (ι : Type*) where
  /-- The available amount of the resource. -/
  capacity : ℝ
  /-- The capacity is strictly positive. -/
  capacity_pos : 0 < capacity
  /-- Each user's utility as a function of its allocated amount. -/
  utility : ι → ℝ → ℝ

variable {ι : Type*} [Fintype ι]

/-- The sum of the users' nonnegative bids. -/
noncomputable def totalBid (b : ι → ℝ≥0) : ℝ := ∑ i, (b i : ℝ)

/-- The total bid is nonnegative. -/
theorem totalBid_nonneg (b : ι → ℝ≥0) : 0 ≤ totalBid b := by
  exact sum_nonneg fun i _ ↦ (b i).property

namespace Model

variable (G : Model ι)

/-- The common price is the total bid divided by capacity. -/
noncomputable def price (b : ι → ℝ≥0) : ℝ := totalBid b / G.capacity

/-- A user's share is capacity times its bid divided by the total bid, with value zero when
all bids are zero. -/
noncomputable def allocation (b : ι → ℝ≥0) (i : ι) : ℝ :=
  G.capacity * (b i : ℝ) / totalBid b

/-- The share is also the bid divided by the common price, with the same zero convention. -/
theorem allocation_eq_bid_div_price (b : ι → ℝ≥0) (i : ι) :
    G.allocation b i = (b i : ℝ) / G.price b := by
  rw [allocation, price, div_div_eq_mul_div, mul_comm]

/-- An all-zero bid profile allocates nothing. -/
theorem allocation_of_totalBid_eq_zero (b : ι → ℝ≥0) (h : totalBid b = 0) (i : ι) :
    G.allocation b i = 0 := by
  simp [allocation, h]

/-- If the total bid is positive, the allocation uses the whole capacity. -/
theorem sum_allocation_of_totalBid_pos (b : ι → ℝ≥0) (h : 0 < totalBid b) :
    ∑ i, G.allocation b i = G.capacity := by
  calc
    _ = G.capacity * totalBid b / totalBid b := by
      simp only [allocation, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, totalBid]
    _ = G.capacity := mul_div_cancel_right₀ _ h.ne'

/-- An allocation is feasible if each user's amount is nonnegative and the sum is at most
capacity. -/
def IsFeasible (d : ι → ℝ) : Prop := (∀ i, 0 ≤ d i) ∧ ∑ i, d i ≤ G.capacity

/-- Proportional allocation is feasible, including when everyone bids zero. -/
theorem allocation_isFeasible (b : ι → ℝ≥0) : G.IsFeasible (G.allocation b) := by
  constructor
  · intro i
    exact div_nonneg (mul_nonneg G.capacity_pos.le (b i).property) (totalBid_nonneg b)
  · rcases (totalBid_nonneg b).eq_or_lt with hz | hp
    · simp [G.allocation_of_totalBid_eq_zero b hz.symm, G.capacity_pos.le]
    · exact (G.sum_allocation_of_totalBid_pos b hp).le

/-- A user's payoff is the utility of its share minus its bid. -/
noncomputable def payoff (b : ι → ℝ≥0) (i : ι) : ℝ :=
  G.utility i (G.allocation b i) - (b i : ℝ)

/-- At a quoted price $p$, user $i$ values a nonnegative bid $w$ at $U_i(w/p)-w$.
A price taker holds $p$ fixed when varying $w$. Division by zero gives zero, so at price zero
the formula returns $U_i(0)-w$; a price-taking equilibrium requires a positive price.

Source: [R. Johari, *The price of anarchy and the design of scalable resource allocation
mechanisms* (author's version, §1.1.1)][johari2007price] (not read; unverified). -/
noncomputable def payoffAtPrice (p : ℝ) (i : ι) (w : ℝ≥0) : ℝ :=
  G.utility i ((w : ℝ) / p) - w

/-- The social welfare of an allocation is the sum of the users' utilities, without payments. -/
noncomputable def welfare (d : ι → ℝ) : ℝ :=
  VCG.welfare (fun i x ↦ G.utility i (x i)) d

/-- A social optimum is a feasible allocation maximizing welfare over feasible allocations. -/
def IsSocialOptimum (d : ι → ℝ) : Prop :=
  G.IsFeasible d ∧ ∀ d', G.IsFeasible d' → G.welfare d' ≤ G.welfare d

/-- At a price-taking equilibrium the price is positive and no user improves its payoff by
changing its bid while treating the price as fixed. The price is the market-clearing price
of the actual bids. -/
def IsPriceTakingEquilibrium (b : ι → ℝ≥0) : Prop :=
  0 < G.price b ∧ ∀ i (w : ℝ≥0), G.utility i ((w : ℝ) / G.price b) - (w : ℝ) ≤ G.payoff b i

/-- In Kelly's mechanism with finitely many users and capacity $C>0$, a profile of nonnegative
bids $b$ is a price-taking equilibrium exactly when the price $p = (\sum_j b_j)/C$ is positive
and each user's bid maximizes its payoff over all nonnegative bids at that fixed price. -/
theorem isPriceTakingEquilibrium_iff (b : ι → ℝ≥0) :
    G.IsPriceTakingEquilibrium b ↔
      0 < G.price b ∧ ∀ i, IsMaxOn (G.payoffAtPrice (G.price b) i) Set.univ (b i) := by
  simp only [IsPriceTakingEquilibrium, isMaxOn_univ_iff, payoffAtPrice, payoff,
    allocation_eq_bid_div_price]

/-- **Social optimality of a price-taking allocation.** Summing the individual optimality
inequalities and using capacity clearing shows that a competitive allocation maximizes welfare. -/
theorem isSocialOptimum_of_isPriceTakingEquilibrium (b : ι → ℝ≥0)
    (h : G.IsPriceTakingEquilibrium b) : G.IsSocialOptimum (G.allocation b) := by
  refine ⟨G.allocation_isFeasible b, fun d hd ↦ ?_⟩
  have hpoint (i : ι) : G.utility i (d i) - d i * G.price b ≤ G.payoff b i := by
    have h' := h.2 i ⟨d i * G.price b, mul_nonneg (hd.1 i) h.1.le⟩
    change G.utility i (d i * G.price b / G.price b) - d i * G.price b ≤ G.payoff b i at h'
    rwa [mul_div_cancel_right₀ _ h.1.ne'] at h'
  have hs := sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint i)
  simp only [payoff, Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  change (∑ i, G.utility i (d i)) - (∑ i, d i) * G.price b ≤
    (∑ i, G.utility i (G.allocation b i)) - totalBid b at hs
  have hb : G.price b * G.capacity = totalBid b := by
    rw [price, div_mul_cancel₀ _ G.capacity_pos.ne']
  have hc : (∑ i, d i) * G.price b ≤ totalBid b := calc
    _ ≤ G.capacity * G.price b := mul_le_mul_of_nonneg_right hd.2 h.1.le
    _ = _ := by rw [mul_comm, hb]
  change (∑ i, G.utility i (d i)) ≤ ∑ i, G.utility i (G.allocation b i)
  linarith only [hs, hc]

variable [DecidableEq ι]

/-- In Kelly's mechanism with finitely many users, nonnegative bids and capacity $C>0$, the
payoff to a price anticipator changing its bid to $w \ge 0$ is $U_i(w/p')-w$, where $p'$ is
the new total bid divided by $C$. If the new total is zero, the share is zero.

Source: [R. Johari, *The price of anarchy and the design of scalable resource allocation
mechanisms* (author's version, §1.1.2)][johari2007price] (not read; unverified). -/
theorem payoff_update_eq_payoffAtPrice (b : ι → ℝ≥0) (i : ι) (w : ℝ≥0) :
    G.payoff (Function.update b i w) i = G.payoffAtPrice (G.price (Function.update b i w)) i w := by
  rw [payoff, allocation_eq_bid_div_price, Function.update_self, payoffAtPrice]

/-- A price-anticipating equilibrium is a pure Nash equilibrium with the cost equal to minus
the payoff. Unlike a price taker, a deviating user induces a new price and allocation. -/
def IsPriceAnticipatingEquilibrium (b : ι → ℝ≥0) : Prop :=
  PotentialGame.IsPureNash (fun i b' ↦ -G.payoff b' i) b

/-- A price anticipator cannot gain by a unilateral change of bid, using the resulting
allocation in the deviating payoff. -/
theorem isPriceAnticipatingEquilibrium_iff (b : ι → ℝ≥0) :
    G.IsPriceAnticipatingEquilibrium b ↔
      ∀ i (w : ℝ≥0), G.payoff (Function.update b i w) i ≤ G.payoff b i := by
  simp only [IsPriceAnticipatingEquilibrium, PotentialGame.IsPureNash, neg_le_neg_iff]

end Model

end MathlibExt.GameTheory.MechanismDesign.Kelly
