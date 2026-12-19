/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionLP
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The first welfare theorem for Walrasian equilibria

For finite bidders `ι`, finite items `M` and arbitrary real bundle valuations `v`, a Walrasian
allocation `A` maximizes welfare `∑ i, v i (A i)` among all allocations of disjoint bundles.
The comparison with fractional allocations needs a further hypothesis. If every bidder values
the empty bundle nonnegatively, the indicator of `A` also maximizes the objective over all
feasible points of `configurationLP v`. Theorem 11.13 of Blumrosen and Nisan gives this LP
conclusion for normalized valuations.

The proof sets `u i := v i (A i) - ∑ j ∈ A i, p j`. Demand makes `(u, p)` satisfy the dual
bundle constraints, disjointness and market clearing make its dual objective equal to the
welfare of `A`, and weak duality (`primalObjective_le_dualObjective`) bounds every feasible
primal objective. Dual feasibility also needs `0 ≤ u i`: a fractional point may give bidder `i`
total weight below one, and a negative utility would then be charged for unused capacity. The
equilibrium utility is at least `v i ∅`, so it suffices that empty bundles have nonnegative
value; the source assumes normalized valuations, `v i ∅ = 0`.

## Main results

* `primalObjective_le_dualObjective`: weak duality for the configuration LP.
* `IsWalrasian.primalObjective_le`: Theorem 11.13 for every feasible fractional point, assuming
  `0 ≤ v i ∅` for all bidders. `IsWalrasian.primalObjective_le_of_normalized` is the stated
  normalized form, and `IsWalrasian.primalObjective_le_of_utility_nonneg` needs only
  nonnegative equilibrium utilities.
* `IsWalrasian.isGreatest_primalObjective`: if `0 ≤ v i ∅` for every bidder, the integral point
  of `A` attains the greatest feasible objective of the configuration LP.
* `IsWalrasian.sum_le`: the ordinary first welfare theorem against every allocation of pairwise
  disjoint bundles; it needs no assumption on `v i ∅`, because an allocation gives every bidder
  total weight exactly one.
* `IsWalrasian.firstWelfareTheorem` packages the two conclusions, with the sign condition
  confined to the fractional claim.

Monotonicity of valuations, also assumed in the source, is not used.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: §11.3.1–11.3.2, pp. 276–278, Definitions 11.11–11.12
  and Theorem 11.13.
-/

public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

variable {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq M]

/-- **Weak duality for the configuration LP.** For arbitrary real valuations `v`, the objective
of every primal feasible point is at most the objective of every dual feasible pair. -/
theorem primalObjective_le_dualObjective {v : ι → Finset M → ℝ} {x : ι → Finset M → ℝ}
    {up : (ι → ℝ) × (M → ℝ)} (hx : x ∈ (configurationLP v).primalFeasible)
    (hup : up ∈ (configurationLP v).dualFeasible) :
    (configurationLP v).primalObjective x ≤ (configurationLP v).dualObjective up := by
  obtain ⟨u, p⟩ := up
  obtain ⟨hx0, hxi, hxj⟩ := (mem_primalFeasible_iff v x).mp hx
  obtain ⟨hu0, hp0, hv⟩ := (mem_dualFeasible_iff v u p).mp hup
  rw [primalObjective_eq_welfare, dualObjective_eq, VCG.welfare]
  have hswap : ∀ i, ∑ j, p j * ∑ S ∈ univ.filter (j ∈ ·), x i S =
      ∑ S, x i S * ∑ j ∈ S, p j := by
    intro i
    symm
    simp_rw [mul_sum]
    rw [sum_comm' (s := univ) (t := fun S => S) (t' := univ)
      (s' := fun j => univ.filter (j ∈ ·)) (fun S j => by simp)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun S _ => mul_comm _ _
  have hbidder : ∀ i, ∑ S, x i S * v i S ≤
      u i * ∑ S, x i S + ∑ j, p j * ∑ S ∈ univ.filter (j ∈ ·), x i S := by
    intro i
    rw [hswap, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hv i S) (hx0 i S)
    linarith
  calc ∑ i, ∑ S, x i S * v i S
      ≤ ∑ i, (u i * ∑ S, x i S + ∑ j, p j * ∑ S ∈ univ.filter (j ∈ ·), x i S) :=
        sum_le_sum fun i _ => hbidder i
    _ = ∑ i, u i * ∑ S, x i S + ∑ j, p j * ∑ i, ∑ S ∈ univ.filter (j ∈ ·), x i S := by
        rw [sum_add_distrib, sum_comm (s := univ) (t := univ)]
        simp_rw [mul_sum]
    _ ≤ ∑ i, u i + ∑ j, p j :=
        add_le_add (sum_le_sum fun i _ => mul_le_of_le_one_right (hu0 i) (hxi i))
          (sum_le_sum fun j _ => mul_le_of_le_one_right (hp0 j) (hxj j))

/-- **Integral points of allocations.** The indicator of an allocation of pairwise disjoint
bundles, which puts weight one on each bidder's bundle, is primal feasible. Bundles need not
cover all items, and any of them may be empty. -/
theorem allocation_mem_primalFeasible (v : ι → Finset M → ℝ) {B : ι → Finset M}
    (hB : Set.univ.PairwiseDisjoint B) :
    (fun i S => if S = B i then (1 : ℝ) else 0) ∈ (configurationLP v).primalFeasible := by
  classical
  refine (mem_primalFeasible_iff v _).mpr ⟨fun i S => ?_, fun i => by simp, fun j => ?_⟩
  · split_ifs <;> norm_num
  · simp only [sum_ite_eq', mem_filter, mem_univ, true_and, sum_boole]
    exact_mod_cast card_le_one.mpr fun a ha b hb => by
      by_contra hab
      exact disjoint_left.mp (hB (Set.mem_univ a) (Set.mem_univ b) hab) (mem_filter.mp ha).2
        (mem_filter.mp hb).2

/-- **Objective of an integral point.** At the indicator of an allocation `B`, the primal
objective is the welfare `∑ i, v i (B i)`. -/
theorem primalObjective_allocation (v : ι → Finset M → ℝ) (B : ι → Finset M) :
    (configurationLP v).primalObjective (fun i S => if S = B i then (1 : ℝ) else 0) =
      ∑ i, v i (B i) := by
  simp [primalObjective_eq_welfare, VCG.welfare, ite_mul]

variable {v : ι → Finset M → ℝ} {A : ι → Finset M} {p : M → ℝ}

omit [DecidableEq M] in
/-- **Revenue of a Walrasian equilibrium.** The prices of the assigned bundles add up to the
total price of all items, since bundles are disjoint and unassigned items are free. -/
theorem IsWalrasian.sum_sum_price_eq (h : IsWalrasian v A p) :
    ∑ i, ∑ j ∈ A i, p j = ∑ j, p j := by
  classical
  rw [← sum_biUnion (by rw [coe_univ]; exact h.disjoint)]
  exact sum_subset (subset_univ _) fun j _ hj =>
    h.unallocated_price_eq_zero j fun i hi => hj (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)

omit [DecidableEq M] in
/-- **Equilibrium utilities bound the empty bundle.** A bidder's utility `v i (A i) - ∑ j ∈ A i,
p j` at a Walrasian equilibrium is at least its value `v i ∅` of the empty bundle. -/
theorem IsWalrasian.le_utility (h : IsWalrasian v A p) (i : ι) :
    v i ∅ ≤ v i (A i) - ∑ j ∈ A i, p j := by
  simpa using h.demand i ∅

/-- **The equilibrium as a dual point.** When every equilibrium utility is nonnegative, the
utilities together with the equilibrium prices are dual feasible. -/
theorem IsWalrasian.mem_dualFeasible (h : IsWalrasian v A p)
    (hu : ∀ i, 0 ≤ v i (A i) - ∑ j ∈ A i, p j) :
    ((fun i => v i (A i) - ∑ j ∈ A i, p j), p) ∈ (configurationLP v).dualFeasible :=
  (mem_dualFeasible_iff v _ p).mpr ⟨hu, h.price_nonneg, h.demand⟩

/-- **Dual objective of the equilibrium.** The sum of equilibrium utilities and item prices is
the welfare of the equilibrium allocation. -/
theorem IsWalrasian.dualObjective_eq_sum (h : IsWalrasian v A p) :
    (configurationLP v).dualObjective ((fun i => v i (A i) - ∑ j ∈ A i, p j), p) =
      ∑ i, v i (A i) := by
  rw [dualObjective_eq, sum_sub_distrib, h.sum_sum_price_eq, sub_add_cancel]

/-- **First welfare theorem, utility form.** If all equilibrium utilities are nonnegative, the
welfare of a Walrasian allocation is at least the objective of every feasible fractional point
of the configuration LP. -/
theorem IsWalrasian.primalObjective_le_of_utility_nonneg (h : IsWalrasian v A p)
    (hu : ∀ i, 0 ≤ v i (A i) - ∑ j ∈ A i, p j) {x : ι → Finset M → ℝ}
    (hx : x ∈ (configurationLP v).primalFeasible) :
    (configurationLP v).primalObjective x ≤ ∑ i, v i (A i) :=
  (primalObjective_le_dualObjective hx (h.mem_dualFeasible hu)).trans_eq h.dualObjective_eq_sum

/-- **First welfare theorem (Blumrosen–Nisan, Theorem 11.13).** If every bidder values the empty
bundle nonnegatively, the welfare `∑ i, v i (A i)` of a Walrasian equilibrium `(A, p)` is at
least the objective of every feasible fractional point of the configuration LP. Monotonicity is
not needed. -/
theorem IsWalrasian.primalObjective_le (h : IsWalrasian v A p) (hv : ∀ i, 0 ≤ v i ∅)
    {x : ι → Finset M → ℝ} (hx : x ∈ (configurationLP v).primalFeasible) :
    (configurationLP v).primalObjective x ≤ ∑ i, v i (A i) :=
  h.primalObjective_le_of_utility_nonneg (fun i => (hv i).trans (h.le_utility i)) hx

/-- **First welfare theorem for normalized valuations (Blumrosen–Nisan, Theorem 11.13).**
If `(A, p)` is Walrasian and each bidder values the empty bundle at zero, every feasible
fractional point of the configuration LP has objective at most `∑ i, v i (A i)`. -/
theorem IsWalrasian.primalObjective_le_of_normalized (h : IsWalrasian v A p)
    (hv : ∀ i, v i ∅ = 0) {x : ι → Finset M → ℝ}
    (hx : x ∈ (configurationLP v).primalFeasible) :
    (configurationLP v).primalObjective x ≤ ∑ i, v i (A i) :=
  h.primalObjective_le (fun i => (hv i).ge) hx

/-- **A Walrasian allocation solves the configuration LP.** If every bidder values the empty
bundle nonnegatively, the welfare of a Walrasian allocation is the greatest primal objective
over the feasible region, attained by the allocation's integral point. -/
theorem IsWalrasian.isGreatest_primalObjective (h : IsWalrasian v A p) (hv : ∀ i, 0 ≤ v i ∅) :
    IsGreatest ((configurationLP v).primalObjective '' (configurationLP v).primalFeasible)
      (∑ i, v i (A i)) :=
  ⟨⟨_, allocation_mem_primalFeasible v h.disjoint, primalObjective_allocation v A⟩, by
    rintro _ ⟨x, hx, rfl⟩
    exact h.primalObjective_le hv hx⟩

omit [DecidableEq M] in
/-- **First welfare theorem for allocations.** A Walrasian allocation has welfare at least that
of every allocation `B` of pairwise disjoint bundles, for arbitrary real valuations: no
normalization, nonnegativity or monotonicity is needed. -/
theorem IsWalrasian.sum_le (h : IsWalrasian v A p) {B : ι → Finset M}
    (hB : Set.univ.PairwiseDisjoint B) : ∑ i, v i (B i) ≤ ∑ i, v i (A i) := by
  classical
  have hBp : ∑ i, ∑ j ∈ B i, p j ≤ ∑ j, p j := by
    rw [← sum_biUnion (by rw [coe_univ]; exact hB)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => h.price_nonneg j
  calc ∑ i, v i (B i)
      ≤ ∑ i, (v i (A i) - ∑ j ∈ A i, p j + ∑ j ∈ B i, p j) :=
        sum_le_sum fun i _ => by linarith [h.demand i (B i)]
    _ = ∑ i, v i (A i) - ∑ i, ∑ j ∈ A i, p j + ∑ i, ∑ j ∈ B i, p j := by
        rw [sum_add_distrib, sum_sub_distrib]
    _ ≤ ∑ i, v i (A i) := by
        rw [h.sum_sum_price_eq]
        linarith

/-- **First welfare theorem for combinatorial auctions.** At a Walrasian equilibrium `(A, p)`,
`A` maximizes welfare among disjoint allocations for arbitrary real valuations. If every bidder
values the empty bundle nonnegatively, `A` also attains the greatest feasible objective of the
configuration LP. -/
theorem IsWalrasian.firstWelfareTheorem (h : IsWalrasian v A p) :
    (∀ B : ι → Finset M, Set.univ.PairwiseDisjoint B → ∑ i, v i (B i) ≤ ∑ i, v i (A i)) ∧
    ((∀ i, 0 ≤ v i ∅) → IsGreatest ((configurationLP v).primalObjective ''
      (configurationLP v).primalFeasible) (∑ i, v i (A i))) :=
  ⟨fun _ hB => h.sum_le hB, h.isGreatest_primalObjective⟩

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
