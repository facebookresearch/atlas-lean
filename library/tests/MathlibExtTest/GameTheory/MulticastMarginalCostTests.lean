/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MulticastMarginalCost
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum

/-!
# Tests for the marginal-cost multicast mechanism

* One receiver of reported value `3` behind a link of cost `1`: it is served, and its charge is
  `3 - (2 - 0) = 1`, the cost of the link.
* For every problem, the served set maximizes the net welfare, every receiver reporting its true
  value gets a nonnegative utility, no receiver gains by misreporting, and the welfare of the
  receivers and the network in the Vickrey–Clarke–Groves profile is the net welfare.
* Some problem makes the charges add up to something other than the cost of serving.
-/

namespace MathlibExtTest.GameTheory.MulticastMarginalCost

open MathlibExt.GameTheory.Multicast
open SimpleGraph
open scoped NNReal

/-! ### One receiver behind one link -/

-- The source `0`, one link of cost `1` to the vertex `1`, where the only receiver is.
private noncomputable abbrev oneLink : MulticastInstance (Fin 2) Unit where
  tree := starGraph 0
  isTree := isTree_starGraph 0
  root := 0
  linkCost _ := 1
  receiverAt _ := 1
  value _ := 3

private theorem adj01 : (starGraph (0 : Fin 2)).Adj 0 1 := by decide

private def path01 : (starGraph (0 : Fin 2)).Walk 0 1 := .cons adj01 .nil

private theorem path01_isPath : path01.IsPath := by
  rw [Walk.isPath_def]
  change ([0, 1] : List (Fin 2)).Nodup
  decide

private theorem chosenPath (j : Unit) :
    (oneLink.isTree.existsUnique_path oneLink.root (oneLink.receiverAt j)).exists.choose =
      path01 :=
  let h := oneLink.isTree.existsUnique_path oneLink.root (oneLink.receiverAt j)
  h.unique h.exists.choose_spec path01_isPath

private theorem cost_singleton : (oneLink.cost {()} : ℝ) = 1 := by
  classical
  have hd : oneLink.deliveryEdges {()} = {⟨s(0, 1), adj01⟩} := by
    ext e
    simp only [MulticastInstance.deliveryEdges, Finset.singleton_biUnion, Finset.mem_subtype,
      List.mem_toFinset, chosenPath ()]
    simp [path01, ← Subtype.val_inj]
  rw [MulticastInstance.cost, hd]
  simp

private theorem cost_empty : (oneLink.cost ∅ : ℝ) = 0 := by
  simp [MulticastInstance.cost, MulticastInstance.deliveryEdges]

private theorem univ_eq : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by
  decide

-- At the reported value `3`, the maximum net welfare is `3 - 1 = 2`.
private theorem maxNetWelfare_three : oneLink.maxNetWelfare (fun _ => 3) = 2 := by
  simp only [MulticastInstance.maxNetWelfare, MulticastInstance.netWelfare_withValue]
  rw [Finset.sup'_eq_csSup_image, univ_eq]
  simp [cost_singleton, cost_empty]
  norm_num

-- At the reported value `0`, the maximum net welfare is `0`, serving no one.
private theorem maxNetWelfare_zero :
    oneLink.maxNetWelfare (Function.update (fun _ => 3) () 0) = 0 := by
  simp only [MulticastInstance.maxNetWelfare, MulticastInstance.netWelfare_withValue]
  rw [Finset.sup'_eq_csSup_image, univ_eq]
  simp [cost_singleton, cost_empty]

-- The receiver is served.
example : () ∈ oneLink.marginalCostMechanism.served (fun _ => 3) := by
  have h := ((MulticastInstance.marginalCostMechanism_efficient_strategyproof oneLink).2.2.2.1
    (fun _ => 3)).2 {()} (fun T => ?_)
  · exact h (Finset.mem_singleton_self ())
  · rw [MulticastInstance.netWelfare_withValue, MulticastInstance.netWelfare_withValue]
    have hT : T = ∅ ∨ T = {()} := by
      rcases Finset.eq_empty_or_nonempty T with hT | ⟨u, hu⟩
      · exact Or.inl hT
      · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2 ⟨hu, fun x _ => rfl⟩)
    rcases hT with rfl | rfl <;> simp [cost_singleton, cost_empty]

-- Its charge is `3 - (2 - 0) = 1`.
example (h : () ∈ oneLink.marginalCostMechanism.served (fun _ => 3)) :
    (oneLink.marginalCostMechanism.charge (fun _ => 3) ⟨(), h⟩ : ℝ) = 1 := by
  rw [((MulticastInstance.marginalCostMechanism_efficient_strategyproof oneLink).2.2.2.2.1
    (fun _ => 3) () h).1, maxNetWelfare_three, maxNetWelfare_zero]
  norm_num

/-! ### Consequences for every problem -/

variable {V Receiver : Type*} [Fintype Receiver] [DecidableEq Receiver]

-- The served set maximizes the net welfare at the reported values.
example (I : MulticastInstance V Receiver) (b : Receiver → ℝ≥0) (R : Finset Receiver) :
    (I.withValue b).netWelfare R ≤
      (I.withValue b).netWelfare (I.marginalCostMechanism.served b) :=
  ((I.marginalCostMechanism_efficient_strategyproof).2.2.2.1 b).1 R

-- A receiver reporting its true value gets a nonnegative utility.
example (I : MulticastInstance V Receiver) (b : Receiver → ℝ≥0) (j : Receiver) :
    0 ≤ I.marginalCostMechanism.utility (b j) b j :=
  (I.marginalCostMechanism_efficient_strategyproof).2.2.2.2.2.2.2.1 b j

-- No receiver gains by misreporting.
example (I : MulticastInstance V Receiver) (b : Receiver → ℝ≥0) (j : Receiver) (r : ℝ≥0) :
    I.marginalCostMechanism.utility (b j) (Function.update b j r) j ≤
      I.marginalCostMechanism.utility (b j) b j :=
  (I.marginalCostMechanism_efficient_strategyproof).2.2.2.2.2.2.1 b j r

-- The welfare of the receivers and the network is the net welfare.
example (I : MulticastInstance V Receiver) (b : Receiver → ℝ≥0) (R : Finset Receiver) :
    MathlibExt.GameTheory.MechanismDesign.VCG.welfare (I.vcgProfile b) R =
      (I.withValue b).netWelfare R :=
  I.welfare_vcgProfile b R

-- Some problem is not budget-balanced.
example : ∃ (I : MulticastInstance (Fin 2) (Fin 2)) (b : Fin 2 → ℝ≥0),
    ∑ j, (I.marginalCostMechanism.charge b j : ℝ) ≠
      (I.cost (I.marginalCostMechanism.served b) : ℝ) :=
  (MulticastInstance.marginalCostMechanism_efficient_strategyproof oneLink).2.2.2.2.2.2.2.2

end MathlibExtTest.GameTheory.MulticastMarginalCost
