/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Tree
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Validity
import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Generate
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness

/-!
# SAT reduces to MINIMUM LATENCY ON WEIGHTED TREES

The NP-hardness of this problem is a published result: R. Sitters, "The minimum latency problem is
NP-hard for weighted trees", Integer Programming and Combinatorial Optimization (IPCO 2002),
LNCS 2337, 230-239, doi:10.1007/3-540-47867-1_17, Corollary 2 (ii). It is formalized here with a
reduction from 3-PARTITION whose numbers are bounded by a polynomial in the length of the input. The
instances are defined in `MinimumLatencyWeightedTrees.Tree`; their correctness is proved in
`MinimumLatencyWeightedTrees.Validity`, and that they are generated in polynomial time in
`MinimumLatencyWeightedTrees.Generate`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees

open ThreePartition BitstringEncoding Loads

private theorem weights_eq (l : List ℕ) : weights l = List.ofFn (weight l) := by
  unfold weights
  conv => lhs; arg 2; rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => by simp [weight])

private theorem sum_weights (l : List ℕ) : (weights l).sum = ∑ i, weight l i := by
  rw [weights_eq, List.sum_ofFn]

private theorem walk_iff (l : List ℕ) (m b : ℕ) (h : (weights l).sum = m * b) :
    WellFormed (instanceOf m b (weights l)) ∧
      MinimumLatencyWeightedTreesFeasible (instanceOf m b (weights l)) ↔
        Balanced m b (weight l) := by
  rw [weights_eq] at h ⊢
  exact tree_iff m b _ (weight_pos l) h

private theorem run_iff (l : List ℕ) (b : ℕ) :
    WellFormed (run l b) ∧ MinimumLatencyWeightedTreesFeasible (run l b) ↔
    ThreePartition.WellFormed (l, b) ∧ ThreePartitionFeasible (l, b) := by
  rw [feasible_iff, run]
  simp only [ThreePartition.WellFormed]
  split
  · next h =>
      rw [walk_iff _ _ _ h.2, and_iff_right (show l.length % 3 = 0 by omega)]
  · next h =>
      constructor
      · rintro ⟨hw, -⟩
        exact absurd hw.2.2.2 (Nat.lt_irrefl _)
      · rintro ⟨hw, he, -⟩
        exact (h ⟨by omega, (sum_weights l).trans he⟩).elim

private theorem gadget_correct (y : List Bool) (b : ℕ)
    (hb : ∀ i : ThreePartitionInstance, bitDecode y = some i → (∀ a ∈ i.1, a ≤ b) ∧ i.2 ≤ b) :
    threePartitionDec y = minimumLatencyWeightedTreesDec (gadget y b) := by
  rw [gadget, minimumLatencyWeightedTreesDec, bitDecode_bitEncode, threePartitionDec]
  cases hd : bitDecode (α := ThreePartitionInstance) y with
  | none =>
    have hn : ¬WellFormed (0, [], 0, 0) := fun h => Nat.lt_irrefl 0 h.2.2.2
    simp [hn]
  | some i =>
    obtain ⟨h₁, h₂⟩ := hb i hd
    have he : i.1.map (fun a => min b a) = i.1 := by
      exact List.map_congr_left (g := id) (fun a ha => min_eq_right (h₁ a ha)) |>.trans
        (List.map_id _)
    rw [Bool.eq_iff_iff]
    have hc : cappedRun b i = run i.1 i.2 := by rw [cappedRun, he, min_eq_right h₂]
    classical
    change decide (ThreePartition.WellFormed i ∧ ThreePartitionFeasible i) = true ↔
      decide (WellFormed (cappedRun b i) ∧
        MinimumLatencyWeightedTreesFeasible (cappedRun b i)) = true
    rw [decide_eq_true_eq, decide_eq_true_eq, hc, run_iff]

/-- **SAT reduces to MINIMUM LATENCY ON WEIGHTED TREES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Sitters (2002), Corollary 2 (ii). -/
public theorem satDec_polyManyOneRed_minimumLatencyWeightedTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumLatencyWeightedTreesDec := by
  obtain ⟨f, hf, he, p, hp⟩ := satDec_polyManyOneRed_threePartition_bounded
  exact ⟨_, gadget_polyTime f hf p, fun x => by
    rw [he x]; exact gadget_correct _ _ (hp x)⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees
