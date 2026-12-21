/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.ProbabilisticTermination

/-!
# Termination probability of the binary branching grammar from tree cylinders

The finite-tree cylinder masses are expressed using the numbers of branch and leaf
addresses, with one more leaf than branch. The combined theorem also records the
bounded-depth partitions and recurrence, measurability, convergence, leastness, and
closed forms of the eventual termination probability for `0 ≤ p ≤ 1`.

Source: M375T/M396C: Topics in Complex Networks, Lecture 3 notes, University of Texas at
Austin, Theorem 3.1.
-/

@[expose] public section

namespace Cslib.BinaryGrammarTerminationWanted

open Cslib.Language
open MeasureTheory Filter Topology

private theorem address_card_and_weight (p q : ℝ) (t : CGTree) :
    ∀ u : List Bool,
      t.weight p q = p ^ (t.branchAddresses u).card * q ^ (t.leafAddresses u).card ∧
        (t.leafAddresses u).card = (t.branchAddresses u).card + 1 := by
  induction t with
  | leaf =>
    intro u
    simp [CGTree.weight, CGTree.branchAddresses, CGTree.leafAddresses]
  | node l r ihl ihr =>
    intro u
    have hd := disjoint_active_child l r u false true (by decide)
    have hb : Disjoint (l.branchAddresses (u ++ [false]))
        (r.branchAddresses (u ++ [true])) := hd.mono
      (by rw [(l.activeAddresses_eq_union (u ++ [false])).1]
          exact Finset.subset_union_left)
      (by rw [(r.activeAddresses_eq_union (u ++ [true])).1]
          exact Finset.subset_union_left)
    have hl : Disjoint (l.leafAddresses (u ++ [false]))
        (r.leafAddresses (u ++ [true])) := hd.mono
      (by rw [(l.activeAddresses_eq_union (u ++ [false])).1]
          exact Finset.subset_union_right)
      (by rw [(r.activeAddresses_eq_union (u ++ [true])).1]
          exact Finset.subset_union_right)
    have hroot : u ∉ l.branchAddresses (u ++ [false]) ∪
        r.branchAddresses (u ++ [true]) := by
      simp only [Finset.mem_union, not_or]
      exact ⟨not_mem_branch_child l u false, not_mem_branch_child r u true⟩
    rw [CGTree.branchAddresses_node, CGTree.leafAddresses_node,
      Finset.card_insert_of_notMem hroot, Finset.card_union_of_disjoint hb,
      Finset.card_union_of_disjoint hl]
    constructor
    · rw [CGTree.weight, (ihl (u ++ [false])).1, (ihr (u ++ [true])).1,
        pow_succ, pow_add, pow_add]
      ring
    · rw [(ihl (u ++ [false])).2, (ihr (u ++ [true])).2]
      omega

/-- Termination probability of the binary branching grammar `S → SS` (probability `p`)
or `S → a` (probability `1 - p`): each finite derivation tree's cylinder has probability
`p ^ i * (1 - p) ^ ℓ` with `ℓ = i + 1` leaves for `i` internal nodes; distinct trees have
disjoint cylinders; terminating within depth `h` is the finite disjoint union of the
cylinders of the trees of depth at most `h`, and the termination events are measurable and
increase; their probabilities satisfy `q 0 = 0` and `q (h + 1) = (1 - p) + p * (q h) ^ 2`
and converge to the termination probability, which is the least root in `[0, 1]` of
`q = (1 - p) + p * q ^ 2`, equal to `1` for `p ≤ 1 / 2` and to `(1 - p) / p` for
`p > 1 / 2`; for `p = 2 / 3` termination and nontermination both have probability `1 / 2`.
Source: M375T/M396C: Topics in Complex Networks, Lecture 3 notes, University of Texas at
Austin, Theorem 3.1. -/
public theorem binary_grammar_termination_probability {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∀ t : CGTree, BinaryTreeAddressLaw.law p hp0 hp1 (treeCylinder t) =
      ENNReal.ofReal (p ^ (t.branchAddresses []).card * (1 - p) ^ (t.leafAddresses []).card)) ∧
      (∀ t : CGTree, (t.leafAddresses []).card = (t.branchAddresses []).card + 1) ∧
      (∀ t₁ t₂ : CGTree, t₁ ≠ t₂ → Disjoint (treeCylinder t₁) (treeCylinder t₂)) ∧
      (∀ h : ℕ, terminationByDepth h = ⋃ t ∈ cgTrees h, treeCylinder t) ∧
      (∀ h : ℕ, (↑(cgTrees h) : Set CGTree).PairwiseDisjoint treeCylinder) ∧
      (∀ h : ℕ, BinaryTreeAddressLaw.law p hp0 hp1 (terminationByDepth h) =
        ENNReal.ofReal (cgTotal p (1 - p) h)) ∧
      cgTotal p (1 - p) 0 = 0 ∧
      (∀ h : ℕ, cgTotal p (1 - p) (h + 1) = (1 - p) + p * (cgTotal p (1 - p) h) ^ 2) ∧
      (∀ h : ℕ, MeasurableSet (terminationByDepth h)) ∧
      Monotone terminationByDepth ∧
      MeasurableSet eventualTermination ∧
      Tendsto (fun h => BinaryTreeAddressLaw.law p hp0 hp1 (terminationByDepth h)) atTop
        (𝓝 (BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination)) ∧
      IsLeast {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ s = 1 - p + p * s ^ 2}
        (BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination).toReal ∧
      (p ≤ 1 / 2 → BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination = 1) ∧
      (1 / 2 < p → BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination =
        ENNReal.ofReal ((1 - p) / p)) ∧
      (p = 2 / 3 → (BinaryTreeAddressLaw.law p hp0 hp1 eventualTermination).toReal = 1 / 2 ∧
        (BinaryTreeAddressLaw.law p hp0 hp1 eventualTerminationᶜ).toReal = 1 / 2)
    := by
  refine ⟨?_, ?_, fun _ _ h => treeCylinder_disjoint_of_ne h,
    terminationByDepth_eq_biUnion, pairwiseDisjoint_treeCylinder_cgTrees,
    law_terminationByDepth hp0 hp1, ?_, cgTotal_succ p (1 - p),
    measurableSet_terminationByDepth,
    monotone_nat_of_le_succ terminationByDepth_subset_succ,
    MeasurableSet.iUnion measurableSet_terminationByDepth, tendsto_law_terminationByDepth hp0 hp1,
    isLeast_law_eventualTermination hp0 hp1, law_eventualTermination_of_le hp0 hp1,
    law_eventualTermination_of_gt hp0 hp1, ?_⟩
  · intro t
    rw [treeCylinder_weight hp0 hp1 t, (address_card_and_weight p (1 - p) t []).1]
  · intro t
    exact (address_card_and_weight p (1 - p) t []).2
  · simp [cgTotal, cgTrees]
  · rintro rfl
    obtain ⟨ht, hn⟩ := law_eventualTermination_two_thirds
    constructor
    · rw [ht]
      norm_num
    · rw [hn]
      norm_num

end Cslib.BinaryGrammarTerminationWanted
