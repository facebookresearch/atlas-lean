/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TreeChildHybridization
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the tree-child hybridization algorithm

The trees `((0,1),2)` and `((0,2),1)` conflict: their cherries are not trivial, no tree-child
network without a reticulation displays both, and an explicit network with one reticulation does.
So the program rejects them for `k = 0` and accepts them for `k = 1`, with certificates. Further
tests take a negative parameter, a single taxon, and the safe pick of a trivial cherry in two
different trees on four taxa.
-/

open MathlibExt.Biology.Phylogenetics.TreeCount Cslib.Decidability
open WantedExt.Biology.TreeChildHybridizationWanted

namespace DomainsTest.Biology.Phylogenetics.TreeChildHybridization

private def leftTree : PlaneTree ℕ := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

private def rightTree : PlaneTree ℕ := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1)

/-- Two conflicting trees on three taxa. -/
private def pair : List (PlaneTree.On (Finset.range 3)) :=
  [⟨leftTree, by decide⟩, ⟨rightTree, by decide⟩]

/-- The cherries `{0, 1}` and `{0, 2}` of the two trees are distinct and not trivial. -/
private theorem pair_not_trivial (x y : ℕ) : ¬ TrivialCherry (reduceTrees 3 pair []) x y := by
  rintro ⟨⟨T, hT, hc⟩, h⟩
  have hred : reduceTrees 3 pair [] = [leftTree, rightTree] := rfl
  rw [hred] at hT h
  have hmem : x ≤ 2 ∧ y ≤ 2 := by
    have key : ∀ a ∈ ({x, y} : Finset ℕ), a ≤ 2 := by
      rcases List.mem_cons.1 hT with rfl | hT
      · have h1 : ({x, y} : Finset ℕ) = {0, 1} := by simpa [leftTree, treeCherries] using hc.2
        rw [h1]; decide
      · obtain rfl := List.mem_singleton.1 hT
        have h1 : ({x, y} : Finset ℕ) = {0, 2} := by simpa [rightTree, treeCherries] using hc.2
        rw [h1]; decide
    exact ⟨key x (by simp), key y (by simp)⟩
  have h1 := h leftTree (by simp)
  have h2 := h rightTree (by simp)
  obtain ⟨hx, hy⟩ := hmem
  unfold IsCherry at h1 h2
  revert h1 h2
  have h3 := hc.1
  interval_cases x <;> interval_cases y <;> first | exact absurd rfl h3 | decide

/-- By the bound for the number of cherries, no sequence of weight `0` reduces both trees. -/
private theorem pair_no_sequence (S : Sequence) (hS : IsTreeChildSequence 3 pair S) :
    ¬ weight 3 S ≤ 0 := by
  intro hw
  have h := (exists_treeChildHybridization_algorithm.2 3 pair (by decide) (by simp [pair])).2 [] 0
    ⟨S, ⟨List.nil_prefix, hS⟩, hw⟩ pair_not_trivial
  have hcard : (collectionCherries (reduceTrees 3 pair [])).card = 2 := by decide
  rw [hcard] at h
  omega

/-- A network with the reticulation vertex `3` that displays both trees. -/
private def net : Network where
  vertices := 7
  root := 6
  arcs := [(3, 0), (4, 1), (4, 3), (5, 2), (5, 3), (6, 5), (6, 4)]
  labels := [0, 1, 2]

private theorem net_arc {u v : ℕ} (h : Arc net u v) : v < u ∧ u < 7 := by
  have key : ∀ e ∈ net.arcs, e.2 < e.1 ∧ e.1 < 7 := by decide
  exact key _ h

private theorem net_isNetwork : IsNetwork 3 net := by
  have hdec : ∀ {u v : ℕ}, Relation.TransGen (Arc net) u v → v < u := by
    intro u v h
    induction h with
    | single h => exact (net_arc h).1
    | tail _ h ih => exact (net_arc h).1.trans ih
  refine ⟨by decide, by decide, by decide, rfl, by decide, by decide,
    fun v _ h => absurd (hdec h) (lt_irrefl v), ?_, ?_⟩
  · have s5 : Relation.ReflTransGen (Arc net) 6 5 := .single (by unfold Arc; decide)
    have s4 : Relation.ReflTransGen (Arc net) 6 4 := .single (by unfold Arc; decide)
    have s3 : Relation.ReflTransGen (Arc net) 6 3 := s4.tail (by unfold Arc; decide)
    have s2 : Relation.ReflTransGen (Arc net) 6 2 := s5.tail (by unfold Arc; decide)
    have s1 : Relation.ReflTransGen (Arc net) 6 1 := s4.tail (by unfold Arc; decide)
    have s0 : Relation.ReflTransGen (Arc net) 6 0 := s3.tail (by unfold Arc; decide)
    intro v hv
    change v < 7 at hv
    change Relation.ReflTransGen (Arc net) 6 v
    interval_cases v
    exacts [s0, s1, s2, s3, s4, s5, .refl]
  · rw [ite_eq_right (by decide)]
    decide

private theorem net_treeChild : TreeChild net := by
  have key : ∀ v < 7, outdegree net v ≠ 0 → ∃ e ∈ net.arcs, e.1 = v ∧ indegree net e.2 = 1 := by
    decide
  intro v hv h
  obtain ⟨⟨a, w⟩, he, rfl, hw⟩ := key v hv h
  exact ⟨w, he, hw⟩

private theorem net_path {u v : ℕ} {p : List ℕ}
    (h : p.head? = some u ∧ p.getLast? = some v ∧ 2 ≤ p.length ∧ p.Nodup)
    (hc : ∀ e ∈ p.zip p.tail, e ∈ net.arcs) : DirectedPath net u v p := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  clear h
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    cases p with
    | nil => exact .singleton _
    | cons b p =>
      refine .cons_cons (hc (a, b) (by simp)) (ih fun e he => hc e ?_)
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he ⊢
      exact .inr he

private theorem net_displays : ∀ T ∈ pair, Displays net T.val := by
  have e0 : Embeds net (.leaf 0) 0 ∅ := .leaf 0 0 rfl
  have e1 : Embeds net (.leaf 1) 1 ∅ := .leaf 1 1 rfl
  have e2 : Embeds net (.leaf 2) 2 ∅ := .leaf 2 2 rfl
  intro T hT
  rcases List.mem_cons.1 hT with rfl | hT
  · refine ⟨6, _, .node _ _ 6 4 2 [6, 4] [6, 5, 2] _ _ (.node _ _ 4 0 1 [4, 3, 0] [4, 1] _ _ e0 e1
      (net_path (by decide) (by decide)) (net_path (by decide) (by decide)) ?_) e2
      (net_path (by decide) (by decide)) (net_path (by decide) (by decide)) ?_⟩ <;> decide
  · obtain rfl := List.mem_singleton.1 hT
    refine ⟨6, _, .node _ _ 6 5 1 [6, 5] [6, 4, 1] _ _ (.node _ _ 5 0 2 [5, 3, 0] [5, 2] _ _ e0 e2
      (net_path (by decide) (by decide)) (net_path (by decide) (by decide)) ?_) e1
      (net_path (by decide) (by decide)) (net_path (by decide) (by decide)) ?_⟩ <;> decide

private theorem pair_feasible : Feasible 3 pair 1 :=
  ⟨net, net_isNetwork, net_treeChild, net_displays, by decide⟩

/-- One program and one constant from the theorem serve all four decision regimes: it halts and
rejects `pair` for `k = 0` and for `k = -2`, halts and accepts `pair` for `k = 1` with weight-1
certificates, and halts and accepts the single-taxon instance within `C` steps with an empty
sequence and a valid one-vertex network. -/
example : ∃ (prog : List RAMInstr) (C : ℕ), 0 < C ∧
    (∃ steps ≤ C * timeBound 3 2 0,
      let s := ramExecN prog steps (ramInit (encodeInput 3 pair 0))
      prog.length ≤ s.pc ∧ s.acc = 0) ∧
    (∃ steps ≤ C * timeBound 3 2 0,
      let s := ramExecN prog steps (ramInit (encodeInput 3 pair (-2)))
      prog.length ≤ s.pc ∧ s.acc = 0) ∧
    (∃ steps ≤ C * timeBound 3 2 1,
      let s := ramExecN prog steps (ramInit (encodeInput 3 pair 1))
      prog.length ≤ s.pc ∧ s.acc = 1 ∧
      ∃ (S : Sequence) (N : Network), IsTreeChildSequence 3 pair S ∧ weight 3 S = 1 ∧
        IsNetwork 3 N ∧ TreeChild N ∧ (∀ T ∈ pair, Displays N T.val) ∧ hybridization N ≤ 1 ∧
        Outputs s (encodeCertificates S N)) ∧
    (∃ steps ≤ C,
      let s := ramExecN prog steps (ramInit (encodeInput 1 [⟨.leaf 0, by decide⟩] 0))
      prog.length ≤ s.pc ∧ s.acc = 1 ∧
      ∃ (S : Sequence) (N : Network), S.pairs = [] ∧ IsNetwork 1 N ∧ N.vertices = 1 ∧
        N.arcs = [] ∧ Outputs s (encodeCertificates S N)) := by
  obtain ⟨prog, C, hC, h⟩ := exists_treeChildHybridization_algorithm.1
  refine ⟨prog, C, hC, ?_, ?_, ?_, ?_⟩
  · obtain ⟨steps, hs, hpc, h01, -, hcert⟩ := h 3 pair 0 (by decide) (by simp [pair])
    refine ⟨steps, hs, hpc, h01.resolve_right fun h1 => ?_⟩
    obtain ⟨S, N, hS, hw, -⟩ := hcert h1
    exact pair_no_sequence S hS hw
  · obtain ⟨steps, hs, hpc, h01, hiff, -⟩ := h 3 pair (-2) (by decide) (by simp [pair])
    refine ⟨steps, hs, hpc, h01.resolve_right fun h1 => ?_⟩
    obtain ⟨N, -, -, -, hk⟩ := hiff.1 h1
    omega
  · obtain ⟨steps, hs, hpc, -, hiff, hcert⟩ := h 3 pair 1 (by decide) (by simp [pair])
    have h1 := hiff.2 pair_feasible
    obtain ⟨S, N, hS, hw, hN, hT, hD, hk, hO⟩ := hcert h1
    have hne := pair_no_sequence S hS
    exact ⟨steps, hs, hpc, h1, S, N, hS, by omega, hN, hT, hD, by exact_mod_cast hk, hO⟩
  · obtain ⟨steps, hs, hpc, -, hiff, hcert⟩ := h 1 [⟨.leaf 0, by decide⟩] 0 (by decide) (by simp)
    have hf : Feasible 1 [⟨.leaf 0, by decide⟩] 0 := by
      refine ⟨⟨1, 0, [], [0]⟩, ⟨by decide, by decide, by decide, rfl, by decide, by decide,
        fun v _ hv => ?_, fun v hv => ?_, by simp⟩, fun v _ hv => absurd rfl hv, fun T hT => ?_,
        by decide⟩
      · rcases hv with hv | ⟨-, hv⟩ <;> simp [Arc] at hv
      · obtain rfl : v = 0 := by simpa using hv
        exact .refl
      · obtain rfl := List.mem_singleton.1 hT
        exact ⟨0, ∅, .leaf 0 0 rfl⟩
    have h1 := hiff.2 hf
    obtain ⟨S, N, -, hw, hN, -, -, -, hO⟩ := hcert h1
    have hN1 := hN.2.2.2.2.2.2.2.2
    rw [ite_eq_left rfl] at hN1
    change steps ≤ C * timeBound 1 1 0 at hs
    refine ⟨steps, by simpa [timeBound] using hs, hpc, h1, S, N, ?_, hN, hN1.1, hN1.2.1, hO⟩
    rw [weight] at hw
    exact List.length_eq_zero_iff.1 (by omega)

/-- Two trees on three taxa with different labelled cherries are infeasible for `k = 0`. -/
example : ¬ Feasible 3 pair 0 := by
  obtain ⟨prog, C, -, h⟩ := exists_treeChildHybridization_algorithm.1
  obtain ⟨steps, -, -, -, hiff, hcert⟩ := h 3 pair 0 (by decide) (by simp [pair])
  intro hf
  obtain ⟨S, N, hS, hw, -⟩ := hcert (hiff.2 hf)
  exact pair_no_sequence S hS hw

/-- Two different trees on four taxa with the trivial cherry `{0, 1}`. -/
private def quartets : List (PlaneTree.On (Finset.range 4)) :=
  [⟨.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3), by decide⟩,
    ⟨.node (.node (.node (.leaf 1) (.leaf 0)) (.leaf 3)) (.leaf 2), by decide⟩]

/-- The trivial cherry can be picked first in both orders without a larger weight: the sequence
`(0,1), (1,2), (1,3), (2,3)` with the last taxon `3` has weight `1`. -/
example : (∃ S, CompletesPrefix 4 quartets [(0, 1)] S ∧ weight 4 S ≤ 1) ∧
    ∃ S, CompletesPrefix 4 quartets [(1, 0)] S ∧ weight 4 S ≤ 1 := by
  have hS : CompletesPrefix 4 quartets [] ⟨[(0, 1), (1, 2), (1, 3), (2, 3)], 3⟩ :=
    ⟨List.nil_prefix, by decide, by decide, by decide, by decide⟩
  have hred : reduceTrees 4 quartets [] = quartets.map (·.val) := rfl
  have hc : TrivialCherry (reduceTrees 4 quartets []) 0 1 ∧
      TrivialCherry (reduceTrees 4 quartets []) 1 0 := by
    rw [hred]
    unfold TrivialCherry IsCherry
    decide
  have h := (exists_treeChildHybridization_algorithm.2 4 quartets (by decide)
    (by simp [quartets])).1 []
  obtain ⟨S, h1, h2⟩ := h 0 1 ⟨_, hS⟩ hc.1 (by decide)
  obtain ⟨S', h3, h4⟩ := h 1 0 ⟨_, hS⟩ hc.2 (by decide)
  exact ⟨⟨S, h1, (h2 _ hS).trans (by decide)⟩, S', h3, (h4 _ hS).trans (by decide)⟩

end DomainsTest.Biology.Phylogenetics.TreeChildHybridization
