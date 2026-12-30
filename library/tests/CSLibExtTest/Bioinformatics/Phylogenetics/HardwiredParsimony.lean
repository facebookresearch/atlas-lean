/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.HardwiredParsimonyDecision
import all CSLibExt.Bioinformatics.Phylogenetics.HardwiredParsimony
import all CSLibExt.Bioinformatics.Phylogenetics.HardwiredParsimonyDecision

/-!
# Tests for hardwired parsimony

* A rooted network with one reticulation, four internal nodes and three leaves, with a binary
  character: the network satisfies the rooted phylogenetic network predicate, its hardwired
  parsimony score is `1`, an assignment that puts the reticulation in the other state changes `2`
  edges, and the minimum multiterminal cut of its terminal-merged multigraph has size `1`.
* The same network as a network code: its edges and states are valid, the decoded score is `1`,
  the lists `[1, 1, 1, 1]` and `[1, 1, 1, 0]` of states for the nodes that are not leaves, read
  with the states of the leaves by `NetworkCode.assignment`, change `1` and `2` arcs, and the code
  satisfies the rooted-network predicate of a score at most `K` for `K = 1` but not for `K = 0`.
* A rooted binary tree with three leaves and unit costs, whose multigraph has hardwired parsimony
  score `2`, the minimum over root states of Sankoff's cost.
* The path `0 - 3 - 1 - 2` with the terminals `0`, `1` and `2`, a well-formed multiway cut
  instance: the list `[0, 1, 2, 0]` is a terminal labelling of it whose cost is `2`, while
  `[0, 1, 1, 0]` (label `1` at the terminal `2`) and `[0, 1, 2]` (three entries for four
  vertices) are not terminal labellings.
-/

public section

namespace CSLibExtTest.Bioinformatics.Phylogenetics.HardwiredParsimony

open Cslib.Bioinformatics.Phylogenetics HardwiredParsimony SimpleGraph

/-! ### A rooted network with one reticulation -/

/-- Arcs of a rooted network: internal nodes `0` (the root), `1`, `2` and `3` (a reticulation),
leaves `0`, `1`, `2`; the root has children `1` and `2`, both parents of `3`, and the leaves
hang below `1`, `3` and `2`. -/
def retArc : Fin 7 → (Fin 4 ⊕ Fin 3) × (Fin 4 ⊕ Fin 3)
  | 0 => (.inl 0, .inl 1)
  | 1 => (.inl 0, .inl 2)
  | 2 => (.inl 1, .inl 3)
  | 3 => (.inl 2, .inl 3)
  | 4 => (.inl 1, .inr 0)
  | 5 => (.inl 3, .inr 1)
  | 6 => (.inl 2, .inr 2)

/-- The underlying multigraph of `retArc`. -/
def retNet : EdgeIndexedMultigraph (Fin 4 ⊕ Fin 3) (Fin 7) where
  ends e := s((retArc e).1, (retArc e).2)
  loopless := by decide

/-- A binary character: the leaf below the reticulation has state `false`, the others `true`. -/
def retChar (j : Fin 3) : Bool := decide (j ≠ 1)

/-- A height that every arc increases. -/
def retHeight : Fin 4 ⊕ Fin 3 → ℕ
  | .inl 0 => 0
  | .inl 1 => 1
  | .inl 2 => 1
  | .inl _ => 2
  | .inr _ => 3

theorem retHeight_lt {a b : Fin 4 ⊕ Fin 3}
    (h : Relation.TransGen (fun a b => ∃ e, (retArc e).1 = a ∧ (retArc e).2 = b) a b) :
    retHeight a < retHeight b := by
  have harc : ∀ e, retHeight (retArc e).1 < retHeight (retArc e).2 := by decide
  induction h with
  | single hab =>
    obtain ⟨e, rfl, rfl⟩ := hab
    exact harc e
  | tail _ hbc ih =>
    obtain ⟨e, rfl, rfl⟩ := hbc
    exact ih.trans (harc e)

-- The arcs form a rooted phylogenetic network on the three leaves.
example : IsRootedPhylogeneticNetwork (fun e => (retArc e).1) (fun e => (retArc e).2) := by
  refine ⟨fun v hv => (retHeight_lt hv).ne rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Fintype.existsUnique_iff_card_one] <;> decide

-- All internal nodes in state `true`: only the edge to the leaf below the reticulation changes.
example : changeCount retNet (Sum.elim (fun _ => true) retChar) = 1 := by decide

-- The reticulation in state `false` and the other internal nodes in state `true`: two changes.
example : changeCount retNet (Sum.elim (fun i => decide (i ≠ 3)) retChar) = 2 := by decide

-- The hardwired parsimony score is `1`.
theorem hardwiredScore_retNet : hardwiredScore retNet retChar = 1 := by decide

-- So the minimum multiterminal cut of the terminal-merged multigraph has size `1`.
example : minMultiterminalCut (mergeLeaves retNet retChar) (Set.range Sum.inr) = 1 := by
  rw [← hardwiredScore_eq_minMultiterminalCut, hardwiredScore_retNet]

/-! ### The same network as a network code -/

/-- The code of the network above: leaf `j` is node `4 + j`. -/
def retCode : NetworkCode :=
  (4, 3, [(0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (3, 5), (2, 6)], [1, 0, 1])

theorem retCode_edgesValid : retCode.EdgesValid := by unfold NetworkCode.EdgesValid; decide

theorem retCode_statesValid : retCode.StatesValid 2 := by unfold NetworkCode.StatesValid; decide

theorem hardwiredScore_retCode :
    hardwiredScore (retCode.multigraph retCode_edgesValid)
      (retCode.character retCode_statesValid) = 1 := by
  decide

/-- A height on the decoded nodes that every arc increases. -/
def codeHeight : Fin 4 ⊕ Fin 3 → ℕ
  | .inl 0 => 0
  | .inl 1 => 1
  | .inl 2 => 1
  | .inl _ => 2
  | .inr _ => 3

private theorem codeHeight_lt {a b : Fin 4 ⊕ Fin 3}
    (h : Relation.TransGen (fun a b => ∃ e, retCode.src retCode_edgesValid e = a ∧
      retCode.tgt retCode_edgesValid e = b) a b) :
    codeHeight a < codeHeight b := by
  have harc : ∀ e, codeHeight (retCode.src retCode_edgesValid e) <
      codeHeight (retCode.tgt retCode_edgesValid e) := by decide
  induction h with
  | single hab =>
    obtain ⟨e, rfl, rfl⟩ := hab
    exact harc e
  | tail _ hbc ih =>
    obtain ⟨e, rfl, rfl⟩ := hbc
    exact ih.trans (harc e)

theorem isRooted_retCode :
    IsRootedPhylogeneticNetwork (retCode.src retCode_edgesValid)
      (retCode.tgt retCode_edgesValid) := by
  refine ⟨fun v hv => (codeHeight_lt hv).ne rfl, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [Fintype.existsUnique_iff_card_one]) <;> decide

-- The code has score at most `1` on a rooted network, and not at most `0`.
example : RootedScoreAtMost 2 retCode 1 :=
  ⟨retCode_edgesValid, retCode_statesValid, isRooted_retCode, hardwiredScore_retCode.le⟩

-- The list `[1, 1, 1, 1]` of states for the nodes that are not leaves, read with the states of
-- the leaves, changes one arc, as many as an optimal extension.
example :
    changeCount (retCode.multigraph retCode_edgesValid) (retCode.assignment [1, 1, 1, 1]) = 1 := by
  decide

-- The list `[1, 1, 1, 0]` puts the reticulation in the state of the leaf below it: two changes.
example :
    changeCount (retCode.multigraph retCode_edgesValid) (retCode.assignment [1, 1, 1, 0]) = 2 := by
  decide

example : ¬ RootedScoreAtMost 2 retCode 0 := by
  rintro ⟨h, hs, -, hK⟩
  have h1 : hardwiredScore (retCode.multigraph h) (retCode.character hs) = 1 :=
    hardwiredScore_retCode
  rw [h1] at hK
  exact absurd hK (by decide)

/-! ### A rooted binary tree -/

open FelsensteinPruning FelsensteinPruning.Tree Parsimony in
/-- The tree `(0, (1, 2))` with unit costs. -/
def treeEx : Tree (Fin 3) (Fin 3) Cost :=
  node unitCost (leaf 0) unitCost (node unitCost (leaf 1) unitCost (leaf 2))

/-- Three different observed states. -/
def treeStates : Fin 3 → Fin 3 := id

open FelsensteinPruning FelsensteinPruning.Tree Parsimony in
theorem treeEx_isUnitCost : IsUnitCost treeEx := by simp [treeEx, IsUnitCost]

-- Three different states at three leaves need two changes.
theorem hardwiredScore_treeEx :
    hardwiredScore (treeNetwork treeEx) (treeStates ∘ treeLeafLabel treeEx) = 2 := by decide

open Parsimony in
-- This is the minimum over root states of Sankoff's cost.
example : Finset.univ.inf (sankoff treeStates treeEx) = 2 := by
  rw [← hardwiredScore_treeNetwork treeStates treeEx treeEx_isUnitCost, hardwiredScore_treeEx]

/-! ### Terminal labellings of a multiway cut instance -/

open MetaMathlibExt.Complexity.NPComplete.MultiwayCut (MultiwayCutInstance WellFormed)

/-- The path `0 - 3 - 1 - 2` with the terminals `0`, `1` and `2` and the bound `0`. -/
def pathCut : MultiwayCutInstance := (4, [(0, 3), (3, 1), (1, 2)], [0, 1, 2], 0)

example : WellFormed pathCut := by unfold WellFormed; decide

-- `[0, 1, 2, 0]` gives each terminal its index and cuts the edges `(3, 1)` and `(1, 2)`.
example : IsMultiwayLabelling pathCut [0, 1, 2, 0] ∧ multiwayCutCost pathCut [0, 1, 2, 0] = 2 := by
  unfold IsMultiwayLabelling; decide

-- A wrong label at a terminal, or too few entries, is not a terminal labelling.
example : ¬ IsMultiwayLabelling pathCut [0, 1, 1, 0] ∧ ¬ IsMultiwayLabelling pathCut [0, 1, 2] := by
  unfold IsMultiwayLabelling; decide

end CSLibExtTest.Bioinformatics.Phylogenetics.HardwiredParsimony
