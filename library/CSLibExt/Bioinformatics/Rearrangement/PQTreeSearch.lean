/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Machines.RealExpRAM.Structured
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Searching a genome with a PQ-tree

The two alphabets are numbered separately. A leaf carries both its name (unique in the tree)
and its label (which can recur). Keeping names in the alignment makes it possible to recover
which occurrence was matched. We use reduced trees: an internal node has at least two children.

Source: ATLAS `af_7169c606ca6d80a4ea8720c1`, Setting and PQ-tree Search (decision).
The column representation and the postorder wire format are conventions here.
-/

@[expose] public section

namespace Cslib.Bioinformatics.PQTreeSearch

/-- A leaf with a name and a label, or an ordered list of at least two children under a P-node
(`isP = true`) or Q-node (`isP = false`). -/
inductive Tree where
  | leaf (name label : ℕ)
  | node (isP : Bool) (first second : Tree) (rest : List Tree)

mutual
  /-- Subtrees in postorder, including the whole tree last. -/
  def Tree.nodes : Tree → List Tree
    | .leaf i x => [.leaf i x]
    | .node p a b cs => a.nodes ++ b.nodes ++ Tree.nodesOf cs ++ [.node p a b cs]

  /-- Concatenate the postorders of a forest without merging identical subtrees. -/
  def Tree.nodesOf : List Tree → List Tree
    | [] => []
    | t :: ts => t.nodes ++ Tree.nodesOf ts
end

/-- The record of a single node: tag `0` and the name and label of a leaf, or tag `1` (P)
or `2` (Q), the number of children and a padding zero. In postorder an internal record
combines that many preceding subtrees, preserving their order. -/
def Tree.record : Tree → ℕ × ℕ × ℕ
  | .leaf i x => (0, i, x)
  | .node p _ _ cs => (if p then 1 else 2, cs.length + 2, 0)

/-- Leaf occurrences in the original left-to-right order, as (name, label) pairs. -/
def Tree.leaves (t : Tree) : List (ℕ × ℕ) :=
  t.nodes.filterMap fun u => match u with
    | .leaf i x => some (i, x)
    | .node .. => none

/-- Maximum number of children, zero for a single leaf. -/
def Tree.degree (t : Tree) : ℕ :=
  t.nodes.foldl (fun d u => match u with
    | .leaf .. => d
    | .node _ _ _ cs => max d (cs.length + 2)) 0

mutual
  /-- Full frontiers before deletion. First choose one frontier per child; then permute whole
  blocks at a P-node or keep or reverse the block order at a Q-node. -/
  def Tree.frontiers : Tree → Set (List (ℕ × ℕ))
    | .leaf i x => {[(i, x)]}
    | .node p a b cs => {w | ∃ blocks order : List (List (ℕ × ℕ)),
        List.Forall₂ (fun (s : Set _) v => v ∈ s)
          (a.frontiers :: b.frontiers :: Tree.choices cs) blocks ∧
        (if p then order.Perm blocks else order = blocks ∨ order = blocks.reverse) ∧
        w = order.flatten}

  /-- The possible blocks at each position of a forest, before a parent reorders them. -/
  def Tree.choices : List Tree → List (Set (List (ℕ × ℕ)))
    | [] => []
    | t :: ts => t.frontiers :: Tree.choices ts
end

/-- A tree with distinct leaf names, a genome and the two deletion budgets. -/
structure Input where
  tree : Tree
  distinct : (tree.leaves.map Prod.fst).Nodup
  genome : List ℕ
  dT : ℕ
  dS : ℕ

/-- A substitution (genome letter first), a deleted leaf, or a deleted genome letter.
The two natural numbers of a leaf are its name and label, respectively. -/
inductive Column where
  | pair (letter name label : ℕ)
  | skipTree (name label : ℕ)
  | skipString (letter : ℕ)

/-- The tree projection remembers even the leaves that were deleted. -/
def Column.leaf? : Column → Option (ℕ × ℕ)
  | .pair _ i x | .skipTree i x => some (i, x)
  | .skipString _ => none

/-- The genome projection includes letters deleted inside the chosen substring. -/
def Column.letter? : Column → Option ℕ
  | .pair y _ _ | .skipString y => some y
  | .skipTree .. => none

/-- Substitution scores (with `none` forbidding a pair) and per-symbol deletion charges. -/
structure Scoring where
  subst : ℕ → ℕ → Option ℝ
  delTree : ℕ → ℝ
  delString : ℕ → ℝ

/-- The contribution of one column. Deletion charges are subtracted. -/
noncomputable def Column.weight (σ : Scoring) : Column → Option ℝ
  | .pair y _ x => σ.subst y x
  | .skipTree _ x => some (-σ.delTree x)
  | .skipString y => some (-σ.delString y)

/-- `a` aligns a legal frontier of `t` with a substring of `s` starting at gap `i` (zero
based, including the final gap), deleting exactly `k` leaves and `l` letters, with score `v`.
One missing projection counts one deletion. Erasing deleted leaves from the chosen frontier
also accounts for smoothing: suppressing an empty or unary node changes no surviving order. -/
def Derives (t : Tree) (s : List ℕ) (σ : Scoring) (i k l : ℕ) (a : List Column) (v : ℝ) : Prop :=
  a.filterMap Column.leaf? ∈ t.frontiers ∧ i ≤ s.length ∧
    (a.filterMap Column.letter?).IsPrefix (s.drop i) ∧
    a.length - (a.filterMap Column.letter?).length = k ∧
    a.length - (a.filterMap Column.leaf?).length = l ∧
    ∃ weights, a.mapM (Column.weight σ) = some weights ∧ weights.sum = v

/-- A feasible scored alignment of the whole tree, at any start and within both budgets. -/
def Input.Feasible (I : Input) (σ : Scoring) (i : ℕ) (a : List Column) (v : ℝ) : Prop :=
  ∃ k ≤ I.dT, ∃ l ≤ I.dS, Derives I.tree I.genome σ i k l a v

/-- The Boolean relation lists allowed (genome letter, leaf label) pairs. Every legal edit
has score zero, so only existence of an alignment matters. -/
noncomputable def compatibility (h : List (ℕ × ℕ)) : Scoring where
  subst y x := if (y, x) ∈ h then some 0 else none
  delTree _ := 0
  delString _ := 0

/-- The canonical bit encoding of the postorder records, genome, budgets and allowed pairs. -/
def Input.encode (I : Input) (h : List (ℕ × ℕ)) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode
    (I.tree.nodes.map Tree.record, I.genome, I.dT, I.dS, h)

open Classical in
/-- Decision language with an optional restriction `D` on the maximum degree. Only actual
encodings of feasible instances are accepted; malformed strings have answer `false`. -/
noncomputable def search (D : ℕ → Prop) : Cslib.Complexity.DecisionProblem := fun bits =>
  decide (∃ (I : Input) (h : List (ℕ × ℕ)), I.encode h = bits ∧ D I.tree.degree ∧
    ∃ i a v, I.Feasible (compatibility h) i a v)

/-! ## Interface to the unit-cost real RAM

Inputs, output witness and the entire array of optimal subproblem scores have fixed layouts.
The latter is the table in ATLAS `af_7169c606ca6d80a4ea8720c1`, Expansion, Algorithm.
The interface specifies what a dynamic program must compute without prescribing its scratch
layout (for instance, one subset table reused across different starting positions).
-/

open Computability.RealExpRAM

/-- Header (node count, genome length, budgets), postorder triples, genome, tree and genome
charges and the substitution table by leaf occurrence and genome position. Each substitution
uses a presence bit and a score. Thus the RAM sees only input data, not any partial optima. -/
noncomputable def Input.words (I : Input) (σ : Scoring) : List ℝ :=
  [I.tree.nodes.length, I.genome.length, I.dT, I.dS].map Nat.cast ++
    I.tree.nodes.flatMap (fun u => [u.record.1, u.record.2.1, u.record.2.2].map Nat.cast) ++
    I.genome.map Nat.cast ++ I.tree.leaves.map (fun x => σ.delTree x.2) ++
    I.genome.map σ.delString ++ I.tree.leaves.flatMap fun x => I.genome.flatMap fun y =>
      match σ.subst y x.2 with
      | none => [0, 0]
      | some v => [1, v]

/-- Four output words per alignment column: tag, genome letter, leaf name and leaf label.
A missing field is padded with zero; it is the tag that indicates absence. -/
noncomputable def Column.words : Column → List ℝ
  | .pair y i x => [0, y, i, x]
  | .skipTree i x => [1, 0, i, x]
  | .skipString y => [2, y, 0, 0]

/-- Either report infeasibility by a zero flag, or return a one flag, maximum score, start,
column count and an attaining alignment, in consecutive words starting at address zero. -/
def Input.OptimalOutput (I : Input) (σ : Scoring) (mem : ℕ → ℝ) : Prop :=
  (mem 0 = 0 ∧ ¬ ∃ i a v, I.Feasible σ i a v) ∨
    ∃ i a v, I.Feasible σ i a v ∧ (∀ j b w, I.Feasible σ j b w → w ≤ v) ∧
      let out := [1, v, (i : ℝ), (a.length : ℝ)] ++ a.flatMap Column.words
      ∀ r : Fin out.length, mem r = out.get r

/-- The DP table follows the reserved output area. Each postorder node, start gap and pair
of exact deletion counts has a feasibility bit and, when feasible, the best score. Counts
above the respective total numbers of leaves and letters need no storage. -/
def Input.ScoreTable (I : Input) (σ : Scoring) (mem : ℕ → ℝ) : Prop :=
  let m := I.tree.leaves.length
  let n := I.genome.length
  let d := min I.dT m + 1
  let e := min I.dS n + 1
  ∀ j : Fin I.tree.nodes.length, ∀ i ≤ n, ∀ k < d, ∀ l < e,
    let r := 4 * (1 + m + n) + 2 * (((j.val * (n + 1) + i) * d + k) * e + l)
    let scores := {v | ∃ a, Derives (I.tree.nodes.get j) I.genome σ i k l a v}
    (mem r = 0 ∧ scores = ∅) ∨ (mem r = 1 ∧ IsGreatest scores (mem (r + 1)))

/-- Check all indirect addresses during a run, not just the final memory. Direct operands
of a fixed finite program occupy constant space. Follow the RAM's own instruction effects,
rejecting exponentiation; `run` separately requires a successful halt within the fuel. -/
def AccessSafe (code : List Instruction) (space : ℕ) : ℕ → ℕ → (ℕ → ℝ) → Prop
  | 0, _, _ => True
  | fuel + 1, pc, mem =>
    match code[pc]? with
    | none | some (.exp ..) => False
    | some .halt => True
    | some (.branchLE a b yes no) =>
      AccessSafe code space fuel (if mem a ≤ mem b then yes else no) mem
    | some op =>
      (match op with
       | .read _ a | .write a _ => mem a < (space : ℝ)
       | _ => True) ∧
      ∃ next, op.apply mem = some next ∧ AccessSafe code space fuel (pc + 1) next

/-- A single execution within the instruction and space bounds, producing both the DP table
and a solution (or an infeasibility flag). Input memory is zero-padded. -/
def Input.SolvedBy (I : Input) (σ : Scoring) (code : List Instruction) (time space : ℕ) : Prop :=
  let init := fun r : ℕ => (I.words σ)[r]?.getD 0
  (I.words σ).length ≤ space ∧ AccessSafe code space time 0 init ∧
    ∃ mem, run code time 0 init = some mem ∧ I.ScoreTable σ mem ∧ I.OptimalOutput σ mem

end Cslib.Bioinformatics.PQTreeSearch
