/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Evolutionary histories of a gene family in a species tree

A gene family evolves in a species tree from a single ancestral gene through speciations, losses,
duplications and (in the DLT-model) horizontal transfers to an incomparable species. The
*histories* are the ordered trees of the gene copies with their species and events, and the
combinatorial grammar of the source describes them recursively: a history rooted in the species `u`
is, if `u` is a leaf, an extant gene, and otherwise a speciation (the genes continuing in both
children of `u`, or in one of them with the other copy lost), then in every case also a duplication
(two histories rooted in `u`, the second being the novel copy) or a transfer (a history rooted in
`u` and a history rooted in a receiver species).

A species tree is an inductive tree with leaves, unary nodes (the time-slice nodes of a ranked
tree) and binary nodes, and its nodes are addressed by paths (`false` to the only or left child,
`true` to the right child). The species that may receive a transfer from `u` are given by a
relation: the nodes incomparable with `u` in an unranked tree, the other nodes of the same time
slice (the same depth) in a ranked tree, and none in the DL-model.

## Main definitions

* `STree`, `STree.sub`: species trees and the subtree at a path;
* `STree.IsRanked`: a ranked species tree of size `k`: a unary-binary tree whose leaves are at depth
  `k - 1` and with exactly one binary node at each smaller depth (the tree `T_π` of the source, the
  time slices being the depths);
* `unrankedReceivers`, `rankedReceivers`, `noReceivers`: the donor–receiver relations of the
  unranked DLT, ranked DLT and DL models;
* `History`, `History.size`, `historyCount`: the histories rooted in a species (with the flag of the
  Speciation-Loss model), their size (number of extant genes) and their number;
* `caterpillar`, `completeTree`: the species trees of the source's examples.

## References

* C. Chauve, Y. Ponty and M. Wallner, *Counting and sampling gene family evolutionary histories in
  the duplication-loss and duplication-loss-transfer models*, Journal of Mathematical Biology 80
  (2020) 1353–1388, doi:10.1007/s00285-019-01465-x (arXiv:1905.04971v1): Section 2 (the model),
  Section 3 and Section 4.1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.GeneFamilyHistories

/-- A **species tree**: leaves, unary nodes (the nodes of the time slices of a ranked tree) and
binary nodes. -/
inductive STree : Type
  | leaf : STree
  | unary (c : STree) : STree
  | binary (l r : STree) : STree

/-- A path from the root: `false` is the only or left child, `true` the right child. -/
abbrev Path := List Bool

namespace STree

/-- The subtree at a path, if the path is a node of the tree. -/
def sub : STree → Path → Option STree
  | t, [] => some t
  | leaf, _ :: _ => none
  | unary c, false :: p => sub c p
  | unary _, true :: _ => none
  | binary l _, false :: p => sub l p
  | binary _ r, true :: p => sub r p

/-- The number of leaves, the size of the tree. -/
def size : STree → ℕ
  | leaf => 1
  | unary c => c.size
  | binary l r => l.size + r.size

/-- The tree has no unary node: an unranked species tree. -/
def IsBinaryTree : STree → Prop
  | leaf => True
  | unary _ => False
  | binary l r => l.IsBinaryTree ∧ r.IsBinaryTree

/-- All the leaves are at depth `d`. -/
def LeavesAtDepth : STree → ℕ → Prop
  | leaf, d => d = 0
  | unary _, 0 => False
  | unary c, d + 1 => c.LeavesAtDepth d
  | binary _ _, 0 => False
  | binary l r, d + 1 => l.LeavesAtDepth d ∧ r.LeavesAtDepth d

/-- The number of binary nodes at depth `d`. -/
def binaryAt : STree → ℕ → ℕ
  | leaf, _ => 0
  | unary _, 0 => 0
  | unary c, d + 1 => c.binaryAt d
  | binary _ _, 0 => 1
  | binary l r, d + 1 => l.binaryAt d + r.binaryAt d

/-- **A ranked species tree of size `k`**, encoded as the unary-binary tree `T_π` of the source:
all the leaves are at depth `k - 1` (every lineage has a node in each of the `k` time slices, the
slices being the depths) and there is exactly one binary node (one speciation) at each depth
smaller than `k - 1`. -/
def IsRanked (S : STree) (k : ℕ) : Prop :=
  0 < k ∧ S.LeavesAtDepth (k - 1) ∧ ∀ d < k - 1, S.binaryAt d = 1

end STree

/-- The nodes incomparable with `u` in the tree `S` (neither an ancestor nor a descendant of `u`):
the possible receivers of a transfer in the unranked DLT-model. -/
def unrankedReceivers (S : STree) (u v : Path) : Prop :=
  S.sub v ≠ none ∧ ¬ u <+: v ∧ ¬ v <+: u

/-- The other nodes of the time slice of `u` in a ranked species tree `S`: the nodes at the same
depth. These are the possible receivers of a transfer in the ranked DLT-model. -/
def rankedReceivers (S : STree) (u v : Path) : Prop :=
  S.sub v ≠ none ∧ v.length = u.length ∧ v ≠ u

/-- No receiver: the DL-model, which has no transfers. -/
def noReceivers (_u _v : Path) : Prop := False

/-- **The histories** of a gene family rooted in the species `u` of the species tree `S`, as the
combinatorial class of the source's grammar. `rcv u v` says that `v` can receive a transfer from
`u`. A speciation at a binary node sends the gene to both children or loses one copy; with `sl`
(the Speciation-Loss model) a speciation always loses one copy. -/
inductive History (S : STree) (rcv : Path → Path → Prop) (sl : Bool) : Path → Type
  /-- An extant gene in a species that is a leaf. -/
  | extant {u : Path} : S.sub u = some .leaf → History S rcv sl u
  /-- A speciation at a unary node. -/
  | specUnary {u : Path} (hu : ∃ c, S.sub u = some (.unary c))
      (h : History S rcv sl (u ++ [false])) : History S rcv sl u
  /-- A speciation at a binary node, both copies being kept. -/
  | spec {u : Path} (hu : ∃ l r, S.sub u = some (.binary l r)) (hsl : sl = false)
      (hl : History S rcv sl (u ++ [false])) (hr : History S rcv sl (u ++ [true])) :
      History S rcv sl u
  /-- A speciation at a binary node, the gene of the left child being lost. -/
  | lossLeft {u : Path} (hu : ∃ l r, S.sub u = some (.binary l r))
      (hr : History S rcv sl (u ++ [true])) : History S rcv sl u
  /-- A speciation at a binary node, the gene of the right child being lost. -/
  | lossRight {u : Path} (hu : ∃ l r, S.sub u = some (.binary l r))
      (hl : History S rcv sl (u ++ [false])) : History S rcv sl u
  /-- A duplication: two histories in `u`, the second being the novel copy. -/
  | dup {u : Path} (hu : S.sub u ≠ none) (h₁ h₂ : History S rcv sl u) : History S rcv sl u
  /-- A transfer to a receiver `v` of `u`: a history in `u` and a history in `v`. -/
  | trans {u v : Path} (hu : S.sub u ≠ none) (hv : rcv u v) (h₁ : History S rcv sl u)
      (h₂ : History S rcv sl v) : History S rcv sl u

namespace History

variable {S : STree} {rcv : Path → Path → Prop} {sl : Bool}

/-- **The size** of a history: its number of extant genes. -/
def size : {u : Path} → History S rcv sl u → ℕ
  | _, extant _ => 1
  | _, specUnary _ h => h.size
  | _, spec _ _ hl hr => hl.size + hr.size
  | _, lossLeft _ hr => hr.size
  | _, lossRight _ hl => hl.size
  | _, dup _ h₁ h₂ => h₁.size + h₂.size
  | _, trans _ _ h₁ h₂ => h₁.size + h₂.size

end History

-- The set is finite in every model: each duplication and transfer has two children that are
-- histories, so it adds an extant gene, and a lineage has at most as many speciations as the depth
-- of the species tree.
/-- **The number of histories of size `n`** rooted in the species `u`. -/
noncomputable def historyCount (S : STree) (rcv : Path → Path → Prop) (sl : Bool) (u : Path)
    (n : ℕ) : ℕ :=
  Nat.card {h : History S rcv sl u // h.size = n}

-- The mirror image of a species tree has the same number of histories.
/-- **The caterpillar**: `caterpillar k` is the caterpillar `CT_{k+1}` of the source, with `k + 1`
leaves: the leaf is the left child at every internal node, the mirror image of the source's
tree. -/
def caterpillar : ℕ → STree
  | 0 => .leaf
  | k + 1 => .binary .leaf (caterpillar k)

/-- **The complete binary tree** of height `h`. -/
def completeTree : ℕ → STree
  | 0 => .leaf
  | h + 1 => .binary (completeTree h) (completeTree h)

/-- **The events** at the nodes of the gene tree of a history. -/
inductive Event : Type
  | spec | dup | loss | trans | extant
  deriving DecidableEq

/-- **A gene tree**: an ordered rooted unary-binary tree whose nodes carry the species `s` of the
gene (a path in the species tree) and, for the leaves and the binary nodes, the event `e`. A unary
node is a speciation at a unary node of the species tree. -/
inductive GeneTree : Type
  | leaf (s : Path) (e : Event) : GeneTree
  | unary (s : Path) (c : GeneTree) : GeneTree
  | binary (s : Path) (e : Event) (l r : GeneTree) : GeneTree

namespace GeneTree

/-- The species of the root gene. -/
def species : GeneTree → Path
  | leaf s _ => s
  | unary s _ => s
  | binary s _ _ _ => s

/-- The size: the number of extant leaves. -/
def size : GeneTree → ℕ
  | leaf _ e => if e = Event.extant then 1 else 0
  | unary _ c => c.size
  | binary _ _ l r => l.size + r.size

end GeneTree

/-- **The gene trees that are histories** rooted in the species `u`, by the constraints of the
source's definition of a history together with the conventions of its model: every leaf other
than a lost copy is an extant gene in a leaf of the species tree, a loss is a leaf which is the
lost copy of a speciation at a binary node of the species tree (so a duplication or a transfer has
no lost copy), a unary gene node is a speciation at a unary species node, a speciation at a binary
node sends the genes to the two children (or, if not `sl`, loses one copy), a duplication keeps
both children in `u`, and a transfer keeps the left child in `u` and sends the right child to a
receiver of `u`. -/
def IsHistoryTree (S : STree) (rcv : Path → Path → Prop) (sl : Bool) :
    Path → GeneTree → Prop
  | u, .leaf s e => s = u ∧ e = Event.extant ∧ S.sub u = some .leaf
  | u, .unary s c =>
      s = u ∧ (∃ d, S.sub u = some (.unary d)) ∧ IsHistoryTree S rcv sl (u ++ [false]) c
  | u, .binary s e l r =>
      s = u ∧ S.sub u ≠ none ∧
        match e with
        | Event.spec =>
          (∃ a b, S.sub u = some (.binary a b)) ∧
            ((sl = false ∧ IsHistoryTree S rcv sl (u ++ [false]) l ∧
                IsHistoryTree S rcv sl (u ++ [true]) r) ∨
              (l = .leaf (u ++ [false]) Event.loss ∧ IsHistoryTree S rcv sl (u ++ [true]) r) ∨
              (r = .leaf (u ++ [true]) Event.loss ∧ IsHistoryTree S rcv sl (u ++ [false]) l))
        | Event.dup => IsHistoryTree S rcv sl u l ∧ IsHistoryTree S rcv sl u r
        | Event.trans => IsHistoryTree S rcv sl u l ∧ ∃ v, rcv u v ∧ IsHistoryTree S rcv sl v r
        | _ => False

/-- **The radicands `s_k(X)`** of the caterpillar `CT_k`: `s_1 = 0` and
`s_k(X) = ((3 X - 4) - s_{k-1}(X)²) / (X - 3)`. -/
noncomputable def caterpillarRadicand : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | k + 2 => fun X => ((3 * X - 4) - caterpillarRadicand (k + 1) X ^ 2) / (X - 3)

/-- **The recursion `q_0 = 0`, `q_{h+1} = (3 - √(5 - q_h))²`** of the complete binary trees. -/
noncomputable def completeRecursion : ℕ → ℝ
  | 0 => 0
  | h + 1 => (3 - Real.sqrt (5 - completeRecursion h)) ^ 2

end Domains.Biology.ComputationalBiology.GeneFamilyHistories
