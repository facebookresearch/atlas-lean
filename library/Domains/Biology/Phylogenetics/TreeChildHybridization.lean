/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeChildHybridizationDefs
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# A fixed-parameter algorithm for the tree-child hybridization number of many trees

This module proves that one random-access program decides, for every nonempty list of rooted
binary trees on the taxa `0, …, n-1` and every integer `k`, whether the tree-child hybridization
number of the trees is at most `k`, within a constant times
`1 + (8 * max k 0)^(max k 0) n t ⌊log₂ t⌋ + n t ⌊log₂ (n t)⌋` steps, and writes a cherry picking
sequence and a tree-child network as certificates when it accepts. It also proves the two facts on
cherry picking sequences that the search rests on.

## Main definitions

* `WantedExt.Biology.TreeChildHybridizationWanted.Feasible`: some tree-child network that displays
  all the trees has reticulation number at most `k`;
* `WantedExt.Biology.TreeChildHybridizationWanted.pick`: picking a pair of taxa from a tree;
* `WantedExt.Biology.TreeChildHybridizationWanted.IsTreeChildSequence`: tree-child cherry picking
  sequences of a list of trees;
* `WantedExt.Biology.TreeChildHybridizationWanted.TrivialCherry`: the cherries that are a cherry of
  every tree with both taxa;
* `WantedExt.Biology.TreeChildHybridizationWanted.encodeInput`,
  `WantedExt.Biology.TreeChildHybridizationWanted.encodeCertificates`: the words of the input and
  of the output;
* `WantedExt.Biology.TreeChildHybridizationWanted.timeBound`: the time bound.

## Main results

* `WantedExt.Biology.TreeChildHybridizationWanted.exists_treeChildHybridization_algorithm`: the
  algorithm with its time bound and its certificates, the safe pick of a trivial cherry, and the
  bound `4k` for the number of cherries when no cherry is trivial.

## Proof outline

* *Safe picks.* Let `{x, y}` be a trivial cherry and `y` no earlier first entry. Then `y` is in
  every tree. In a completion, the first pair among `(x, y)` and `(y, x)` is moved to the front,
  after an exchange of `x` and `y` in it and in the later pairs when it is `(y, x)`. Pairs before it
  that change no tree because of the cherry are dropped where the order condition needs it. Each new
  tree is the old one restricted to a set of taxa that contains all taxa that are no earlier first
  entry, and this relation is kept by every pick.
* *At most `4k` cherries.* In a sequence of weight at most `k`, at most `2k` pairs have a first
  entry that occurs more than once as a first entry. Each cherry is removed by some pair. If the
  first entry of that pair occurs more than once, the cherry is charged to that pair; if not, a pair
  before it whose second entry is a taxon of the cherry has such a first entry, and the cherry is
  charged to that one. Each pair is charged at most once in each way.
* *Networks and sequences (Linz–Semple / Proposition 2).* In a tree-child network every non-leaf
  vertex has a chosen child of indegree one, and the chosen paths end at leaves. The vertices of
  outdegree two, descendants
  first, give a tree-child sequence whose weight is the reticulation number. Conversely, a sequence
  gives a network with one vertex for each pair and one reticulation vertex for each taxon that is a
  first entry more than once.
* *The search.* A run reads the trees, picks a given list of pairs, and then picks trivial cherries
  as long as there is one. If cherries are left, then a completion of weight at most `k` needs at
  most `4k` cherries and fewer than `k` branchings so far, and the search goes on with each of the
  at most `8k` legal ordered pairs. A run takes a constant times `n t` steps, because each step is
  paid for by a node that is read or removed.
* *The machine.* The program is written in a small language with arrays that can be set to zero in
  one step. A compiler to the random-access machine, with a constant number of machine steps for
  each step of the language, stores with each array cell the round in which it was written.

## References

* L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh,
  "A Practical Fixed-Parameter Algorithm for Constructing Tree-Child Networks from Multiple
  Binary Trees", arXiv:1907.08474 (2019), Section 2, Theorem 3 and Corollary 4, with
  Proposition 2 (crediting Linz and Semple for the cherry-picking network construction) and
  Propositions 8–9 for the structural claims, https://doi.org/10.48550/arXiv.1907.08474.
-/

@[expose] public section

namespace WantedExt.Biology.TreeChildHybridizationWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open Cslib.Decidability

/-- Feasibility is exactly `h_tc(T) ≤ k`, without assigning a minimum to an empty set. -/
def Feasible (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))) (k : ℤ) : Prop :=
  ∃ N : Network, IsNetwork n N ∧ TreeChild N ∧
    (∀ T ∈ trees, Displays N T.val) ∧ (hybridization N : ℤ) ≤ k

/-- Picking the pair `(x, y)` from a planar tree: a node whose two children are the leaves `x`
and `y`, in either order, becomes the leaf `y`, so `x` is removed and its parent suppressed;
the rest of the tree is unchanged, and so is a tree with no such node. -/
def pick (x y : ℕ) : PlaneTree ℕ → PlaneTree ℕ
  | .leaf a => .leaf a
  | .node l r =>
      if (l = .leaf x ∧ r = .leaf y) ∨ (l = .leaf y ∧ r = .leaf x)
      then .leaf y else .node (pick x y l) (pick x y r)

def reduceTree (P : List (ℕ × ℕ)) (T : PlaneTree ℕ) : PlaneTree ℕ :=
  P.foldl (fun U p => pick p.1 p.2 U) T

/-- The collection reduced by the list of pairs `P`: each tree of the collection with the
pairs of `P` picked in order (`pick`). Reduced trees may have different remaining leaf
sets. -/
def reduceTrees (n : ℕ) (trees : List (PlaneTree.On (Finset.range n)))
    (P : List (ℕ × ℕ)) : List (PlaneTree ℕ) :=
  trees.map fun T => reduceTree P T.val

/-- Distinct unordered pairs of sibling leaves, anywhere in the tree. -/
def treeCherries : PlaneTree ℕ → Finset (Finset ℕ)
  | .leaf _ => ∅
  | .node (.leaf x) (.leaf y) => if x = y then ∅ else {{x, y}}
  | .node l r => treeCherries l ∪ treeCherries r

def IsCherry (x y : ℕ) (T : PlaneTree ℕ) : Prop :=
  x ≠ y ∧ {x, y} ∈ treeCherries T

/-- A trivial cherry occurs somewhere and is a cherry wherever both leaves remain. -/
def TrivialCherry (trees : List (PlaneTree ℕ)) (x y : ℕ) : Prop :=
  (∃ T ∈ trees, IsCherry x y T) ∧
    ∀ T ∈ trees, x ∈ T.leaves → y ∈ T.leaves → IsCherry x y T

def collectionCherries (trees : List (PlaneTree ℕ)) : Finset (Finset ℕ) :=
  trees.foldl (fun C T => C ∪ treeCherries T) ∅

def forbidden (P : List (ℕ × ℕ)) : Finset ℕ :=
  (P.map Prod.fst).toFinset

def IsTreeChildSequence (n : ℕ) (trees : List (PlaneTree.On (Finset.range n)))
    (S : Sequence) : Prop :=
  S.terminal < n ∧
  (∀ p ∈ S.pairs, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
  S.pairs.Pairwise (fun p q => q.2 ≠ p.1) ∧
  ∀ T ∈ trees,
    S.pairs.foldl (fun U p => pick p.1 p.2 U) T.val = .leaf S.terminal

/-- `S` completes the prefix `P`: `P` is a prefix of the pairs of `S`, and `S` is a tree-child
cherry picking sequence for the trees (`IsTreeChildSequence`): its final singleton entry and
the entries of its pairs are taxa below `n`, the two entries of each pair differ, no pair's
second entry is the first entry of an earlier pair, and picking its pairs in order reduces
every tree to the single leaf given by its final singleton entry. The tree-child condition is
tested on the entire sequence, including the prefix/suffix boundary. -/
def CompletesPrefix (n : ℕ) (trees : List (PlaneTree.On (Finset.range n)))
    (P : List (ℕ × ℕ)) (S : Sequence) : Prop :=
  P.IsPrefix S.pairs ∧ IsTreeChildSequence n trees S

def encodePairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

/-- The input words: `n`, the number of trees, `1` if `k < 0` and `0` otherwise, and `|k|`,
followed by the preorder code of each tree in turn, where a leaf `x` is coded `0, x` and a
node with subtrees `l` and `r` is coded `1` followed by the code of `l` and then that of
`r`. -/
def encodeInput (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))) (k : ℤ) : List ℕ :=
  [n, trees.length, if k < 0 then 1 else 0, k.natAbs] ++
    trees.flatMap (fun T => encodeTree T.val)

/-- The output words for a sequence `S` and a network `N`: the number of pairs of `S`, its
final singleton entry, and the two entries of each pair in order; then the vertex count, the
root and the number of arcs of `N`, and the two endpoints of each arc in order; then the
number of labels of `N`, followed by the labels in order. -/
def encodeCertificates (S : Sequence) (N : Network) : List ℕ :=
  [S.pairs.length, S.terminal] ++ encodePairs S.pairs ++
    [N.vertices, N.root, N.arcs.length] ++ encodePairs N.arcs ++
    [N.labels.length] ++ N.labels

/-- Register zero stores output length, followed by the output words. -/
def Outputs (s : RAMState) (words : List ℕ) : Prop :=
  s.regs 0 = words.length ∧ ∀ i : Fin words.length, s.regs (i.val + 1) = words.get i

/-- The time bound `1 + (8k)^k · n · t · ⌊log₂ t⌋ + n · t · ⌊log₂ (n t)⌋` in natural
numbers, with integer binary logarithms (`Nat.log 2`) and `0 ^ 0 = 1`; the additive `1`
covers the singleton input. -/
def timeBound (n t k : ℕ) : ℕ :=
  1 + (8 * k) ^ k * n * t * Nat.log 2 t + n * t * Nat.log 2 (n * t)

section Definitions

/-! ### Lists of trees -/

/-- Every tree of the list has the taxa `0, …, n-1`. -/
private def OnX (n : ℕ) (Ts : List (PlaneTree ℕ)) : Prop :=
  ∀ T ∈ Ts, T.leaves = (Finset.range n).val

private def redL (P : List (ℕ × ℕ)) (Ts : List (PlaneTree ℕ)) : List (PlaneTree ℕ) :=
  Ts.map (reduceTree P)

/-- `S` is a tree-child sequence for the raw trees `Ts` that starts with `P`. -/
private def Comp (n : ℕ) (Ts : List (PlaneTree ℕ)) (P : List (ℕ × ℕ)) (S : Sequence) : Prop :=
  P <+: S.pairs ∧ S.terminal < n ∧
  (∀ p ∈ S.pairs, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
  S.pairs.Pairwise (fun p q => q.2 ≠ p.1) ∧
  ∀ T ∈ Ts, reduceTree S.pairs T = .leaf S.terminal

/-- `P` has a completion of weight at most `k`. -/
private def ExtW (n : ℕ) (Ts : List (PlaneTree ℕ)) (P : List (ℕ × ℕ)) (k : ℤ) : Prop :=
  ∃ S, Comp n Ts P S ∧ weight n S ≤ k

/-- Each pair of `P` picks a cherry of a tree reduced by the earlier pairs, and its second
entry is not the first entry of an earlier pair. -/
private def EffP (Ts : List (PlaneTree ℕ)) (P : List (ℕ × ℕ)) : Prop :=
  ∀ A x y B, P = A ++ (x, y) :: B →
    y ∉ forbidden A ∧ ∃ T ∈ redL A Ts, IsCherry x y T

/-- The taxa that are left in some tree. -/
private def leafSet (Ts : List (PlaneTree ℕ)) : Finset ℕ :=
  Ts.foldr (fun T C => T.leaves.toFinset ∪ C) ∅

/-- The excess of a prefix. -/
private def exc (n : ℕ) (Ts : List (PlaneTree ℕ)) (P : List (ℕ × ℕ)) : ℤ :=
  P.length + (leafSet (redL P Ts)).card - n

/-! ### The network of a sequence -/

private structure NB where
  cu : ℕ → ℕ
  rt : ℕ → ℕ
  nv : ℕ
  ar : List (ℕ × ℕ)

private def nbInit (n : ℕ) : NB := ⟨fun _ => 0, fun _ => 0, n, []⟩

/-- The top vertex of the chain above the leaf `y`. -/
private def NB.top (b : NB) (y : ℕ) : ℕ := if b.cu y = 0 then y else b.cu y

/-- A new reticulation vertex above the chain of `x`. -/
private def NB.ret (b : NB) (x : ℕ) : NB :=
  if b.rt x = 0 then
    { b with rt := Function.update b.rt x b.nv, nv := b.nv + 1, ar := b.ar ++ [(b.nv, b.top x)] }
  else b

/-- One pair `(x, y)`; `c x` is the number of pairs with first entry `x`. -/
private def nbStep (c : ℕ → ℕ) (b : NB) (p : ℕ × ℕ) : NB :=
  if c p.1 = 1 then
    { b with
      cu := Function.update b.cu p.2 b.nv
      nv := b.nv + 1
      ar := b.ar ++ [(b.nv, b.top p.2), (b.nv, b.top p.1)] }
  else
    { b.ret p.1 with
      cu := Function.update b.cu p.2 (b.ret p.1).nv
      nv := (b.ret p.1).nv + 1
      ar := (b.ret p.1).ar ++
        [((b.ret p.1).nv, b.top p.2), ((b.ret p.1).nv, (b.ret p.1).rt p.1)] }

private def nbRun (n : ℕ) (P : List (ℕ × ℕ)) : NB :=
  P.foldl (nbStep fun x => (P.map Prod.fst).count x) (nbInit n)

private def buildNet (n : ℕ) (P : List (ℕ × ℕ)) : Network :=
  { vertices := (nbRun n P).nv, root := (nbRun n P).nv - 1, arcs := (nbRun n P).ar,
    labels := List.range n }

/-! ### One run as a function -/

/-- State of one run. Tree nodes are the positions of the words `1` in the input. -/
private structure RunState where
  /-- parent node, `0` for a root -/
  par : ℕ → ℕ
  /-- `a + 1` for the first leaf child `a` that arrived, `0` for none -/
  wt : ℕ → ℕ
  /-- number of trees from which the taxon was removed -/
  rem : ℕ → ℕ
  /-- number of live records with the taxon -/
  deg : ℕ → ℕ
  /-- sum of the numbers of the live records with the taxon -/
  sm : ℕ → ℕ
  /-- number of pairs with this first entry -/
  fb : ℕ → ℕ
  /-- the live record of a pair of taxa, `0` for none -/
  en : ℕ → ℕ → ℕ
  /-- the taxa of a record -/
  rx : ℕ → ℕ
  ry : ℕ → ℕ
  /-- the nodes of a record; a record is live when this is not empty -/
  rl : ℕ → List ℕ
  /-- records are numbered `1, …, nr` -/
  nr : ℕ
  /-- number of live records -/
  al : ℕ
  /-- queue of taxa to check -/
  q : List ℕ
  /-- the pairs picked so far -/
  P : List (ℕ × ℕ)

private def RunState.init : RunState :=
  { par := fun _ => 0, wt := fun _ => 0, rem := fun _ => 0, deg := fun _ => 0, sm := fun _ => 0,
    fb := fun _ => 0, en := fun _ _ => 0, rx := fun _ => 0, ry := fun _ => 0, rl := fun _ => [],
    nr := 0, al := 0, q := [], P := [] }

/-- Update of a function at two points, the second one last. -/
private def upd2 (f : ℕ → ℕ) (a b : ℕ) (F : ℕ → ℕ) : ℕ → ℕ :=
  fun z => if z = a ∨ z = b then F (f z) else f z

private def updE (e : ℕ → ℕ → ℕ) (a b i : ℕ) : ℕ → ℕ → ℕ :=
  fun x y => if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then i else e x y

/-- Open a record for `{a, b}` if there is none. -/
private def RunState.open (r : RunState) (a b : ℕ) : RunState :=
  if r.en a b = 0 then
    { r with
      en := updE r.en a b (r.nr + 1)
      rx := Function.update r.rx (r.nr + 1) a
      ry := Function.update r.ry (r.nr + 1) b
      deg := upd2 r.deg a b (· + 1)
      sm := upd2 r.sm a b (· + (r.nr + 1))
      nr := r.nr + 1
      al := r.al + 1 }
  else r

/-- The node `g` becomes a cherry with leaves `a` and `b`. -/
private def RunState.form (r : RunState) (g a b : ℕ) : RunState :=
  { r.open a b with
    rl := Function.update (r.open a b).rl ((r.open a b).en a b)
      (g :: (r.open a b).rl ((r.open a b).en a b))
    q := r.q ++ [a, b] }

/-- A child of `g` becomes the leaf `y`. -/
private def RunState.arrive (r : RunState) (g y : ℕ) : RunState :=
  if g = 0 then r
  else if r.wt g = 0 then { r with wt := Function.update r.wt g (y + 1) }
  else r.form g (r.wt g - 1) y

private def len (T : PlaneTree ℕ) : ℕ := (encodeTree T).length

/-- Read the tree `T` whose code starts at position `o`, as a child of `g`. -/
private def RunState.parseT (r : RunState) (g o : ℕ) : PlaneTree ℕ → RunState
  | .leaf x => r.arrive g x
  | .node l h =>
      (({ r with par := Function.update r.par o g } : RunState).parseT o (o + 1) l).parseT o
        (o + 1 + len l) h

private def RunState.parseF (r : RunState) (o : ℕ) : List (PlaneTree ℕ) → RunState
  | [] => r
  | T :: Ts => (r.parseT 0 o T).parseF (o + len T) Ts

/-- First part of a pick: the record `i` of `{x, y}` is closed and `x` is removed. -/
private def RunState.close (r : RunState) (i x y : ℕ) : RunState :=
  { r with
    fb := Function.update r.fb x (r.fb x + 1)
    P := r.P ++ [(x, y)]
    rem := Function.update r.rem x (r.rem x + (r.rl i).length)
    deg := upd2 r.deg x y (· - 1)
    sm := upd2 r.sm x y (· - i)
    en := updE r.en x y 0
    al := r.al - 1
    rl := Function.update r.rl i [] }

/-- The nodes `l` become the leaf `y`, one after the other. -/
private def RunState.lift (r : RunState) (l : List ℕ) (y : ℕ) : RunState := l.foldl
    (fun r p => r.arrive (r.par p) y) r

/-- Pick `(x, y)`, whose record is `i`. -/
private def RunState.pick (r : RunState) (i x y : ℕ) : RunState :=
  let r' := (r.close i x y).lift (r.rl i) y
  { r' with q := r'.q ++ [x] }

/-- The partner of `x` in its only record. -/
private def RunState.mate (r : RunState) (x : ℕ) : ℕ := r.rx (r.sm x) + r.ry (r.sm x) - x

/-- The test for a safe pick of `x`. -/
private def RunState.safe (t : ℕ) (r : RunState) (x : ℕ) : Prop :=
  r.deg x = 1 ∧ t ≤ (r.rl (r.sm x)).length + r.rem x ∧ r.fb (r.mate x) = 0

private instance (t : ℕ) (r : RunState) (x : ℕ) : Decidable (r.safe t x) :=
    by unfold RunState.safe; infer_instance

/-- Check the taxon `x`, with `q` the rest of the queue. -/
private def RunState.check (t : ℕ) (r : RunState) (x : ℕ) (q : List ℕ) : RunState :=
  if r.safe t x then ({ r with q := q } : RunState).pick (r.sm x) x (r.mate x) else
      { r with q := q }

/-! #### Side conditions under which the memory follows the pure algorithm -/

/-- The arrival of `y` at `g` does not touch a node that is in use. -/
private def ArrOK (n : ℕ) (r : RunState) (pend : List ℕ) (g y : ℕ) : Prop :=
  y < n ∧ (g ≠ 0 → r.wt g ≠ 0 → g ∉ pend ∧ (∀ i, g ∉ r.rl i) ∧ r.wt g - 1 < n ∧ r.wt g - 1 ≠ y)

private def ParseOK (n : ℕ) (r : RunState) (g o : ℕ) : PlaneTree ℕ → Prop
  | .leaf x => ArrOK n r [] g x
  | .node l h =>
      ParseOK n { r with par := Function.update r.par o g } o (o + 1) l ∧
      ParseOK n (({ r with par := Function.update r.par o g } : RunState).parseT o (o + 1) l) o
        (o + 1 + len l) h

private def ParseFOK (n : ℕ) (r : RunState) (o : ℕ) : List (PlaneTree ℕ) → Prop
  | [] => True
  | T :: Ts => ParseOK n r 0 o T ∧ ParseFOK n (r.parseT 0 o T) (o + len T) Ts

private def LiftOK (n : ℕ) (r : RunState) (y : ℕ) : List ℕ → Prop
  | [] => True
  | p :: l => p ≠ 0 ∧ p ∉ l ∧ ArrOK n r l (r.par p) y ∧ LiftOK n (r.arrive (r.par p) y) y l

private def PickOK (n : ℕ) (r : RunState) (i x y : ℕ) : Prop :=
  x < n ∧ y < n ∧ x ≠ y ∧ i ≠ 0 ∧ LiftOK n (r.close i x y) y (r.rl i)

/-- Potential of a run: `8` for each node that is left, `1` for each entry of the queue and each
record. -/
private def pot (n t : ℕ) (r : RunState) : ℕ :=
  8 * ((n - 1) * t - ∑ x ∈ Finset.range n, r.rem x) + r.q.length + r.nr

end Definitions

section Trees

/-! ### Basic facts on picks, cherries and leaves -/

private theorem pair_eq_iff {a b x y : ℕ} :
    ({a, b} : Finset ℕ) = {x, y} ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rw [← Finset.coe_inj]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  exact Set.pair_eq_pair_iff

private theorem isCherry_leaf {x y a : ℕ} : ¬ IsCherry x y (.leaf a) := by
  simp [IsCherry, treeCherries]

private theorem isCherry_node {x y : ℕ} {l r : PlaneTree ℕ} :
    IsCherry x y (.node l r) ↔ (x ≠ y ∧ ((l = .leaf x ∧ r = .leaf y) ∨
      (l = .leaf y ∧ r = .leaf x))) ∨ IsCherry x y l ∨ IsCherry x y r := by
  cases l with
  | leaf a =>
    cases r with
    | leaf b =>
      by_cases hab : a = b
      · subst hab
        simp only [IsCherry, treeCherries, ite_true, Finset.notMem_empty, and_false, or_false,
          PlaneTree.leaf.injEq, false_iff]
        omega
      · simp only [IsCherry, treeCherries, ite_eq_right hab, Finset.mem_singleton,
          Finset.notMem_empty,
          and_false, or_false, PlaneTree.leaf.injEq, pair_eq_iff]
        constructor <;> rintro ⟨h, h' | h'⟩ <;> simp_all
    | node b c => simp [IsCherry, treeCherries]
  | node a b => simp [IsCherry, treeCherries, and_or_left]

private theorem IsCherry.symm {x y : ℕ} {T : PlaneTree ℕ} (h : IsCherry x y T) : IsCherry y x T :=
  ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩

private theorem IsCherry.mem {x y : ℕ} {T : PlaneTree ℕ} (h : IsCherry x y T) :
    x ∈ T.leaves ∧ y ∈ T.leaves := by
  induction T with
  | leaf a => exact absurd h isCherry_leaf
  | node l r hl hr =>
    simp only [PlaneTree.leaves, Multiset.mem_add]
    rcases isCherry_node.1 h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h | h
    · simp [PlaneTree.leaves]
    · simp [PlaneTree.leaves]
    · exact ⟨.inl (hl h).1, .inl (hl h).2⟩
    · exact ⟨.inr (hr h).1, .inr (hr h).2⟩

private theorem pick_of_not {x y : ℕ} {T : PlaneTree ℕ} (hxy : x ≠ y) (h : ¬ IsCherry x y T) :
    pick x y T = T := by
  induction T with
  | leaf a => rfl
  | node l r hl hr =>
    rw [isCherry_node] at h
    push Not at h
    rw [pick, ite_eq_right (by have := h.1 hxy; tauto), hl h.2.1, hr h.2.2]

private theorem leaves_nodup_node {l r : PlaneTree ℕ} (h : (PlaneTree.node l r).leaves.Nodup) :
    l.leaves.Nodup ∧ r.leaves.Nodup ∧ ∀ a ∈ l.leaves, a ∉ r.leaves := by
  simp only [PlaneTree.leaves, Multiset.nodup_add] at h
  exact ⟨h.1, h.2.1, fun a ha hb => (Multiset.disjoint_left.1 h.2.2) ha hb⟩

private theorem leaves_pick {x y : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (h : IsCherry x y T) :
    (pick x y T).leaves = T.leaves.erase x := by
  induction T with
  | leaf a => exact absurd h isCherry_leaf
  | node l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    rw [pick]
    split_ifs with hc
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [PlaneTree.leaves]
      · simp only [PlaneTree.leaves]
        rw [add_comm]
        simp
    · rcases isCherry_node.1 h with ⟨-, h⟩ | h | h
      · exact absurd h hc
      · have hx := h.mem.1
        have hr' : ¬ IsCherry x y r := fun h' => h3 x hx h'.mem.1
        rw [pick_of_not h.1 hr', PlaneTree.leaves, PlaneTree.leaves, hl h1 h,
          Multiset.erase_add_left_pos _ hx]
      · have hx := h.mem.1
        have hl' : ¬ IsCherry x y l := fun h' => h3 x h'.mem.1 hx
        rw [pick_of_not h.1 hl', PlaneTree.leaves, PlaneTree.leaves, hr h2 h,
          Multiset.erase_add_right_pos _ hx]

private theorem leaves_pick_le (x y : ℕ) {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (hxy : x ≠ y) :
    (pick x y T).leaves ≤ T.leaves := by
  by_cases h : IsCherry x y T
  · rw [leaves_pick hT h]; exact Multiset.erase_le _ _
  · rw [pick_of_not hxy h]

private theorem mem_leaves_pick {x y a : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (hxy : x ≠ y) :
    a ∈ (pick x y T).leaves ↔ a ∈ T.leaves ∧ ¬ (a = x ∧ IsCherry x y T) := by
  by_cases h : IsCherry x y T
  · rw [leaves_pick hT h, hT.mem_erase_iff]
    simp [h, and_comm]
  · simp [pick_of_not hxy h, h]

@[simp] private theorem reduceTree_nil (T : PlaneTree ℕ) : reduceTree [] T = T := rfl

@[simp] private theorem reduceTree_cons (p : ℕ × ℕ) (P : List (ℕ × ℕ)) (T : PlaneTree ℕ) :
    reduceTree (p :: P) T = reduceTree P (pick p.1 p.2 T) := rfl

private theorem reduceTree_append (P Q : List (ℕ × ℕ)) (T : PlaneTree ℕ) :
    reduceTree (P ++ Q) T = reduceTree Q (reduceTree P T) := by
  simp [reduceTree, List.foldl_append]

private theorem redL_append (P Q : List (ℕ × ℕ)) (Ts : List (PlaneTree ℕ)) :
    redL (P ++ Q) Ts = redL Q (redL P Ts) := by
  simp [redL, reduceTree_append]

@[simp] private theorem redL_nil (Ts : List (PlaneTree ℕ)) : redL [] Ts = Ts := by
  have h : reduceTree [] = id := rfl
  simp [redL, h]

private theorem redL_snoc (P : List (ℕ × ℕ)) (x y : ℕ) (Ts : List (PlaneTree ℕ)) :
    redL (P ++ [(x, y)]) Ts = (redL P Ts).map (pick x y) := by
  rw [redL_append]; rfl

private theorem pick_self {x : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) : pick x x T = T := by
  induction T with
  | leaf a => rfl
  | node l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    rw [pick, ite_eq_right, hl h1, hr h2]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h3 x (by simp [PlaneTree.leaves])
      (by simp [PlaneTree.leaves])

private theorem leaves_reduce_le (P : List (ℕ × ℕ)) {T : PlaneTree ℕ} (hT : T.leaves.Nodup) :
    (reduceTree P T).leaves ≤ T.leaves := by
  induction P generalizing T with
  | nil => exact le_rfl
  | cons p P ih =>
    have h : (pick p.1 p.2 T).leaves ≤ T.leaves := by
      by_cases hp : p.1 = p.2
      · rw [hp, pick_self hT]
      · exact leaves_pick_le _ _ hT hp
    exact (ih (Multiset.nodup_of_le h hT)).trans h

private theorem nodup_reduce (P : List (ℕ × ℕ)) {T : PlaneTree ℕ} (hT : T.leaves.Nodup) :
    (reduceTree P T).leaves.Nodup := Multiset.nodup_of_le (leaves_reduce_le P hT) hT

private theorem forbidden_append (P Q : List (ℕ × ℕ)) : forbidden (P ++ Q) =
    forbidden P ∪ forbidden Q := by
  ext a; simp [forbidden]

private theorem mem_forbidden {P : List (ℕ × ℕ)} {a : ℕ} : a ∈ forbidden P ↔ ∃ b, (a, b) ∈ P := by
  simp [forbidden]

/-- A taxon that is no first entry stays in the tree. -/
private theorem mem_leaves_reduce {P : List (ℕ × ℕ)} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) {a : ℕ}
    (ha : a ∈ T.leaves) (hP : a ∉ forbidden P) : a ∈ (reduceTree P T).leaves := by
  induction P generalizing T with
  | nil => exact ha
  | cons p P ih =>
    have h1 : a ≠ p.1 := fun h => hP (mem_forbidden.2 ⟨p.2, by simp [h]⟩)
    have h2 : a ∉ forbidden P := fun h => hP (by
      obtain ⟨b, hb⟩ := mem_forbidden.1 h
      exact mem_forbidden.2 ⟨b, List.mem_cons_of_mem _ hb⟩)
    by_cases hp : p.1 = p.2
    · rw [reduceTree_cons, hp, pick_self hT]; exact ih hT ha h2
    · exact ih (Multiset.nodup_of_le (leaves_pick_le _ _ hT hp) hT)
        ((mem_leaves_pick hT hp).2 ⟨ha, fun h => h1 h.1⟩) h2

private theorem exists_isCherry {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (h : ∀ z, T ≠ .leaf z) :
    ∃ x y, IsCherry x y T := by
  induction T with
  | leaf a => exact absurd rfl (h a)
  | node l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    cases l with
    | node a b =>
      obtain ⟨x, y, hxy⟩ := hl h1 (by simp)
      exact ⟨x, y, isCherry_node.2 (.inr (.inl hxy))⟩
    | leaf a =>
      cases r with
      | node c d =>
        obtain ⟨x, y, hxy⟩ := hr h2 (by simp)
        exact ⟨x, y, isCherry_node.2 (.inr (.inr hxy))⟩
      | leaf b =>
        refine ⟨a, b, isCherry_node.2 (.inl ⟨?_, .inl ⟨rfl, rfl⟩⟩)⟩
        rintro rfl
        exact h3 a (by simp [PlaneTree.leaves]) (by simp [PlaneTree.leaves])

private theorem mem_treeCherries {T : PlaneTree ℕ} {C : Finset ℕ} :
    C ∈ treeCherries T ↔ ∃ x y, C = {x, y} ∧ IsCherry x y T := by
  constructor
  · intro h
    induction T with
    | leaf a => simp [treeCherries] at h
    | node l r hl hr =>
      have key : (∃ a b, l = .leaf a ∧ r = .leaf b) ∨
          treeCherries (.node l r) = treeCherries l ∪ treeCherries r := by
        cases l <;> cases r <;> simp [treeCherries]
      rcases key with ⟨a, b, rfl, rfl⟩ | key
      · rw [treeCherries] at h
        split_ifs at h with hab
        · simp at h
        · exact ⟨a, b, by simpa using h, isCherry_node.2 (.inl ⟨hab, .inl ⟨rfl, rfl⟩⟩)⟩
      · rw [key, Finset.mem_union] at h
        rcases h with h | h
        · obtain ⟨x, y, h, h'⟩ := hl h; exact ⟨x, y, h, isCherry_node.2 (.inr (.inl h'))⟩
        · obtain ⟨x, y, h, h'⟩ := hr h; exact ⟨x, y, h, isCherry_node.2 (.inr (.inr h'))⟩
  · rintro ⟨x, y, rfl, h⟩; exact h.2

private theorem mem_collectionCherries {Ts : List (PlaneTree ℕ)} {C : Finset ℕ} :
    C ∈ collectionCherries Ts ↔ ∃ T ∈ Ts, ∃ x y, C = {x, y} ∧ IsCherry x y T := by
  have key : ∀ (l : List (PlaneTree ℕ)) (D : Finset (Finset ℕ)),
      C ∈ l.foldl (fun C T => C ∪ treeCherries T) D ↔ C ∈ D ∨ ∃ T ∈ l, C ∈ treeCherries T := by
    intro l
    induction l with
    | nil => simp
    | cons T l ih => intro D; simp [ih, or_assoc]
  rw [collectionCherries, key]
  simp [mem_treeCherries]

end Trees

section Sequences

/-! ### Combinatorics of tree-child sequences -/

/-! #### Cherries under picks -/

/-- A cherry stays under the pick of another pair. -/
private theorem pA_persist {x y a b : ℕ} {T : PlaneTree ℕ} (h : IsCherry x y T)
    (h1 : (a, b) ≠ (x, y)) (h2 : (a, b) ≠ (y, x)) : IsCherry x y (pick a b T) := by
  induction T with
  | leaf c => exact absurd h isCherry_leaf
  | node l r hl hr =>
    rcases isCherry_node.1 h with ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h' | h'
    · rw [pick, ite_eq_right]
      · exact h
      · simp only [PlaneTree.leaf.injEq]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 rfl
        · exact h2 rfl
    · rw [pick, ite_eq_right]
      · exact h
      · simp only [PlaneTree.leaf.injEq]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h2 rfl
        · exact h1 rfl
    · rw [pick, ite_eq_right]
      · exact isCherry_node.2 (.inr (.inl (hl h')))
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> exact isCherry_leaf h'
    · rw [pick, ite_eq_right]
      · exact isCherry_node.2 (.inr (.inr (hr h')))
      · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> exact isCherry_leaf h'

/-- A leaf has at most one partner. -/
private theorem pA_partner {x y a : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (h : IsCherry x y T)
    (h' : IsCherry x a T) : a = y := by
  induction T with
  | leaf c => exact absurd h isCherry_leaf
  | node l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    rcases isCherry_node.1 h with ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | g | g <;>
      rcases isCherry_node.1 h' with ⟨hne', ⟨g', g''⟩ | ⟨g', g''⟩⟩ | g' | g' <;>
      first
      | exact absurd g' isCherry_leaf
      | (simp only [PlaneTree.leaf.injEq] at g' g''; omega)
      | (subst g'; exact absurd g isCherry_leaf)
      | (subst g''; exact absurd g isCherry_leaf)
      | exact hl h1 g g'
      | exact hr h2 g g'
      | exact absurd g'.mem.1 (h3 _ g.mem.1)
      | exact absurd g.mem.1 (h3 _ g'.mem.1)

/-- A new cherry comes from a pick whose second entry belongs to it. -/
private theorem pA_new {x y a b : ℕ} {T : PlaneTree ℕ} (hab : a ≠ b) (h : ¬ IsCherry x y T)
    (h' : IsCherry x y (pick a b T)) : IsCherry a b T ∧ (b = x ∨ b = y) := by
  refine ⟨by_contra fun hc => h (by rwa [pick_of_not hab hc] at h'), ?_⟩
  induction T with
  | leaf c => exact absurd h' h
  | node l r hl hr =>
    rw [pick] at h'
    split_ifs at h' with hc
    · exact absurd h' isCherry_leaf
    · rcases isCherry_node.1 h' with ⟨hne, h1⟩ | h1 | h1
      · have key : ∀ (U : PlaneTree ℕ) (c : ℕ), pick a b U = .leaf c → U = .leaf c ∨ b = c := by
          intro U c hU
          cases U with
          | leaf d => exact .inl hU
          | node l' r' =>
            rw [pick] at hU
            split_ifs at hU
            exact .inr (PlaneTree.leaf.inj hU)
        by_contra hb
        push Not at hb
        refine h (isCherry_node.2 (.inl ⟨hne, ?_⟩))
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨(key _ _ h1).resolve_right hb.1, (key _ _ h2).resolve_right hb.2⟩
        · exact .inr ⟨(key _ _ h1).resolve_right hb.2, (key _ _ h2).resolve_right hb.1⟩
      · exact hl (fun g => h (isCherry_node.2 (.inr (.inl g)))) h1
      · exact hr (fun g => h (isCherry_node.2 (.inr (.inr g)))) h1

private theorem pA_nodup {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {T : PlaneTree ℕ}
    (hT : T ∈ Ts) : T.leaves.Nodup := by
  rw [hX T hT]; exact (Finset.range n).nodup

private theorem pA_mem_redL {P : List (ℕ × ℕ)} {Ts : List (PlaneTree ℕ)} {T : PlaneTree ℕ} :
    T ∈ redL P Ts ↔ ∃ U ∈ Ts, reduceTree P U = T := by
  simp [redL]

private theorem pA_nodup' {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {T : PlaneTree ℕ} (hT : T ∈ redL P Ts) : T.leaves.Nodup := by
  obtain ⟨U, hU, rfl⟩ := pA_mem_redL.1 hT
  exact nodup_reduce P (pA_nodup hX hU)

private theorem pA_lt {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {T : PlaneTree ℕ} (hT : T ∈ redL P Ts) {a : ℕ} (ha : a ∈ T.leaves) : a < n := by
  obtain ⟨U, hU, rfl⟩ := pA_mem_redL.1 hT
  have := Multiset.mem_of_le (leaves_reduce_le P (pA_nodup hX hU)) ha
  rw [hX U hU] at this
  simpa using this

/-- A taxon that is not forbidden is in all trees. -/
private theorem pA_mem {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {T : PlaneTree ℕ} (hT : T ∈ redL P Ts) {a : ℕ} (ha : a < n) (hP : a ∉ forbidden P) :
    a ∈ T.leaves := by
  obtain ⟨U, hU, rfl⟩ := pA_mem_redL.1 hT
  refine mem_leaves_reduce (pA_nodup hX hU) ?_ hP
  rw [hX U hU]
  simpa using ha

private theorem pA_first {α : Type*} {p : α → Prop} {l : List α} (h : ∃ a ∈ l, p a) :
    ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ p a ∧ ∀ b ∈ l₁, ¬ p b := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · obtain ⟨a, ha, hp⟩ := h
      have ha' : a ∈ l := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hp hc
        · exact h
      obtain ⟨l₁, b, l₂, rfl, hb, hl⟩ := ih ⟨a, ha', hp⟩
      refine ⟨c :: l₁, b, l₂, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact hl d hd

/-- A cherry that is not picked stays. -/
private theorem pA_persist_list {x y : ℕ} {R : List (ℕ × ℕ)} {T : PlaneTree ℕ} (h : IsCherry x y T)
    (hR : ∀ p ∈ R, ¬ (p = (x, y) ∨ p = (y, x))) : IsCherry x y (reduceTree R T) := by
  induction R generalizing T with
  | nil => exact h
  | cons p R ih =>
    have hp := hR p (by simp)
    push Not at hp
    exact ih (pA_persist h hp.1 hp.2) fun q hq => hR q (List.mem_cons_of_mem _ hq)

/-- The pairs after the prefix. -/
private theorem pA_rest {n : ℕ} {Ts : List (PlaneTree ℕ)} {P : List (ℕ × ℕ)} {S : Sequence}
    (hS : Comp n Ts P S) : ∃ R, S.pairs = P ++ R ∧
      ∀ T ∈ redL P Ts, reduceTree R T = .leaf S.terminal := by
  obtain ⟨⟨R, hR⟩, -, -, -, h⟩ := hS
  refine ⟨R, hR.symm, fun T hT => ?_⟩
  obtain ⟨U, hU, rfl⟩ := pA_mem_redL.1 hT
  rw [← reduceTree_append, hR, h U hU]

private theorem pA_exists_pair {R : List (ℕ × ℕ)} {T : PlaneTree ℕ} {x y z : ℕ} (h : IsCherry x y T)
    (hR : reduceTree R T = .leaf z) : ∃ p ∈ R, p = (x, y) ∨ p = (y, x) := by
  by_contra hc
  push Not at hc
  have := pA_persist_list (R := R) h (fun p hp hq => by
    rcases hq with hq | hq
    · exact (hc p hp).1 hq
    · exact (hc p hp).2 hq)
  rw [hR] at this
  exact isCherry_leaf this

/-- If a trivial cherry has two forbidden taxa, then there is no completion. -/
private theorem pA_dead {n : ℕ} {Ts : List (PlaneTree ℕ)} (_hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {S : Sequence} (hS : Comp n Ts P S) {x y : ℕ} (h : ∃ T ∈ redL P Ts, IsCherry x y T) :
    x ∉ forbidden P ∨ y ∉ forbidden P := by
  obtain ⟨R, hR, hz⟩ := pA_rest hS
  obtain ⟨T, hT, hc⟩ := h
  have hpw := hS.2.2.2.1
  rw [hR, List.pairwise_append] at hpw
  obtain ⟨p, hp, rfl | rfl⟩ := pA_exists_pair hc (hz T hT)
  · refine .inr fun hf => ?_
    obtain ⟨b, hb⟩ := mem_forbidden.1 hf
    exact hpw.2.2 _ hb _ hp rfl
  · refine .inl fun hf => ?_
    obtain ⟨b, hb⟩ := mem_forbidden.1 hf
    exact hpw.2.2 _ hb _ hp rfl

/-! #### Restrictions of a tree -/

/-- `pA_Sub T' T`: the tree `T'` is the restriction of `T` to some of its leaves. -/
private inductive pA_Sub : PlaneTree ℕ → PlaneTree ℕ → Prop where
  | leaf (a : ℕ) : pA_Sub (.leaf a) (.leaf a)
  | node {l' l r' r : PlaneTree ℕ} (hl : pA_Sub l' l) (hr : pA_Sub r' r) :
      pA_Sub (.node l' r') (.node l r)
  | left {t l : PlaneTree ℕ} (r : PlaneTree ℕ) (h : pA_Sub t l) : pA_Sub t (.node l r)
  | right {t r : PlaneTree ℕ} (l : PlaneTree ℕ) (h : pA_Sub t r) : pA_Sub t (.node l r)

private theorem pA_Sub.refl (T : PlaneTree ℕ) : pA_Sub T T := by
  induction T with
  | leaf a => exact .leaf a
  | node l r hl hr => exact .node hl hr

private theorem pA_Sub.mem {T' T : PlaneTree ℕ} (h : pA_Sub T' T) {a : ℕ} (ha : a ∈ T'.leaves) :
    a ∈ T.leaves := by
  induction h with
  | leaf b => exact ha
  | node hl hr il ir =>
    simp only [PlaneTree.leaves, Multiset.mem_add] at ha ⊢
    exact ha.imp il ir
  | left r h ih => simp only [PlaneTree.leaves, Multiset.mem_add]; exact .inl (ih ha)
  | right l h ih => simp only [PlaneTree.leaves, Multiset.mem_add]; exact .inr (ih ha)

private theorem pA_Sub.of_mem {T : PlaneTree ℕ} {a : ℕ} (ha : a ∈ T.leaves) :
    pA_Sub (.leaf a) T := by
  induction T with
  | leaf b =>
    have : a = b := by simpa [PlaneTree.leaves] using ha
    exact this ▸ .leaf a
  | node l r hl hr =>
    simp only [PlaneTree.leaves, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact .left r (hl ha)
    · exact .right l (hr ha)

private theorem pA_Sub.eq_leaf {T : PlaneTree ℕ} {a : ℕ} (h : pA_Sub T (.leaf a)) : T = .leaf a :=
    by
  cases h; rfl

private theorem pA_sub_pick {T' T : PlaneTree ℕ} (h : pA_Sub T' T) (hT : T.leaves.Nodup) {a b : ℕ}
    (hab : a ≠ b) (hb : b ∈ T.leaves → b ∈ T'.leaves) :
    pA_Sub (pick a b T') (pick a b T) := by
  induction h with
  | leaf c => exact .leaf c
  | @node l' l r' r hl hr il ir =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    simp only [PlaneTree.leaves, Multiset.mem_add] at hb
    by_cases hc : (l = .leaf a ∧ r = .leaf b) ∨ (l = .leaf b ∧ r = .leaf a)
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hl.eq_leaf, hr.eq_leaf]; exact .refl _
      · rw [hl.eq_leaf, hr.eq_leaf]; exact .refl _
    · have hl' : b ∈ l.leaves → b ∈ l'.leaves := fun hbl =>
        (hb (.inl hbl)).resolve_right fun hbr => h3 b hbl (hr.mem hbr)
      have hr' : b ∈ r.leaves → b ∈ r'.leaves := fun hbr =>
        (hb (.inr hbr)).resolve_left fun hbl => h3 b (hl.mem hbl) hbr
      have e : pick a b (.node l r) = .node (pick a b l) (pick a b r) := by
        rw [pick, ite_eq_right hc]
      rw [e, pick]
      split_ifs with hc'
      · apply pA_Sub.of_mem
        simp only [PlaneTree.leaves, Multiset.mem_add]
        rcases hc' with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact .inr ((mem_leaves_pick h2 hab).2
            ⟨hr.mem (by simp [PlaneTree.leaves]), fun h => hab h.1.symm⟩)
        · exact .inl ((mem_leaves_pick h1 hab).2
            ⟨hl.mem (by simp [PlaneTree.leaves]), fun h => hab h.1.symm⟩)
      · exact .node (il h1 hl') (ir h2 hr')
  | @left t l r h ih =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    simp only [PlaneTree.leaves, Multiset.mem_add] at hb
    rw [pick]
    split_ifs with hc
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := hb (.inr (by simp [PlaneTree.leaves]))
        rw [h.eq_leaf] at this
        exact absurd (by simpa [PlaneTree.leaves] using this) hab.symm
      · rw [h.eq_leaf]; exact .refl _
    · exact .left _ (ih h1 fun hbl => hb (.inl hbl))
  | @right t r l h ih =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    simp only [PlaneTree.leaves, Multiset.mem_add] at hb
    rw [pick]
    split_ifs with hc
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h.eq_leaf]; exact .refl _
      · have := hb (.inl (by simp [PlaneTree.leaves]))
        rw [h.eq_leaf] at this
        exact absurd (by simpa [PlaneTree.leaves] using this) hab.symm
    · exact .right _ (ih h2 fun hbr => hb (.inr hbr))

/-- `T'` is a restriction of `T` that has all leaves outside `F`. -/
private def pA_J (F : Set ℕ) (T' T : PlaneTree ℕ) : Prop :=
  T'.leaves.Nodup ∧ T.leaves.Nodup ∧ pA_Sub T' T ∧ ∀ c ∈ T.leaves, c ∉ F → c ∈ T'.leaves

private theorem pA_J.step {F : Set ℕ} {T' T : PlaneTree ℕ} (h : pA_J F T' T) {a b : ℕ} (hab : a ≠ b)
    (hb : b ∉ F) : pA_J (F ∪ {a}) (pick a b T') (pick a b T) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Multiset.nodup_of_le (leaves_pick_le _ _ h1 hab) h1,
    Multiset.nodup_of_le (leaves_pick_le _ _ h2 hab) h2,
    pA_sub_pick h3 h2 hab fun h => h4 b h hb, ?_⟩
  intro c hc hF
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hF
  exact (mem_leaves_pick h1 hab).2
    ⟨h4 c ((mem_leaves_pick h2 hab).1 hc).1 hF.1, fun h => hF.2 h.1⟩

private theorem pA_J.run {Q : List (ℕ × ℕ)} {F : Set ℕ} {T' T : PlaneTree ℕ} (h : pA_J F T' T)
    (hne : ∀ p ∈ Q, p.1 ≠ p.2) (hF : ∀ p ∈ Q, p.2 ∉ F)
    (hQ : Q.Pairwise fun p q => q.2 ≠ p.1) {z : ℕ} (hz : reduceTree Q T = .leaf z) :
    reduceTree Q T' = .leaf z := by
  induction Q generalizing F T' T with
  | nil =>
    obtain rfl : T = .leaf z := hz
    exact h.2.2.1.eq_leaf
  | cons p Q ih =>
    rw [List.pairwise_cons] at hQ
    refine ih (h.step (hne p (by simp)) (hF p (by simp)))
      (fun q hq => hne q (List.mem_cons_of_mem _ hq)) (fun q hq hc => ?_) hQ.2 hz
    rcases hc with hc | hc
    · exact hF q (List.mem_cons_of_mem _ hq) hc
    · exact hQ.1 q hq hc

/-! #### Relabelling -/

/-- Relabel the leaves of a tree. -/
private def pA_map (f : ℕ → ℕ) : PlaneTree ℕ → PlaneTree ℕ
  | .leaf a => .leaf (f a)
  | .node l r => .node (pA_map f l) (pA_map f r)

private theorem pA_map_eq_leaf {f : ℕ → ℕ} (hf : Function.Injective f) {T : PlaneTree ℕ} {a : ℕ} :
    pA_map f T = .leaf (f a) ↔ T = .leaf a := by
  cases T with
  | leaf b => simp [pA_map, hf.eq_iff]
  | node l r => simp [pA_map]

private theorem pA_map_pick {f : ℕ → ℕ} (hf : Function.Injective f) (a b : ℕ) (T : PlaneTree ℕ) :
    pA_map f (pick a b T) = pick (f a) (f b) (pA_map f T) := by
  induction T with
  | leaf c => rfl
  | node l r hl hr =>
    simp only [pick, pA_map, pA_map_eq_leaf hf]
    split_ifs
    · rfl
    · rw [pA_map, hl, hr]

private theorem pA_map_reduce {f : ℕ → ℕ} (hf : Function.Injective f) (Q : List (ℕ × ℕ))
    (T : PlaneTree ℕ) :
    pA_map f (reduceTree Q T) = reduceTree (Q.map fun p => (f p.1, f p.2)) (pA_map f T) := by
  induction Q generalizing T with
  | nil => rfl
  | cons p Q ih => simp only [reduceTree_cons, List.map_cons, ih, pA_map_pick hf]

private theorem pA_map_id {f : ℕ → ℕ} {T : PlaneTree ℕ} (h : ∀ a ∈ T.leaves, f a = a) :
    pA_map f T = T := by
  induction T with
  | leaf a => rw [pA_map, h a (by simp [PlaneTree.leaves])]
  | node l r hl hr =>
    simp only [PlaneTree.leaves, Multiset.mem_add] at h
    rw [pA_map, hl fun a ha => h a (.inl ha), hr fun a ha => h a (.inr ha)]

private theorem pA_map_swap {x y : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (h : IsCherry x y T) :
    pA_map (Equiv.swap x y) (pick y x T) = pick x y T := by
  induction T with
  | leaf a => exact absurd h isCherry_leaf
  | node l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    have hid : ∀ U : PlaneTree ℕ, x ∉ U.leaves → y ∉ U.leaves →
        pA_map (Equiv.swap x y) U = U := fun U hx hy =>
      pA_map_id fun a ha => Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ ha))
        fun e => hy (e ▸ ha)
    by_cases hc : (l = .leaf x ∧ r = .leaf y) ∨ (l = .leaf y ∧ r = .leaf x)
    · rw [pick, pick, ite_eq_left hc, ite_eq_left hc.symm, pA_map, Equiv.swap_apply_left]
    · rw [pick, pick, ite_eq_right hc, ite_eq_right fun h => hc h.symm, pA_map]
      rcases isCherry_node.1 h with ⟨-, h⟩ | h | h
      · exact absurd h hc
      · have hr' : ¬ IsCherry x y r := fun h' => h3 x h.mem.1 h'.mem.1
        rw [hl h1 h, pick_of_not h.1 hr', pick_of_not h.1.symm fun g => hr' g.symm,
          hid r (h3 x h.mem.1) (h3 y h.mem.2)]
      · have hl' : ¬ IsCherry x y l := fun h' => h3 x h'.mem.1 h.mem.1
        rw [hr h2 h, pick_of_not h.1 hl', pick_of_not h.1.symm fun g => hl' g.symm,
          hid l (fun g => h3 x g h.mem.1) fun g => h3 y g h.mem.2]

/-! #### Safe picks -/

private theorem pA_sub_pick_self {a b : ℕ} (T : PlaneTree ℕ) : pA_Sub (pick a b T) T := by
  induction T with
  | leaf c => exact .leaf c
  | node l r hl hr =>
    rw [pick]
    split_ifs with hc
    · apply pA_Sub.of_mem
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [PlaneTree.leaves]
    · exact .node hl hr

private theorem pA_notMem_pick {x y : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (hxy : x ≠ y)
    (h : x ∈ T.leaves → IsCherry x y T) : x ∉ (pick x y T).leaves := fun hx => by
  have := (mem_leaves_pick hT hxy).1 hx
  exact this.2 ⟨rfl, h this.1⟩

private theorem pA_J.mono {F G : Set ℕ} {T' T : PlaneTree ℕ} (h : pA_J F T' T) (hFG : F ⊆ G) :
    pA_J G T' T :=
  ⟨h.1, h.2.1, h.2.2.1, fun c hc hG => h.2.2.2 c hc fun hF => hG (hFG hF)⟩

/-- Assuming the pairs dropped by `K` act trivially on trees satisfying `Q`, filtering `R` by `K`
preserves `pA_J` and `Q`. -/
private theorem pA_phase {Q : PlaneTree ℕ → Prop} {K : ℕ × ℕ → Bool} {R : List (ℕ × ℕ)} {F : Set ℕ}
    {T' T : PlaneTree ℕ} (h : pA_J F T' T) (hT : Q T) (hne : ∀ p ∈ R, p.1 ≠ p.2)
    (hQ : ∀ p ∈ R, ∀ U, U.leaves.Nodup → Q U → Q (pick p.1 p.2 U))
    (hK : ∀ p ∈ R, K p = false → ∀ U, U.leaves.Nodup → Q U → pick p.1 p.2 U = U)
    (hF : ∀ p ∈ R, K p = true → p.2 ∉ F) (hR : R.Pairwise fun p q => q.2 ≠ p.1) :
    pA_J (F ∪ {c | c ∈ forbidden (R.filter K)}) (reduceTree (R.filter K) T') (reduceTree R T) ∧
      Q (reduceTree R T) := by
  induction R generalizing F T' T with
  | nil => exact ⟨h.mono Set.subset_union_left, hT⟩
  | cons p R ih =>
    rw [List.pairwise_cons] at hR
    have hne' := fun q hq => hne q (List.mem_cons_of_mem p hq)
    have hQ' := fun q hq => hQ q (List.mem_cons_of_mem p hq)
    have hK' := fun q hq => hK q (List.mem_cons_of_mem p hq)
    have hF' := fun q hq => hF q (List.mem_cons_of_mem p hq)
    cases hp : K p with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), reduceTree_cons,
        hK p (by simp) hp T h.2.1 hT]
      exact ih h hT hne' hQ' hK' hF' hR.2
    | true =>
      rw [List.filter_cons_of_pos hp, reduceTree_cons, reduceTree_cons]
      have h1 := h.step (hne p (by simp)) (hF p (by simp) hp)
      have h2 := ih h1 (hQ p (by simp) T h.2.1 hT) hne' hQ' hK' (fun q hq hKq hc => by
        rcases hc with hc | hc
        · exact hF' q hq hKq hc
        · exact hR.1 q hq hc) hR.2
      refine ⟨h2.1.mono ?_, h2.2⟩
      rintro c ((hc | hc) | hc)
      · exact .inl hc
      · refine .inr ?_
        simp only [Set.mem_singleton_iff] at hc
        exact mem_forbidden.2 ⟨p.2, by simp [hc]⟩
      · refine .inr ?_
        obtain ⟨b, hb⟩ := mem_forbidden.1 hc
        exact mem_forbidden.2 ⟨b, List.mem_cons_of_mem _ hb⟩

private theorem pA_forbidden_filter {K : ℕ × ℕ → Bool} {R : List (ℕ × ℕ)} {c : ℕ}
    (h : c ∈ forbidden (R.filter K)) : ∃ b, (c, b) ∈ R ∧ K (c, b) = true := by
  obtain ⟨b, hb⟩ := mem_forbidden.1 h
  exact ⟨b, (List.mem_filter.1 hb).1, (List.mem_filter.1 hb).2⟩

/-- Start of the comparison: `pick x y T` satisfies `pA_J F (pick x y T) T` whenever `x ∈ F` (it
removes `x` when `{x, y}` is a cherry and leaves `T` unchanged otherwise). -/
private theorem pA_J_start {x y : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (hxy : x ≠ y)
    (F : Set ℕ) (hx : x ∈ F) : pA_J F (pick x y T) T :=
  ⟨Multiset.nodup_of_le (leaves_pick_le _ _ hT hxy) hT, hT, pA_sub_pick_self T,
    fun _ hc hF => (mem_leaves_pick hT hxy).2 ⟨hc, fun h => hF (h.1 ▸ hx)⟩⟩

/-- First case: `(x, y)` comes first among the pairs of the cherry. -/
private theorem pA_moveA {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P R₁ R₂ : List (ℕ × ℕ)}
    {x y z : ℕ} (h : TrivialCherry (redL P Ts) x y) (hy : y ∉ forbidden P)
    (hU : Comp n Ts P ⟨P ++ (R₁ ++ (x, y) :: R₂), z⟩)
    (h1 : ∀ p ∈ R₁, ¬ (p = (x, y) ∨ p = (y, x))) :
    Comp n Ts (P ++ [(x, y)]) ⟨P ++ (x, y) :: (R₁.filter (fun p => p.2 ≠ x) ++ R₂), z⟩ := by
  obtain ⟨-, hz, hb, hpw, hred⟩ := hU
  obtain ⟨⟨T₀, hT₀, hc₀⟩, htr⟩ := h
  have hxy := hc₀.1
  have hyn := pA_lt hX hT₀ hc₀.mem.2
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at hpw hb
  obtain ⟨hP, ⟨hR₁, ⟨hxR₂, hR₂⟩, hR₁₂⟩, hPR⟩ := hpw
  refine ⟨⟨R₁.filter (fun p => p.2 ≠ x) ++ R₂, by simp⟩, hz, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.mem_filter] at hp
    apply hb
    tauto
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons,
      List.mem_filter, decide_eq_true_eq]
    refine ⟨hP, ⟨?_, hR₁.filter _, hR₂, fun a ha b hb => hR₁₂ a ha.1 b (.inr hb)⟩, ?_⟩
    · rintro p (hp | hp)
      · exact hp.2
      · exact hxR₂ p hp
    · intro a ha b hb
      exact hPR a ha b (by tauto)
  · intro U hU
    have hT : reduceTree P U ∈ redL P Ts := pA_mem_redL.2 ⟨U, hU, rfl⟩
    have hnd := pA_nodup' hX hT
    set T := reduceTree P U with hTdef
    have hyT := pA_mem hX hT hyn hy
    have hQT : x ∈ T.leaves → IsCherry x y T := fun hx => htr T hT hx hyT
    have hzT := hred U hU
    rw [reduceTree_append, reduceTree_append, ← hTdef, reduceTree_cons] at hzT
    have hJ := pA_J_start hnd hxy ({c | c ∈ forbidden P} ∪ {x}) (.inr rfl)
    have hph := pA_phase (Q := fun U => x ∈ U.leaves → IsCherry x y U)
      (K := fun p => decide (p.2 ≠ x)) (R := R₁) hJ hQT (fun p hp => (hb p (by tauto)).2.2)
      (fun p hp V hV hQ hx => pA_persist
        (hQ ((mem_leaves_pick hV (hb p (by tauto)).2.2).1 hx).1)
        (fun e => h1 p hp (.inl e)) fun e => h1 p hp (.inr e))
      (fun p hp hK V hV hQ => by
        have e : p.2 = x := by simpa using hK
        refine pick_of_not (hb p (by tauto)).2.2 fun hc => ?_
        rw [e] at hc
        have := pA_partner hV (hQ hc.mem.2) hc.symm
        exact h1 p hp (.inr (Prod.ext this e)))
      (fun p hp hK hc => by
        rcases hc with hc | hc
        · obtain ⟨b, hb'⟩ := mem_forbidden.1 hc
          exact hPR _ hb' p (by tauto) rfl
        · exact (by simpa using hK : p.2 ≠ x) hc) hR₁
    have hyF : y ∉ ({c | c ∈ forbidden P} ∪ {x} ∪
        {c | c ∈ forbidden (R₁.filter fun p => decide (p.2 ≠ x))} : Set ℕ) := by
      rintro ((hc | hc) | hc)
      · exact hy hc
      · exact hxy hc.symm
      · obtain ⟨b, hb', -⟩ := pA_forbidden_filter hc
        exact hR₁₂ _ hb' _ (.inl rfl) rfl
    have h2 := hph.1.step hxy hyF
    have hx' : x ∉ (reduceTree (R₁.filter fun p => decide (p.2 ≠ x)) (pick x y T)).leaves :=
      fun hx => pA_notMem_pick hnd hxy hQT (Multiset.mem_of_le (leaves_reduce_le _ hJ.1) hx)
    rw [pick_of_not hxy fun hc => hx' hc.mem.1] at h2
    rw [reduceTree_append, reduceTree_cons, reduceTree_append]
    refine h2.run (fun p hp => (hb p (by tauto)).2.2) ?_ hR₂ hzT
    rintro p hp (((hc | hc) | hc) | hc)
    · obtain ⟨b, hb'⟩ := mem_forbidden.1 hc
      exact hPR _ hb' p (by tauto) rfl
    · exact hxR₂ p hp hc
    · obtain ⟨b, hb', -⟩ := pA_forbidden_filter hc
      exact hR₁₂ _ hb' p (.inr hp) rfl
    · exact hxR₂ p hp hc

/-- Second case: `(y, x)` comes first among the pairs of the cherry. -/
private theorem pA_moveB {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P R₁ R₂ : List (ℕ × ℕ)}
    {x y z : ℕ} (h : TrivialCherry (redL P Ts) x y) (hy : y ∉ forbidden P)
    (hU : Comp n Ts P ⟨P ++ (R₁ ++ (y, x) :: R₂), z⟩)
    (h1 : ∀ p ∈ R₁, ¬ (p = (x, y) ∨ p = (y, x))) :
    Comp n Ts (P ++ [(x, y)])
      ⟨P ++ (x, y) :: (R₁.filter (fun p => p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y) ++
        R₂.map fun p => (Equiv.swap x y p.1, Equiv.swap x y p.2)), Equiv.swap x y z⟩ := by
  obtain ⟨-, hz, hb, hpw, hred⟩ := hU
  obtain ⟨⟨T₀, hT₀, hc₀⟩, htr⟩ := h
  have hxy := hc₀.1
  have hyn := pA_lt hX hT₀ hc₀.mem.2
  have hxn := pA_lt hX hT₀ hc₀.mem.1
  have hinj := (Equiv.swap x y).injective
  have hsw : ∀ a, a < n → Equiv.swap x y a < n := fun a ha => by
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at hpw hb
  obtain ⟨hP, ⟨hR₁, ⟨hyR₂, hR₂⟩, hR₁₂⟩, hPR⟩ := hpw
  have hx : x ∉ forbidden P := fun hc => by
    obtain ⟨b, hb'⟩ := mem_forbidden.1 hc
    exact hPR _ hb' (y, x) (by simp) rfl
  have hsx : ∀ p ∈ R₂, Equiv.swap x y p.2 ≠ x := fun p hp hc =>
    hyR₂ p hp (hinj (hc.trans (Equiv.swap_apply_right x y).symm))
  have hsP : ∀ q ∈ P, ∀ p ∈ R₂, Equiv.swap x y p.2 ≠ q.1 := by
    intro q hq p hp
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · exact fun hc => hy (mem_forbidden.2 ⟨q.2, by rw [hc]; exact hq⟩)
    · exact fun hc => hx (mem_forbidden.2 ⟨q.2, by rw [hc]; exact hq⟩)
    · exact hPR q hq p (by tauto)
  have hsR : ∀ q ∈ R₁, q.1 ≠ y → ∀ p ∈ R₂, Equiv.swap x y p.2 ≠ q.1 := by
    intro q hq hqy p hp
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · exact hqy.symm
    · exact absurd h4 (hyR₂ p hp)
    · exact hR₁₂ q hq p (.inr hp)
  have hpwσ : (R₂.map fun p => (Equiv.swap x y p.1, Equiv.swap x y p.2)).Pairwise
      (fun p q => q.2 ≠ p.1) := by
    rw [List.pairwise_map]
    exact hR₂.imp fun hpq hc => hpq (hinj hc)
  refine ⟨⟨R₁.filter (fun p => p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y) ++
    R₂.map fun p => (Equiv.swap x y p.1, Equiv.swap x y p.2), by simp⟩, hsw z hz, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.mem_filter, List.mem_map] at hp
    rcases hp with hp | rfl | hp | ⟨q, hq, rfl⟩
    · exact hb p (by tauto)
    · exact ⟨hxn, hyn, hxy⟩
    · exact hb p (by tauto)
    · have := hb q (by tauto)
      exact ⟨hsw _ this.1, hsw _ this.2.1, fun hc => this.2.2 (hinj hc)⟩
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons,
      List.mem_filter, decide_eq_true_eq]
    refine ⟨hP, ⟨?_, hR₁.filter _, hpwσ, ?_⟩, ?_⟩
    · rintro p (hp | hp)
      · exact hp.2.2.1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact hsx q hq
    · intro a ha b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      exact hsR a ha.1 ha.2.1 q hq
    · rintro a ha b (rfl | hb | hb)
      · intro hc
        have hc' : y = a.1 := hc
        exact hy (mem_forbidden.2 ⟨a.2, by rw [hc']; exact ha⟩)
      · exact hPR a ha b (by tauto)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
        exact hsP a ha q hq
  · intro U hU
    have hT : reduceTree P U ∈ redL P Ts := pA_mem_redL.2 ⟨U, hU, rfl⟩
    have hnd := pA_nodup' hX hT
    set T := reduceTree P U with hTdef
    have hQT : IsCherry x y T := htr T hT (pA_mem hX hT hxn hx) (pA_mem hX hT hyn hy)
    have hzT := hred U hU
    rw [reduceTree_append, reduceTree_append, ← hTdef, reduceTree_cons] at hzT
    have hJ := pA_J_start hnd hxy ({c | c ∈ forbidden P} ∪ {x}) (.inr rfl)
    have hph := pA_phase (Q := fun U => IsCherry x y U)
      (K := fun p => decide (p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y)) (R := R₁) hJ hQT
      (fun p hp => (hb p (by tauto)).2.2)
      (fun p hp V hV hQ => pA_persist hQ
        (fun e => h1 p hp (.inl e)) fun e => h1 p hp (.inr e))
      (fun p hp hK V hV hQ => by
        refine pick_of_not (hb p (by tauto)).2.2 fun hc => ?_
        have e : p.1 = y ∨ p.2 = x ∨ p.2 = y := by
          simp only [decide_eq_false_iff_not] at hK
          tauto
        rcases e with e | e | e
        · rw [e] at hc
          exact h1 p hp (.inr (Prod.ext e (pA_partner hV hQ.symm hc)))
        · rw [e] at hc
          exact h1 p hp (.inr (Prod.ext (pA_partner hV hQ hc.symm) e))
        · rw [e] at hc
          exact h1 p hp (.inl (Prod.ext (pA_partner hV hQ.symm hc.symm) e)))
      (fun p hp hK hc => by
        rcases hc with hc | hc
        · obtain ⟨b, hb'⟩ := mem_forbidden.1 hc
          exact hPR _ hb' p (by tauto) rfl
        · exact (of_decide_eq_true hK).2.1 hc) hR₁
    have hyF : y ∉ ({c | c ∈ forbidden P} ∪ {x} ∪ {c | c ∈ forbidden (R₁.filter
        fun p => decide (p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y))} : Set ℕ) := by
      rintro ((hc | hc) | hc)
      · exact hy hc
      · exact hxy hc.symm
      · obtain ⟨b, hb', hK⟩ := pA_forbidden_filter hc
        exact (of_decide_eq_true hK).1 rfl
    have h2 := hph.1.step hxy hyF
    have hx' : x ∉ (reduceTree (R₁.filter fun p =>
        decide (p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y)) (pick x y T)).leaves :=
      fun hx => pA_notMem_pick hnd hxy (fun _ => hQT)
        (Multiset.mem_of_le (leaves_reduce_le _ hJ.1) hx)
    rw [pick_of_not hxy fun hc => hx' hc.mem.1, ← pA_map_swap (nodup_reduce _ hnd) hph.2] at h2
    rw [reduceTree_append, reduceTree_cons, reduceTree_append]
    refine h2.run ?_ ?_ hpwσ (by rw [← pA_map_reduce hinj, hzT]; rfl)
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact fun hc => (hb q (by tauto)).2.2 (hinj hc)
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      rintro (((hc | hc) | hc) | hc)
      · obtain ⟨b, hb'⟩ := mem_forbidden.1 hc
        exact hsP _ hb' q hq rfl
      · exact hsx q hq hc
      · obtain ⟨b, hb', hK⟩ := pA_forbidden_filter hc
        exact hsR _ hb' (of_decide_eq_true hK).1 q hq rfl
      · exact hsx q hq hc

private theorem pA_move {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {x y : ℕ}
    (h : TrivialCherry (redL P Ts) x y) (hy : y ∉ forbidden P) {U : Sequence}
    (hU : Comp n Ts P U) :
    ∃ S, Comp n Ts (P ++ [(x, y)]) S ∧ S.pairs.length ≤ U.pairs.length := by
  obtain ⟨R, hR, hz⟩ := pA_rest hU
  obtain ⟨T, hT, hc⟩ := h.1
  obtain ⟨R₁, p, R₂, rfl, hp, h1⟩ := pA_first (pA_exists_pair hc (hz T hT))
  obtain ⟨L, z⟩ := U
  obtain rfl : L = P ++ (R₁ ++ p :: R₂) := hR
  rcases hp with rfl | rfl
  · refine ⟨_, pA_moveA hX h hy hU h1, ?_⟩
    have := List.length_filter_le (fun p : ℕ × ℕ => decide (p.2 ≠ x)) R₁
    simp only [List.length_append, List.length_cons]
    omega
  · refine ⟨_, pA_moveB hX h hy hU h1, ?_⟩
    have := List.length_filter_le
      (fun p : ℕ × ℕ => decide (p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y)) R₁
    simp only [List.length_append, List.length_cons, List.length_map]
    omega

private theorem pA_safe {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {x y : ℕ}
    (hP : ∃ S, Comp n Ts P S) (h : TrivialCherry (redL P Ts) x y) (hy : y ∉ forbidden P) :
    ∃ S, Comp n Ts (P ++ [(x, y)]) S ∧ ∀ U, Comp n Ts P U → weight n S ≤ weight n U := by
  classical
  have hex : ∃ m, ∃ U, Comp n Ts P U ∧ U.pairs.length = m := by
    obtain ⟨S, hS⟩ := hP
    exact ⟨_, S, hS, rfl⟩
  obtain ⟨U₀, hU₀, hm⟩ := Nat.find_spec hex
  obtain ⟨S, hS, hle⟩ := pA_move hX h hy hU₀
  refine ⟨S, hS, fun U hU => ?_⟩
  have := Nat.find_min' hex ⟨U, hU, rfl⟩
  simp only [weight]
  omega

/-! #### Branching and the excess -/

/-- A prefix with a completion of weight at most `k` whose trees are not all leaves can be extended
by a legal cherry. -/
private theorem pA_branch {n : ℕ} {Ts : List (PlaneTree ℕ)} (_hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {k : ℤ} (hS : ExtW n Ts P k) (h : collectionCherries (redL P Ts) ≠ ∅) :
    ∃ x y, (∃ T ∈ redL P Ts, IsCherry x y T) ∧ y ∉ forbidden P ∧
      ExtW n Ts (P ++ [(x, y)]) k := by
  classical
  obtain ⟨S, hS, hw⟩ := hS
  obtain ⟨R, hR, hz⟩ := pA_rest hS
  obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 h
  obtain ⟨T, hT, u, v, -, hc⟩ := mem_collectionCherries.1 hC
  have hex : ∃ p ∈ R, ∃ T ∈ redL P Ts, IsCherry p.1 p.2 T := by
    obtain ⟨p, hp, rfl | rfl⟩ := pA_exists_pair hc (hz T hT)
    · exact ⟨_, hp, T, hT, hc⟩
    · exact ⟨_, hp, T, hT, hc.symm⟩
  obtain ⟨R₁, ⟨x, y⟩, R₂, rfl, hp, h1⟩ := pA_first hex
  have hpw := hS.2.2.2.1
  have hb := hS.2.2.1
  rw [hR] at hpw hb
  have hsub : (P ++ (x, y) :: R₂).Sublist (P ++ (R₁ ++ (x, y) :: R₂)) :=
    List.Sublist.append_left (List.sublist_append_right _ _) _
  refine ⟨x, y, hp, ?_, ⟨P ++ (x, y) :: R₂, S.terminal⟩, ⟨⟨R₂, by simp⟩, hS.2.1,
    fun p hp => hb p (hsub.subset hp), hpw.sublist hsub, ?_⟩, ?_⟩
  · intro hf
    obtain ⟨b, hb'⟩ := mem_forbidden.1 hf
    exact (List.pairwise_append.1 hpw).2.2 _ hb' (x, y) (by simp) rfl
  · intro U hU
    have hU' : reduceTree P U ∈ redL P Ts := pA_mem_redL.2 ⟨U, hU, rfl⟩
    have key : ∀ (Q : List (ℕ × ℕ)), (∀ p ∈ Q, p.1 ≠ p.2 ∧
        ¬ IsCherry p.1 p.2 (reduceTree P U)) →
        reduceTree Q (reduceTree P U) = reduceTree P U := by
      intro Q hQ
      induction Q with
      | nil => rfl
      | cons q Q ih =>
        have := hQ q (by simp)
        rw [reduceTree_cons, pick_of_not this.1 this.2]
        exact ih fun p hp => hQ p (List.mem_cons_of_mem _ hp)
    have := hz _ hU'
    rw [reduceTree_append, key R₁ fun p hp => ⟨(hb p (by simp [hp])).2.2,
      fun hc => h1 p hp ⟨_, hU', hc⟩⟩] at this
    rw [reduceTree_append]
    exact this
  · have := hsub.length_le
    simp only [weight, hR] at hw ⊢
    omega

private theorem pA_mem_leafSet {Ts : List (PlaneTree ℕ)} {a : ℕ} :
    a ∈ leafSet Ts ↔ ∃ T ∈ Ts, a ∈ T.leaves := by
  induction Ts with
  | nil => simp [leafSet]
  | cons T Ts ih =>
    have : leafSet (T :: Ts) = T.leaves.toFinset ∪ leafSet Ts := rfl
    simp [this, ih]

private theorem pA_exc_nil {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) (hne : Ts ≠ []) :
    exc n Ts [] = 0 := by
  have : leafSet Ts = Finset.range n := by
    ext a
    rw [pA_mem_leafSet]
    constructor
    · rintro ⟨T, hT, ha⟩
      rw [hX T hT] at ha
      exact ha
    · intro ha
      obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨T, hT, by rw [hX T hT]; exact ha⟩
  simp [exc, this]

private theorem pA_exc_le {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {S : Sequence} (hS : Comp n Ts P S) : exc n Ts P ≤ weight n S := by
  obtain ⟨R, hR, hz⟩ := pA_rest hS
  have hsub : leafSet (redL P Ts) ⊆ insert S.terminal (forbidden R) := by
    intro a ha
    obtain ⟨T, hT, haT⟩ := pA_mem_leafSet.1 ha
    by_contra hc
    simp only [Finset.mem_insert, not_or] at hc
    have := mem_leaves_reduce (pA_nodup' hX hT) haT hc.2
    rw [hz T hT] at this
    exact hc.1 (by simpa [PlaneTree.leaves] using this)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h2 : (forbidden R).card ≤ R.length := by
    have := List.toFinset_card_le (R.map Prod.fst)
    rwa [List.length_map] at this
  simp only [exc, weight, hR, List.length_append]
  push_cast
  omega

private theorem pA_mem_redL_snoc {P : List (ℕ × ℕ)} {x y : ℕ} {Ts : List (PlaneTree ℕ)}
    {T : PlaneTree ℕ} :
    T ∈ redL (P ++ [(x, y)]) Ts ↔ ∃ U ∈ redL P Ts, pick x y U = T := by
  simp [redL_snoc]

private theorem pA_exc_safe {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {x y : ℕ} (h : TrivialCherry (redL P Ts) x y) (hy : y ∉ forbidden P) :
    exc n Ts (P ++ [(x, y)]) = exc n Ts P := by
  obtain ⟨⟨T₀, hT₀, hc₀⟩, htr⟩ := h
  have hxy := hc₀.1
  have hyn := pA_lt hX hT₀ hc₀.mem.2
  have hx : x ∈ leafSet (redL P Ts) := pA_mem_leafSet.2 ⟨T₀, hT₀, hc₀.mem.1⟩
  have : leafSet (redL (P ++ [(x, y)]) Ts) = (leafSet (redL P Ts)).erase x := by
    ext a
    simp only [pA_mem_leafSet, Finset.mem_erase, pA_mem_redL_snoc]
    constructor
    · rintro ⟨T, ⟨U, hU, rfl⟩, ha⟩
      refine ⟨?_, U, hU, ((mem_leaves_pick (pA_nodup' hX hU) hxy).1 ha).1⟩
      rintro rfl
      exact pA_notMem_pick (pA_nodup' hX hU) hxy
        (fun hx => htr U hU hx (pA_mem hX hU hyn hy)) ha
    · rintro ⟨hne, U, hU, ha⟩
      exact ⟨_, ⟨U, hU, rfl⟩,
        (mem_leaves_pick (pA_nodup' hX hU) hxy).2 ⟨ha, fun h => hne h.1⟩⟩
  have hpos : 0 < (leafSet (redL P Ts)).card := Finset.card_pos.2 ⟨x, hx⟩
  simp only [exc, this, Finset.card_erase_of_mem hx, List.length_append, List.length_singleton]
  omega

private theorem pA_exc_branch {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {x y : ℕ} (h : ∃ T ∈ redL P Ts, IsCherry x y T) (hn : ¬ TrivialCherry (redL P Ts) x y) :
    exc n Ts (P ++ [(x, y)]) = exc n Ts P + 1 := by
  obtain ⟨T₀, hT₀, hc₀⟩ := h
  have hxy := hc₀.1
  have h1 : ∃ T ∈ redL P Ts, x ∈ T.leaves ∧ ¬ IsCherry x y T := by
    by_contra hc
    push Not at hc
    exact hn ⟨⟨T₀, hT₀, hc₀⟩, fun T hT hx _ => hc T hT hx⟩
  obtain ⟨T₁, hT₁, hx₁, hc₁⟩ := h1
  have : leafSet (redL (P ++ [(x, y)]) Ts) = leafSet (redL P Ts) := by
    ext a
    simp only [pA_mem_leafSet, pA_mem_redL_snoc]
    constructor
    · rintro ⟨T, ⟨U, hU, rfl⟩, ha⟩
      exact ⟨U, hU, ((mem_leaves_pick (pA_nodup' hX hU) hxy).1 ha).1⟩
    · rintro ⟨U, hU, ha⟩
      by_cases hax : a = x
      · subst hax
        exact ⟨_, ⟨T₁, hT₁, rfl⟩,
          (mem_leaves_pick (pA_nodup' hX hT₁) hxy).2 ⟨hx₁, fun h => hc₁ h.2⟩⟩
      · exact ⟨_, ⟨U, hU, rfl⟩,
          (mem_leaves_pick (pA_nodup' hX hU) hxy).2 ⟨ha, fun h => hax h.1⟩⟩
  simp only [exc, this, List.length_append, List.length_singleton]
  push_cast
  omega

private theorem pA_done {n : ℕ} (hn : 2 ≤ n) {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts)
    (hne : Ts ≠ [])
    {P : List (ℕ × ℕ)} (hP : EffP Ts P) (h : collectionCherries (redL P Ts) = ∅) :
    ∃ hP0 : P ≠ [], Comp n Ts P ⟨P, (P.getLast hP0).2⟩ ∧
      weight n ⟨P, (P.getLast hP0).2⟩ = exc n Ts P := by
  have hleaf : ∀ T ∈ redL P Ts, ∃ z, T = .leaf z := by
    intro T hT
    by_contra hc
    push Not at hc
    obtain ⟨x, y, hxy⟩ := exists_isCherry (pA_nodup' hX hT) hc
    have : ({x, y} : Finset ℕ) ∈ collectionCherries (redL P Ts) :=
      mem_collectionCherries.2 ⟨T, hT, x, y, rfl, hxy⟩
    rw [h] at this
    simp at this
  obtain ⟨T₀, hT₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hP0 : P ≠ [] := by
    rintro rfl
    obtain ⟨z, hz⟩ := hleaf T₀ (by simpa using hT₀)
    have := congrArg Multiset.card (hX T₀ hT₀)
    rw [hz] at this
    simp only [PlaneTree.leaves, Multiset.card_singleton, Finset.card_val, Finset.card_range]
      at this
    omega
  refine ⟨hP0, ?_⟩
  obtain ⟨A, ⟨x, y⟩, rfl⟩ : ∃ A p, P = A ++ [p] := ⟨_, _, (List.dropLast_append_getLast hP0).symm⟩
  simp only [List.getLast_append_singleton]
  obtain ⟨hyA, T₁, hT₁, hc₁⟩ := hP A x y [] rfl
  have hyn := pA_lt hX hT₁ hc₁.mem.2
  have hyP : y ∉ forbidden (A ++ [(x, y)]) := by
    rw [forbidden_append, Finset.mem_union]
    rintro (hc | hc)
    · exact hyA hc
    · obtain ⟨b, hb⟩ := mem_forbidden.1 hc
      simp only [List.mem_singleton, Prod.mk.injEq] at hb
      exact hc₁.1 hb.1.symm
  have hall : ∀ T ∈ redL (A ++ [(x, y)]) Ts, T = .leaf y := by
    intro T hT
    obtain ⟨z, rfl⟩ := hleaf T hT
    have := pA_mem hX hT hyn hyP
    rw [show y = z by simpa [PlaneTree.leaves] using this]
  refine ⟨⟨List.prefix_rfl, hyn, ?_, ?_, fun U hU => hall _ (pA_mem_redL.2 ⟨U, hU, rfl⟩)⟩, ?_⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨B, D, hBD⟩ := List.append_of_mem hp
    obtain ⟨-, T, hT, hc⟩ := hP B a b D hBD
    exact ⟨pA_lt hX hT hc.mem.1, pA_lt hX hT hc.mem.2, hc.1⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hc
    have hsplit : A ++ [(x, y)] = (A ++ [(x, y)]).take j ++
        ((A ++ [(x, y)])[j].1, (A ++ [(x, y)])[j].2) :: (A ++ [(x, y)]).drop (j + 1) := by
      rw [Prod.mk.eta, List.getElem_cons_drop, List.take_append_drop]
    refine (hP _ _ _ _ hsplit).1 (mem_forbidden.2 ⟨(A ++ [(x, y)])[i].2, ?_⟩)
    rw [hc, Prod.mk.eta]
    exact List.mem_take_iff_getElem.2 ⟨i, lt_min hij hi, rfl⟩
  · have : leafSet (redL (A ++ [(x, y)]) Ts) = {y} := by
      ext a
      rw [pA_mem_leafSet, Finset.mem_singleton]
      constructor
      · rintro ⟨T, hT, ha⟩
        rw [hall T hT] at ha
        simpa [PlaneTree.leaves] using ha
      · rintro rfl
        have hT : reduceTree (A ++ [(x, a)]) T₀ ∈ redL (A ++ [(x, a)]) Ts :=
          pA_mem_redL.2 ⟨T₀, hT₀, rfl⟩
        exact ⟨_, hT, by rw [hall _ hT]; simp [PlaneTree.leaves]⟩
    simp only [weight, exc, this, Finset.card_singleton]
    push_cast
    omega

/-! #### The number of cherries -/

/-- The last moment before a property is lost. -/
private theorem pA_change {p : ℕ → Prop} {i m : ℕ} (him : i ≤ m) (h : p i) (h' : ¬ p m) :
    ∃ l, i ≤ l ∧ l < m ∧ (∀ j, i ≤ j → j ≤ l → p j) ∧ ¬ p (l + 1) := by
  classical
  have hex : ∃ j, i ≤ j ∧ ¬ p j := ⟨m, him, h'⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ j, i ≤ j → j < Nat.find hex → p j := fun j hj hlt =>
    by_contra fun hc => Nat.find_min hex hlt ⟨hj, hc⟩
  have hle := Nat.find_min' hex ⟨him, h'⟩
  have hne : Nat.find hex ≠ i := fun hc => h2 (by rw [hc]; exact h)
  refine ⟨Nat.find hex - 1, by omega, by omega, fun j hj hj' => hmin j hj (by omega), ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

/-- The data of a sequence `g 0, …, g (m-1)` that reduces the trees `red 0 T` to the leaf `z`. -/
private structure pA_Run (n m z : ℕ) (g : ℕ → ℕ × ℕ) (red : ℕ → PlaneTree ℕ → PlaneTree ℕ)
    (Ts : List (PlaneTree ℕ)) : Prop where
  step : ∀ i < m, ∀ T, red (i + 1) T = pick (g i).1 (g i).2 (red i T)
  ne : ∀ i < m, (g i).1 ≠ (g i).2
  lt : ∀ i < m, (g i).1 < n
  tc : ∀ i j, i < j → j < m → (g j).2 ≠ (g i).1
  nd : ∀ i, ∀ T ∈ Ts, (red i T).leaves.Nodup
  init : ∀ T ∈ Ts, ∀ a, a ∈ (red 0 T).leaves ↔ a < n
  fin : ∀ T ∈ Ts, red m T = .leaf z

namespace pA_Run

variable {n m z : ℕ} {g : ℕ → ℕ × ℕ} {red : ℕ → PlaneTree ℕ → PlaneTree ℕ}
  {Ts : List (PlaneTree ℕ)}

private theorem cherry (h : pA_Run n m z g red Ts) {T : PlaneTree ℕ} (hT : T ∈ Ts) {x y i : ℕ}
    (hi : i ≤ m) (hc : IsCherry x y (red i T)) :
    ∃ l, i ≤ l ∧ l < m ∧ (∀ j, i ≤ j → j ≤ l → IsCherry x y (red j T)) ∧
      (g l = (x, y) ∨ g l = (y, x)) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := pA_change (p := fun j => IsCherry x y (red j T)) hi hc
    (by rw [h.fin T hT]; exact isCherry_leaf)
  refine ⟨l, h1, h2, h3, by_contra fun hg => h4 ?_⟩
  push Not at hg
  rw [h.step l h2]
  exact pA_persist (h3 l h1 le_rfl) hg.1 hg.2

private theorem removal (h : pA_Run n m z g red Ts) {T : PlaneTree ℕ} (hT : T ∈ Ts) {a i : ℕ}
    (hi : i ≤ m) (ha : a ∈ (red i T).leaves) (haz : a ≠ z) :
    ∃ l, i ≤ l ∧ l < m ∧ (g l).1 = a ∧ IsCherry (g l).1 (g l).2 (red l T) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := pA_change (p := fun j => a ∈ (red j T).leaves) hi ha
    (by rw [h.fin T hT]; simpa [PlaneTree.leaves] using haz)
  rw [h.step l h2, mem_leaves_pick (h.nd l T hT) (h.ne l h2)] at h4
  have := h3 l h1 le_rfl
  have h5 : a = (g l).1 ∧ IsCherry (g l).1 (g l).2 (red l T) := by tauto
  exact ⟨l, h1, h2, h5.1.symm, h5.2⟩

private theorem leaves_anti (h : pA_Run n m z g red Ts) {T : PlaneTree ℕ} (hT : T ∈ Ts) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ m) {a : ℕ} (ha : a ∈ (red j T).leaves) : a ∈ (red i T).leaves := by
  induction j, hij using Nat.le_induction with
  | base => exact ha
  | succ j hij ih =>
    refine ih (by omega) ?_
    rw [h.step j (by omega), mem_leaves_pick (h.nd j T hT) (h.ne j (by omega))] at ha
    exact ha.1

/-- A removed taxon is not the last one. -/
private theorem ne_last (h : pA_Run n m z g red Ts) {T : PlaneTree ℕ} (hT : T ∈ Ts) {l : ℕ}
    (hl : l < m) (hc : IsCherry (g l).1 (g l).2 (red l T)) : (g l).1 ≠ z := by
  intro hz
  have : z ∈ (red (l + 1) T).leaves :=
    h.leaves_anti hT (by omega) le_rfl (by rw [h.fin T hT]; simp [PlaneTree.leaves])
  rw [h.step l hl, mem_leaves_pick (h.nd l T hT) (h.ne l hl)] at this
  exact this.2 ⟨hz.symm, hc⟩

/-- The positions of the pairs with first entry `a`. -/
private def pos (m : ℕ) (g : ℕ → ℕ × ℕ) (a : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => (g i).1 = a

private theorem two_le {a i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) (h1 : (g i).1 = a)
    (h2 : (g j).1 = a) : 2 ≤ (pos m g a).card :=
  Finset.one_lt_card.2 ⟨i, by simp [pos, hi, h1], j, by simp [pos, hj, h2], hij⟩

/-- The cherry of the pair number `l` is there from the position `p` on, and its first entry
occurs once. -/
private def Single (m p : ℕ) (g : ℕ → ℕ × ℕ) (red : ℕ → PlaneTree ℕ → PlaneTree ℕ)
    (Ts : List (PlaneTree ℕ)) (l : ℕ) : Prop :=
  p ≤ l ∧ l < m ∧ (pos m g (g l).1).card < 2 ∧
    ∃ T ∈ Ts, ∀ j, p ≤ j → j ≤ l → IsCherry (g l).1 (g l).2 (red j T)

/-- A pair before `l` that touches the cherry of `l` has a first entry occurring at least twice. -/
private theorem multi (h : pA_Run n m z g red Ts) {p l i : ℕ} (hl : Single m p g red Ts l)
    (hp : p ≤ i) (hi : i < l) (hz : (g i).1 ≠ z) (hb : (g i).2 = (g l).1 ∨ (g i).2 = (g l).2) :
    2 ≤ (pos m g (g i).1).card := by
  obtain ⟨hpl, hlm, h1, T, hT, hc⟩ := hl
  have him : i < m := by omega
  obtain ⟨j, -, hj, hja, hjc⟩ := h.removal hT (Nat.zero_le m)
    ((h.init T hT _).2 (h.lt i him)) hz
  by_cases hij : i = j
  · subst hij
    have hci := hc i hp hi.le
    rcases hb with hb | hb
    · rw [hb] at hjc
      have := pA_partner (h.nd i T hT) hci hjc.symm
      exact absurd this.symm (h.tc i l hi hlm)
    · rw [hb] at hjc
      have := pA_partner (h.nd i T hT) hci.symm hjc.symm
      have := two_le (g := g) him hlm hi.ne this rfl
      omega
  · exact two_le him hj hij rfl hja

/-- Two cherries of this kind that are touched by the same pair before them are equal. -/
private theorem unique (h : pA_Run n m z g red Ts) {p l l' i : ℕ} (hl : Single m p g red Ts l)
    (hl' : Single m p g red Ts l') (hp : p ≤ i) (hi : i < l) (hi' : i < l')
    (hb : (g i).2 = (g l).1 ∨ (g i).2 = (g l).2)
    (hb' : (g i).2 = (g l').1 ∨ (g i).2 = (g l').2) : l = l' := by
  have hz : (g l).1 ≠ z := by
    obtain ⟨h1, h2, -, T, hT, hc⟩ := hl
    exact h.ne_last hT h2 (hc l h1 le_rfl)
  have hz' : (g l').1 ≠ z := by
    obtain ⟨h1, h2, -, T, hT, hc⟩ := hl'
    exact h.ne_last hT h2 (hc l' h1 le_rfl)
  by_contra hne
  have hs := hl.2.2.1
  have hs' := hl'.2.2.1
  have hlm := hl.2.1
  have hlm' := hl'.2.1
  rcases hb with hb | hb <;> rcases hb' with hb' | hb'
  · have := two_le (g := g) hlm hlm' hne rfl (hb'.symm.trans hb)
    omega
  · have e : (g l').2 = (g l).1 := hb'.symm.trans hb
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h.tc l l' hlt hlm' e
    · have := h.multi hl (by omega) hlt hz' (.inl e)
      omega
  · have e : (g l).2 = (g l').1 := hb.symm.trans hb'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h.multi hl' (by omega) hlt hz (.inl e)
      omega
    · exact h.tc l' l hlt hlm e
  · have e : (g l).2 = (g l').2 := hb.symm.trans hb'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h.multi hl' (by omega) hlt hz (.inr e)
      omega
    · have := h.multi hl (by omega) hlt hz' (.inr e.symm)
      omega

/-- The positions of the pairs whose first entry occurs at least twice. -/
private def multis (m : ℕ) (g : ℕ → ℕ × ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => 2 ≤ (pos m g (g i).1).card

private theorem card_multis (h : pA_Run n m z g red Ts) (hne : Ts ≠ []) :
    (multis m g).card + 2 * n ≤ 2 * (m + 1) := by
  classical
  obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ hne
  set F := (Finset.range m).image fun i => (g i).1 with hF
  have h1 : n ≤ F.card + 1 := by
    have hsub : Finset.range n ⊆ insert z F := by
      intro a ha
      by_cases haz : a = z
      · simp [haz]
      · obtain ⟨l, -, hl, hla, -⟩ := h.removal hT (Nat.zero_le m)
          ((h.init T hT a).2 (Finset.mem_range.1 ha)) haz
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨l, Finset.mem_range.2 hl, hla⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rwa [Finset.card_range] at this
  have h2 : m = ∑ a ∈ F, (pos m g a).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun i => (g i).1) (s := Finset.range m)
      (t := F) fun i hi => Finset.mem_image_of_mem _ hi
    rwa [Finset.card_range] at this
  have h3 : (multis m g).card = ∑ a ∈ F, ((multis m g).filter fun i => (g i).1 = a).card :=
    Finset.card_eq_sum_card_fiberwise fun i hi =>
      Finset.mem_image_of_mem _ (Finset.mem_filter.1 hi).1
  have h4 : ∀ a ∈ F, ((multis m g).filter fun i => (g i).1 = a).card + 2 ≤
      2 * (pos m g a).card := by
    intro a ha
    have hpos : 0 < (pos m g a).card := by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 ha
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hia⟩⟩
    by_cases hc : 2 ≤ (pos m g a).card
    · have : ((multis m g).filter fun i => (g i).1 = a).card ≤ (pos m g a).card :=
        Finset.card_le_card fun i hi => by
          rw [Finset.mem_filter] at hi
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi.1).1, hi.2⟩
      omega
    · have : (multis m g).filter (fun i => (g i).1 = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro i hi rfl
        exact hc (Finset.mem_filter.1 hi).2
      rw [this, Finset.card_empty]
      omega
  have h5 := Finset.sum_le_sum h4
  rw [Finset.sum_add_distrib, ← h3, ← Finset.mul_sum, ← h2, Finset.sum_const, smul_eq_mul] at h5
  omega

open scoped Classical in
private theorem bound (h : pA_Run n m z g red Ts) (hne : Ts ≠ []) {p : ℕ} (hp : p ≤ m)
    (hnt : ∀ x y, ¬ TrivialCherry (Ts.map (red p)) x y) :
    (collectionCherries (Ts.map (red p))).card + 4 * n ≤ 4 * (m + 1) := by
  set CC := collectionCherries (Ts.map (red p)) with hCC
  let r₁ : Finset ℕ → ℕ → Prop := fun C i => C = {(g i).1, (g i).2}
  let r₂ : Finset ℕ → ℕ → Prop := fun C i => p ≤ i ∧ ∃ l, i < l ∧ Single m p g red Ts l ∧
    C = {(g l).1, (g l).2} ∧ ((g i).2 = (g l).1 ∨ (g i).2 = (g l).2)
  have hcov : ∀ C ∈ CC, (∃ i ∈ multis m g, r₁ C i) ∨ ∃ i ∈ multis m g, r₂ C i := by
    intro C hC
    obtain ⟨_, hT', u, v, rfl, hc⟩ := mem_collectionCherries.1 hC
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    obtain ⟨l, hpl, hlm, hcl, hg⟩ := h.cherry hT hp hc
    have hCl : ({u, v} : Finset ℕ) = {(g l).1, (g l).2} := by
      rcases hg with hg | hg <;> rw [hg]
      exact Finset.pair_comm u v
    have hcl' : ∀ j, p ≤ j → j ≤ l → IsCherry (g l).1 (g l).2 (red j T) := by
      intro j hj hj'
      have := hcl j hj hj'
      rcases hg with hg | hg <;> rw [hg]
      · exact this
      · exact this.symm
    by_cases hm : 2 ≤ (pos m g (g l).1).card
    · exact .inl ⟨l, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlm, hm⟩, hCl⟩
    · have hs : Single m p g red Ts l := ⟨hpl, hlm, by omega, T, hT, hcl'⟩
      have hzl : (g l).1 ≠ z := h.ne_last hT hlm (hcl' l hpl le_rfl)
      obtain ⟨T₁, hT₁, hx₁, hy₁, hc₁⟩ : ∃ T₁ ∈ Ts, (g l).1 ∈ (red p T₁).leaves ∧
          (g l).2 ∈ (red p T₁).leaves ∧ ¬ IsCherry (g l).1 (g l).2 (red p T₁) := by
        by_contra hcon
        push Not at hcon
        refine hnt (g l).1 (g l).2 ⟨⟨_, hT', hcl' p le_rfl hpl⟩, ?_⟩
        intro U hU hxU hyU
        obtain ⟨T₁, hT₁, rfl⟩ := List.mem_map.1 hU
        exact hcon T₁ hT₁ hxU hyU
      obtain ⟨l', hpl', hlm', hl', hc'⟩ := h.removal hT₁ hp hx₁ hzl
      obtain rfl : l = l' := by
        by_contra hne'
        have := two_le (g := g) hlm hlm' hne' rfl hl'
        omega
      obtain ⟨i, hi, hil, hbef, haft⟩ := pA_change
        (p := fun j => ¬ IsCherry (g l).1 (g l).2 (red j T₁)) hpl' hc₁ (not_not.2 hc')
      have him : i < m := by omega
      rw [not_not, h.step i him] at haft
      obtain ⟨hci, hb⟩ := pA_new (h.ne i him) (hbef i hi le_rfl) haft
      exact .inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 him,
        h.multi hs hi hil (h.ne_last hT₁ him hci) hb⟩, hi, l, hil, hs, hCl, hb⟩
  have hsub : CC ⊆ (CC.filter fun C => ∃ i ∈ multis m g, r₁ C i) ∪
      (CC.filter fun C => ∃ i ∈ multis m g, r₂ C i) := by
    intro C hC
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact (hcov C hC).imp (fun h => ⟨hC, h⟩) fun h => ⟨hC, h⟩
  have h1 : (CC.filter fun C => ∃ i ∈ multis m g, r₁ C i).card ≤ (multis m g).card :=
    Finset.card_le_card_of_forall_subsingleton r₁
      (fun C hC => (Finset.mem_filter.1 hC).2) fun i _ C hC C' hC' =>
        (show r₁ C i from hC.2).trans (show r₁ C' i from hC'.2).symm
  have h2 : (CC.filter fun C => ∃ i ∈ multis m g, r₂ C i).card ≤ (multis m g).card := by
    refine Finset.card_le_card_of_forall_subsingleton r₂
      (fun C hC => (Finset.mem_filter.1 hC).2) ?_
    rintro i - C ⟨-, hpi, l, hl, hs, rfl, hb⟩ C' ⟨-, -, l', hl', hs', rfl, hb'⟩
    rw [h.unique hs hs' hpi hl hl' hb hb']
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := h.card_multis hne
  omega

end pA_Run

/-- The bound for the number of cherries. The list of trees must not be empty: without trees a
completion can have the weight `1 - n`. -/
private theorem pA_bound {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) (hne : Ts ≠ [])
    {P : List (ℕ × ℕ)} {S : Sequence} {k : ℤ} (hS : Comp n Ts P S) (hk : weight n S ≤ k)
    (h : ∀ x y, ¬ TrivialCherry (redL P Ts) x y) :
    ((collectionCherries (redL P Ts)).card : ℤ) ≤ 4 * k := by
  obtain ⟨⟨R, hR⟩, hz, hb, hpw, hred⟩ := hS
  have hget : ∀ i (hi : i < S.pairs.length), S.pairs.getD i (0, 0) = S.pairs[i] :=
    fun i hi => List.getD_eq_getElem _ _ hi
  have hrun : pA_Run n S.pairs.length S.terminal (fun i => S.pairs.getD i (0, 0))
      (fun i T => reduceTree (S.pairs.take i) T) Ts := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi T
      rw [hget i hi, List.take_succ_eq_append_getElem hi, reduceTree_append]
      rfl
    · intro i hi
      rw [hget i hi]
      exact (hb _ (List.getElem_mem hi)).2.2
    · intro i hi
      rw [hget i hi]
      exact (hb _ (List.getElem_mem hi)).1
    · intro i j hij hj
      rw [hget i (by omega), hget j hj]
      exact List.pairwise_iff_getElem.1 hpw i j (by omega) hj hij
    · exact fun i T hT => nodup_reduce _ (pA_nodup hX hT)
    · intro T hT a
      rw [List.take_zero, reduceTree_nil, hX T hT]
      exact Finset.mem_range
    · intro T hT
      rw [List.take_length]
      exact hred T hT
  have hP : S.pairs.take P.length = P := by rw [← hR]; exact List.take_left
  have := hrun.bound hne (p := P.length) (by rw [← hR]; simp) (by
    rw [hP]
    exact h)
  rw [hP] at this
  change (collectionCherries (redL P Ts)).card + _ ≤ _ at this
  simp only [weight] at hk
  omega

end Sequences

section NetworkToSequence

open Relation

/-! ### From a network to a sequence -/

/-- The chosen children `ch`, the other children `ot`, the leaf labels `ell` at the ends of the
chosen paths and a rank `rk` that decreases along arcs. -/
private structure pB_Ctx (N : Network) (ch ot ell rk : ℕ → ℕ) : Prop where
  lt : ∀ u v, Arc N u v → u < N.vertices ∧ v < N.vertices
  rkl : ∀ u v, Arc N u v → rk v < rk u
  par : ∀ u u' v, Arc N u v → Arc N u' v → indegree N v = 1 → u = u'
  chl : ∀ v < N.vertices, outdegree N v ≠ 0 → Arc N v (ch v) ∧ indegree N (ch v) = 1
  one : ∀ v w, outdegree N v = 1 → Arc N v w → w = ch v
  two : ∀ v < N.vertices, outdegree N v = 2 →
    Arc N v (ot v) ∧ ot v ≠ ch v ∧ ∀ w, Arc N v w → w = ch v ∨ w = ot v
  le2 : ∀ v < N.vertices, outdegree N v ≤ 2
  in2 : ∀ u v, outdegree N v = 2 → Arc N u v → indegree N v = 1
  lab : ∀ x v, N.labels[x]? = some v → v < N.vertices ∧ outdegree N v = 0 ∧ ell v = x
  ell0 : ∀ v < N.vertices, outdegree N v = 0 → N.labels[ell v]? = some v
  ell1 : ∀ v < N.vertices, outdegree N v ≠ 0 → ell v = ell (ch v)

private theorem pB_mono {R R' : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → R' u v) {u v : ℕ}
    (h : ReflTransGen R u v) : ReflTransGen R' u v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hR _ _ hbc)

/-- One step along a chosen arc. -/
private def pB_C (N : Network) (ch : ℕ → ℕ) (u v : ℕ) : Prop :=
  u < N.vertices ∧ outdegree N u ≠ 0 ∧ v = ch u

/-- One step along an arc of the set `F`. -/
private def pB_E (N : Network) (F : Finset (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ F ∧ Arc N u v

/-- A tree whose inner nodes lie at vertices of `L`: the two children of a node are reached by
chosen paths from the two children of its vertex, and a leaf `x` lies at a vertex with label
`x`. -/
private inductive pB_Q (N : Network) (ch ot ell : ℕ → ℕ) (L : List ℕ) : PlaneTree ℕ → ℕ → Prop where
  | leaf {x v : ℕ} (h : ell v = x) : pB_Q N ch ot ell L (.leaf x) v
  | node {l r : PlaneTree ℕ} {v a b : ℕ} (hv : v ∈ L) (hl : pB_Q N ch ot ell L l a)
      (hr : pB_Q N ch ot ell L r b)
      (h : ReflTransGen (pB_C N ch) (ch v) a ∧ ReflTransGen (pB_C N ch) (ot v) b ∨
        ReflTransGen (pB_C N ch) (ot v) a ∧ ReflTransGen (pB_C N ch) (ch v) b) :
      pB_Q N ch ot ell L (.node l r) v

section Ctx

variable {N : Network} {ch ot ell rk : ℕ → ℕ}

private theorem pB_Carc (h : pB_Ctx N ch ot ell rk) {u v : ℕ} (hc : pB_C N ch u v) :
    Arc N u v ∧ indegree N v = 1 := by
  obtain ⟨h1, h2, rfl⟩ := hc
  exact h.chl u h1 h2

private theorem pB_rank (h : pB_Ctx N ch ot ell rk) {u v : ℕ} (hc : ReflTransGen (Arc N) u v) :
    rk v ≤ rk u := by
  induction hc with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (h.rkl _ _ hbc).le.trans ih

private theorem pB_Cs (h : pB_Ctx N ch ot ell rk) {u v : ℕ} (hc : ReflTransGen (pB_C N ch) u v) :
    ReflTransGen (Arc N) u v := pB_mono (fun _ _ h' => (pB_Carc h h').1) hc

private theorem pB_Cell (h : pB_Ctx N ch ot ell rk) {u v : ℕ} (hc : ReflTransGen (pB_C N ch) u v) :
    ell u = ell v := by
  induction hc with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨h1, h2, rfl⟩ := hbc
    rw [ih, h.ell1 _ h1 h2]

private theorem pB_end (h : pB_Ctx N ch ot ell rk) : ∀ (m v : ℕ), rk v ≤ m → v < N.vertices →
    ∃ l, N.labels[ell v]? = some l ∧ ReflTransGen (pB_C N ch) v l := by
  intro m
  induction m with
  | zero =>
    intro v hm hv
    by_cases h0 : outdegree N v = 0
    · exact ⟨v, h.ell0 v hv h0, .refl⟩
    · have := h.rkl _ _ (h.chl v hv h0).1
      omega
  | succ m ih =>
    intro v hm hv
    by_cases h0 : outdegree N v = 0
    · exact ⟨v, h.ell0 v hv h0, .refl⟩
    · have ha := (h.chl v hv h0).1
      have := h.rkl _ _ ha
      obtain ⟨l, h1, h2⟩ := ih (ch v) (by omega) (h.lt _ _ ha).2
      exact ⟨l, by rw [h.ell1 v hv h0]; exact h1, .head ⟨hv, h0, rfl⟩ h2⟩

/-- Below a chosen path every vertex has one parent. -/
private theorem pB_up (h : pB_Ctx N ch ot ell rk) {R : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → Arc N u v)
    {c u l : ℕ} (hc : ReflTransGen (pB_C N ch) c l) (hu : ReflTransGen R u l) :
    ReflTransGen R u c ∨ ReflTransGen (pB_C N ch) c u := by
  induction hc with
  | refl => exact .inl hu
  | @tail m l hcm hml ih =>
    rcases ReflTransGen.cases_tail hu with rfl | ⟨m', hum, hml'⟩
    · exact .inr (.tail hcm hml)
    · obtain ⟨ha, hi⟩ := pB_Carc h hml
      obtain rfl := h.par _ _ _ ha (hR _ _ hml') hi
      exact ih hum

/-- The two children of a vertex have different labels. -/
private theorem pB_ne (h : pB_Ctx N ch ot ell rk) {w l : ℕ} (hw : w < N.vertices)
    (h2 : outdegree N w = 2) (hc : ReflTransGen (pB_C N ch) (ch w) l)
    (ho : ReflTransGen (Arc N) (ot w) l) : False := by
  obtain ⟨hao, hne, -⟩ := h.two w hw h2
  obtain ⟨hac, hic⟩ := h.chl w hw (by omega)
  rcases pB_up h (fun _ _ h => h) hc ho with h' | h'
  · rcases ReflTransGen.cases_tail h' with h' | ⟨m, hm, ha⟩
    · exact hne h'.symm
    · obtain rfl := h.par _ _ _ hac ha hic
      have := h.rkl _ _ hao
      have := pB_rank h hm
      omega
  · rcases ReflTransGen.cases_tail h' with h' | ⟨m, hm, ha⟩
    · exact hne h'
    · obtain ⟨ha', hi⟩ := pB_Carc h ha
      obtain rfl := h.par _ _ _ hao ha' hi
      exact hne ha.2.2

/-- Paths with disjoint arcs from one vertex do not meet at a vertex of outdegree two. -/
private theorem pB_div (h : pB_Ctx N ch ot ell rk) {R R' : ℕ → ℕ → Prop}
    (hR : ∀ u v, R u v → Arc N u v) (hR' : ∀ u v, R' u v → Arc N u v)
    (hd : ∀ u v, R u v → R' u v → False) {v w l : ℕ} (h2 : outdegree N w = 2)
    (hvw : TransGen R v w) (hc : ReflTransGen (pB_C N ch) w l) (hu : ReflTransGen R' v l) :
    False := by
  obtain ⟨m, hm, hmw⟩ := TransGen.tail'_iff.1 hvw
  have hlt : rk w < rk v := by
    have h1 := h.rkl _ _ (hR _ _ hmw)
    have h3 := pB_rank h (pB_mono hR hm)
    omega
  rcases pB_up h hR' hc hu with h' | h'
  · rcases ReflTransGen.cases_tail h' with h' | ⟨m', hm', ha⟩
    · subst h'; omega
    · have hi := h.in2 _ _ h2 (hR _ _ hmw)
      obtain rfl := h.par _ _ _ (hR _ _ hmw) (hR' _ _ ha) hi
      exact hd _ _ hmw ha
  · have := pB_rank h (pB_Cs h h')
    omega

private theorem pB_Emono {F G : Finset (ℕ × ℕ)} (hFG : F ⊆ G) {u v : ℕ}
    (h : ReflTransGen (pB_E N F) u v) : ReflTransGen (pB_E N G) u v :=
  pB_mono (fun _ _ h' => ⟨hFG h'.1, h'.2⟩) h

private theorem pB_chain : ∀ (p : List ℕ) (u a : ℕ), (u :: p).getLast? = some a →
    (u :: p).IsChain (Arc N) → ReflTransGen (pB_E N (pathArcs (u :: p))) u a := by
  intro p
  induction p with
  | nil =>
    intro u a h _
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    rw [h]
  | cons c p ih =>
    intro u a h hc
    rw [List.isChain_cons_cons] at hc
    have h1 := ih c a (by simpa [List.getLast?_cons_cons] using h) hc.2
    have hs : pathArcs (u :: c :: p) = insert (u, c) (pathArcs (c :: p)) := by
      simp [pathArcs]
    rw [hs]
    exact .head ⟨by simp, hc.1⟩ (pB_Emono (Finset.subset_insert _ _) h1)

private theorem pB_path {v a : ℕ} {p : List ℕ} (hp : DirectedPath N v a p) :
    ∃ c, pB_E N (pathArcs p) v c ∧ ReflTransGen (pB_E N (pathArcs p)) c a := by
  obtain ⟨h1, h2, h3, -, h5⟩ := hp
  match p, h1, h2, h3, h5 with
  | u :: c :: p, h1, h2, _, h5 =>
    obtain rfl : u = v := by simpa using h1
    rw [List.isChain_cons_cons] at h5
    have h6 := pB_chain p c a (by simpa [List.getLast?_cons_cons] using h2) h5.2
    have hs : pathArcs (u :: c :: p) = insert (u, c) (pathArcs (c :: p)) := by
      simp [pathArcs]
    rw [hs]
    exact ⟨c, ⟨by simp, h5.1⟩, pB_Emono (Finset.subset_insert _ _) h6⟩

private theorem pB_reach {T : PlaneTree ℕ} {v : ℕ} {F : Finset (ℕ × ℕ)} (hE : Embeds N T v F)
    {x : ℕ}
    (hx : x ∈ T.leaves) : ∃ l, N.labels[x]? = some l ∧ ReflTransGen (pB_E N F) v l := by
  induction hE with
  | leaf y v h =>
    simp only [PlaneTree.leaves, Multiset.mem_singleton] at hx
    subst hx
    exact ⟨v, h, .refl⟩
  | node l r v a b p q E F hl hr hp hq hd ihl ihr =>
    simp only [PlaneTree.leaves, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · obtain ⟨m, h1, h2⟩ := ihl hx
      obtain ⟨c, h3, h4⟩ := pB_path hp
      refine ⟨m, h1, ?_⟩
      have h5 := pB_Emono (G := pathArcs p ∪ pathArcs q ∪ E ∪ F) (by intro; simp_all)
        (ReflTransGen.head h3 h4)
      exact h5.trans (pB_Emono (by intro; simp_all) h2)
    · obtain ⟨m, h1, h2⟩ := ihr hx
      obtain ⟨c, h3, h4⟩ := pB_path hq
      refine ⟨m, h1, ?_⟩
      have h5 := pB_Emono (G := pathArcs p ∪ pathArcs q ∪ E ∪ F) (by intro; simp_all)
        (ReflTransGen.head h3 h4)
      exact h5.trans (pB_Emono (by intro; simp_all) h2)

/-- One side of a branch: the path to the child follows chosen arcs after its first arc. -/
private theorem pB_side (h : pB_Ctx N ch ot ell rk) {v a : ℕ} {P E Q : Finset (ℕ × ℕ)}
    {l r : PlaneTree ℕ} {c : ℕ} (hl : Embeds N l a E) (hvc : pB_E N P v c)
    (hca : ReflTransGen (pB_E N P) c a) (hr : ∀ x ∈ r.leaves, ∃ m, N.labels[x]? = some m ∧
      ReflTransGen (pB_E N Q) v m) (hd : Disjoint (P ∪ E) Q)
    (hF : ∀ w, ReflTransGen (pB_E N (P ∪ E)) v w → outdegree N w = 2 →
      ell w ∈ l.leaves ∨ ell w ∈ r.leaves) :
    ReflTransGen (pB_C N ch) c a ∧
      ∀ w, ReflTransGen (pB_E N E) a w → outdegree N w = 2 → ell w ∈ l.leaves := by
  have hR : ∀ F : Finset (ℕ × ℕ), ∀ u v, pB_E N F u v → Arc N u v := fun F u v h => h.2
  have hdiv : ∀ w, ReflTransGen (pB_E N (P ∪ E)) c w → outdegree N w = 2 →
      ell w ∈ l.leaves := by
    intro w hw h2
    have hvw : TransGen (pB_E N (P ∪ E)) v w :=
      .head' ⟨Finset.mem_union_left _ hvc.1, hvc.2⟩ hw
    refine (hF w hvw.to_reflTransGen h2).resolve_right fun hx => ?_
    obtain ⟨m, hm, hvm⟩ := hr _ hx
    have hwV : w < N.vertices := by
      obtain ⟨m', -, h'⟩ := TransGen.tail'_iff.1 hvw
      exact (h.lt _ _ h'.2).2
    obtain ⟨m', hm', hC⟩ := pB_end h _ w le_rfl hwV
    obtain rfl : m = m' := by simpa [hm] using hm'
    exact pB_div h (hR _) (hR _) (fun u v h1 h2 => Finset.disjoint_left.1 hd h1.1 h2.1) h2 hvw
      hC hvm
  have hP : P ⊆ P ∪ E := Finset.subset_union_left
  have hE : E ⊆ P ∪ E := Finset.subset_union_right
  refine ⟨?_, fun w hw h2 => hdiv w ((pB_Emono hP hca).trans (pB_Emono hE hw)) h2⟩
  have key : ∀ u, ReflTransGen (pB_E N P) c u → ReflTransGen (pB_E N P) u a →
      ReflTransGen (pB_C N ch) c u := by
    intro u hcu
    induction hcu with
    | refl => intro _; exact .refl
    | @tail w u hcw hwu ih =>
      intro hua
      have hw := ih (.head hwu hua)
      have hwV := (h.lt _ _ hwu.2).1
      have h0 : outdegree N w ≠ 0 := by
        intro h0
        have : (w, u) ∈ N.arcs.filter fun e => e.1 == w :=
          List.mem_filter.2 ⟨hwu.2, by simp⟩
        rw [outdegree, List.length_eq_zero_iff] at h0
        simp [h0] at this
      refine .tail hw ⟨hwV, h0, ?_⟩
      have hle := h.le2 w hwV
      by_cases h1 : outdegree N w = 1
      · exact h.one w u h1 hwu.2
      · have h2 : outdegree N w = 2 := by omega
        refine ((h.two w hwV h2).2.2 u hwu.2).resolve_right ?_
        rintro rfl
        have hx := hdiv w (pB_Emono hP hcw) h2
        obtain ⟨m, hm, ham⟩ := pB_reach hl hx
        rw [h.ell1 w hwV h0] at hm
        obtain ⟨m', hm', hC⟩ := pB_end h _ (ch w) le_rfl (h.lt _ _ (h.chl w hwV h0).1).2
        obtain rfl : m = m' := by simpa [hm] using hm'
        exact pB_ne h hwV h2 hC ((pB_mono (hR _) hua).trans (pB_mono (hR _) ham))
  exact key a hca .refl

/-- An embedding whose vertices of outdegree two have their labels in the tree. -/
private theorem pB_good (h : pB_Ctx N ch ot ell rk) {L : List ℕ}
    (hL : ∀ v < N.vertices, outdegree N v = 2 → v ∈ L) {T : PlaneTree ℕ} {v : ℕ}
    {F : Finset (ℕ × ℕ)} (hE : Embeds N T v F)
    (hF : ∀ w, ReflTransGen (pB_E N F) v w → outdegree N w = 2 → ell w ∈ T.leaves) :
    pB_Q N ch ot ell L T v := by
  induction hE with
  | leaf x v hx => exact .leaf (h.lab x v hx).2.2
  | node l r v a b p q E F hl hr hp hq hd ihl ihr =>
    obtain ⟨c, hvc, hca⟩ := pB_path hp
    obtain ⟨d, hvd, hdb⟩ := pB_path hq
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hd
    obtain ⟨⟨hpq, hpE, hpF⟩, ⟨hqE, hqF⟩, hEF⟩ := hd
    have hmono1 : pathArcs p ∪ E ⊆ pathArcs p ∪ pathArcs q ∪ E ∪ F := by
      intro; simp only [Finset.mem_union]; tauto
    have hmono2 : pathArcs q ∪ F ⊆ pathArcs p ∪ pathArcs q ∪ E ∪ F := by
      intro; simp only [Finset.mem_union]; tauto
    have hr' : ∀ x ∈ r.leaves, ∃ m, N.labels[x]? = some m ∧
        ReflTransGen (pB_E N (pathArcs q ∪ F)) v m := by
      intro x hx
      obtain ⟨m, h1, h2⟩ := pB_reach hr hx
      exact ⟨m, h1, (pB_Emono Finset.subset_union_left (.head hvd hdb)).trans
        (pB_Emono Finset.subset_union_right h2)⟩
    have hl' : ∀ x ∈ l.leaves, ∃ m, N.labels[x]? = some m ∧
        ReflTransGen (pB_E N (pathArcs p ∪ E)) v m := by
      intro x hx
      obtain ⟨m, h1, h2⟩ := pB_reach hl hx
      exact ⟨m, h1, (pB_Emono Finset.subset_union_left (.head hvc hca)).trans
        (pB_Emono Finset.subset_union_right h2)⟩
    have hdis : Disjoint (pathArcs p ∪ E) (pathArcs q ∪ F) := by
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hpq, hqE.symm⟩, hpF, hEF⟩
    obtain ⟨hC1, hF1⟩ := pB_side h (r := r) hl hvc hca hr' hdis (by
      intro w hw h2
      simpa [PlaneTree.leaves] using hF w (pB_Emono hmono1 hw) h2)
    obtain ⟨hC2, hF2⟩ := pB_side h (r := l) hr hvd hdb hl' hdis.symm (by
      intro w hw h2
      simpa [PlaneTree.leaves, or_comm] using hF w (pB_Emono hmono2 hw) h2)
    have hcd : c ≠ d := by
      rintro rfl
      exact Finset.disjoint_left.1 hpq hvc.1 hvd.1
    have hvV := (h.lt _ _ hvc.2).1
    have h2 : outdegree N v = 2 := by
      have hle := h.le2 v hvV
      have hsub : [(v, c), (v, d)] ⊆ N.arcs.filter fun e => e.1 == v := by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact List.mem_filter.2 ⟨hvc.2, by simp⟩
        · exact List.mem_filter.2 ⟨hvd.2, by simp⟩
      have := (List.subperm_of_subset (by simp [hcd]) hsub).length_le
      simp only [List.length_cons, List.length_nil] at this
      unfold outdegree at *
      omega
    obtain ⟨-, -, hall⟩ := h.two v hvV h2
    refine .node (hL v hvV h2) (ihl hF1) (ihr hF2) ?_
    rcases hall c hvc.2 with rfl | rfl <;> rcases hall d hvd.2 with rfl | rfl
    · exact absurd rfl hcd
    · exact .inl ⟨hC1, hC2⟩
    · exact .inr ⟨hC1, hC2⟩
    · exact absurd rfl hcd

/-- The pair of a vertex. -/
private def pB_pr (ch ot ell : ℕ → ℕ) (v : ℕ) : ℕ × ℕ := (ell (ot v), ell (ch v))

/-- Processing the first vertex of the list. -/
private theorem pB_step (h : pB_Ctx N ch ot ell rk) {v : ℕ} {L : List ℕ}
    (hL : ∀ w ∈ v :: L, w < N.vertices ∧ outdegree N w = 2)
    (hrk : ∀ w ∈ L, rk v ≤ rk w) (htc : ∀ w ∈ L, ell (ch w) ≠ ell (ot v))
    {U : PlaneTree ℕ} {u : ℕ} (hQ : pB_Q N ch ot ell (v :: L) U u) :
    pB_Q N ch ot ell L (pick (ell (ot v)) (ell (ch v)) U) u := by
  induction hQ with
  | leaf hx => exact .leaf hx
  | @node l r u a b hu hl hr hC ihl ihr =>
    obtain ⟨huV, hu2⟩ := hL u hu
    have hlab : ∀ {s : PlaneTree ℕ} {c z : ℕ}, pB_Q N ch ot ell (v :: L) s c →
        s = .leaf z → ell c = z := by
      intro s c z hs he
      cases hs with
      | leaf hx => exact hx.trans (by simpa using he)
      | node => simp at he
    have hbelow : ∀ {s : PlaneTree ℕ} {c d : ℕ}, pB_Q N ch ot ell (v :: L) s c →
        Arc N v d → ReflTransGen (pB_C N ch) d c → s = .leaf (ell d) := by
      intro s c d hs hd hdc
      have h1 := h.rkl _ _ hd
      have h2 := pB_rank h (pB_Cs h hdc)
      cases hs with
      | leaf hx => rw [← hx, pB_Cell h hdc]
      | node hc =>
        rcases List.mem_cons.1 hc with rfl | hc
        · omega
        · have := hrk _ hc
          omega
    rw [pick]
    split_ifs with hc
    · refine .leaf ?_
      rw [h.ell1 u huV (by omega)]
      rcases List.mem_cons.1 hu with rfl | hu
      · rfl
      · have hn := htc u hu
        rcases hC with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 := pB_Cell h h1
          rcases hc with ⟨hc, -⟩ | ⟨hc, -⟩
          · exact absurd (e1.trans (hlab hl hc)) hn
          · exact e1.trans (hlab hl hc)
        · have e1 := pB_Cell h h2
          rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
          · exact e1.trans (hlab hr hc)
          · exact absurd (e1.trans (hlab hr hc)) hn
    · refine .node ?_ ihl ihr hC
      rcases List.mem_cons.1 hu with rfl | hu
      · refine absurd ?_ hc
        have hac := (h.chl u huV (by omega)).1
        have hao := (h.two u huV hu2).1
        rcases hC with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨hbelow hl hac h1, hbelow hr hao h2⟩
        · exact .inl ⟨hbelow hl hao h1, hbelow hr hac h2⟩
      · exact hu

private theorem pB_reduce (h : pB_Ctx N ch ot ell rk) : ∀ (L : List ℕ),
    (∀ w ∈ L, w < N.vertices ∧ outdegree N w = 2) → L.Pairwise (fun v w => rk v ≤ rk w) →
    L.Pairwise (fun v w => ell (ch w) ≠ ell (ot v)) → ∀ {U : PlaneTree ℕ} {u : ℕ},
    pB_Q N ch ot ell L U u → reduceTree (L.map (pB_pr ch ot ell)) U = .leaf (ell u) := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ U u hQ
    cases hQ with
    | leaf hx => simp [hx]
    | node hv => simp at hv
  | cons v L ih =>
    intro hL hrk htc U u hQ
    rw [List.pairwise_cons] at hrk htc
    rw [List.map_cons, reduceTree_cons]
    exact ih (fun w hw => hL w (List.mem_cons_of_mem _ hw)) hrk.2 htc.2
      (pB_step h hL hrk.1 htc.1 hQ)

/-- The tree-child condition for two vertices in the order of the list. -/
private theorem pB_tc (h : pB_Ctx N ch ot ell rk) {v w : ℕ} (hv : v < N.vertices)
    (hw : w < N.vertices) (hv2 : outdegree N v = 2) (hw2 : outdegree N w = 2)
    (hrk : rk v ≤ rk w) : ell (ch w) ≠ ell (ot v) := by
  intro he
  obtain ⟨hao, hne, -⟩ := h.two v hv hv2
  have hoV := (h.lt _ _ hao).2
  obtain ⟨l, h1, h2⟩ := pB_end h _ w le_rfl hw
  obtain ⟨l', h3, h4⟩ := pB_end h _ (ot v) le_rfl hoV
  rw [h.ell1 w hw (by omega), he] at h1
  obtain rfl : l = l' := by simpa [h1] using h3
  have hrk' := h.rkl _ _ hao
  rcases pB_up h (fun _ _ h => h) h2 (pB_Cs h h4) with h' | h'
  · have := pB_rank h h'
    omega
  · rcases ReflTransGen.cases_tail h' with h' | ⟨m, hm, ha⟩
    · subst h'; omega
    · obtain ⟨ha', hi⟩ := pB_Carc h ha
      obtain rfl := h.par _ _ _ hao ha' hi
      exact hne ha.2.2

end Ctx

/-! #### The choices exist -/

private theorem pB_deg_sum (V : ℕ) (f : ℕ × ℕ → ℕ) : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, f e < V) →
    ∑ v ∈ Finset.range V, (l.filter fun e => f e == v).length = l.length := by
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro h
    have h1 : ∀ v, ((e :: l).filter fun e => f e == v).length =
        (if f e = v then 1 else 0) + (l.filter fun e => f e == v).length := by
      intro v
      by_cases hv : f e = v
      · simp [hv, add_comm]
      · simp [hv]
    simp only [h1, Finset.sum_add_distrib, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    simp [h e List.mem_cons_self, add_comm]

/-- An ordering function for an acyclic code. -/
private theorem pB_exists_rk {N : Network} (ha : ∀ e ∈ N.arcs, e.1 < N.vertices ∧ e.2 < N.vertices)
    (hc : ∀ v < N.vertices, ¬ TransGen (Arc N) v v) :
    ∃ rk : ℕ → ℕ, ∀ u v, Arc N u v → rk v < rk u := by
  classical
  refine ⟨fun v => ((Finset.range N.vertices).filter fun w => TransGen (Arc N) v w).card, ?_⟩
  intro u v huv
  have hv := (ha _ huv).2
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨v, ?_, ?_⟩)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, .head huv hw.2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, .single huv⟩
  · intro h
    exact hc v hv (Finset.mem_filter.1 h).2

private theorem pB_exists_ell {V : ℕ} {rk ch lb : ℕ → ℕ} {p : ℕ → Prop}
    (h : ∀ v < V, ¬ p v → rk (ch v) < rk v) :
    ∃ ell : ℕ → ℕ, ∀ v < V, (p v → ell v = lb v) ∧ (¬ p v → ell v = ell (ch v)) := by
  classical
  have key : ∀ m, ∃ ell : ℕ → ℕ, ∀ v < V, rk v < m →
      (p v → ell v = lb v) ∧ (¬ p v → ell v = ell (ch v)) := by
    intro m
    induction m with
    | zero => exact ⟨id, fun v _ h => absurd h (by omega)⟩
    | succ m ih =>
      obtain ⟨ell, he⟩ := ih
      refine ⟨fun v => if rk v < m then ell v else if p v then lb v else ell (ch v), ?_⟩
      intro v hv hm
      by_cases h1 : rk v < m
      · refine ⟨fun hp => by simp [h1, (he v hv h1).1 hp], fun hp => ?_⟩
        have h2 := h v hv hp
        simp [h1, (he v hv h1).2 hp, show rk (ch v) < m by omega]
      · refine ⟨fun hp => by simp [h1, hp], fun hp => ?_⟩
        have h2 := h v hv hp
        simp [h1, hp, show rk (ch v) < m by omega]
  obtain ⟨ell, he⟩ := key ((Finset.range V).sup rk + 1)
  exact ⟨ell, fun v hv => he v hv
    (Nat.lt_succ_of_le (Finset.le_sup (f := rk) (Finset.mem_range.2 hv)))⟩

private theorem pB_exists_ctx {n : ℕ} (hn : 2 ≤ n) {N : Network} (hN : IsNetwork n N)
    (hT : TreeChild N) : ∃ ch ot ell rk, pB_Ctx N ch ot ell rk := by
  classical
  obtain ⟨-, hnd, hln, -, hlV, haV, hac, -, hdeg⟩ := hN
  rw [ite_eq_right (by omega : n ≠ 1)] at hdeg
  obtain ⟨hrl, hdeg⟩ := hdeg
  obtain ⟨rk, hrk⟩ := pB_exists_rk haV hac
  have hin : ∀ {u v}, Arc N u v → (u, v) ∈ N.arcs.filter fun e => e.2 == v :=
    fun h => List.mem_filter.2 ⟨h, by simp⟩
  have hout : ∀ {u v}, Arc N u v → (u, v) ∈ N.arcs.filter fun e => e.1 == u :=
    fun h => List.mem_filter.2 ⟨h, by simp⟩
  have hpar : ∀ u u' v, Arc N u v → Arc N u' v → indegree N v = 1 → u = u' := by
    intro u u' v h h' h1
    obtain ⟨e, he⟩ := List.length_eq_one_iff.1 h1
    have h2 := hin h
    have h3 := hin h'
    rw [he, List.mem_singleton] at h2 h3
    exact congrArg Prod.fst (h2.trans h3.symm)
  let ch : ℕ → ℕ := fun v =>
    if h : ∃ w, Arc N v w ∧ indegree N w = 1 then h.choose else 0
  have hch : ∀ v < N.vertices, outdegree N v ≠ 0 → Arc N v (ch v) ∧ indegree N (ch v) = 1 := by
    intro v hv h0
    have h := hT v hv h0
    simp only [ch, dite_eq_left h]
    exact h.choose_spec
  have hone : ∀ v w, outdegree N v = 1 → Arc N v w → w = ch v := by
    intro v w h1 h
    obtain ⟨e, he⟩ := List.length_eq_one_iff.1 h1
    have h2 := hout h
    have h3 := hout (hch v (haV _ h).1 (by omega)).1
    rw [he, List.mem_singleton] at h2 h3
    exact congrArg Prod.snd (h2.trans h3.symm)
  have htwo : ∀ v, ∃ o, v < N.vertices → outdegree N v = 2 →
      Arc N v o ∧ o ≠ ch v ∧ ∀ w, Arc N v w → w = ch v ∨ w = o := by
    intro v
    by_cases hv : v < N.vertices ∧ outdegree N v = 2
    · obtain ⟨hv, h2⟩ := hv
      obtain ⟨e, f, he⟩ := List.length_eq_two.1 h2
      have hc := hout (hch v hv (by omega)).1
      have hnd' : [e, f].Nodup := he ▸ hnd.filter _
      have hmem : ∀ g ∈ [e, f], g.1 = v ∧ Arc N v g.2 := by
        intro g hg
        rw [← he, List.mem_filter] at hg
        obtain ⟨hg, hg'⟩ := hg
        have hg' : g.1 = v := by simpa using hg'
        exact ⟨hg', by rw [← hg']; exact hg⟩
      have he1 := hmem e (by simp)
      have hf1 := hmem f (by simp)
      have hef : e.2 ≠ f.2 := by
        intro h
        have : e = f := Prod.ext (he1.1.trans hf1.1.symm) h
        simp [this] at hnd'
      have hall : ∀ w, Arc N v w → w = e.2 ∨ w = f.2 := by
        intro w hw
        have := hout hw
        rw [he] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      rcases hall (ch v) (hch v hv (by omega)).1 with h | h
      · exact ⟨f.2, fun _ _ => ⟨hf1.2, by rw [h]; exact hef.symm, by rw [h]; exact hall⟩⟩
      · exact ⟨e.2, fun _ _ => ⟨he1.2, by rw [h]; exact hef,
          fun w hw => by rw [h]; exact (hall w hw).symm⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  choose ot hot using htwo
  have hcase : ∀ v < N.vertices, (v = N.root ∧ v ∉ N.labels ∧ indegree N v = 0 ∧
      outdegree N v = 2) ∨ (v ∈ N.labels ∧ outdegree N v = 0) ∨ (v ∉ N.labels ∧
      (indegree N v = 1 ∧ outdegree N v = 2 ∨ 2 ≤ indegree N v ∧ outdegree N v = 1)) := by
    intro v hv
    have h := hdeg v hv
    by_cases h1 : v = N.root
    · rw [ite_eq_left h1] at h
      exact .inl ⟨h1, h1 ▸ hrl, h⟩
    · rw [ite_eq_right h1] at h
      by_cases h2 : v ∈ N.labels
      · rw [ite_eq_left h2] at h
        exact .inr (.inl ⟨h2, h.2⟩)
      · rw [ite_eq_right h2] at h
        exact .inr (.inr ⟨h2, h⟩)
  obtain ⟨ell, hell⟩ := pB_exists_ell (V := N.vertices) (rk := rk) (ch := ch)
    (lb := fun v => N.labels.idxOf v) (p := fun v => outdegree N v = 0)
    (fun v hv h0 => hrk _ _ (hch v hv h0).1)
  have hell0 : ∀ v < N.vertices, outdegree N v = 0 → N.labels[ell v]? = some v := by
    intro v hv h0
    have hl : v ∈ N.labels := by
      rcases hcase v hv with h | h | ⟨-, h | h⟩
      · omega
      · exact h.1
      · omega
      · omega
    rw [(hell v hv).1 h0]
    exact List.getElem?_idxOf hl
  refine ⟨ch, ot, ell, rk, ⟨fun u v h => haV _ h, hrk, hpar, hch, hone, fun v hv h2 => hot v hv h2,
    ?_, ?_, ?_, hell0, fun v hv h0 => (hell v hv).2 h0⟩⟩
  · intro v hv
    rcases hcase v hv with h | h | ⟨-, h | h⟩ <;> omega
  · intro u v h2 huv
    rcases hcase v (haV _ huv).2 with h | h | ⟨-, h | h⟩
    · have := List.length_pos_of_mem (hin huv)
      unfold indegree at h
      omega
    · omega
    · exact h.1
    · omega
  · intro x v hx
    have hm := List.mem_of_getElem? hx
    have hv := hlV v hm
    have h0 : outdegree N v = 0 := by
      rcases hcase v hv with h | h | h
      · exact absurd hm h.2.1
      · exact h.2
      · exact absurd hm h.1
    refine ⟨hv, h0, ?_⟩
    have h1 := hell0 v hv h0
    obtain ⟨hx', hxe⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hy', hye⟩ := List.getElem?_eq_some_iff.1 h1
    exact (List.Nodup.getElem_inj_iff hln).1 (hye.trans hxe.symm)

/-- The number of vertices of outdegree two. -/
private theorem pB_count {n : ℕ} (hn : 2 ≤ n) {N : Network} (hN : IsNetwork n N) :
    ((Finset.range N.vertices).filter fun v => outdegree N v = 2).card + 1 =
      n + hybridization N := by
  obtain ⟨hr, -, hln, hlen, hlV, haV, -, -, hdeg⟩ := hN
  rw [ite_eq_right (by omega : n ≠ 1)] at hdeg
  obtain ⟨hrl, hdeg⟩ := hdeg
  have h1 : ∑ v ∈ Finset.range N.vertices, outdegree N v = N.arcs.length :=
    pB_deg_sum _ Prod.fst _ fun e he => (haV e he).1
  have h2 : ∑ v ∈ Finset.range N.vertices, indegree N v = N.arcs.length :=
    pB_deg_sum _ Prod.snd _ fun e he => (haV e he).2
  have h3 : ∑ v ∈ Finset.range N.vertices, (if v ∈ N.labels then 1 else 0) = n := by
    rw [← Finset.card_filter, ← hlen, ← List.toFinset_card_of_nodup hln]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hlV v h, h⟩⟩
  have h4 : ∑ v ∈ Finset.range N.vertices, (if v = N.root then 1 else 0) = 1 := by
    simp [hr]
  have h5 : ∑ v ∈ Finset.range N.vertices, (indegree N v - 1) = hybridization N := by
    rfl
  have h6 : ∀ v ∈ Finset.range N.vertices,
      (if outdegree N v = 2 then 1 else 0) + indegree N v + (if v = N.root then 1 else 0) =
        outdegree N v + (indegree N v - 1) + (if v ∈ N.labels then 1 else 0) := by
    intro v hv
    have h := hdeg v (Finset.mem_range.1 hv)
    by_cases hv1 : v = N.root
    · rw [ite_eq_left hv1] at h
      have hv2 : v ∉ N.labels := hv1 ▸ hrl
      simp only [hv2, h.1, h.2, ite_false, ite_true, ite_eq_left hv1]
    · rw [ite_eq_right hv1] at h
      by_cases hv2 : v ∈ N.labels
      · rw [ite_eq_left hv2] at h
        simp [hv1, hv2, h.1, h.2]
      · rw [ite_eq_right hv2] at h
        rcases h with h | h
        · simp [hv1, hv2, h.1, h.2]
        · simp only [hv1, hv2, h.2, ite_false]
          simp only [OfNat.one_ne_ofNat, ite_false]
          omega
  have h7 := Finset.sum_congr rfl h6
  simp only [Finset.sum_add_distrib, h1, h2, h3, h4, h5] at h7
  rw [Finset.card_filter]
  omega

private theorem pB_seq {n : ℕ} (hn : 2 ≤ n) {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {N : Network}
    (hN : IsNetwork n N) (hT : TreeChild N) (hD : ∀ T ∈ Ts, Displays N T) :
    ∃ S, Comp n Ts [] S ∧ weight n S ≤ hybridization N := by
  obtain ⟨ch, ot, ell, rk, h⟩ := pB_exists_ctx hn hN hT
  have hcount := pB_count hn hN
  obtain ⟨hr, -, hln, hlen, -, -, -, -, hdeg⟩ := hN
  rw [ite_eq_right (by omega : n ≠ 1)] at hdeg
  have hroot := hdeg.2 N.root hr
  rw [ite_eq_left rfl] at hroot
  have hlt : ∀ v < N.vertices, ell v < n := by
    intro v hv
    obtain ⟨l, h1, -⟩ := pB_end h _ v le_rfl hv
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.1 h1).1
  let L0 := (List.range N.vertices).filter fun v => outdegree N v = 2
  let L := L0.insertionSort fun v w => rk v ≤ rk w
  have hperm : L.Perm L0 := List.perm_insertionSort _ _
  have hmem : ∀ v, v ∈ L ↔ v < N.vertices ∧ outdegree N v = 2 := by
    intro v
    rw [hperm.mem_iff]
    simp [L0]
  have : Std.Total fun v w : ℕ => rk v ≤ rk w := ⟨fun a b => le_total _ _⟩
  have : IsTrans ℕ fun v w => rk v ≤ rk w := ⟨fun a b c => le_trans⟩
  have hsort : L.Pairwise fun v w => rk v ≤ rk w := List.pairwise_insertionSort _ _
  have htc : L.Pairwise fun v w => ell (ch w) ≠ ell (ot v) :=
    hsort.imp_of_mem fun hv hw hvw =>
      pB_tc h ((hmem _).1 hv).1 ((hmem _).1 hw).1 ((hmem _).1 hv).2 ((hmem _).1 hw).2 hvw
  have hLlen : L.length + 1 = n + hybridization N := by
    rw [hperm.length_eq, ← hcount, Finset.card_def]
    rfl
  refine ⟨⟨L.map (pB_pr ch ot ell), ell N.root⟩, ⟨List.nil_prefix, hlt _ hr, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hvV, hv2⟩ := (hmem v).1 hv
    have hac := (h.chl v hvV (by omega)).1
    have hao := (h.two v hvV hv2).1
    refine ⟨hlt _ (h.lt _ _ hao).2, hlt _ (h.lt _ _ hac).2, ?_⟩
    intro he
    change ell (ot v) = ell (ch v) at he
    obtain ⟨l, h1, h2⟩ := pB_end h _ (ch v) le_rfl (h.lt _ _ hac).2
    obtain ⟨l', h3, h4⟩ := pB_end h _ (ot v) le_rfl (h.lt _ _ hao).2
    rw [he] at h3
    obtain rfl : l = l' := by simpa [h1] using h3
    exact pB_ne h hvV hv2 h2 (pB_Cs h h4)
  · exact List.pairwise_map.2 htc
  · intro T hTs
    obtain ⟨v, F, hE⟩ := hD T hTs
    have hall : ∀ w < N.vertices, ell w ∈ T.leaves := by
      intro w hw
      rw [hX T hTs]
      exact Finset.mem_range.2 (hlt w hw)
    have hQ := pB_good h (fun w hw h2 => (hmem w).2 ⟨hw, h2⟩) hE (by
      intro w _ h2
      by_cases hw : w < N.vertices
      · exact hall w hw
      · exfalso
        obtain ⟨e, f, he⟩ := List.length_eq_two.1 h2
        have : e ∈ N.arcs.filter fun e => e.1 == w := by rw [he]; simp
        obtain ⟨he1, he2⟩ := List.mem_filter.1 this
        have he2 : e.1 = w := by simpa using he2
        exact hw (he2 ▸ (h.lt e.1 e.2 he1).1))
    rw [pB_reduce h L (fun w hw => (hmem w).1 hw) hsort htc hQ]
    obtain ⟨l, h1, h2⟩ := pB_reach hE (hall _ hr)
    obtain ⟨l', h3, h4⟩ := pB_end h _ N.root le_rfl hr
    obtain rfl : l = l' := by simpa [h1] using h3
    congr 1
    rcases pB_up h (fun _ _ h' => h'.2) h4 h2 with h' | h'
    · rcases ReflTransGen.cases_tail h' with h' | ⟨m, -, hm⟩
      · rw [h']
      · exfalso
        have := List.length_pos_of_mem (a := (m, N.root))
          (l := N.arcs.filter fun e => e.2 == N.root) (List.mem_filter.2 ⟨hm.2, by simp⟩)
        have h0 := hroot.1
        unfold indegree at h0
        omega
    · exact (pB_Cell h h').symm
  · simp only [weight, List.length_map]
    omega

end NetworkToSequence

section SequenceToNetwork

/-! ### From a sequence to a network -/

/-- Number of arcs of the list with head `v`. -/
private def pC_ind (l : List (ℕ × ℕ)) (v : ℕ) : ℕ := (l.filter fun e => e.2 == v).length

/-- Number of arcs of the list with tail `v`. -/
private def pC_out (l : List (ℕ × ℕ)) (v : ℕ) : ℕ := (l.filter fun e => e.1 == v).length

private theorem pC_ind_append (l l' : List (ℕ × ℕ)) (v : ℕ) :
    pC_ind (l ++ l') v = pC_ind l v + pC_ind l' v := by simp [pC_ind]

private theorem pC_out_append (l l' : List (ℕ × ℕ)) (v : ℕ) :
    pC_out (l ++ l') v = pC_out l v + pC_out l' v := by simp [pC_out]

private theorem pC_ind_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) (v : ℕ) :
    pC_ind (e :: l) v = (if e.2 = v then 1 else 0) + pC_ind l v := by
  by_cases h : e.2 = v <;> simp [pC_ind, h, add_comm]

private theorem pC_out_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) (v : ℕ) :
    pC_out (e :: l) v = (if e.1 = v then 1 else 0) + pC_out l v := by
  by_cases h : e.1 = v <;> simp [pC_out, h, add_comm]

@[simp] private theorem pC_ind_nil (v : ℕ) : pC_ind [] v = 0 := rfl
@[simp] private theorem pC_out_nil (v : ℕ) : pC_out [] v = 0 := rfl

private theorem pC_ind_zero {l : List (ℕ × ℕ)} {v : ℕ} (h : ∀ e ∈ l, e.2 ≠ v) : pC_ind l v = 0 := by
  simpa [pC_ind] using h

private theorem pC_out_zero {l : List (ℕ × ℕ)} {v : ℕ} (h : ∀ e ∈ l, e.1 ≠ v) : pC_out l v = 0 := by
  simpa [pC_out] using h

private theorem pC_ind_pos {l : List (ℕ × ℕ)} {v : ℕ} (h : pC_ind l v ≠ 0) : ∃ u, (u, v) ∈ l := by
  by_contra hc
  push Not at hc
  exact h (pC_ind_zero fun e he hv => hc e.1 (by rw [← hv]; exact he))

private theorem pC_sum_ind {m : ℕ} (l : List (ℕ × ℕ)) (h : ∀ e ∈ l, e.2 < m) :
    ∑ v ∈ Finset.range m, pC_ind l v = l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 := h e (by simp)
    simp only [pC_ind_cons, Finset.sum_add_distrib, ih fun e he => h e (by simp [he])]
    simp [h1, add_comm]

/-- `v` is not a reticulation vertex. -/
private def pC_nr (b : NB) (v : ℕ) : Prop := ∀ x, b.rt x ≠ 0 → b.rt x ≠ v

/-- The graph invariant: `F` is the set of the first entries so far, `k` their counts, `m` the
number of pairs so far, `c` the final counts and `o` the taxon that owns a vertex. -/
private structure pC_G (n : ℕ) (c : ℕ → ℕ) (F : Finset ℕ) (k : ℕ → ℕ) (m : ℕ) (b : NB) (o : ℕ → ℕ) :
    Prop where
  nv : n ≤ b.nv
  ol : ∀ v < n, o v = v
  on : ∀ v < b.nv, o v < n
  tw : ∀ y < n, o (b.top y) = y
  tl : ∀ y < n, b.top y < b.nv
  tn : ∀ y < n, pC_nr b (b.top y)
  tm : ∀ v < b.nv, pC_nr b v → v ≤ b.top (o v)
  rt : ∀ x, b.rt x ≠ 0 → x < n ∧ n ≤ b.rt x ∧ b.rt x < b.nv ∧ o (b.rt x) = x ∧ x ∈ F ∧ c x ≠ 1
  rF : ∀ x ∈ F, c x ≠ 1 → b.rt x ≠ 0
  ar : ∀ e ∈ b.ar, n ≤ e.1 ∧ e.2 < e.1 ∧ e.1 < b.nv
  nd : b.ar.Nodup
  i1 : ∀ v < b.nv, pC_nr b v →
    pC_ind b.ar v = if v = b.top (o v) ∧ o v ∉ F then 0 else 1
  i2 : ∀ x, b.rt x ≠ 0 → pC_ind b.ar (b.rt x) = k x
  o1 : ∀ v, n ≤ v → v < b.nv → pC_nr b v → pC_out b.ar v = 2
  o2 : ∀ x, b.rt x ≠ 0 → pC_out b.ar (b.rt x) = 1
  ch : ∀ v, n ≤ v → v < b.nv → pC_nr b v → ∃ u, (v, u) ∈ b.ar ∧ o u = o v ∧ pC_nr b u ∧
    ∀ u', u < u' → u' < v → pC_nr b u' → o u' ≠ o v
  rc : ∀ x, b.rt x ≠ 0 → ∃ u, (b.rt x, u) ∈ b.ar ∧ o u = x ∧ pC_nr b u ∧
    ∀ u' < b.nv, pC_nr b u' → o u' = x → u' ≤ u
  len : b.ar.length + n = b.nv + m

private theorem pC_init (n : ℕ) (c k : ℕ → ℕ) : pC_G n c ∅ k 0 (nbInit n) id where
  nv := le_rfl
  ol _ _ := rfl
  on _ h := h
  tw _ _ := by simp [NB.top, nbInit]
  tl _ h := by simpa [NB.top, nbInit] using h
  tn _ _ := by simp [pC_nr, nbInit]
  tm _ _ _ := by simp [NB.top, nbInit]
  rt _ h := by simp [nbInit] at h
  rF _ h := by simp at h
  ar _ h := by simp [nbInit] at h
  nd := by simp [nbInit]
  i1 _ _ _ := by simp [nbInit, NB.top]
  i2 _ h := by simp [nbInit] at h
  o1 _ h h' := by simp only [nbInit] at h'; omega
  o2 _ h := by simp [nbInit] at h
  ch _ h h' := by simp only [nbInit] at h'; omega
  rc _ h := by simp [nbInit] at h
  len := by simp [nbInit]

/-! #### A new reticulation vertex -/

private theorem pC_ret_eq {b : NB} {x : ℕ} (h : b.rt x = 0) :
    b.ret x = ⟨b.cu, Function.update b.rt x b.nv, b.nv + 1, b.ar ++ [(b.nv, b.top x)]⟩ := by
  simp [NB.ret, h]

private theorem pC_ret_top (b : NB) (x y : ℕ) : (b.ret x).top y = b.top y := by
  unfold NB.ret; split_ifs <;> rfl

private theorem pC_ret_cu (b : NB) (x : ℕ) : (b.ret x).cu = b.cu := by
  unfold NB.ret; split_ifs <;> rfl

private theorem pC_ret_nr {b : NB} {x v : ℕ} (h : b.rt x = 0) (hv : v < b.nv) :
    pC_nr (b.ret x) v ↔ pC_nr b v := by
  rw [pC_ret_eq h]
  constructor
  · intro H x' hx' he
    have hne : x' ≠ x := by rintro rfl; exact hx' h
    exact H x' (by simpa [Function.update_of_ne hne] using hx')
      (by simpa [Function.update_of_ne hne] using he)
  · intro H x' hx' he
    by_cases hx : x' = x
    · subst hx
      simp only [Function.update_self] at he
      omega
    · simp only [Function.update_of_ne hx] at he hx'
      exact H x' hx' he

private theorem pC_ret {n : ℕ} {c : ℕ → ℕ} {F : Finset ℕ} {k : ℕ → ℕ} {m : ℕ} {b : NB} {o : ℕ → ℕ}
    (hG : pC_G n c F k m b o) {x : ℕ} (hx : x < n) (hF : x ∉ F) (hc : c x ≠ 1) (hk : k x = 0) :
    pC_G n c (insert x F) k m (b.ret x) (Function.update o b.nv x) := by
  have h0 : b.rt x = 0 := by
    by_contra h
    exact hF (hG.rt x h).2.2.2.2.1
  have hnv := hG.nv
  have hb := pC_ret_eq h0
  have hnv' : (b.ret x).nv = b.nv + 1 := by rw [hb]
  have har : (b.ret x).ar = b.ar ++ [(b.nv, b.top x)] := by rw [hb]
  have hrx : (b.ret x).rt x = b.nv := by rw [hb]; simp
  have hrt : ∀ x' ≠ x, (b.ret x).rt x' = b.rt x' := by
    intro x' h; rw [hb]; simp [Function.update_of_ne h]
  have ho : ∀ v < b.nv, Function.update o b.nv x v = o v := fun v hv =>
    Function.update_of_ne hv.ne _ _
  have hnr : ∀ v < b.nv, (pC_nr (b.ret x) v ↔ pC_nr b v) := fun v hv => pC_ret_nr h0 hv
  have hnn : ¬ pC_nr (b.ret x) b.nv := fun h => h x (by rw [hrx]; omega) hrx
  have hlt : ∀ v < b.nv + 1, pC_nr (b.ret x) v → v < b.nv := by
    intro v hv h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h' | rfl
    · exact h'
    · exact absurd h hnn
  have hold2 : ∀ v < b.nv,
      pC_ind (b.ret x).ar v = pC_ind b.ar v + if b.top x = v then 1 else 0 := by
    intro v hv
    rw [har, pC_ind_append, pC_ind_cons]; simp
  have hold1 : ∀ v < b.nv, pC_out (b.ret x).ar v = pC_out b.ar v := by
    intro v hv
    rw [har, pC_out_append, pC_out_cons]
    simp [hv.ne']
  constructor
  · omega
  · intro v hv; rw [ho v (by omega)]; exact hG.ol v hv
  · intro v hv
    by_cases h : v = b.nv
    · subst h; simpa using hx
    · rw [ho v (by omega)]; exact hG.on v (by omega)
  · intro y hy; rw [pC_ret_top, ho _ (hG.tl y hy)]; exact hG.tw y hy
  · intro y hy; rw [pC_ret_top]; have := hG.tl y hy; omega
  · intro y hy; rw [pC_ret_top, hnr _ (hG.tl y hy)]; exact hG.tn y hy
  · intro v hv h
    have hv' := hlt v (by omega) h
    rw [pC_ret_top, ho v hv']
    exact hG.tm v hv' ((hnr v hv').1 h)
  · intro x' h
    by_cases hxx : x' = x
    · subst hxx
      rw [hrx]
      exact ⟨hx, hnv, by omega, by simp, by simp, hc⟩
    · rw [hrt x' hxx] at h ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG.rt x' h
      exact ⟨h1, h2, by omega, by rw [ho _ h3]; exact h4, by simp [h5], h6⟩
  · intro x' h h'
    by_cases hxx : x' = x
    · subst hxx; rw [hrx]; omega
    · rw [hrt x' hxx]; exact hG.rF x' ((Finset.mem_insert.1 h).resolve_left hxx) h'
  · intro e he
    rw [har, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · have := hG.ar e he; omega
    · have := hG.tl x hx; exact ⟨hnv, this, by omega⟩
  · rw [har]
    refine List.Nodup.append hG.nd (by simp) ?_
    intro e he he'
    rw [List.mem_singleton] at he'
    subst he'
    have := (hG.ar _ he).2.2
    simp at this
  · intro v hv h
    have hv' := hlt v (by omega) h
    rw [hold2 v hv', hG.i1 v hv' ((hnr v hv').1 h), pC_ret_top, ho v hv']
    by_cases hvx : b.top x = v
    · subst hvx
      simp [hG.tw x hx, hF]
    · by_cases hvo : o v = x
      · have : v ≠ b.top (o v) := by rw [hvo]; exact Ne.symm hvx
        simp [hvx, this]
      · simp [hvx, hvo]
  · intro x' h
    by_cases hxx : x' = x
    · subst hxx
      rw [hrx, hk]
      refine pC_ind_zero fun e he => ?_
      rw [har, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · have := hG.ar e he; omega
      · exact (hG.tl x' hx).ne
    · rw [hrt x' hxx] at h ⊢
      have h3 := (hG.rt x' h).2.2.1
      rw [hold2 _ h3, hG.i2 x' h, ite_eq_right, add_zero]
      exact fun h' => hG.tn x hx x' h h'.symm
  · intro v h1 h2 h
    have hv' := hlt v (by omega) h
    rw [hold1 v hv']; exact hG.o1 v h1 hv' ((hnr v hv').1 h)
  · intro x' h
    by_cases hxx : x' = x
    · subst hxx
      rw [hrx, har, pC_out_append, pC_out_zero, pC_out_cons]
      · simp
      · intro e he; have := (hG.ar e he).2.2; omega
    · rw [hrt x' hxx] at h ⊢
      rw [hold1 _ (hG.rt x' h).2.2.1]; exact hG.o2 x' h
  · intro v h1 h2 h
    have hv' := hlt v (by omega) h
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hG.ch v h1 hv' ((hnr v hv').1 h)
    have hu5 := (hG.ar _ hu1).2.1
    simp only at hu5
    refine ⟨u, by rw [har]; simp [hu1], ?_, (hnr u (by omega)).2 hu3, ?_⟩
    · rw [ho v hv', ho u (by omega)]; exact hu2
    · intro u' h1 h2 h3
      rw [ho v hv', ho u' (by omega)]
      exact hu4 u' h1 h2 ((hnr u' (by omega)).1 h3)
  · intro x' h
    by_cases hxx : x' = x
    · subst hxx
      have ht := hG.tl x' hx
      refine ⟨b.top x', by rw [hrx, har]; simp, ?_, (hnr _ ht).2 (hG.tn x' hx), ?_⟩
      · rw [ho _ ht]; exact hG.tw x' hx
      · intro u' h1 h2 h3
        have hu := hlt u' (by omega) h2
        rw [ho u' hu] at h3
        rw [← h3]
        exact hG.tm u' hu ((hnr u' hu).1 h2)
    · rw [hrt x' hxx] at h ⊢
      obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hG.rc x' h
      have hu5 := hG.ar _ hu1
      simp only at hu5
      refine ⟨u, by rw [har]; simp [hu1], ?_, (hnr u (by omega)).2 hu3, ?_⟩
      · rw [ho u (by omega)]; exact hu2
      · intro u' h1 h2 h3
        have hu := hlt u' (by omega) h2
        rw [ho u' hu] at h3
        exact hu4 u' hu ((hnr u' hu).1 h2) h3
  · rw [har, hnv']; have := hG.len; simp; omega

/-! #### A new chain vertex -/

/-- A new vertex on top of the chain of `y`, with second child `u`. -/
private def pC_ch (b : NB) (y u : ℕ) : NB :=
  ⟨Function.update b.cu y b.nv, b.rt, b.nv + 1, b.ar ++ [(b.nv, b.top y), (b.nv, u)]⟩

private theorem pC_step_eq (c : ℕ → ℕ) (b : NB) (x y : ℕ) :
    nbStep c b (x, y) = if c x = 1 then pC_ch b y (b.top x)
      else pC_ch (b.ret x) y ((b.ret x).rt x) := by
  unfold nbStep pC_ch
  simp only [pC_ret_top, pC_ret_cu]

private theorem pC_ch_top {b : NB} {y u : ℕ} (hb : b.nv ≠ 0) (z : ℕ) :
    (pC_ch b y u).top z = if z = y then b.nv else b.top z := by
  by_cases h : z = y
  · subst h; simp [NB.top, pC_ch, hb]
  · simp [NB.top, pC_ch, h]

private theorem pC_chain {n : ℕ} {c : ℕ → ℕ} {F : Finset ℕ} {k : ℕ → ℕ} {m : ℕ} {b : NB} {o : ℕ → ℕ}
    (hG : pC_G n c F k m b o) {x y u : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y) (hF : y ∉ F)
    (hu : (u = b.top x ∧ x ∉ F ∧ c x = 1) ∨ (u = b.rt x ∧ b.rt x ≠ 0)) :
    pC_G n c (insert x F) (Function.update k x (k x + 1)) (m + 1) (pC_ch b y u)
      (Function.update o b.nv y) := by
  have hnv := hG.nv
  have hnv' : (pC_ch b y u).nv = b.nv + 1 := rfl
  have har : (pC_ch b y u).ar = b.ar ++ [(b.nv, b.top y), (b.nv, u)] := rfl
  have hrt : (pC_ch b y u).rt = b.rt := rfl
  have ho : ∀ v < b.nv, Function.update o b.nv y v = o v := fun v hv =>
    Function.update_of_ne hv.ne _ _
  have hnr : ∀ v, (pC_nr (pC_ch b y u) v ↔ pC_nr b v) := fun v => Iff.rfl
  have htop := pC_ch_top (b := b) (y := y) (u := u) (by omega)
  have hnn : pC_nr b b.nv := fun x' h => (hG.rt x' h).2.2.1.ne
  have hul : u < b.nv ∧ o u = x := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, h⟩
    · exact ⟨hG.tl x hx, hG.tw x hx⟩
    · exact ⟨(hG.rt x h).2.2.1, (hG.rt x h).2.2.2.1⟩
  have hty := hG.tl y hy
  have hyx : y ∉ insert x F := by simp [hF, Ne.symm hxy]
  have hind : ∀ v, pC_ind (pC_ch b y u).ar v =
      pC_ind b.ar v + (if b.top y = v then 1 else 0) + (if u = v then 1 else 0) := by
    intro v; rw [har, pC_ind_append, pC_ind_cons, pC_ind_cons]; simp [add_assoc]
  have hold1 : ∀ v < b.nv, pC_out (pC_ch b y u).ar v = pC_out b.ar v := by
    intro v hv
    rw [har, pC_out_append, pC_out_cons, pC_out_cons]
    simp [hv.ne']
  constructor
  · omega
  · intro v hv; rw [ho v (by omega)]; exact hG.ol v hv
  · intro v hv
    by_cases h : v = b.nv
    · subst h; simpa using hy
    · rw [ho v (by omega)]; exact hG.on v (by omega)
  · intro z hz
    rw [htop]
    split_ifs with h
    · simp [h]
    · rw [ho _ (hG.tl z hz)]; exact hG.tw z hz
  · intro z hz
    rw [htop]
    have := hG.tl z hz
    split_ifs <;> omega
  · intro z hz
    rw [htop, hnr]
    split_ifs with h
    · exact hnn
    · exact hG.tn z hz
  · intro v hv h
    by_cases hv' : v = b.nv
    · subst hv'; rw [htop]; simp
    · have hv'' : v < b.nv := by omega
      rw [ho v hv'', htop]
      split_ifs with h'
      · omega
      · exact hG.tm v hv'' h
  · intro x' h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG.rt x' h
    exact ⟨h1, h2, by rw [hrt]; omega, by rw [hrt, ho _ h3]; exact h4, by simp [h5], h6⟩
  · intro x' h h'
    rcases Finset.mem_insert.1 h with rfl | h
    · rcases hu with ⟨-, -, h1⟩ | ⟨-, h1⟩
      · exact absurd h1 h'
      · exact h1
    · exact hG.rF x' h h'
  · intro e he
    rw [har, List.mem_append, List.mem_pair] at he
    rcases he with he | rfl | rfl
    · have := hG.ar e he; omega
    · exact ⟨hnv, hty, by omega⟩
    · exact ⟨hnv, hul.1, by omega⟩
  · rw [har]
    refine List.Nodup.append hG.nd ?_ ?_
    · have : b.top y ≠ u := by
        intro h
        have h1 := hG.tw y hy
        rw [h, hul.2] at h1
        exact hxy h1
      simp [this]
    · intro e he he'
      have := (hG.ar _ he).2.2
      rw [List.mem_pair] at he'
      rcases he' with rfl | rfl <;> simp at this
  · intro v hv h
    by_cases hv' : v = b.nv
    · subst hv'
      rw [hind, pC_ind_zero, htop]
      · simp [hty.ne, hul.1.ne, hyx]
      · intro e he; have := hG.ar e he; omega
    · have hv'' : v < b.nv := by omega
      rw [hind, hG.i1 v hv'' h, ho v hv'', htop]
      by_cases hvy : b.top y = v
      · have hoy : o v = y := by rw [← hvy]; exact hG.tw y hy
        have hun : u ≠ v := by rintro rfl; exact hxy (hul.2.symm.trans hoy)
        simp [hoy, hvy, hun, hF, hv']
      · by_cases hoy : o v = y
        · have hun : u ≠ v := by rintro rfl; exact hxy (hul.2.symm.trans hoy)
          have : v ≠ b.top y := Ne.symm hvy
          simp [hoy, hvy, hun, this, hv']
        · simp only [hvy, ite_false, add_zero, hoy]
          by_cases hox : o v = x
          · rcases hu with ⟨rfl, h1, -⟩ | ⟨rfl, h1⟩
            · by_cases hvx : b.top x = v
              · simp [hox, hvx, h1]
              · have : v ≠ b.top x := Ne.symm hvx
                simp [hox, hvx, this]
            · have h2 := (hG.rt x h1).2.2.2.2.1
              have h3 : b.rt x ≠ v := h x h1
              simp [hox, h2, h3]
          · have hun : u ≠ v := by rintro rfl; exact hox hul.2
            simp [hun, hox]
  · intro x' h
    rw [hrt] at h ⊢
    have h1 : b.top y ≠ b.rt x' := fun h' => hG.tn y hy x' h h'.symm
    rw [hind, hG.i2 x' h, ite_eq_right h1, add_zero]
    by_cases hxx : x' = x
    · subst hxx
      rcases hu with ⟨-, h2, -⟩ | ⟨rfl, -⟩
      · exact absurd (hG.rt x' h).2.2.2.2.1 h2
      · simp
    · have : u ≠ b.rt x' := by
        intro h'
        have h3 := (hG.rt x' h).2.2.2.1
        rw [← h', hul.2] at h3
        exact hxx h3.symm
      simp [this, hxx]
  · intro v h1 h2 h
    by_cases hv' : v = b.nv
    · subst hv'
      rw [har, pC_out_append, pC_out_zero, pC_out_cons, pC_out_cons]
      · simp
      · intro e he; have := (hG.ar e he).2.2; omega
    · rw [hold1 v (by omega)]; exact hG.o1 v h1 (by omega) h
  · intro x' h
    rw [hrt] at h ⊢
    rw [hold1 _ (hG.rt x' h).2.2.1]; exact hG.o2 x' h
  · intro v h1 h2 h
    by_cases hv' : v = b.nv
    · subst hv'
      refine ⟨b.top y, by rw [har]; simp, ?_, hG.tn y hy, ?_⟩
      · rw [ho _ hty]; simpa using hG.tw y hy
      · intro u' h3 h4 h5 h6
        rw [ho _ h4] at h6
        simp only [Function.update_self] at h6
        have := hG.tm u' h4 h5
        rw [h6] at this
        omega
    · have hv'' : v < b.nv := by omega
      obtain ⟨u1, hu1, hu2, hu3, hu4⟩ := hG.ch v h1 hv'' h
      have hu5 := (hG.ar _ hu1).2.1
      simp only at hu5
      refine ⟨u1, by rw [har]; simp [hu1], ?_, hu3, ?_⟩
      · rw [ho v hv'', ho u1 (by omega)]; exact hu2
      · intro u' h1 h2 h3
        rw [ho v hv'', ho u' (by omega)]
        exact hu4 u' h1 h2 h3
  · intro x' h
    rw [hrt] at h ⊢
    obtain ⟨u1, hu1, hu2, hu3, hu4⟩ := hG.rc x' h
    have hu5 := hG.ar _ hu1
    simp only at hu5
    refine ⟨u1, by rw [har]; simp [hu1], ?_, hu3, ?_⟩
    · rw [ho u1 (by omega)]; exact hu2
    · intro u' h1 h2 h3
      by_cases hv' : u' = b.nv
      · subst hv'
        simp only [Function.update_self] at h3
        subst h3
        exact absurd (hG.rt y h).2.2.2.2.1 hF
      · rw [ho u' (by omega)] at h3
        exact hu4 u' (by omega) h2 h3
  · rw [har, hnv']; have := hG.len; simp; omega

/-! #### Descending paths -/

/-- `a :: tl` is a path of arcs from `a` down to `h`, with decreasing vertices. -/
private structure pC_Path (l : List (ℕ × ℕ)) (a h : ℕ) (tl : List ℕ) : Prop where
  la : (a :: tl).getLast? = some h
  ch : (a :: tl).IsChain fun u v => (u, v) ∈ l
  pw : (a :: tl).Pairwise (· > ·)

private theorem pC_path_nil (l : List (ℕ × ℕ)) (a : ℕ) : pC_Path l a a [] :=
  ⟨by simp, by simp, by simp⟩

private theorem pC_path_cons {l : List (ℕ × ℕ)} {v a h : ℕ} {tl : List ℕ} (hp : pC_Path l a h tl)
    (hv : (v, a) ∈ l) (hav : a < v) : pC_Path l v h (a :: tl) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getLast?_cons_cons]; exact hp.la
  · exact List.isChain_cons_cons.2 ⟨hv, hp.ch⟩
  · refine List.pairwise_cons.2 ⟨fun q hq => ?_, hp.pw⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hav
    · have := (List.pairwise_cons.1 hp.pw).1 q hq
      omega

private theorem pC_arcs_cons (v a : ℕ) (tl : List ℕ) :
    pathArcs (v :: a :: tl) = insert (v, a) (pathArcs (a :: tl)) := by
  simp [pathArcs]

private theorem pC_arcs_nil (a : ℕ) : pathArcs [a] = ∅ := by simp [pathArcs]

/-- A path with at least one arc is a directed path of the network code. -/
private theorem pC_path_dir {N : Network} {v a h : ℕ} {tl : List ℕ}
    (hp : pC_Path N.arcs v h (a :: tl)) :
    DirectedPath N v h (v :: a :: tl) :=
  ⟨rfl, hp.la, by simp, hp.pw.imp fun h => Nat.ne_of_gt h, hp.ch⟩

section

variable {n : ℕ} {c : ℕ → ℕ} {F : Finset ℕ} {k : ℕ → ℕ} {m : ℕ} {o : ℕ → ℕ}

/-- The path along a chain. -/
private theorem pC_path_chain {b : NB} (hG : pC_G n c F k m b o) {h : ℕ} (hh : h < b.nv)
    (hnh : pC_nr b h) (a : ℕ)
    (ha : a < b.nv) (hna : pC_nr b a) (hoa : o a = o h) (hle : h ≤ a) :
    ∃ tl, pC_Path b.ar a h tl ∧ ∀ e ∈ pathArcs (a :: tl), o e.2 = o h ∧ h ≤ e.2 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases hah : a = h
    · subst hah
      exact ⟨[], pC_path_nil _ _, by simp [pC_arcs_nil]⟩
    · have han : n ≤ a := by
        by_contra hlt
        have h1 := hG.ol a (by omega)
        have h2 := hG.ol h (by omega)
        exact hah (by rw [← h1, ← h2, hoa])
      obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hG.ch a han ha hna
      have hu5 := (hG.ar _ hu1).2.1
      simp only at hu5
      have hhu : h ≤ u := by
        by_contra hlt
        exact hu4 h (by omega) (by omega) hnh hoa.symm
      obtain ⟨tl, h1, h2⟩ := ih u hu5 (by omega) hu3 (hu2.trans hoa) hhu
      refine ⟨u :: tl, pC_path_cons h1 hu1 hu5, ?_⟩
      intro e he
      rw [pC_arcs_cons, Finset.mem_insert] at he
      rcases he with rfl | he
      · exact ⟨hu2.trans hoa, hhu⟩
      · exact h2 e he

/-- The path from the top of the chain of `x`, or from the reticulation vertex above it. -/
private theorem pC_path_u {b : NB} (hG : pC_G n c F k m b o) {x u h : ℕ} (hx : x < n)
    (hu : u = b.top x ∨ (u = b.rt x ∧ b.rt x ≠ 0)) (hh : h < b.nv) (hnh : pC_nr b h)
    (ho : o h = x) :
    ∃ tl, pC_Path b.ar u h tl ∧ (∀ e ∈ pathArcs (u :: tl), o e.2 = x ∧ h ≤ e.2) ∧ h ≤ u := by
  rcases hu with rfl | ⟨rfl, h0⟩
  · have hle : h ≤ b.top x := by rw [← ho]; exact hG.tm h hh hnh
    obtain ⟨tl, h1, h2⟩ := pC_path_chain hG hh hnh (b.top x) (hG.tl x hx) (hG.tn x hx)
      ((hG.tw x hx).trans ho.symm) hle
    exact ⟨tl, h1, fun e he => ⟨(h2 e he).1.trans ho, (h2 e he).2⟩, hle⟩
  · obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hG.rc x h0
    have hu5 := hG.ar _ hu1
    simp only at hu5
    have hle := hu4 h hh hnh ho
    obtain ⟨tl, h1, h2⟩ := pC_path_chain hG hh hnh u (by omega) hu3 (hu2.trans ho.symm) hle
    refine ⟨u :: tl, pC_path_cons h1 hu1 hu5.2.1, ?_, by omega⟩
    intro e he
    rw [pC_arcs_cons, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨hu2, hle⟩
    · exact ⟨(h2 e he).1.trans ho, (h2 e he).2⟩

end

/-! #### The embedding of the contracted parts -/

/-- The network code of the arcs so far. -/
private def pC_code (n : ℕ) (b : NB) : Network := ⟨b.nv, b.nv - 1, b.ar, List.range n⟩

/-- Replace every leaf `x` by the tree `σ x`. -/
private def pC_sub (σ : ℕ → PlaneTree ℕ) : PlaneTree ℕ → PlaneTree ℕ
  | .leaf x => σ x
  | .node l r => .node (pC_sub σ l) (pC_sub σ r)

private theorem pC_sub_congr {σ τ : ℕ → PlaneTree ℕ} {T : PlaneTree ℕ}
    (h : ∀ x ∈ T.leaves, σ x = τ x) :
    pC_sub σ T = pC_sub τ T := by
  induction T with
  | leaf a => exact h a (by simp [PlaneTree.leaves])
  | node l r hl hr =>
    simp only [PlaneTree.leaves, Multiset.mem_add] at h
    simp only [pC_sub]
    rw [hl fun x hx => h x (.inl hx), hr fun x hx => h x (.inr hx)]

private theorem pC_sub_leaf (T : PlaneTree ℕ) : pC_sub .leaf T = T := by
  induction T with
  | leaf a => rfl
  | node l r hl hr => simp [pC_sub, hl, hr]

/-- Undo a pick by enlarging the tree at the leaf that is left. -/
private theorem pC_sub_pick {x y : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup) (h : IsCherry x y T)
    (σ : ℕ → PlaneTree ℕ) :
    ∃ t, (t = .node (σ x) (σ y) ∨ t = .node (σ y) (σ x)) ∧
      pC_sub (Function.update σ y t) (pick x y T) = pC_sub σ T := by
  induction T with
  | leaf a => exact absurd h isCherry_leaf
  | node l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    by_cases hc : (l = .leaf x ∧ r = .leaf y) ∨ (l = .leaf y ∧ r = .leaf x)
    · rw [pick, ite_eq_left hc]
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, .inl rfl, by simp [pC_sub]⟩
      · exact ⟨_, .inr rfl, by simp [pC_sub]⟩
    · rw [pick, ite_eq_right hc]
      rcases isCherry_node.1 h with ⟨-, h⟩ | h | h
      · exact absurd h hc
      · obtain ⟨t, ht, ht'⟩ := hl h1 h
        refine ⟨t, ht, ?_⟩
        have hr' : ¬ IsCherry x y r := fun h' => h3 x h.mem.1 h'.mem.1
        rw [pick_of_not h.1 hr', pC_sub, pC_sub, ht']
        congr 1
        refine pC_sub_congr fun a ha => Function.update_of_ne ?_ _ _
        rintro rfl
        exact h3 a h.mem.2 ha
      · obtain ⟨t, ht, ht'⟩ := hr h2 h
        refine ⟨t, ht, ?_⟩
        have hl' : ¬ IsCherry x y l := fun h' => h3 x h'.mem.1 h.mem.1
        rw [pick_of_not h.1 hl', pC_sub, pC_sub, ht']
        congr 1
        refine pC_sub_congr fun a ha => Function.update_of_ne ?_ _ _
        rintro rfl
        exact h3 a ha h.mem.2

private theorem pC_embeds_mono {N N' : Network} (hl : N.labels = N'.labels) (ha : N.arcs ⊆ N'.arcs)
    {T : PlaneTree ℕ} {v : ℕ} {E : Finset (ℕ × ℕ)} (h : Embeds N T v E) : Embeds N' T v E := by
  have hd : ∀ {u v p}, DirectedPath N u v p → DirectedPath N' u v p := fun h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp fun _ _ h => ha h⟩
  induction h with
  | leaf x v h => exact .leaf x v (by rw [← hl]; exact h)
  | node l r v a b p q E F _ _ hp hq hdj ihl ihr =>
    exact .node l r v a b p q E F ihl ihr (hd hp) (hd hq) hdj

/-- The part of `T` that is contracted into the leaf `x` of `U` is `σ x`, and it is embedded at
the vertex `w x` of the chain of `x` with the arcs `E x`. -/
private structure pC_D (n : ℕ) (b : NB) (o : ℕ → ℕ) (T U : PlaneTree ℕ) (σ : ℕ → PlaneTree ℕ)
    (w : ℕ → ℕ)
    (E : ℕ → Finset (ℕ × ℕ)) : Prop where
  sub : pC_sub σ U = T
  nd : U.leaves.Nodup
  lv : ∀ x ∈ U.leaves, x < n
  se : ∀ x ∈ U.leaves, x ∈ (σ x).leaves
  dj : ∀ x ∈ U.leaves, ∀ y ∈ U.leaves, x ≠ y → ∀ a ∈ (σ x).leaves, a ∉ (σ y).leaves
  em : ∀ x ∈ U.leaves, Embeds (pC_code n b) (σ x) (w x) (E x)
  w1 : ∀ x ∈ U.leaves, w x < b.nv ∧ o (w x) = x ∧ pC_nr b (w x)
  e1 : ∀ x ∈ U.leaves, ∀ e ∈ E x, e.2 < b.nv ∧ o e.2 ∈ (σ x).leaves ∧ (o e.2 = x → e.2 < w x)

private theorem pC_D_init {n : ℕ} {T : PlaneTree ℕ} (hT : T.leaves = (Finset.range n).val) :
    pC_D n (nbInit n) id T T .leaf id fun _ => ∅ := by
  have hlt : ∀ x ∈ T.leaves, x < n := fun x hx => by rw [hT] at hx; simpa using hx
  refine ⟨pC_sub_leaf T, by rw [hT]; exact (Finset.range n).nodup, hlt, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _; simp [PlaneTree.leaves]
  · intro x _ y _ hxy a ha
    simp only [PlaneTree.leaves, Multiset.mem_singleton] at ha ⊢
    omega
  · intro x hx
    exact .leaf x x (by simp [pC_code, hlt x hx])
  · intro x hx
    exact ⟨hlt x hx, rfl, by simp [pC_nr, nbInit]⟩
  · simp

private theorem pC_D_mono {n : ℕ} {b b' : NB} {o o' : ℕ → ℕ} {T U : PlaneTree ℕ}
    {σ : ℕ → PlaneTree ℕ}
    {w : ℕ → ℕ} {E : ℕ → Finset (ℕ × ℕ)} (h : pC_D n b o T U σ w E) (hnv : b.nv ≤ b'.nv)
    (har : b.ar ⊆ b'.ar) (ho : ∀ v < b.nv, o' v = o v)
    (hnr : ∀ v < b.nv, pC_nr b v → pC_nr b' v) : pC_D n b' o' T U σ w E where
  sub := h.sub
  nd := h.nd
  lv := h.lv
  se := h.se
  dj := h.dj
  em x hx := pC_embeds_mono (N := pC_code n b) (N' := pC_code n b') rfl har (h.em x hx)
  w1 x hx := by
    obtain ⟨h1, h2, h3⟩ := h.w1 x hx
    exact ⟨by omega, by rw [ho _ h1]; exact h2, hnr _ h1 h3⟩
  e1 x hx e he := by
    obtain ⟨h1, h2, h3⟩ := h.e1 x hx e he
    rw [ho _ h1]
    exact ⟨by omega, h2, h3⟩

private theorem pC_D_chain {n : ℕ} {c : ℕ → ℕ} {F : Finset ℕ} {k : ℕ → ℕ} {m : ℕ} {b : NB}
    {o : ℕ → ℕ}
    (hG : pC_G n c F k m b o) {x y u : ℕ}
    (hu : u = b.top x ∨ (u = b.rt x ∧ b.rt x ≠ 0)) {T U : PlaneTree ℕ} {σ : ℕ → PlaneTree ℕ}
    {w : ℕ → ℕ} {E : ℕ → Finset (ℕ × ℕ)} (h : pC_D n b o T U σ w E) (hc : IsCherry x y U) :
    ∃ σ' w' E', pC_D n (pC_ch b y u) (Function.update o b.nv y) T (pick x y U) σ' w' E' := by
  obtain ⟨hxU, hyU⟩ := hc.mem
  have hxy := hc.1
  have hx := h.lv x hxU
  have hy := h.lv y hyU
  have hnv := hG.nv
  have ho : ∀ v < b.nv, Function.update o b.nv y v = o v := fun v hv =>
    Function.update_of_ne hv.ne _ _
  have har : (pC_ch b y u).ar = b.ar ++ [(b.nv, b.top y), (b.nv, u)] := rfl
  have hsub : b.ar ⊆ (pC_ch b y u).ar := by rw [har]; exact List.subset_append_left _ _
  have hD := pC_D_mono (b' := pC_ch b y u) (o' := Function.update o b.nv y) h
    (Nat.le_succ _) hsub ho fun _ _ h => h
  obtain ⟨wx1, wx2, wx3⟩ := h.w1 x hxU
  obtain ⟨wy1, wy2, wy3⟩ := h.w1 y hyU
  obtain ⟨tx, hx1, hx2, hx3⟩ := pC_path_u hG hx hu wx1 wx3 wx2
  obtain ⟨ty, hy1, hy2, hy3⟩ := pC_path_u hG hy (.inl rfl) wy1 wy3 wy2
  have hul : u < b.nv ∧ o u = x := by
    rcases hu with rfl | ⟨rfl, h⟩
    · exact ⟨hG.tl x hx, hG.tw x hx⟩
    · exact ⟨(hG.rt x h).2.2.1, (hG.rt x h).2.2.2.1⟩
  have hty := hG.tl y hy
  have hpx : pC_Path (pC_ch b y u).ar b.nv (w x) (u :: tx) :=
    pC_path_cons ⟨hx1.la, hx1.ch.imp fun _ _ h => hsub h, hx1.pw⟩ (by rw [har]; simp) hul.1
  have hpy : pC_Path (pC_ch b y u).ar b.nv (w y) (b.top y :: ty) :=
    pC_path_cons ⟨hy1.la, hy1.ch.imp fun _ _ h => hsub h, hy1.pw⟩ (by rw [har]; simp) hty
  have hdx := pC_path_dir (N := pC_code n (pC_ch b y u)) hpx
  have hdy := pC_path_dir (N := pC_code n (pC_ch b y u)) hpy
  have hax : ∀ e ∈ pathArcs (b.nv :: u :: tx), o e.2 = x ∧ w x ≤ e.2 := by
    intro e he
    rw [pC_arcs_cons, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨hul.2, hx3⟩
    · exact hx2 e he
  have hay : ∀ e ∈ pathArcs (b.nv :: b.top y :: ty), o e.2 = y ∧ w y ≤ e.2 := by
    intro e he
    rw [pC_arcs_cons, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨hG.tw y hy, hy3⟩
    · exact hy2 e he
  have hltP : ∀ {p : List ℕ}, (b.nv :: p).IsChain (fun u' v => (u', v) ∈ (pC_ch b y u).ar) →
      ∀ e ∈ pathArcs (b.nv :: p), e.2 < b.nv := by
    intro p hp e he
    have hmem : e ∈ (pC_ch b y u).ar := by
      rw [pathArcs, List.mem_toFinset] at he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      simp only [List.getElem_zip, List.getElem_tail]
      exact List.isChain_iff_getElem.1 hp i (by simp at hi; simpa using hi)
    rw [har, List.mem_append, List.mem_pair] at hmem
    rcases hmem with h | rfl | rfl
    · have := hG.ar e h; omega
    · exact hty
    · exact hul.1
  have d1 : Disjoint (pathArcs (b.nv :: u :: tx)) (pathArcs (b.nv :: b.top y :: ty)) :=
    Finset.disjoint_left.2 fun e h1 h2 => hxy ((hax e h1).1.symm.trans (hay e h2).1)
  have d2 : Disjoint (pathArcs (b.nv :: u :: tx)) (E x) :=
    Finset.disjoint_left.2 fun e h1 h2 => by
      have := (h.e1 x hxU e h2).2.2 (hax e h1).1
      have := (hax e h1).2
      omega
  have d3 : Disjoint (pathArcs (b.nv :: u :: tx)) (E y) :=
    Finset.disjoint_left.2 fun e h1 h2 => by
      have h3 := (h.e1 y hyU e h2).2.1
      rw [(hax e h1).1] at h3
      exact h.dj x hxU y hyU hxy x (h.se x hxU) h3
  have d4 : Disjoint (pathArcs (b.nv :: b.top y :: ty)) (E x) :=
    Finset.disjoint_left.2 fun e h1 h2 => by
      have h3 := (h.e1 x hxU e h2).2.1
      rw [(hay e h1).1] at h3
      exact h.dj x hxU y hyU hxy y h3 (h.se y hyU)
  have d5 : Disjoint (pathArcs (b.nv :: b.top y :: ty)) (E y) :=
    Finset.disjoint_left.2 fun e h1 h2 => by
      have := (h.e1 y hyU e h2).2.2 (hay e h1).1
      have := (hay e h1).2
      omega
  have d6 : Disjoint (E x) (E y) :=
    Finset.disjoint_left.2 fun e h1 h2 =>
      h.dj x hxU y hyU hxy _ (h.e1 x hxU e h1).2.1 (h.e1 y hyU e h2).2.1
  obtain ⟨t, ht, hts⟩ := pC_sub_pick h.nd hc σ
  have htl : ∀ a, a ∈ t.leaves ↔ a ∈ (σ x).leaves ∨ a ∈ (σ y).leaves := by
    intro a
    rcases ht with rfl | rfl
    · simp [PlaneTree.leaves]
    · simp [PlaneTree.leaves, or_comm]
  have hemb : ∃ F, Embeds (pC_code n (pC_ch b y u)) t b.nv F ∧ ∀ e ∈ F, e ∈ E x ∨ e ∈ E y ∨
      e ∈ pathArcs (b.nv :: u :: tx) ∨ e ∈ pathArcs (b.nv :: b.top y :: ty) := by
    rcases ht with rfl | rfl
    · refine ⟨_, .node _ _ _ _ _ _ _ _ _ (hD.em x hxU) (hD.em y hyU) hdx hdy ?_, ?_⟩
      · simp [d1, d2, d3, d4, d5, d6]
      · intro e he; simp only [Finset.mem_union] at he; tauto
    · refine ⟨_, .node _ _ _ _ _ _ _ _ _ (hD.em y hyU) (hD.em x hxU) hdy hdx ?_, ?_⟩
      · simp [d1.symm, d2, d3, d4, d5, d6.symm]
      · intro e he; simp only [Finset.mem_union] at he; tauto
  obtain ⟨F', hF1, hF2⟩ := hemb
  have hml : ∀ a, a ∈ (pick x y U).leaves ↔ a ∈ U.leaves ∧ a ≠ x := by
    intro a
    rw [mem_leaves_pick h.nd hxy]
    simp [hc]
  refine ⟨Function.update σ y t, Function.update w y b.nv, Function.update E y F', hts.trans h.sub,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Multiset.nodup_of_le (leaves_pick_le x y h.nd hxy) h.nd
  · exact fun a ha => h.lv a ((hml a).1 ha).1
  · intro a ha
    by_cases hay' : a = y
    · subst hay'; simp only [Function.update_self]; exact (htl a).2 (.inr (h.se a hyU))
    · rw [Function.update_of_ne hay']; exact h.se a ((hml a).1 ha).1
  · intro a ha a' ha' hne z hz
    obtain ⟨ha1, ha2⟩ := (hml a).1 ha
    obtain ⟨ha1', ha2'⟩ := (hml a').1 ha'
    by_cases h1 : a = y
    · subst h1
      rw [Function.update_of_ne (Ne.symm hne)]
      rw [Function.update_self, htl] at hz
      rcases hz with hz | hz
      · exact h.dj x hxU a' ha1' (Ne.symm ha2') z hz
      · exact h.dj a hyU a' ha1' hne z hz
    · rw [Function.update_of_ne h1] at hz
      by_cases h2 : a' = y
      · subst h2
        rw [Function.update_self, htl]
        rintro (h3 | h3)
        · exact h.dj a ha1 x hxU ha2 z hz h3
        · exact h.dj a ha1 a' hyU hne z hz h3
      · rw [Function.update_of_ne h2]
        exact h.dj a ha1 a' ha1' hne z hz
  · intro a ha
    by_cases h1 : a = y
    · subst h1; simpa using hF1
    · simpa [Function.update_of_ne h1] using hD.em a ((hml a).1 ha).1
  · intro a ha
    by_cases h1 : a = y
    · subst h1
      simp only [Function.update_self]
      exact ⟨Nat.lt_succ_self _, trivial, fun x' h => (hG.rt x' h).2.2.1.ne⟩
    · simpa [Function.update_of_ne h1] using hD.w1 a ((hml a).1 ha).1
  · intro a ha e he
    by_cases h1 : a = y
    · subst h1
      simp only [Function.update_self] at he ⊢
      have key : e.2 < b.nv ∧ (o e.2 ∈ (σ x).leaves ∨ o e.2 ∈ (σ a).leaves) := by
        rcases hF2 e he with h1 | h1 | h1 | h1
        · exact ⟨(h.e1 x hxU e h1).1, .inl (h.e1 x hxU e h1).2.1⟩
        · exact ⟨(h.e1 a hyU e h1).1, .inr (h.e1 a hyU e h1).2.1⟩
        · exact ⟨hltP hdx.2.2.2.2 e h1, .inl (by rw [(hax e h1).1]; exact h.se x hxU)⟩
        · exact ⟨hltP hdy.2.2.2.2 e h1, .inr (by rw [(hay e h1).1]; exact h.se a hyU)⟩
      rw [ho _ key.1]
      exact ⟨key.1.trans (Nat.lt_succ_self _), (htl _).2 key.2, fun _ => key.1⟩
    · rw [Function.update_of_ne h1] at he ⊢
      rw [Function.update_of_ne h1]
      exact hD.e1 a ((hml a).1 ha).1 e he

/-! #### All pairs -/

private theorem pC_nodup {n : ℕ} {T : PlaneTree ℕ} (hT : T.leaves = (Finset.range n).val) :
    T.leaves.Nodup := by rw [hT]; exact (Finset.range n).nodup

private theorem pC_mem_lt {n : ℕ} {T : PlaneTree ℕ} (hT : T.leaves = (Finset.range n).val)
    {P : List (ℕ × ℕ)} {a : ℕ} (ha : a ∈ (reduceTree P T).leaves) : a < n := by
  have := Multiset.mem_of_le (leaves_reduce_le P (pC_nodup hT)) ha
  rw [hT] at this
  simpa using this

private theorem pC_pair {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    (hP : EffP Ts P) {A B : List (ℕ × ℕ)} {x y : ℕ} (h : P = A ++ (x, y) :: B) :
    x < n ∧ y < n ∧ x ≠ y ∧ y ∉ forbidden A := by
  obtain ⟨h1, T, hT, h2⟩ := hP A x y B h
  obtain ⟨T, hT', rfl⟩ := List.mem_map.1 hT
  exact ⟨pC_mem_lt (hX T hT') h2.mem.1, pC_mem_lt (hX T hT') h2.mem.2, h2.1, h1⟩

private theorem pC_not_mem {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    {z : ℕ}
    (hP : EffP Ts P) (hz : ∀ T ∈ redL P Ts, T = .leaf z) : z ∉ forbidden P := by
  intro h
  obtain ⟨y, hy⟩ := mem_forbidden.1 h
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  obtain ⟨-, T, hT, h2⟩ := hP A z y B rfl
  obtain ⟨T, hT', rfl⟩ := List.mem_map.1 hT
  have hnd := nodup_reduce A (pC_nodup (hX T hT'))
  have h3 := hz _ (List.mem_map_of_mem (f := reduceTree (A ++ (z, y) :: B)) hT')
  rw [reduceTree_append, reduceTree_cons] at h3
  have h4 := leaves_reduce_le B (T := pick z y (reduceTree A T))
    (Multiset.nodup_of_le (leaves_pick_le z y hnd h2.1) hnd)
  rw [h3] at h4
  have h5 := Multiset.mem_of_le h4 (a := z) (by simp [PlaneTree.leaves])
  exact ((mem_leaves_pick hnd h2.1).1 h5).2 ⟨rfl, h2⟩

private theorem pC_mem {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) (hne : Ts ≠ [])
    {P : List (ℕ × ℕ)} {z : ℕ} (hz : ∀ T ∈ redL P Ts, T = .leaf z) :
    z < n ∧ ∀ x < n, x ≠ z → x ∈ forbidden P := by
  obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil Ts hne
  have h3 := hz _ (List.mem_map_of_mem (f := reduceTree P) hT)
  constructor
  · exact pC_mem_lt (hX T hT) (P := P) (by rw [h3]; simp [PlaneTree.leaves])
  · intro x hx hxz
    by_contra h
    have := mem_leaves_reduce (pC_nodup (hX T hT)) (a := x) (by rw [hX T hT]; simpa using hx) h
    rw [h3] at this
    exact hxz (by simpa [PlaneTree.leaves] using this)

private theorem pC_count_step (A : List (ℕ × ℕ)) (x y : ℕ) :
    (fun a => ((A ++ [(x, y)]).map Prod.fst).count a) =
      Function.update (fun a => (A.map Prod.fst).count a) x ((A.map Prod.fst).count x + 1) := by
  funext a
  by_cases h : a = x
  · subst h; simp
  · simp [Function.update_of_ne h, Ne.symm h]

private theorem pC_ret_nv (b : NB) (x : ℕ) : b.nv ≤ (b.ret x).nv := by
  unfold NB.ret
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

private theorem pC_run {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P : List (ℕ × ℕ)}
    (hP : EffP Ts P) (A : List (ℕ × ℕ)) : ∀ B, P = A ++ B →
    ∃ o, pC_G n (fun x => (P.map Prod.fst).count x) (forbidden A)
        (fun x => (A.map Prod.fst).count x) A.length
        (A.foldl (nbStep fun x => (P.map Prod.fst).count x) (nbInit n)) o ∧
      ∀ T ∈ Ts, ∃ σ w E, pC_D n (A.foldl (nbStep fun x => (P.map Prod.fst).count x) (nbInit n)) o T
        (reduceTree A T) σ w E := by
  induction A using List.reverseRecOn with
  | nil =>
    intro B _
    exact ⟨id, pC_init n _ _, fun T hT => ⟨_, _, _, pC_D_init (hX T hT)⟩⟩
  | append_singleton A p ih =>
    intro B hB
    obtain ⟨x, y⟩ := p
    have hPA : P = A ++ (x, y) :: B := by rw [hB]; simp
    obtain ⟨o, hG, hD⟩ := ih _ hPA
    obtain ⟨hx, hy, hxy, hyF⟩ := pC_pair hX hP hPA
    have hc : (P.map Prod.fst).count x =
        (A.map Prod.fst).count x + 1 + (B.map Prod.fst).count x := by
      rw [hPA]; simp; omega
    have hFA : forbidden (A ++ [(x, y)]) = insert x (forbidden A) := by
      rw [forbidden_append, Finset.union_comm]; rfl
    have hmem : x ∈ forbidden A ↔ (A.map Prod.fst).count x ≠ 0 := by
      rw [Ne, List.count_eq_zero, not_not]; simp [forbidden]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hFA, pC_count_step, List.length_append,
      List.length_singleton, pC_step_eq]
    generalize A.foldl (nbStep fun x => (P.map Prod.fst).count x) (nbInit n) = b at hG hD
    -- the display part is the same in all cases
    have fin : ∀ (b' : NB) (o' : ℕ → ℕ) (F' : Finset ℕ) (u : ℕ), pC_G n
        (fun x => (P.map Prod.fst).count x) F' (fun x => (A.map Prod.fst).count x) A.length b' o' →
        (u = b'.top x ∨ (u = b'.rt x ∧ b'.rt x ≠ 0)) →
        (∀ T ∈ Ts, ∃ σ w E, pC_D n b' o' T (reduceTree A T) σ w E) → ∀ T ∈ Ts, ∃ σ w E,
        pC_D n (pC_ch b' y u) (Function.update o' b'.nv y) T (reduceTree (A ++ [(x, y)]) T)
          σ w E := by
      intro b' o' F' u hG' hu hD' T hT
      obtain ⟨σ, w, E, h⟩ := hD' T hT
      rw [reduceTree_append, reduceTree_cons, reduceTree_nil]
      by_cases hch : IsCherry x y (reduceTree A T)
      · exact pC_D_chain hG' hu h hch
      · rw [pick_of_not hxy hch]
        exact ⟨σ, w, E, pC_D_mono h (Nat.le_succ _) (List.subset_append_left _ _)
          (fun v hv => Function.update_of_ne hv.ne _ _) fun _ _ h => h⟩
    split_ifs with h1
    · have hxF : x ∉ forbidden A := by rw [hmem]; omega
      exact ⟨_, pC_chain hG hx hy hxy hyF (.inl ⟨rfl, hxF, h1⟩), fin b o _ _ hG (.inl rfl) hD⟩
    · by_cases hxF : x ∈ forbidden A
      · have hr := hG.rF x hxF h1
        have hbr : b.ret x = b := by simp [NB.ret, hr]
        rw [hbr]
        exact ⟨_, pC_chain hG hx hy hxy hyF (.inr ⟨rfl, hr⟩), fin b o _ _ hG (.inr ⟨rfl, hr⟩) hD⟩
      · have h0 : b.rt x = 0 := by
          by_contra h
          exact hxF (hG.rt x h).2.2.2.2.1
        have hG' := pC_ret hG hx hxF h1 (by rw [hmem] at hxF; exact not_not.1 hxF)
        have hr : (b.ret x).rt x ≠ 0 := hG'.rF x (by simp) h1
        have hD' : ∀ T ∈ Ts, ∃ σ w E, pC_D n (b.ret x) (Function.update o b.nv x) T
            (reduceTree A T) σ w E := by
          intro T hT
          obtain ⟨σ, w, E, h⟩ := hD T hT
          refine ⟨σ, w, E, pC_D_mono h ?_ ?_ (fun v hv => Function.update_of_ne hv.ne _ _)
            fun v hv => (pC_ret_nr h0 hv).2⟩
          · rw [pC_ret_eq h0]; exact Nat.le_succ _
          · rw [pC_ret_eq h0]; exact List.subset_append_left _ _
        have hy' : y ∉ insert x (forbidden A) := by simp [hyF, Ne.symm hxy]
        have h2 := pC_chain hG' hx hy hxy hy' (.inr ⟨rfl, hr⟩)
        rw [Finset.insert_idem] at h2
        exact ⟨_, h2, fin _ _ _ _ hG' (.inr ⟨rfl, hr⟩) hD'⟩

private theorem pC_net {n : ℕ} (hn : 2 ≤ n) {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts)
    (hne : Ts ≠ [])
    {P : List (ℕ × ℕ)} {z : ℕ} (hP : EffP Ts P) (hz : ∀ T ∈ redL P Ts, T = .leaf z) :
    IsNetwork n (buildNet n P) ∧ TreeChild (buildNet n P) ∧
      (∀ T ∈ Ts, Displays (buildNet n P) T) ∧
      (hybridization (buildNet n P) : ℤ) = P.length + 1 - n := by
  obtain ⟨o, hG, hD⟩ := pC_run hX hP P [] (by simp)
  have hzP := pC_not_mem hX hP hz
  obtain ⟨hzn, hall⟩ := pC_mem hX hne hz
  -- the last pair keeps `z`
  have hP0 : P ≠ [] := by
    rintro rfl
    have := hall (if z = 0 then 1 else 0) (by split_ifs <;> omega) (by split_ifs <;> omega)
    simp [forbidden] at this
  have htop : (nbRun n P).top z = (nbRun n P).nv - 1 := by
    obtain ⟨A, p, rfl⟩ : ∃ A p, P = A ++ [p] := ⟨_, _, (List.dropLast_append_getLast hP0).symm⟩
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy, hxy, hyF⟩ := pC_pair hX hP (A := A) (B := []) (x := x) (y := y) (by simp)
    have hyz : y = z := by
      by_contra h
      have := hall y hy h
      rw [forbidden_append, Finset.mem_union] at this
      rcases this with h | h
      · exact hyF h
      · exact hxy (by simpa [forbidden, eq_comm] using h)
    subst hyz
    obtain ⟨o', hG', -⟩ := pC_run hX hP A [(x, y)] rfl
    have h0 := hG'.nv
    unfold nbRun
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, pC_step_eq]
    split_ifs with h1
    · rw [pC_ch_top (by omega)]; simp [pC_ch]
    · have h2 := pC_ret_nv (A.foldl (nbStep fun a => ((A ++ [(x, y)]).map Prod.fst).count a)
          (nbInit n)) x
      rw [pC_ch_top (by omega)]; simp [pC_ch]
  change pC_G n _ _ _ _ (nbRun n P) o at hG
  change ∀ T ∈ Ts, ∃ σ w E, pC_D n (nbRun n P) o T (reduceTree P T) σ w E at hD
  have hN : buildNet n P = pC_code n (nbRun n P) := rfl
  rw [hN]
  generalize nbRun n P = b at hG hD htop
  have hnv := hG.nv
  have hF : ∀ x < n, (x ∉ forbidden P ↔ x = z) := fun x hx =>
    ⟨fun h => by_contra fun h' => h (hall x hx h'), fun h => h ▸ hzP⟩
  have hi1 : ∀ v < b.nv, pC_nr b v → pC_ind b.ar v = if v = b.nv - 1 then 0 else 1 := by
    intro v hv h
    rw [hG.i1 v hv h]
    by_cases hoz : o v = z
    · simp [hoz, hzP, htop]
    · have h1 : ¬ o v ∉ forbidden P := fun h => hoz ((hF _ (hG.on v hv)).1 h)
      have h2 : v ≠ b.nv - 1 := by
        rintro rfl
        rw [← htop] at hoz
        exact hoz (hG.tw z hzn)
      simp only [h1, h2, and_false, ite_false]
  have hnl : n < b.nv := by
    by_contra hlt
    obtain ⟨x, hx, hxz⟩ : ∃ x < n, x ≠ z := by
      by_cases h : z = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have hnr : pC_nr b x := fun x' h' => by have := (hG.rt x' h').2.1; omega
    have h1 := hG.i1 x (by omega) hnr
    rw [hG.ol x hx, ite_eq_right (fun h => h.2 (hall x hx hxz))] at h1
    obtain ⟨u, hu⟩ := pC_ind_pos (l := b.ar) (v := x) (by omega)
    have := hG.ar _ hu
    omega
  have hi2 : ∀ x, b.rt x ≠ 0 → 2 ≤ pC_ind b.ar (b.rt x) := by
    intro x hx
    obtain ⟨-, -, -, -, h5, h6⟩ := hG.rt x hx
    have h7 : (P.map Prod.fst).count x ≠ 0 := by
      rw [Ne, List.count_eq_zero, not_not]; simpa [forbidden] using h5
    rw [hG.i2 x hx]
    omega
  have hcase : ∀ v, pC_nr b v ∨ ∃ x, b.rt x ≠ 0 ∧ b.rt x = v := by
    intro v
    by_cases h : ∃ x, b.rt x ≠ 0 ∧ b.rt x = v
    · exact .inr h
    · exact .inl fun x hx he => h ⟨x, hx, he⟩
  have hroot : pC_nr b (b.nv - 1) := by rw [← htop]; exact hG.tn z hzn
  have hind : ∀ v, indegree (pC_code n b) v = pC_ind b.ar v := fun v => rfl
  have hout : ∀ v, outdegree (pC_code n b) v = pC_out b.ar v := fun v => rfl
  have hpar : ∀ v < b.nv, v ≠ b.nv - 1 → ∃ u, (u, v) ∈ b.ar := by
    intro v hv hv'
    refine pC_ind_pos ?_
    rcases hcase v with h | ⟨x, hx, rfl⟩
    · rw [hi1 v hv h, ite_eq_right hv']; exact one_ne_zero
    · have := hi2 x hx; omega
  have hout0 : ∀ v < n, pC_out b.ar v = 0 := fun v hv =>
    pC_out_zero fun e he => by have := (hG.ar e he).1; omega
  refine ⟨⟨?_, hG.nd, List.nodup_range, List.length_range, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change b.nv - 1 < b.nv; omega
  · intro v hv
    have : v < n := by simpa [pC_code] using hv
    change v < b.nv; omega
  · intro e he
    have := hG.ar e he
    exact ⟨this.2.2, by change e.2 < b.nv; omega⟩
  · intro v _ h
    have key : ∀ u, Relation.TransGen (Arc (pC_code n b)) v u → u < v := by
      intro u h
      induction h with
      | single h => exact (hG.ar _ h).2.1
      | tail _ h ih => exact (hG.ar _ h).2.1.trans ih
    exact lt_irrefl v (key v h)
  · have key : ∀ d v, v + d = b.nv - 1 →
        Relation.ReflTransGen (Arc (pC_code n b)) (b.nv - 1) v := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro v hv
        by_cases h : v = b.nv - 1
        · rw [h]
        · obtain ⟨u, hu⟩ := hpar v (by omega) h
          have hu' := hG.ar _ hu
          simp only at hu'
          exact (ih (b.nv - 1 - u) (by omega) u (by omega)).tail hu
    intro v hv
    exact key (b.nv - 1 - v) v (by change v < b.nv at hv; omega)
  · rw [ite_eq_right (by omega)]
    refine ⟨by simp only [pC_code, List.mem_range]; omega, ?_⟩
    intro v hv
    change v < b.nv at hv
    rw [hind, hout]
    have hlab : v ∈ (pC_code n b).labels ↔ v < n := by simp [pC_code]
    simp only [hlab]
    change if v = b.nv - 1 then _ else _
    split_ifs with h1 h2
    · subst h1
      rw [hi1 _ hv hroot, hG.o1 _ (by omega) hv hroot]
      simp
    · have hnr : pC_nr b v := fun x' h' => by have := (hG.rt x' h').2.1; omega
      rw [hi1 v hv hnr, hout0 v h2, ite_eq_right h1]
      simp
    · rcases hcase v with h | ⟨x, hx, rfl⟩
      · left
        rw [hi1 v hv h, hG.o1 v (by omega) hv h, ite_eq_right h1]
        simp
      · exact .inr ⟨hi2 x hx, hG.o2 x hx⟩
  · intro v hv hv0
    change v < b.nv at hv
    rw [hout] at hv0
    have hvn : n ≤ v := by
      by_contra h
      exact hv0 (hout0 v (by omega))
    obtain ⟨u, hu, hnr⟩ : ∃ u, (v, u) ∈ b.ar ∧ pC_nr b u := by
      rcases hcase v with h | ⟨x, hx, rfl⟩
      · obtain ⟨u, h1, -, h2, -⟩ := hG.ch v hvn hv h; exact ⟨u, h1, h2⟩
      · obtain ⟨u, h1, -, h2, -⟩ := hG.rc x hx; exact ⟨u, h1, h2⟩
    have hu' := hG.ar _ hu
    simp only at hu'
    exact ⟨u, hu, by rw [hind, hi1 u (by omega) hnr, ite_eq_right (by omega)]⟩
  · intro T hT
    obtain ⟨σ, w, E, h⟩ := hD T hT
    have h3 := hz _ (List.mem_map_of_mem (f := reduceTree P) hT)
    rw [h3] at h
    have h4 := h.em z (by simp [PlaneTree.leaves])
    have h5 : σ z = T := h.sub
    rw [h5] at h4
    exact ⟨_, _, h4⟩
  · have h1 : hybridization (pC_code n b) = ∑ v ∈ Finset.range b.nv, (pC_ind b.ar v - 1) := rfl
    have h2 : ∑ v ∈ Finset.range b.nv, (pC_ind b.ar v - 1 + 1) =
        ∑ v ∈ Finset.range b.nv, (pC_ind b.ar v + if v = b.nv - 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := Finset.mem_range.1 hv
      rcases hcase v with h | ⟨x, hx, rfl⟩
      · rw [hi1 v hv' h]; split_ifs <;> rfl
      · have h3 := hi2 x hx
        have h4 : b.rt x ≠ b.nv - 1 := hroot x hx
        simp only [h4, ite_false]; omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, pC_sum_ind b.ar
      (fun e he => by have := hG.ar e he; omega)] at h2
    have h3 := hG.len
    have h4 : b.nv - 1 ∈ Finset.range b.nv := Finset.mem_range.2 (by omega)
    rw [Finset.sum_ite_eq', ite_eq_left h4] at h2
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
    rw [h1]
    omega

end SequenceToNetwork

section PureAlgorithm

/-! ### Correctness of one run -/

/-- The word `wt` for a list of attached leaves. -/
private def pE_hd : List ℕ → ℕ
  | [] => 0
  | a :: _ => a + 1

/-- The live records with the taxon `x`. -/
private def pE_live (r : RunState) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r.nr).filter fun i => r.rl i ≠ [] ∧ (r.rx i = x ∨ r.ry i = x)

/-- `A g` lists the leaves that arrived at the node `g`, and `Z` holds the closed cherry nodes.
The records are the other nodes with two leaves, grouped by their pairs. -/
private structure pE_Core (n : ℕ) (r : RunState) (A : ℕ → List ℕ) (Z : ℕ → Prop) : Prop where
  wt : ∀ g, r.wt g = pE_hd (A g)
  A0 : A 0 = []
  lt : ∀ g, ∀ a ∈ A g, a < n
  ndA : ∀ g, (A g).Nodup
  rl : ∀ i g, g ∈ r.rl i ↔ ¬ Z g ∧ ∃ a b, A g = [a, b] ∧ r.en a b = i ∧ i ≠ 0
  ndl : ∀ i, (r.rl i).Nodup
  cov : ∀ g a b, ¬ Z g → A g = [a, b] → r.en a b ≠ 0
  sym : ∀ x y, r.en x y = r.en y x
  en : ∀ x y, r.en x y ≠ 0 → r.rl (r.en x y) ≠ [] ∧ r.en x y ≤ r.nr ∧ x ≠ y ∧
    (r.rx (r.en x y) = x ∧ r.ry (r.en x y) = y ∨ r.rx (r.en x y) = y ∧ r.ry (r.en x y) = x)
  deg : ∀ x, r.deg x = (pE_live r x).card
  sm : ∀ x, r.sm x = ∑ i ∈ pE_live r x, i
  al : r.al = ((Finset.Icc 1 r.nr).filter fun i => r.rl i ≠ []).card

private theorem pE_Core.of_ne {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop}
    (h : pE_Core n r A Z)
    {i : ℕ} (hi : r.rl i ≠ []) : 1 ≤ i ∧ i ≤ r.nr ∧ r.en (r.rx i) (r.ry i) = i ∧
      ∃ g, ¬ Z g ∧ (A g = [r.rx i, r.ry i] ∨ A g = [r.ry i, r.rx i]) := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hi
  obtain ⟨hz, a, b, hA, he, h0⟩ := (h.rl i g).1 hg
  have := h.en a b (by omega)
  rw [he] at this
  obtain ⟨-, h2, -, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ := this
  · exact ⟨by omega, h2, by rw [h4, h5, he], g, hz, .inl (by rw [h4, h5, hA])⟩
  · exact ⟨by omega, h2, by rw [h4, h5, h.sym, he], g, hz, .inr (by rw [h4, h5, hA])⟩

/-- Equal nonzero record IDs correspond to the same unordered pair. -/
private theorem pE_Core.en_inj {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop}
    (h : pE_Core n r A Z)
    {a b x y : ℕ} (h0 : r.en x y ≠ 0) (he : r.en a b = r.en x y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  obtain ⟨-, -, -, h1⟩ := h.en x y h0
  obtain ⟨-, -, -, h2⟩ := h.en a b (by omega)
  rw [he] at h2
  omega

private theorem pE_Core.nil_of_gt {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop}
    (h : pE_Core n r A Z)
    {i : ℕ} (hi : r.nr < i) : r.rl i = [] := by
  by_contra hne
  have := h.of_ne hne
  omega

/-- The first leaf at `g`. -/
private theorem pE_core_first {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop}
    (h : pE_Core n r A Z)
    {g y : ℕ} (hg : g ≠ 0) (hA : A g = []) (hy : y < n) :
    pE_Core n { r with wt := Function.update r.wt g (y + 1) }
      (Function.update A g [y]) Z where
  wt k := by
    by_cases hk : k = g
    · subst hk; simp [pE_hd]
    · simp [Function.update_of_ne hk, h.wt]
  A0 := by rw [Function.update_of_ne (Ne.symm hg)]; exact h.A0
  lt k := by
    by_cases hk : k = g
    · subst hk; simpa using hy
    · rw [Function.update_of_ne hk]; exact h.lt k
  ndA k := by
    by_cases hk : k = g
    · subst hk; simp
    · rw [Function.update_of_ne hk]; exact h.ndA k
  rl i k := by
    by_cases hk : k = g
    · subst hk
      have := h.rl i k
      simp only [hA] at this
      simpa using this
    · rw [Function.update_of_ne hk]; exact h.rl i k
  ndl := h.ndl
  cov k a b hz := by
    by_cases hk : k = g
    · subst hk; simp
    · rw [Function.update_of_ne hk]; exact h.cov k a b hz
  sym := h.sym
  en := h.en
  deg := h.deg
  sm := h.sm
  al := h.al

/-- The second leaf at `g`, for a pair with a record. -/
private theorem pE_core_old {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop}
    (h : pE_Core n r A Z)
    {g a y : ℕ} (hg : g ≠ 0) (hz : ¬ Z g) (hA : A g = [a]) (hy : y < n) (hay : a ≠ y)
    (he : r.en a y ≠ 0) :
    pE_Core n (r.form g a y) (Function.update A g [a, y]) Z := by
  have ho : r.open a y = r := by rw [RunState.open, ite_eq_right he]
  have hne : ∀ i, Function.update r.rl (r.en a y) (g :: r.rl (r.en a y)) i ≠ [] ↔
      r.rl i ≠ [] := by
    intro i
    by_cases hi : i = r.en a y
    · subst hi; simp [(h.en _ _ he).1]
    · rw [Function.update_of_ne hi]
  have hlive : ∀ x, pE_live (r.form g a y) x = pE_live r x := by
    intro x
    simp only [pE_live, RunState.form, ho]
    exact Finset.filter_congr fun i _ => by rw [hne]
  constructor
  · intro k
    simp only [RunState.form, ho]
    by_cases hk : k = g
    · subst hk; simp [pE_hd, h.wt, hA]
    · rw [Function.update_of_ne hk]; exact h.wt k
  · rw [Function.update_of_ne (Ne.symm hg)]; exact h.A0
  · intro k
    by_cases hk : k = g
    · subst hk
      have := h.lt k a (by simp [hA])
      simp [hy, this]
    · rw [Function.update_of_ne hk]; exact h.lt k
  · intro k
    by_cases hk : k = g
    · subst hk; simp [hay]
    · rw [Function.update_of_ne hk]; exact h.ndA k
  · intro i k
    simp only [RunState.form, ho]
    by_cases hi : i = r.en a y
    · subst hi
      rw [Function.update_self, List.mem_cons, h.rl]
      by_cases hk : k = g
      · subst hk
        simp only [true_or, Function.update_self, true_iff]
        exact ⟨hz, a, y, rfl, rfl, he⟩
      · rw [Function.update_of_ne hk]; simp [hk]
    · rw [Function.update_of_ne hi, h.rl]
      by_cases hk : k = g
      · subst hk
        simp only [hA, Function.update_self]
        constructor
        · rintro ⟨-, b, c, hb, -⟩; simp at hb
        · rintro ⟨-, b, c, hb, hc, -⟩
          simp only [List.cons.injEq, and_true] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact absurd hc.symm hi
      · rw [Function.update_of_ne hk]
  · intro i
    simp only [RunState.form, ho]
    by_cases hi : i = r.en a y
    · subst hi
      rw [Function.update_self, List.nodup_cons]
      refine ⟨fun hm => ?_, h.ndl _⟩
      obtain ⟨-, b, c, hb, -⟩ := (h.rl _ _).1 hm
      simp [hA] at hb
    · rw [Function.update_of_ne hi]; exact h.ndl i
  · intro k b c hzk
    simp only [RunState.form, ho]
    by_cases hk : k = g
    · subst hk
      simp only [Function.update_self, List.cons.injEq, and_true]
      rintro ⟨rfl, rfl⟩
      exact he
    · rw [Function.update_of_ne hk]; exact h.cov k b c hzk
  · simpa only [RunState.form, ho] using h.sym
  · intro b c hbc
    simp only [RunState.form, ho] at hbc ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h.en b c hbc
    exact ⟨(hne _).2 h1, h2, h3, h4⟩
  · intro x; rw [hlive]; simpa only [RunState.form, ho] using h.deg x
  · intro x; rw [hlive]; simpa only [RunState.form, ho] using h.sm x
  · simp only [RunState.form, ho, h.al]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => by rw [hne])

private theorem pE_updE_self (e : ℕ → ℕ → ℕ) (a b i : ℕ) : updE e a b i a b = i := by simp [updE]

/-- The second leaf at `g`, for a pair without a record. -/
private theorem pE_core_new {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop}
    (h : pE_Core n r A Z)
    {g a y : ℕ} (hg : g ≠ 0) (hz : ¬ Z g) (hA : A g = [a]) (hy : y < n) (hay : a ≠ y)
    (he : r.en a y = 0) :
    pE_Core n (r.form g a y) (Function.update A g [a, y]) Z := by
  have hf : r.form g a y = { r with
      en := updE r.en a y (r.nr + 1)
      rx := Function.update r.rx (r.nr + 1) a
      ry := Function.update r.ry (r.nr + 1) y
      deg := upd2 r.deg a y (· + 1)
      sm := upd2 r.sm a y (· + (r.nr + 1))
      nr := r.nr + 1
      al := r.al + 1
      rl := Function.update r.rl (r.nr + 1) [g]
      q := r.q ++ [a, y] } := by
    simp only [RunState.form, RunState.open, ite_eq_left he, pE_updE_self,
          h.nil_of_gt (Nat.lt_succ_self _)]
  rw [hf]
  have hnew : r.rl (r.nr + 1) = [] := h.nil_of_gt (Nat.lt_succ_self _)
  have hen : ∀ b c, ¬ (b = a ∧ c = y ∨ b = y ∧ c = a) →
      updE r.en a y (r.nr + 1) b c = r.en b c := fun b c hbc => by
    simp only [updE]; rw [ite_eq_right hbc]
  have hen' : ∀ b c, (b = a ∧ c = y ∨ b = y ∧ c = a) →
      updE r.en a y (r.nr + 1) b c = r.nr + 1 := fun b c hbc => by
    simp only [updE]; rw [ite_eq_left hbc]
  have hle : ∀ b c, r.en b c ≤ r.nr := fun b c => by
    by_cases h0 : r.en b c = 0
    · omega
    · exact (h.en b c h0).2.1
  have hIcc : Finset.Icc 1 (r.nr + 1) = insert (r.nr + 1) (Finset.Icc 1 r.nr) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotin : r.nr + 1 ∉ Finset.Icc 1 r.nr := by simp
  have hcongr : ∀ i ∈ Finset.Icc 1 r.nr, i ≠ r.nr + 1 := fun i hi => by
    simp only [Finset.mem_Icc] at hi; omega
  constructor
  · intro k
    by_cases hk : k = g
    · subst hk; simp [pE_hd, h.wt, hA]
    · rw [Function.update_of_ne hk]; exact h.wt k
  · rw [Function.update_of_ne (Ne.symm hg)]; exact h.A0
  · intro k
    by_cases hk : k = g
    · subst hk
      have := h.lt k a (by simp [hA])
      simp [hy, this]
    · rw [Function.update_of_ne hk]; exact h.lt k
  · intro k
    by_cases hk : k = g
    · subst hk; simp [hay]
    · rw [Function.update_of_ne hk]; exact h.ndA k
  · intro i k
    change k ∈ Function.update r.rl (r.nr + 1) [g] i ↔
      ¬ Z k ∧ ∃ b c, Function.update A g [a, y] k = [b, c] ∧
        updE r.en a y (r.nr + 1) b c = i ∧ i ≠ 0
    by_cases hi : i = r.nr + 1
    · subst hi
      rw [Function.update_self, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hz, a, y, by simp, pE_updE_self _ _ _ _, by omega⟩
      · rintro ⟨hzk, b, c, hb, hc, -⟩
        by_contra hk
        rw [Function.update_of_ne hk] at hb
        by_cases hbc : b = a ∧ c = y ∨ b = y ∧ c = a
        · have h1 := h.cov k b c hzk hb
          rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1 he
          · exact h1 (by rw [h.sym]; exact he)
        · rw [hen b c hbc] at hc
          have := hle b c
          omega
    · rw [Function.update_of_ne hi, h.rl]
      by_cases hk : k = g
      · subst hk
        simp only [hA, Function.update_self]
        constructor
        · rintro ⟨-, b, c, hb, -⟩; simp at hb
        · rintro ⟨-, b, c, hb, hc, -⟩
          simp only [List.cons.injEq, and_true] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [pE_updE_self] at hc
          exact absurd hc.symm hi
      · rw [Function.update_of_ne hk]
        refine and_congr_right fun hzk => exists_congr fun b => exists_congr fun c => ?_
        refine and_congr_right fun hb => ?_
        have h1 := h.cov k b c hzk hb
        rw [hen b c]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 he
        · exact h1 (by rw [h.sym]; exact he)
  · intro i
    change (Function.update r.rl (r.nr + 1) [g] i).Nodup
    by_cases hi : i = r.nr + 1
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact h.ndl i
  · intro k b c hzk
    change _ → updE r.en a y (r.nr + 1) b c ≠ 0
    by_cases hk : k = g
    · subst hk
      simp only [Function.update_self, List.cons.injEq, and_true]
      rintro ⟨rfl, rfl⟩
      rw [pE_updE_self]; omega
    · rw [Function.update_of_ne hk]
      intro hb
      by_cases hbc : b = a ∧ c = y ∨ b = y ∧ c = a
      · rw [hen' b c hbc]; omega
      · rw [hen b c hbc]; exact h.cov k b c hzk hb
  · intro b c
    change updE r.en a y (r.nr + 1) b c = updE r.en a y (r.nr + 1) c b
    by_cases hbc : b = a ∧ c = y ∨ b = y ∧ c = a
    · rw [hen' b c hbc, hen' c b (by tauto)]
    · rw [hen b c hbc, hen c b (by tauto), h.sym]
  · intro b c hbc
    change updE r.en a y (r.nr + 1) b c ≠ 0 at hbc
    change Function.update r.rl (r.nr + 1) [g] (updE r.en a y (r.nr + 1) b c) ≠ [] ∧
      updE r.en a y (r.nr + 1) b c ≤ r.nr + 1 ∧ b ≠ c ∧
      (Function.update r.rx (r.nr + 1) a (updE r.en a y (r.nr + 1) b c) = b ∧
        Function.update r.ry (r.nr + 1) y (updE r.en a y (r.nr + 1) b c) = c ∨
       Function.update r.rx (r.nr + 1) a (updE r.en a y (r.nr + 1) b c) = c ∧
        Function.update r.ry (r.nr + 1) y (updE r.en a y (r.nr + 1) b c) = b)
    by_cases hh : b = a ∧ c = y ∨ b = y ∧ c = a
    · rw [hen' b c hh]
      simp only [Function.update_self]
      refine ⟨by simp, le_rfl, ?_, ?_⟩
      · rintro rfl; omega
      · omega
    · rw [hen b c hh] at hbc ⊢
      have h1 := h.en b c hbc
      have h2 : r.en b c ≠ r.nr + 1 := by have := h1.2.1; omega
      rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h2]
      exact ⟨h1.1, by omega, h1.2.2⟩
  · intro x
    change upd2 r.deg a y (· + 1) x = ((Finset.Icc 1 (r.nr + 1)).filter fun i =>
      Function.update r.rl (r.nr + 1) [g] i ≠ [] ∧
        (Function.update r.rx (r.nr + 1) a i = x ∨ Function.update r.ry (r.nr + 1) y i = x)).card
    rw [hIcc, Finset.filter_insert]
    have hc : ((Finset.Icc 1 r.nr).filter fun i => Function.update r.rl (r.nr + 1) [g] i ≠ [] ∧
        (Function.update r.rx (r.nr + 1) a i = x ∨
          Function.update r.ry (r.nr + 1) y i = x)) = pE_live r x :=
      Finset.filter_congr fun i hi => by
        rw [Function.update_of_ne (hcongr i hi), Function.update_of_ne (hcongr i hi),
          Function.update_of_ne (hcongr i hi)]
    rw [hc]
    have hn : r.nr + 1 ∉ pE_live r x := fun hm => hnotin (Finset.mem_filter.1 hm).1
    simp only [Function.update_self, upd2, h.deg]
    by_cases hx : x = a ∨ x = y
    · rw [ite_eq_left hx, ite_eq_left ⟨by simp, by tauto⟩, Finset.card_insert_of_notMem hn]
    · rw [ite_eq_right hx, ite_eq_right (by rintro ⟨-, h1 | h1⟩ <;> exact hx (by simp [h1]))]
  · intro x
    change upd2 r.sm a y (· + (r.nr + 1)) x = ∑ i ∈ (Finset.Icc 1 (r.nr + 1)).filter fun i =>
      Function.update r.rl (r.nr + 1) [g] i ≠ [] ∧
        (Function.update r.rx (r.nr + 1) a i = x ∨ Function.update r.ry (r.nr + 1) y i = x), i
    rw [hIcc, Finset.filter_insert]
    have hc : ((Finset.Icc 1 r.nr).filter fun i => Function.update r.rl (r.nr + 1) [g] i ≠ [] ∧
        (Function.update r.rx (r.nr + 1) a i = x ∨
          Function.update r.ry (r.nr + 1) y i = x)) = pE_live r x :=
      Finset.filter_congr fun i hi => by
        rw [Function.update_of_ne (hcongr i hi), Function.update_of_ne (hcongr i hi),
          Function.update_of_ne (hcongr i hi)]
    rw [hc]
    have hn : r.nr + 1 ∉ pE_live r x := fun hm => hnotin (Finset.mem_filter.1 hm).1
    simp only [Function.update_self, upd2, h.sm]
    by_cases hx : x = a ∨ x = y
    · rw [ite_eq_left hx, ite_eq_left ⟨by simp, by tauto⟩, Finset.sum_insert hn, add_comm]
    · rw [ite_eq_right hx, ite_eq_right (by rintro ⟨-, h1 | h1⟩ <;> exact hx (by simp [h1]))]
  · change r.al + 1 = ((Finset.Icc 1 (r.nr + 1)).filter fun i =>
      Function.update r.rl (r.nr + 1) [g] i ≠ []).card
    rw [hIcc, Finset.filter_insert, Function.update_self, ite_eq_left (by simp),
      Finset.card_insert_of_notMem fun hm => hnotin (Finset.mem_filter.1 hm).1, h.al]
    exact congrArg (· + 1) (congrArg Finset.card (Finset.filter_congr fun i hi => by
      rw [Function.update_of_ne (hcongr i hi)]))

/-- The record of `{x, y}` is closed. -/
private theorem pE_core_close {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop}
    (h : pE_Core n r A Z)
    {x y : ℕ} (he : r.en x y ≠ 0) :
    pE_Core n (r.close (r.en x y) x y) A (fun g => Z g ∨ g ∈ r.rl (r.en x y)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.en x y he
  have hen : ∀ b c, ¬ (b = x ∧ c = y ∨ b = y ∧ c = x) → updE r.en x y 0 b c = r.en b c :=
    fun b c hbc => by simp only [updE]; rw [ite_eq_right hbc]
  have hen' : ∀ b c, (b = x ∧ c = y ∨ b = y ∧ c = x) → updE r.en x y 0 b c = 0 :=
    fun b c hbc => by simp only [updE]; rw [ite_eq_left hbc]
  have hin : ∀ b c, (b = x ∧ c = y ∨ b = y ∧ c = x) → r.en b c = r.en x y := by
    rintro b c (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact h.sym _ _
  have hlive : ∀ z, ((Finset.Icc 1 r.nr).filter fun i =>
      Function.update r.rl (r.en x y) [] i ≠ [] ∧ (r.rx i = z ∨ r.ry i = z)) =
        (pE_live r z).erase (r.en x y) := by
    intro z
    ext i
    simp only [pE_live, Finset.mem_filter, Finset.mem_erase]
    by_cases hi : i = r.en x y
    · subst hi; simp
    · rw [Function.update_of_ne hi]; tauto
  have hmem : ∀ z, r.en x y ∈ pE_live r z ↔ z = x ∨ z = y := by
    intro z
    simp only [pE_live, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨-, -, h5⟩; omega
    · intro h5; exact ⟨⟨by omega, h2⟩, h1, by omega⟩
  constructor
  · exact h.wt
  · exact h.A0
  · exact h.lt
  · exact h.ndA
  · intro i k
    change k ∈ Function.update r.rl (r.en x y) [] i ↔ ¬ (Z k ∨ k ∈ r.rl (r.en x y)) ∧
      ∃ b c, A k = [b, c] ∧ updE r.en x y 0 b c = i ∧ i ≠ 0
    by_cases hi : i = r.en x y
    · subst hi
      simp only [Function.update_self, List.not_mem_nil, false_iff]
      rintro ⟨hz, b, c, hb, hc, -⟩
      by_cases hbc : b = x ∧ c = y ∨ b = y ∧ c = x
      · rw [hen' b c hbc] at hc; omega
      · rw [hen b c hbc] at hc
        exact hz (.inr ((h.rl _ _).2 ⟨fun h' => hz (.inl h'), b, c, hb, hc, he⟩))
    · rw [Function.update_of_ne hi]
      constructor
      · intro hk
        obtain ⟨hz, b, c, hb, hc, h0⟩ := (h.rl _ _).1 hk
        have hbc : ¬ (b = x ∧ c = y ∨ b = y ∧ c = x) := fun hh => hi (by rw [← hc, hin b c hh])
        refine ⟨?_, b, c, hb, by rw [hen b c hbc, hc], h0⟩
        rintro (h' | h')
        · exact hz h'
        · obtain ⟨-, b', c', hb', hc', -⟩ := (h.rl _ _).1 h'
          rw [hb] at hb'
          simp only [List.cons.injEq, and_true] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          exact hi (hc.symm.trans hc')
      · rintro ⟨hz, b, c, hb, hc, h0⟩
        have hbc : ¬ (b = x ∧ c = y ∨ b = y ∧ c = x) := fun hh => h0 (by rw [← hc, hen' b c hh])
        rw [hen b c hbc] at hc
        exact (h.rl _ _).2 ⟨fun h' => hz (.inl h'), b, c, hb, hc, h0⟩
  · intro i
    change (Function.update r.rl (r.en x y) [] i).Nodup
    by_cases hi : i = r.en x y
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact h.ndl i
  · intro k b c hz hb
    change updE r.en x y 0 b c ≠ 0
    have h0 := h.cov k b c (fun h' => hz (.inl h')) hb
    have hbc : ¬ (b = x ∧ c = y ∨ b = y ∧ c = x) := fun hh => hz (.inr
      ((h.rl _ _).2 ⟨fun h' => hz (.inl h'), b, c, hb, hin b c hh, he⟩))
    rwa [hen b c hbc]
  · intro b c
    change updE r.en x y 0 b c = updE r.en x y 0 c b
    by_cases hbc : b = x ∧ c = y ∨ b = y ∧ c = x
    · rw [hen' b c hbc, hen' c b (by tauto)]
    · rw [hen b c hbc, hen c b (by tauto), h.sym]
  · intro b c h0
    change updE r.en x y 0 b c ≠ 0 at h0
    change Function.update r.rl (r.en x y) [] (updE r.en x y 0 b c) ≠ [] ∧
      updE r.en x y 0 b c ≤ r.nr ∧ b ≠ c ∧
      (r.rx (updE r.en x y 0 b c) = b ∧ r.ry (updE r.en x y 0 b c) = c ∨
       r.rx (updE r.en x y 0 b c) = c ∧ r.ry (updE r.en x y 0 b c) = b)
    have hbc : ¬ (b = x ∧ c = y ∨ b = y ∧ c = x) := fun hh => h0 (hen' b c hh)
    rw [hen b c hbc] at h0 ⊢
    rw [Function.update_of_ne fun hh => hbc (h.en_inj he hh)]
    exact h.en b c h0
  · intro z
    change upd2 r.deg x y (· - 1) z = ((Finset.Icc 1 r.nr).filter fun i =>
      Function.update r.rl (r.en x y) [] i ≠ [] ∧ (r.rx i = z ∨ r.ry i = z)).card
    rw [hlive]
    simp only [upd2, h.deg]
    by_cases hz : z = x ∨ z = y
    · rw [ite_eq_left hz, Finset.card_erase_of_mem ((hmem z).2 hz)]
    · rw [ite_eq_right hz, Finset.erase_eq_of_notMem fun hh => hz ((hmem z).1 hh)]
  · intro z
    change upd2 r.sm x y (· - r.en x y) z = ∑ i ∈ (Finset.Icc 1 r.nr).filter fun i =>
      Function.update r.rl (r.en x y) [] i ≠ [] ∧ (r.rx i = z ∨ r.ry i = z), i
    rw [hlive]
    simp only [upd2, h.sm]
    by_cases hz : z = x ∨ z = y
    · rw [ite_eq_left hz, ← Finset.sum_erase_add _ _ ((hmem z).2 hz)]
      simp
    · rw [ite_eq_right hz, Finset.erase_eq_of_notMem fun hh => hz ((hmem z).1 hh)]
  · change r.al - 1 = ((Finset.Icc 1 r.nr).filter fun i =>
      Function.update r.rl (r.en x y) [] i ≠ []).card
    have hs : ((Finset.Icc 1 r.nr).filter fun i => Function.update r.rl (r.en x y) [] i ≠ []) =
        ((Finset.Icc 1 r.nr).filter fun i => r.rl i ≠ []).erase (r.en x y) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases hi : i = r.en x y
      · subst hi; simp
      · rw [Function.update_of_ne hi]; tauto
    rw [hs, Finset.card_erase_of_mem, h.al]
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, h1⟩

private theorem pE_Core.congr {n : ℕ} {r r' : RunState} {A : ℕ → List ℕ} {Z Z' : ℕ → Prop}
    (h : pE_Core n r A Z) (hZ : ∀ g a b, A g = [a, b] → (Z g ↔ Z' g))
    (h1 : r'.wt = r.wt) (h2 : r'.rl = r.rl) (h3 : r'.en = r.en) (h4 : r'.rx = r.rx)
    (h5 : r'.ry = r.ry) (h6 : r'.deg = r.deg) (h7 : r'.sm = r.sm) (h8 : r'.nr = r.nr)
    (h9 : r'.al = r.al) : pE_Core n r' A Z' := by
  have hl : ∀ x, pE_live r' x = pE_live r x := fun x => by simp only [pE_live, h2, h4, h5, h8]
  constructor
  · rw [h1]; exact h.wt
  · exact h.A0
  · exact h.lt
  · exact h.ndA
  · intro i g
    rw [h2, h.rl, h3]
    constructor
    · rintro ⟨h', a, b, h'', h3⟩; exact ⟨fun hh => h' ((hZ g a b h'').2 hh), a, b, h'', h3⟩
    · rintro ⟨h', a, b, h'', h3⟩; exact ⟨fun hh => h' ((hZ g a b h'').1 hh), a, b, h'', h3⟩
  · rw [h2]; exact h.ndl
  · intro g a b hz hA
    rw [h3]; exact h.cov g a b (fun hh => hz ((hZ g a b hA).1 hh)) hA
  · rw [h3]; exact h.sym
  · rw [h2, h3, h4, h5, h8]; exact h.en
  · intro x; rw [hl, h6]; exact h.deg x
  · intro x; rw [hl, h7]; exact h.sm x
  · rw [h9, h8, h2]; exact h.al

/-! #### Trees with node numbers -/

private inductive pE_T where
  | leaf : ℕ → pE_T
  | node : ℕ → pE_T → pE_T → pE_T

private def pE_T.er : pE_T → PlaneTree ℕ
  | .leaf x => .leaf x
  | .node _ l h => .node l.er h.er

private def pE_T.ids : pE_T → List ℕ
  | .leaf _ => []
  | .node v l h => v :: (l.ids ++ h.ids)

/-- The label of a tree that is a leaf. -/
private def pE_T.ll : pE_T → List ℕ
  | .leaf x => [x]
  | .node _ _ _ => []

/-- `A v` lists the leaf children of each node `v`, and `par v` is its parent. -/
private def pE_T.G (par : ℕ → ℕ) (A : ℕ → List ℕ) (g : ℕ) : pE_T → Prop
  | .leaf _ => True
  | .node v l h => par v = g ∧ v ≠ 0 ∧ (A v).Perm (l.ll ++ h.ll) ∧ l.G par A v ∧ h.G par A v

/-- The node `p` becomes the leaf `y`. -/
private def pE_T.cut (p y : ℕ) : pE_T → pE_T
  | .leaf a => .leaf a
  | .node v l h => if v = p then .leaf y else .node v (l.cut p y) (h.cut p y)

private theorem pE_G_congr {par par' : ℕ → ℕ} {A A' : ℕ → List ℕ} : ∀ {T : pE_T} {g : ℕ},
    T.G par A g → (∀ v ∈ T.ids, par' v = par v ∧ A' v = A v) → T.G par' A' g
  | .leaf _, _, _, _ => trivial
  | .node v l h, g, hG, hv => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hG
    have hv0 := hv v (by simp [pE_T.ids])
    exact ⟨by rw [hv0.1, h1], h2, by rw [hv0.2]; exact h3,
      pE_G_congr h4 fun u hu => hv u (by simp [pE_T.ids, hu]),
      pE_G_congr h5 fun u hu => hv u (by simp [pE_T.ids, hu])⟩

private theorem pE_cut_of_not {p y : ℕ} : ∀ {T : pE_T}, p ∉ T.ids → T.cut p y = T
  | .leaf _, _ => rfl
  | .node v l h, hp => by
    simp only [pE_T.ids, List.mem_cons, List.mem_append, not_or] at hp
    rw [pE_T.cut, ite_eq_right (Ne.symm hp.1), pE_cut_of_not hp.2.1, pE_cut_of_not hp.2.2]

private theorem pE_ids_cut {p y : ℕ} : ∀ {T : pE_T}, T.ids.Nodup →
    (T.cut p y).ids.Nodup ∧ (∀ g ∈ (T.cut p y).ids, g ∈ T.ids ∧ g ≠ p)
  | .leaf _, _ => by simp [pE_T.cut, pE_T.ids]
  | .node v l h, hn => by
    simp only [pE_T.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hn
    obtain ⟨a1, a2⟩ := pE_ids_cut (p := p) (y := y) h3
    obtain ⟨b1, b2⟩ := pE_ids_cut (p := p) (y := y) h4
    rw [pE_T.cut]
    split_ifs with hv
    · simp [pE_T.ids]
    · simp only [pE_T.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
      refine ⟨⟨⟨fun hh => h1 (a2 _ hh).1, fun hh => h2 (b2 _ hh).1⟩, a1, b1,
        fun a ha b hb => h5 a (a2 _ ha).1 b (b2 _ hb).1⟩, ?_⟩
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨by simp, hv⟩
      · rcases List.mem_append.1 hg with hg | hg
        · exact ⟨by simp [(a2 _ hg).1], (a2 _ hg).2⟩
        · exact ⟨by simp [(b2 _ hg).1], (b2 _ hg).2⟩

/-- `{a, b}` is `{x, y}` as a list. -/
private def pE_is (x y : ℕ) (L : List ℕ) : Prop := L = [x, y] ∨ L = [y, x]

private theorem pE_is_perm {x y : ℕ} {L L' : List ℕ} (h : L.Perm L') : pE_is x y L ↔
    pE_is x y L' := by
  have key : ∀ {L L' : List ℕ}, L.Perm L' → pE_is x y L → pE_is x y L' := by
    rintro L L' h (rfl | rfl)
    · have := h.symm.length_eq
      match L' with
      | [a, b] =>
        have h1 : a ∈ [x, y] := h.symm.subset (by simp)
        have h2 : b ∈ [x, y] := h.symm.subset (by simp)
        have h3 : x ∈ [a, b] := h.subset (by simp)
        have h4 : y ∈ [a, b] := h.subset (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3 h4
        simp only [pE_is, List.cons.injEq, and_true]
        omega
    · have := h.symm.length_eq
      match L' with
      | [a, b] =>
        have h1 : a ∈ [y, x] := h.symm.subset (by simp)
        have h2 : b ∈ [y, x] := h.symm.subset (by simp)
        have h3 : y ∈ [a, b] := h.subset (by simp)
        have h4 : x ∈ [a, b] := h.subset (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3 h4
        simp only [pE_is, List.cons.injEq, and_true]
        omega
  exact ⟨key h, key h.symm⟩

private theorem pE_ll_node {T : pE_T} (h : T.ids ≠ []) : T.ll = [] := by
  cases T with
  | leaf a => simp [pE_T.ids] at h
  | node v l h => rfl

private theorem pE_ll_len (T : pE_T) : T.ll = [] ∨ ∃ a, T = .leaf a ∧ T.ll = [a] := by
  cases T with
  | leaf b => exact .inr ⟨b, rfl, rfl⟩
  | node v l h => exact .inl rfl

/-- What the cut of the cherry node `p` does to a tree with the parent `g0`. -/
private structure pE_CutS (par : ℕ → ℕ) (A : ℕ → List ℕ) (x y p g0 : ℕ) (T : pE_T) : Prop where
  up : (par p = g0 ∧ T.cut p y = .leaf y) ∨ (par p ∈ T.ids ∧ par p ≠ p ∧ (T.cut p y).ll = [] ∧
    (A (par p) = [] ∨ ∃ a, A (par p) = [a] ∧ a ≠ x ∧ a ≠ y))
  ch : IsCherry x y T.er
  er : (T.cut p y).er = pick x y T.er
  ids : ∀ g ∈ T.ids, g ≠ p → g ∈ (T.cut p y).ids
  G : ∀ A' : ℕ → List ℕ, (∀ v, v ≠ par p → A' v = A v) → A' (par p) = A (par p) ++ [y] →
    g0 ∉ T.ids → (T.cut p y).G par A' g0

private theorem pE_cut {par : ℕ → ℕ} {A : ℕ → List ℕ} {x y p : ℕ} (hxy : x ≠ y)
    (hA : pE_is x y (A p)) :
    ∀ {T : pE_T} {g0 : ℕ}, T.G par A g0 → T.ids.Nodup → T.er.leaves.Nodup → p ∈ T.ids →
      pE_CutS par A x y p g0 T
  | .leaf _, _, _, _, _, hp => by simp [pE_T.ids] at hp
  | .node v l h, g0, hG, hn, hl, hp => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hG
    simp only [pE_T.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
    obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := hn
    obtain ⟨l1, l2, l3⟩ := leaves_nodup_node hl
    by_cases hv : v = p
    · subst hv
      rw [pE_is_perm h3] at hA
      have hcut : (pE_T.node v l h).cut v y = .leaf y := by rw [pE_T.cut, ite_eq_left rfl]
      rcases pE_ll_len l with hl0 | ⟨a, rfl, -⟩
      · rcases pE_ll_len h with hh0 | ⟨b, rfl, -⟩
        · rw [hl0, hh0] at hA; simp [pE_is] at hA
        · rw [hl0] at hA; simp [pE_is, pE_T.ll] at hA
      · rcases pE_ll_len h with hh0 | ⟨b, rfl, -⟩
        · rw [hh0] at hA; simp [pE_is, pE_T.ll] at hA
        · simp only [pE_is, pE_T.ll, List.singleton_append, List.cons.injEq, and_true] at hA
          have hc : (PlaneTree.leaf a = .leaf x ∧ PlaneTree.leaf b = .leaf y) ∨
              (PlaneTree.leaf a = .leaf y ∧ PlaneTree.leaf b = .leaf x) := by
            simpa only [PlaneTree.leaf.injEq] using hA
          refine ⟨.inl ⟨h1, hcut⟩, isCherry_node.2 (.inl ⟨hxy, hc⟩), ?_, ?_, ?_⟩
          · rw [hcut]
            simp only [pE_T.er]
            rw [pick, ite_eq_left hc]
          · intro g hg hgp
            simp only [pE_T.ids, List.append_nil, List.mem_singleton] at hg
            exact absurd hg hgp
          · intro A' _ _ _
            rw [hcut]; trivial
    · have hcut : (pE_T.node v l h).cut p y = .node v (l.cut p y) (h.cut p y) := by
        rw [pE_T.cut, ite_eq_right hv]
      have hnl : ∀ {T : pE_T}, IsCherry x y T.er → ∀ a, T.er ≠ .leaf a := fun hc a he => by
        rw [he] at hc; exact isCherry_leaf hc
      simp only [pE_T.ids, List.mem_cons, List.mem_append] at hp
      rcases hp with hp | hp | hp
      · exact absurd hp.symm hv
      · have ih := pE_cut hxy hA h4 n3 l1 hp
        have hph : p ∉ h.ids := fun hh => n5 p hp p hh rfl
        have hll : l.ll = [] := pE_ll_node (List.ne_nil_of_mem hp)
        have hch : ¬ IsCherry x y h.er := fun hh => l3 x ih.ch.mem.1 hh.mem.1
        have hpar : par p = v ∨ par p ∈ l.ids := ih.up.imp And.left And.left
        refine ⟨.inr ?_, isCherry_node.2 (.inr (.inl ih.ch)), ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, by rw [hcut]; rfl, ?_⟩
          · rcases hpar with hh | hh
            · rw [hh]; simp [pE_T.ids]
            · simp [pE_T.ids, hh]
          · rcases ih.up with ⟨hh, -⟩ | ⟨-, hh, -⟩
            · rw [hh]; exact hv
            · exact hh
          · rcases ih.up with ⟨hh, -⟩ | ⟨-, -, -, hh⟩
            · rw [hh]
              rw [hll, List.nil_append] at h3
              rcases pE_ll_len h with hh0 | ⟨a, rfl, ha⟩
              · rw [hh0] at h3; exact .inl h3.eq_nil
              · rw [ha] at h3
                refine .inr ⟨a, List.perm_singleton.1 h3, ?_, ?_⟩
                · rintro rfl; exact l3 _ ih.ch.mem.1 (by simp [pE_T.er, PlaneTree.leaves])
                · rintro rfl; exact l3 _ ih.ch.mem.2 (by simp [pE_T.er, PlaneTree.leaves])
            · exact hh
        · rw [hcut, pE_cut_of_not hph]
          simp only [pE_T.er]
          rw [pick, ite_eq_right, pick_of_not hxy hch, ih.er]
          rintro (⟨hh, -⟩ | ⟨hh, -⟩) <;> exact hnl ih.ch _ hh
        · intro g hg hgp
          rw [hcut, pE_cut_of_not hph]
          simp only [pE_T.ids, List.mem_cons, List.mem_append] at hg ⊢
          exact hg.imp_right (Or.imp_left fun hh => ih.ids g hh hgp)
        · intro A' hA' hA2 _
          rw [hcut, pE_cut_of_not hph]
          refine ⟨h1, h2, ?_, ih.G A' hA' hA2 n1, pE_G_congr h5 fun u hu => ⟨rfl, hA' u ?_⟩⟩
          · rcases ih.up with ⟨hh, hh'⟩ | ⟨hh, -, hh', -⟩
            · rw [← hh, hA2, hh', hh]
              rw [hll, List.nil_append] at h3
              exact (List.perm_append_comm).trans (h3.cons y)
            · rw [hA' v fun he => n1 (he ▸ hh), hh', ← hll]; exact h3
          · rintro rfl
            rcases hpar with hh | hh
            · rw [hh] at hu; exact n2 hu
            · exact n5 _ hh _ hu rfl
      · have ih := pE_cut hxy hA h5 n4 l2 hp
        have hph : p ∉ l.ids := fun hh => n5 p hh p hp rfl
        have hll : h.ll = [] := pE_ll_node (List.ne_nil_of_mem hp)
        have hch : ¬ IsCherry x y l.er := fun hh => l3 x hh.mem.1 ih.ch.mem.1
        have hpar : par p = v ∨ par p ∈ h.ids := ih.up.imp And.left And.left
        refine ⟨.inr ?_, isCherry_node.2 (.inr (.inr ih.ch)), ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, by rw [hcut]; rfl, ?_⟩
          · rcases hpar with hh | hh
            · rw [hh]; simp [pE_T.ids]
            · simp [pE_T.ids, hh]
          · rcases ih.up with ⟨hh, -⟩ | ⟨-, hh, -⟩
            · rw [hh]; exact hv
            · exact hh
          · rcases ih.up with ⟨hh, -⟩ | ⟨-, -, -, hh⟩
            · rw [hh]
              rw [hll, List.append_nil] at h3
              rcases pE_ll_len l with hh0 | ⟨a, rfl, ha⟩
              · rw [hh0] at h3; exact .inl h3.eq_nil
              · rw [ha] at h3
                refine .inr ⟨a, List.perm_singleton.1 h3, ?_, ?_⟩
                · rintro rfl; exact l3 _ (by simp [pE_T.er, PlaneTree.leaves]) ih.ch.mem.1
                · rintro rfl; exact l3 _ (by simp [pE_T.er, PlaneTree.leaves]) ih.ch.mem.2
            · exact hh
        · rw [hcut, pE_cut_of_not hph]
          simp only [pE_T.er]
          rw [pick, ite_eq_right, pick_of_not hxy hch, ih.er]
          rintro (⟨-, hh⟩ | ⟨-, hh⟩) <;> exact hnl ih.ch _ hh
        · intro g hg hgp
          rw [hcut, pE_cut_of_not hph]
          simp only [pE_T.ids, List.mem_cons, List.mem_append] at hg ⊢
          exact hg.imp_right (Or.imp_right fun hh => ih.ids g hh hgp)
        · intro A' hA' hA2 _
          rw [hcut, pE_cut_of_not hph]
          refine ⟨h1, h2, ?_, pE_G_congr h4 fun u hu => ⟨rfl, hA' u ?_⟩, ih.G A' hA' hA2 n2⟩
          · rcases ih.up with ⟨hh, hh'⟩ | ⟨hh, -, hh', -⟩
            · rw [← hh, hA2, hh', hh]
              rw [hll, List.append_nil] at h3
              exact h3.append_right _
            · rw [hA' v fun he => n2 (he ▸ hh), hh', ← hll]; exact h3
          · rintro rfl
            rcases hpar with hh | hh
            · rw [hh] at hu; exact n1 hu
            · exact n5 _ hu _ hh rfl

/-- The cherry nodes for `{x, y}` in a tree. -/
private def pE_T.chn (A : ℕ → List ℕ) (x y : ℕ) (T : pE_T) : List ℕ :=
  T.ids.filter fun v => decide (A v = [x, y] ∨ A v = [y, x])

private theorem pE_chn {par : ℕ → ℕ} {A : ℕ → List ℕ} {x y : ℕ} (hxy : x ≠ y) :
    ∀ {T : pE_T} {g0 : ℕ}, T.G par A g0 → T.er.leaves.Nodup →
      (IsCherry x y T.er → (T.chn A x y).length = 1) ∧
      (¬ IsCherry x y T.er → (T.chn A x y).length = 0)
  | .leaf _, _, _, _ => ⟨fun h => absurd h isCherry_leaf, fun _ => rfl⟩
  | .node v l h, g0, hG, hl => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hG
    obtain ⟨l1, l2, l3⟩ := leaves_nodup_node hl
    have hAv : (A v = [x, y] ∨ A v = [y, x]) ↔ pE_is x y (l.ll ++ h.ll) := pE_is_perm h3
    have key : (l.ll ++ h.ll).length ≤ 1 → (¬ ∃ a b, l = .leaf a ∧ h = .leaf b) →
        (IsCherry x y (pE_T.node v l h).er → ((pE_T.node v l h).chn A x y).length = 1) ∧
        (¬ IsCherry x y (pE_T.node v l h).er → ((pE_T.node v l h).chn A x y).length = 0) := by
      intro hlen hnot
      have e1 : ¬ (A v = [x, y] ∨ A v = [y, x]) := by
        rw [hAv]; rintro (hh | hh) <;> rw [hh] at hlen <;> simp at hlen
      have e2 : ((pE_T.node v l h).chn A x y).length =
          (l.chn A x y).length + (h.chn A x y).length := by
        simp only [pE_T.chn, pE_T.ids, List.filter_cons, List.filter_append]
        rw [ite_eq_right (by simpa using e1), List.length_append]
      have e3 : IsCherry x y (pE_T.node v l h).er ↔ IsCherry x y l.er ∨ IsCherry x y h.er := by
        rw [pE_T.er, isCherry_node, or_iff_right]
        rintro ⟨-, hh⟩
        apply hnot
        cases l with
        | node a b c => simp [pE_T.er] at hh
        | leaf a =>
          cases h with
          | node b c d => simp [pE_T.er] at hh
          | leaf b => exact ⟨a, b, rfl, rfl⟩
      obtain ⟨a1, a2⟩ := pE_chn hxy h4 l1
      obtain ⟨b1, b2⟩ := pE_chn hxy h5 l2
      rw [e2, e3]
      constructor
      · rintro (hh | hh)
        · rw [a1 hh, b2 fun hh' => l3 x hh.mem.1 hh'.mem.1]
        · rw [b1 hh, a2 fun hh' => l3 x hh'.mem.1 hh.mem.1]
      · intro hh
        rw [not_or] at hh
        rw [a2 hh.1, b2 hh.2]
    rcases pE_ll_len l with hl0 | ⟨a, rfl, ha⟩
    · refine key ?_ ?_
      · rw [hl0]; rcases pE_ll_len h with hh | ⟨b, -, hh⟩ <;> rw [hh] <;> simp
      · rintro ⟨a, b, rfl, -⟩; simp [pE_T.ll] at hl0
    · rcases pE_ll_len h with hh | ⟨b, rfl, hb⟩
      · refine key (by rw [ha, hh]; simp) ?_
        rintro ⟨a, b, -, rfl⟩; simp [pE_T.ll] at hh
      · rw [ha, hb] at hAv
        simp only [pE_is, List.singleton_append, List.cons.injEq, and_true] at hAv
        have e3 : IsCherry x y (pE_T.node v (.leaf a) (.leaf b)).er ↔
            (A v = [x, y] ∨ A v = [y, x]) := by
          rw [hAv, pE_T.er, isCherry_node]
          simp [pE_T.er, isCherry_leaf, hxy]
        rw [e3]
        constructor <;> intro hh <;> simp [pE_T.chn, pE_T.ids, hh]

private theorem pE_ch_iff {par : ℕ → ℕ} {A : ℕ → List ℕ} {x y : ℕ} (hxy : x ≠ y) {T : pE_T} {g0 : ℕ}
    (hG : T.G par A g0) (hl : T.er.leaves.Nodup) :
    IsCherry x y T.er ↔ ∃ v ∈ T.ids, pE_is x y (A v) := by
  obtain ⟨h1, h2⟩ := pE_chn hxy hG hl
  constructor
  · intro h
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (by rw [h1 h]; omega)
    rw [pE_T.chn, List.mem_filter, decide_eq_true_iff] at hv
    exact ⟨v, hv⟩
  · rintro ⟨v, hv, hv'⟩
    by_contra h
    have : v ∈ T.chn A x y := by
      rw [pE_T.chn, List.mem_filter, decide_eq_true_iff]; exact ⟨hv, hv'⟩
    rw [List.eq_nil_of_length_eq_zero (h2 h)] at this
    simp at this

/-! #### Forests -/

/-- The node numbers of a forest. -/
private def pE_fi (F : List pE_T) : List ℕ := F.flatMap pE_T.ids

private theorem pE_mem_fi {F : List pE_T} {g : ℕ} : g ∈ pE_fi F ↔ ∃ T ∈ F, g ∈ T.ids :=
    List.mem_flatMap

private theorem pE_nd_tree {F : List pE_T} (h : (pE_fi F).Nodup) {T : pE_T} (hT : T ∈ F) :
    T.ids.Nodup := (List.nodup_flatMap.1 h).1 T hT

private theorem pE_uniq {F : List pE_T} (h : (pE_fi F).Nodup) {T T' : pE_T} (hT : T ∈ F)
    (hT' : T' ∈ F)
    {g : ℕ} (hg : g ∈ T.ids) (hg' : g ∈ T'.ids) : T = T' := by
  induction F with
  | nil => simp at hT
  | cons U F ih =>
    rw [pE_fi, List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, h2, h3⟩ := h
    rcases List.mem_cons.1 hT with h4 | h4 <;> rcases List.mem_cons.1 hT' with h5 | h5
    · rw [h4, h5]
    · exact absurd rfl (h3 g (h4 ▸ hg) g (pE_mem_fi.2 ⟨T', h5, hg'⟩))
    · exact absurd rfl (h3 g (h5 ▸ hg') g (pE_mem_fi.2 ⟨T, h4, hg⟩))
    · exact ih h2 h4 h5

private theorem pE_nd_map {F : List pE_T} {f : pE_T → pE_T} (h : (pE_fi F).Nodup)
    (hf : ∀ T ∈ F, (f T).ids.Nodup ∧ ∀ g ∈ (f T).ids, g ∈ T.ids) : (pE_fi (F.map f)).Nodup := by
  rw [pE_fi, List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun T hT => (hf T hT).1, ?_⟩
  refine (List.nodup_flatMap.1 h).2.imp_of_mem fun {T T'} hT hT' hd g hg hg' => ?_
  exact hd ((hf T hT).2 g hg) ((hf T' hT').2 g hg')

private theorem pE_zero {par : ℕ → ℕ} {A : ℕ → List ℕ} : ∀ {T : pE_T} {g : ℕ}, T.G par A g →
    0 ∉ T.ids
  | .leaf _, _, _ => by simp [pE_T.ids]
  | .node v l h, g, hG => by
    obtain ⟨-, h2, -, h4, h5⟩ := hG
    simp only [pE_T.ids, List.mem_cons, List.mem_append, not_or]
    exact ⟨Ne.symm h2, pE_zero h4, pE_zero h5⟩

/-- What some arrivals do to the other fields; `m` bounds the number of new cherries. -/
private structure pE_Post (n m : ℕ) (r r' : RunState) (A A' : ℕ → List ℕ) : Prop where
  rem : r'.rem = r.rem
  fb : r'.fb = r.fb
  P : r'.P = r.P
  q : ∀ z ∈ r.q, z ∈ r'.q
  qn : ∀ z ∈ r'.q, z ∈ r.q ∨ z < n
  new : ∀ g a b, A' g = [a, b] → A g = [a, b] ∨ (a ∈ r'.q ∧ b ∈ r'.q)
  ql : r'.q.length ≤ r.q.length + 2 * m
  nr : r'.nr ≤ r.nr + m

private theorem pE_Post.trans {n m m' : ℕ} {r r' r'' : RunState} {A A' A'' : ℕ → List ℕ}
    (h : pE_Post n m r r' A A') (h' : pE_Post n m' r' r'' A' A'') :
    pE_Post n (m + m') r r'' A A'' where
  rem := h'.rem.trans h.rem
  fb := h'.fb.trans h.fb
  P := h'.P.trans h.P
  q z hz := h'.q z (h.q z hz)
  qn z hz := (h'.qn z hz).elim (h.qn z) .inr
  new g a b hg := (h'.new g a b hg).elim
    (fun h1 => (h.new g a b h1).imp_right fun h2 => ⟨h'.q a h2.1, h'.q b h2.2⟩) .inr
  ql := by have := h.ql; have := h'.ql; omega
  nr := by have := h.nr; have := h'.nr; omega

private theorem pE_arr {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop} (h : pE_Core n r A Z)
    {pend : List ℕ} {g y : ℕ} (hg : g ≠ 0) (hz : ¬ Z g) (hy : y < n)
    (hA : A g = [] ∨ ∃ a, A g = [a] ∧ a ≠ y) (hp : g ∈ pend → (A g).length = 2) :
    ArrOK n r pend g y ∧
      pE_Core n (r.arrive g y) (Function.update A g (A g ++ [y])) Z ∧
      pE_Post n 1 r (r.arrive g y) A (Function.update A g (A g ++ [y])) ∧
      (r.arrive g y).par = r.par := by
  rcases hA with hA | ⟨a, hA, hay⟩
  · have hw : r.wt g = 0 := by rw [h.wt, hA]; rfl
    refine ⟨⟨hy, fun _ h' => absurd hw h'⟩, ?_, ?_, ?_⟩
    · rw [RunState.arrive, ite_eq_right hg, ite_eq_left hw, hA]
      exact pE_core_first h hg hA hy
    · rw [RunState.arrive, ite_eq_right hg, ite_eq_left hw]
      refine ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h, ?_, by simp, by simp⟩
      intro k b c hk
      by_cases hkg : k = g
      · subst hkg; rw [Function.update_self, hA] at hk; simp at hk
      · rw [Function.update_of_ne hkg] at hk; exact .inl hk
    · rw [RunState.arrive, ite_eq_right hg, ite_eq_left hw]
  · have hw : r.wt g = a + 1 := by rw [h.wt, hA]; rfl
    have hw' : r.wt g ≠ 0 := by omega
    have ha : a < n := h.lt g a (by rw [hA]; simp)
    have hr : r.arrive g y = r.form g a y := by
      rw [RunState.arrive, ite_eq_right hg, ite_eq_right hw', hw]; rfl
    refine ⟨⟨hy, fun _ _ => ⟨fun hh => ?_, fun i hh => ?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
    · have := hp hh; rw [hA] at this; simp at this
    · obtain ⟨-, b, c, hb, -⟩ := (h.rl i g).1 hh
      rw [hA] at hb; simp at hb
    · rw [hw]; exact ha
    · rw [hw]; exact hay
    · rw [hr, hA]
      by_cases he : r.en a y = 0
      · exact pE_core_new h hg hz hA hy hay he
      · exact pE_core_old h hg hz hA hy hay he
    · rw [hr]
      have h1 : (r.open a y).nr ≤ r.nr + 1 := by rw [RunState.open]; split_ifs <;> simp
      refine ⟨?_, ?_, ?_, fun z hz => by simp [RunState.form, hz], ?_, ?_,
        by simp [RunState.form], h1⟩
      · simp only [RunState.form, RunState.open]; split_ifs <;> rfl
      · simp only [RunState.form, RunState.open]; split_ifs <;> rfl
      · simp only [RunState.form, RunState.open]; split_ifs <;> rfl
      · intro z hz
        simp only [RunState.form, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | rfl | rfl
        · exact .inl hz
        · exact .inr ha
        · exact .inr hy
      · intro k b c hk
        by_cases hkg : k = g
        · subst hkg
          rw [Function.update_self, hA] at hk
          simp only [List.singleton_append, List.cons.injEq, and_true] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact .inr (by simp [RunState.form])
        · rw [Function.update_of_ne hkg] at hk; exact .inl hk
    · rw [hr]; simp only [RunState.form, RunState.open]; split_ifs <;> rfl

/-! #### Lifting the nodes of a record -/

/-- State while the cherry nodes `l` for `{x, y}` are lifted. -/
private structure pE_L (n : ℕ) (r : RunState) (A : ℕ → List ℕ) (Z : ℕ → Prop) (F : List pE_T)
    (x y : ℕ)
    (l : List ℕ) : Prop where
  core : pE_Core n r A Z
  G : ∀ T ∈ F, T.G r.par A 0
  nd : (pE_fi F).Nodup
  z : ∀ g ∈ pE_fi F, (Z g ↔ g ∈ l)
  lnd : l.Nodup
  sub : ∀ p ∈ l, p ∈ pE_fi F ∧ pE_is x y (A p)
  cov : ∀ g ∈ pE_fi F, pE_is x y (A g) → g ∈ l
  lv : ∀ T ∈ F, T.er.leaves.Nodup

private theorem pE_is_len {x y : ℕ} {L : List ℕ} (h : pE_is x y L) : L.length = 2 := by
  rcases h with rfl | rfl <;> rfl

private theorem pE_lift1 {n : ℕ} {r : RunState} {A : ℕ → List ℕ} {Z : ℕ → Prop} {F : List pE_T}
    {x y p : ℕ}
    {l : List ℕ} (hxy : x ≠ y) (hy : y < n) (h : pE_L n r A Z F x y (p :: l)) :
    p ≠ 0 ∧ p ∉ l ∧ ArrOK n r l (r.par p) y ∧ ∃ A',
      pE_L n (r.arrive (r.par p) y) A' Z (F.map (·.cut p y)) x y l ∧
      pE_Post n 1 r (r.arrive (r.par p) y) A A' ∧ (r.arrive (r.par p) y).par = r.par ∧
      (∀ T ∈ F, pick x y (T.cut p y).er = pick x y T.er) ∧
      (∀ g ∈ pE_fi F, g ≠ p → g ∈ pE_fi (F.map (·.cut p y))) := by
  obtain ⟨hpl, hlnd⟩ := List.nodup_cons.1 h.lnd
  obtain ⟨hpF, hpA⟩ := h.sub p (by simp)
  obtain ⟨T0, hT0, hp0⟩ := pE_mem_fi.1 hpF
  have hcut : ∀ T ∈ F, p ∈ T.ids → pE_CutS r.par A x y p 0 T := fun T hT hpT =>
    pE_cut hxy hpA (h.G T hT) (pE_nd_tree h.nd hT) (h.lv T hT) hpT
  have h0 := hcut T0 hT0 hp0
  have hzero : 0 ∉ pE_fi F := fun hh => by
    obtain ⟨T, hT, hh⟩ := pE_mem_fi.1 hh; exact pE_zero (h.G T hT) hh
  have hids : ∀ T ∈ F, (T.cut p y).ids.Nodup ∧ ∀ g ∈ (T.cut p y).ids, g ∈ T.ids := fun T hT =>
    (pE_ids_cut (pE_nd_tree h.nd hT)).imp_right fun hh g hg => (hh g hg).1
  have hmem : ∀ g, g ∈ pE_fi (F.map (·.cut p y)) ↔ g ∈ pE_fi F ∧ g ≠ p := by
    intro g
    rw [pE_mem_fi, pE_mem_fi]
    constructor
    · rintro ⟨T', hT', hg⟩
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
      have := (pE_ids_cut (pE_nd_tree h.nd hT)).2 g hg
      exact ⟨⟨T, hT, this.1⟩, this.2⟩
    · rintro ⟨⟨T, hT, hg⟩, hgp⟩
      refine ⟨_, List.mem_map.2 ⟨T, hT, rfl⟩, ?_⟩
      by_cases hpT : p ∈ T.ids
      · exact (hcut T hT hpT).ids g hg hgp
      · rw [pE_cut_of_not hpT]; exact hg
  have hpick : ∀ T ∈ F, pick x y (T.cut p y).er = pick x y T.er := by
    intro T hT
    by_cases hpT : p ∈ T.ids
    · have hc := hcut T hT hpT
      rw [hc.er]
      refine pick_of_not hxy fun hh => ?_
      exact ((mem_leaves_pick (h.lv T hT) hxy).1 hh.mem.1).2 ⟨rfl, hc.ch⟩
    · rw [pE_cut_of_not hpT]
  have hlv : ∀ T ∈ F.map (·.cut p y), T.er.leaves.Nodup := by
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    by_cases hpT : p ∈ T.ids
    · rw [(hcut T hT hpT).er]
      exact Multiset.nodup_of_le (leaves_pick_le _ _ (h.lv T hT) hxy) (h.lv T hT)
    · rw [pE_cut_of_not hpT]; exact h.lv T hT
  have hG : ∀ A' : ℕ → List ℕ, (∀ v, v ≠ r.par p → A' v = A v) →
      (r.par p ≠ 0 → A' (r.par p) = A (r.par p) ++ [y]) →
      ∀ T ∈ F.map (·.cut p y), T.G r.par A' 0 := by
    intro A' hA1 hA2 T' hT'
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    by_cases hpT : p ∈ T.ids
    · by_cases hz : r.par p = 0
      · have h1 := (hcut T hT hpT).G (Function.update A 0 (A 0 ++ [y]))
          (fun v hv => by rw [Function.update_of_ne (by rwa [hz] at hv)])
          (by rw [hz, Function.update_self]) (pE_zero (h.G T hT))
        refine pE_G_congr h1 fun v hv => ⟨rfl, ?_⟩
        have hv0 : v ≠ 0 := fun hh => pE_zero h1 (hh ▸ hv)
        rw [Function.update_of_ne hv0]
        exact hA1 v (by rwa [hz])
      · exact (hcut T hT hpT).G A' hA1 (hA2 hz) (pE_zero (h.G T hT))
    · rw [pE_cut_of_not hpT]
      refine pE_G_congr (h.G T hT) fun v hv => ⟨rfl, hA1 v ?_⟩
      rintro rfl
      rcases h0.up with ⟨hz, -⟩ | ⟨hz, -⟩
      · rw [hz] at hv; exact pE_zero (h.G T hT) hv
      · rw [pE_uniq h.nd hT hT0 hv hz] at hpT
        exact hpT hp0
  have hp00 : p ≠ 0 := fun hh => hzero (hh ▸ hpF)
  by_cases hz : r.par p = 0
  · have hr : r.arrive (r.par p) y = r := by rw [RunState.arrive, ite_eq_left hz]
    rw [hr]
    refine ⟨hp00, hpl, ⟨hy, fun hh => absurd hz hh⟩, A, ⟨h.core,
      hG A (fun _ _ => rfl) fun hh => absurd hz hh, pE_nd_map h.nd hids, ?_, hlnd, ?_, ?_, hlv⟩,
      ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ _ _ h => .inl h, by simp, by simp⟩,
      rfl, hpick, fun g hg hgp => (hmem g).2 ⟨hg, hgp⟩⟩
    · intro g hg
      obtain ⟨h1, h2⟩ := (hmem g).1 hg
      rw [h.z g h1, List.mem_cons, or_iff_right h2]
    · intro q hq
      obtain ⟨h1, h2⟩ := h.sub q (List.mem_cons_of_mem _ hq)
      exact ⟨(hmem q).2 ⟨h1, fun hh => hpl (hh ▸ hq)⟩, h2⟩
    · intro g hg hgA
      obtain ⟨h1, h2⟩ := (hmem g).1 hg
      exact (List.mem_cons.1 (h.cov g h1 hgA)).resolve_left h2
  · obtain ⟨hu1, hu2, -, hu3⟩ : r.par p ∈ T0.ids ∧ r.par p ≠ p ∧ (T0.cut p y).ll = [] ∧
        (A (r.par p) = [] ∨ ∃ a, A (r.par p) = [a] ∧ a ≠ x ∧ a ≠ y) :=
      h0.up.resolve_left fun hh => hz hh.1
    have hgF : r.par p ∈ pE_fi F := pE_mem_fi.2 ⟨T0, hT0, hu1⟩
    have hgl : r.par p ∉ p :: l := fun hh => by
      have := pE_is_len (h.sub _ hh).2
      rcases hu3 with hu | ⟨a, hu, -⟩ <;> rw [hu] at this <;> simp at this
    obtain ⟨a1, a2, a3, a4⟩ := pE_arr h.core (pend := l) hz
      (fun hh => hgl ((h.z _ hgF).1 hh)) hy (hu3.imp_right fun ⟨a, h1, _, h2⟩ => ⟨a, h1, h2⟩)
      fun hh => absurd (List.mem_cons_of_mem _ hh) hgl
    have hAne : ∀ v, v ≠ r.par p →
        Function.update A (r.par p) (A (r.par p) ++ [y]) v = A v := fun v hv =>
      Function.update_of_ne hv _ _
    refine ⟨hp00, hpl, a1, _, ⟨a2, ?_, pE_nd_map h.nd hids, ?_, hlnd, ?_, ?_, hlv⟩, a3, a4, hpick,
      fun g hg hgp => (hmem g).2 ⟨hg, hgp⟩⟩
    · rw [a4]
      exact hG _ hAne fun _ => Function.update_self _ _ _
    · intro g hg
      obtain ⟨h1, h2⟩ := (hmem g).1 hg
      rw [h.z g h1, List.mem_cons, or_iff_right h2]
    · intro q hq
      obtain ⟨h1, h2⟩ := h.sub q (List.mem_cons_of_mem _ hq)
      refine ⟨(hmem q).2 ⟨h1, fun hh => hpl (hh ▸ hq)⟩, ?_⟩
      rw [hAne q fun hh => hgl (hh ▸ List.mem_cons_of_mem _ hq)]; exact h2
    · intro g hg hgA
      obtain ⟨h1, h2⟩ := (hmem g).1 hg
      by_cases hgp : g = r.par p
      · subst hgp
        rw [Function.update_self] at hgA
        exfalso
        rcases hu3 with hu | ⟨a, hu, hu', hu''⟩ <;> rw [hu] at hgA
        · simp [pE_is] at hgA
        · simp only [pE_is, List.singleton_append, List.cons.injEq, and_true] at hgA
          omega
      · rw [hAne g hgp] at hgA
        exact (List.mem_cons.1 (h.cov g h1 hgA)).resolve_left h2

/-- All cuts one after the other. -/
private def pE_cuts (y : ℕ) (l : List ℕ) (T : pE_T) : pE_T := l.foldl (fun T p => T.cut p y) T

private theorem pE_lifts {n : ℕ} {x y : ℕ} {Z : ℕ → Prop} (hxy : x ≠ y) (hy : y < n) : ∀
    (l : List ℕ)
    {r : RunState} {A : ℕ → List ℕ} {F : List pE_T}, pE_L n r A Z F x y l →
    LiftOK n r y l ∧ ∃ A', pE_L n (r.lift l y) A' Z (F.map (pE_cuts y l)) x y [] ∧
      pE_Post n l.length r (r.lift l y) A A' ∧ (r.lift l y).par = r.par ∧
      (∀ T ∈ F, pick x y (pE_cuts y l T).er = pick x y T.er) ∧
      (∀ T ∈ F, ∀ g ∈ (pE_cuts y l T).ids, g ∈ T.ids) ∧
      (∀ g ∈ pE_fi F, g ∉ l → g ∈ pE_fi (F.map (pE_cuts y l)))
  | [], r, A, F, h => by
    have hF : F.map (pE_cuts y []) = F := List.map_id' F
    refine ⟨trivial, A, by rw [hF]; exact h, ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h,
      fun _ _ _ h => .inl h, by simp [RunState.lift], by simp [RunState.lift]⟩, rfl, fun _ _ => rfl,
      fun _ _ _ h => h, fun g hg _ => by rw [hF]; exact hg⟩
  | p :: l, r, A, F, h => by
    obtain ⟨h1, h2, h3, A1, h4, h5, h6, h7, h8⟩ := pE_lift1 hxy hy h
    obtain ⟨g1, A2, g2, g3, g4, g5, g6, g7⟩ := pE_lifts hxy hy l h4
    have hF : (F.map (·.cut p y)).map (pE_cuts y l) = F.map (pE_cuts y (p :: l)) := by
      rw [List.map_map]; rfl
    rw [hF] at g2 g7
    refine ⟨⟨h1, h2, h3, g1⟩, A2, g2, ?_, g4.trans h6, ?_, ?_, ?_⟩
    · have := h5.trans g3
      rwa [add_comm] at this
    · intro T hT
      exact (g5 _ (List.mem_map.2 ⟨T, hT, rfl⟩)).trans (h7 T hT)
    · intro T hT g hg
      exact ((pE_ids_cut (pE_nd_tree h.nd hT)).2 g
        (g6 _ (List.mem_map.2 ⟨T, hT, rfl⟩) g hg)).1
    · intro g hg hgl
      rw [List.mem_cons, not_or] at hgl
      exact g7 g (h8 g hg hgl.1) hgl.2

/-! #### The invariant -/

private instance pE_decCh (x y : ℕ) (T : PlaneTree ℕ) : Decidable (IsCherry x y T) := by
  unfold IsCherry; infer_instance

/-- The invariant for the leaf children `A` and the numbered forest `F`. -/
private structure pE_I (n : ℕ) (Ts : List (PlaneTree ℕ)) (r : RunState) (A : ℕ → List ℕ)
    (F : List pE_T) :
    Prop where
  core : pE_Core n r A fun g => g ∉ pE_fi F
  er : F.map pE_T.er = redL r.P Ts
  G : ∀ T ∈ F, T.G r.par A 0
  nd : (pE_fi F).Nodup
  rem : ∀ x < n, r.rem x = (redL r.P Ts).countP fun T => decide (x ∉ T.leaves)
  fb : ∀ x, r.fb x = (r.P.map Prod.fst).count x
  eff : EffP Ts r.P
  qn : ∀ x ∈ r.q, x < n
  q : ∀ x y, TrivialCherry (redL r.P Ts) x y → y ∉ forbidden r.P → x ∈ r.q
  len : r.P.length ≤ ∑ x ∈ Finset.range n, r.rem x

/-- Invariant of a run between two picks. -/
private def Inv (n : ℕ) (Ts : List (PlaneTree ℕ)) (r : RunState) : Prop := ∃ A F, pE_I n Ts r A F

variable {n : ℕ} {Ts : List (PlaneTree ℕ)}

private theorem pE_red_nodup (hX : OnX n Ts) {P : List (ℕ × ℕ)} {T : PlaneTree ℕ}
    (hT : T ∈ redL P Ts) :
    T.leaves.Nodup ∧ ∀ a ∈ T.leaves, a < n := by
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hT
  have h1 : U.leaves.Nodup := by rw [hX U hU]; exact (Finset.range n).nodup
  refine ⟨nodup_reduce P h1, fun a ha => ?_⟩
  have := Multiset.mem_of_le (leaves_reduce_le P h1) ha
  rw [hX U hU] at this
  simpa using this

private theorem pE_red_mem (hX : OnX n Ts) {P : List (ℕ × ℕ)} {T : PlaneTree ℕ} (hT : T ∈ redL P Ts)
    {a : ℕ} (ha : a < n) (hP : a ∉ forbidden P) : a ∈ T.leaves := by
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hT
  have h1 : U.leaves.Nodup := by rw [hX U hU]; exact (Finset.range n).nodup
  exact mem_leaves_reduce h1 (by rw [hX U hU]; simpa using ha) hP

private theorem pE_I.lv {r : RunState} {A : ℕ → List ℕ} {F : List pE_T} (h : pE_I n Ts r A F)
    (hX : OnX n Ts)
    {T : pE_T} (hT : T ∈ F) : T.er.leaves.Nodup :=
  (pE_red_nodup hX (P := r.P) (by rw [← h.er]; exact List.mem_map.2 ⟨T, hT, rfl⟩)).1

/-- The number of nodes of a record is the number of trees with its cherry. -/
private theorem pE_cnt (hX : OnX n Ts) {r : RunState} {A : ℕ → List ℕ} {F : List pE_T}
    (h : pE_I n Ts r A F)
    {x y : ℕ} (hxy : x ≠ y) :
    (r.rl (r.en x y)).length = (redL r.P Ts).countP fun T => decide (IsCherry x y T) := by
  have h1 : (r.rl (r.en x y)).Perm (F.flatMap (pE_T.chn A x y)) := by
    rw [List.perm_ext_iff_of_nodup (h.core.ndl _) ?_]
    · intro g
      rw [h.core.rl, not_not, List.mem_flatMap]
      constructor
      · rintro ⟨hg, a, b, hA, he, h0⟩
        obtain ⟨T, hT, hg⟩ := pE_mem_fi.1 hg
        refine ⟨T, hT, ?_⟩
        rw [pE_T.chn, List.mem_filter, decide_eq_true_iff]
        refine ⟨hg, ?_⟩
        rcases h.core.en_inj h0 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl hA
        · exact .inr hA
      · rintro ⟨T, hT, hg⟩
        rw [pE_T.chn, List.mem_filter, decide_eq_true_iff] at hg
        have hgF : g ∈ pE_fi F := pE_mem_fi.2 ⟨T, hT, hg.1⟩
        refine ⟨hgF, ?_⟩
        rcases hg.2 with hA | hA
        · exact ⟨x, y, hA, rfl, h.core.cov g x y (not_not.2 hgF) hA⟩
        · refine ⟨y, x, hA, h.core.sym _ _, ?_⟩
          rw [h.core.sym]; exact h.core.cov g y x (not_not.2 hgF) hA
    · rw [List.nodup_flatMap]
      refine ⟨fun T hT => (pE_nd_tree h.nd hT).filter _, ?_⟩
      refine (List.nodup_flatMap.1 h.nd).2.imp fun {T T'} hd g hg hg' => ?_
      exact hd (List.mem_filter.1 hg).1 (List.mem_filter.1 hg').1
  rw [h1.length_eq, ← h.er, List.countP_map]
  have h2 := fun T hT => pE_chn hxy (h.G T hT) (h.lv hX hT)
  clear h1 h
  induction F with
  | nil => rfl
  | cons T F ih =>
    rw [List.flatMap_cons, List.length_append, List.countP_cons,
      ih fun T hT => h2 T (List.mem_cons_of_mem _ hT)]
    obtain ⟨a1, a2⟩ := h2 T (by simp)
    by_cases hc : IsCherry x y T.er
    · simp [a1 hc, hc, add_comm]
    · simp [a2 hc, hc]

private theorem pE_countP_cover {α : Type*} {p q : α → Bool} : ∀ {l : List α},
    (∀ a ∈ l, ¬ (p a = true ∧ q a = true)) →
    (l.length ≤ l.countP p + l.countP q ↔ ∀ a ∈ l, p a = true ∨ q a = true)
  | [], _ => by simp
  | a :: l, h => by
    have ih := pE_countP_cover (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h1 := h a (by simp)
    have h2 : l.countP p + l.countP q ≤ l.length := by
      clear ih h1
      induction l with
      | nil => simp
      | cons b l ih =>
        have h3 := h b (by simp)
        have h4 := ih fun c hc => h c (by
          rcases List.mem_cons.1 hc with rfl | hc
          · simp
          · simp [hc])
        rw [List.countP_cons, List.countP_cons, List.length_cons]
        cases hp : p b <;> cases hq : q b <;> simp_all <;> omega
    rw [List.countP_cons, List.countP_cons, List.length_cons, List.forall_mem_cons, ← ih]
    cases hp : p a <;> cases hq : q a
    · simp; omega
    · simp; omega
    · simp; omega
    · exact absurd ⟨hp, hq⟩ h1

private theorem pE_mate_uniq {x y b : ℕ} {T : PlaneTree ℕ} (hT : T.leaves.Nodup)
    (h : IsCherry x y T)
    (h' : IsCherry x b T) : y = b := by
  induction T with
  | leaf a => exact absurd h isCherry_leaf
  | node l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := leaves_nodup_node hT
    rcases isCherry_node.1 h with ⟨-, h4⟩ | h4 | h4 <;>
      rcases isCherry_node.1 h' with ⟨-, h5⟩ | h5 | h5
    · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
        simp only [PlaneTree.leaf.injEq] at h5 h6 <;> omega
    · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h5 isCherry_leaf
    · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h5 isCherry_leaf
    · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h4 isCherry_leaf
    · exact hl h1 h4 h5
    · exact absurd h5.mem.1 (h3 x h4.mem.1)
    · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h4 isCherry_leaf
    · exact absurd h4.mem.1 (h3 x h5.mem.1)
    · exact hr h2 h4 h5

/-- The removals are bounded by the number of leaves. -/
private theorem pE_sum_rem (hX : OnX n Ts) {r : RunState} {A : ℕ → List ℕ} {F : List pE_T}
    (h : pE_I n Ts r A F) : ∑ x ∈ Finset.range n, r.rem x ≤ (n - 1) * Ts.length := by
  have h1 : ∀ L : List (PlaneTree ℕ), (∀ T ∈ L, ∃ a ∈ T.leaves, a < n) →
      ∑ x ∈ Finset.range n, L.countP (fun T => decide (x ∉ T.leaves)) ≤ (n - 1) * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons T L ih =>
      intro hL
      have h2 := ih fun T hT => hL T (List.mem_cons_of_mem _ hT)
      obtain ⟨a, ha, han⟩ := hL T (by simp)
      simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons, Nat.mul_succ]
      refine Nat.add_le_add h2 ?_
      have h3 : ∑ x ∈ Finset.range n, (if decide (x ∉ T.leaves) = true then 1 else 0) ≤
          ∑ x ∈ (Finset.range n).erase a, 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 han)]
        simp only [ha, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, zero_add]
        exact Finset.sum_le_sum fun x _ => by split_ifs <;> simp
      refine h3.trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 han)]
      simp
  rw [Finset.sum_congr rfl fun x hx => h.rem x (Finset.mem_range.1 hx)]
  refine (h1 (redL r.P Ts) fun T hT => ?_).trans (by simp [redL])
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero T.leaves_ne_zero
  exact ⟨a, ha, (pE_red_nodup hX hT).2 a ha⟩

private theorem pE_effP {P : List (ℕ × ℕ)} (h : EffP Ts P) {x y : ℕ} (hy : y ∉ forbidden P)
    (hc : ∃ T ∈ redL P Ts, IsCherry x y T) : EffP Ts (P ++ [(x, y)]) := by
  intro A a b B hP
  rcases List.eq_nil_or_concat B with rfl | ⟨B', c, rfl⟩
  · obtain ⟨rfl, h2⟩ := List.append_inj' hP rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨hy, hc⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hP
    exact h A a b B' (List.append_inj' hP rfl).1

/-- A cherry has a record. -/
private theorem pE_en_ne (hX : OnX n Ts) {r : RunState} {A : ℕ → List ℕ} {F : List pE_T}
    (h : pE_I n Ts r A F) {x y : ℕ} (hc : ∃ T ∈ redL r.P Ts, IsCherry x y T) :
    r.en x y ≠ 0 := by
  obtain ⟨T, hT, hc⟩ := hc
  rw [← h.er] at hT
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hT
  obtain ⟨g, hg, hA⟩ := (pE_ch_iff hc.1 (h.G U hU) (h.lv hX hU)).1 hc
  have hgF : ¬ g ∉ pE_fi F := not_not.2 (pE_mem_fi.2 ⟨U, hU, hg⟩)
  rcases hA with hA | hA
  · exact h.core.cov g x y hgF hA
  · rw [h.core.sym]; exact h.core.cov g y x hgF hA

/-! #### Picks -/

/-- A legal pick from a state whose queue may already have lost `x`. -/
private theorem pE_pickI (hX : OnX n Ts) {r : RunState} {A : ℕ → List ℕ} {F : List pE_T}
    (h : pE_I n Ts r A F) {x y : ℕ} (hc : ∃ T ∈ redL r.P Ts, IsCherry x y T)
    (hyP : y ∉ forbidden r.P) {q0 : List ℕ} (hq0 : ∀ z ∈ r.q, z = x ∨ z ∈ q0)
    (hq0n : ∀ z ∈ q0, z < n) :
    PickOK n { r with q := q0 } (r.en x y) x y ∧
      Inv n Ts (({ r with q := q0 } : RunState).pick (r.en x y) x y) ∧
      (({ r with q := q0 } : RunState).pick (r.en x y) x y).P = r.P ++ [(x, y)] ∧
      pot n Ts.length (({ r with q := q0 } : RunState).pick (r.en x y) x y) +
        (r.rl (r.en x y)).length + r.q.length + 1 ≤ pot n Ts.length r + q0.length := by
  have hxy : x ≠ y := hc.choose_spec.2.1
  have hlt : x < n ∧ y < n := by
    obtain ⟨T, hT, hc⟩ := hc
    have := (pE_red_nodup hX hT).2
    exact ⟨this x hc.mem.1, this y hc.mem.2⟩
  have he := pE_en_ne hX h hc
  have hen := h.core.en x y he
  set i := r.en x y with hi
  set r0 : RunState := { r with q := q0 } with hr0
  have hcore : pE_Core n (r0.close i x y) A fun g => g ∉ pE_fi F ∨ g ∈ r.rl i :=
    pE_core_close (r := r0)
      (h.core.congr (fun _ _ _ _ => Iff.rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl) he
  have hrl : ∀ g, g ∈ r.rl i ↔ g ∈ pE_fi F ∧ pE_is x y (A g) := by
    intro g
    rw [h.core.rl, not_not]
    refine and_congr_right fun hg => ⟨?_, ?_⟩
    · rintro ⟨a, b, hA, hab, -⟩
      rcases h.core.en_inj he hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl hA
      · exact .inr hA
    · rintro (hA | hA)
      · exact ⟨x, y, hA, hi.symm, he⟩
      · exact ⟨y, x, hA, by rw [hi, h.core.sym], he⟩
  have hL : pE_L n (r0.close i x y) A (fun g => g ∉ pE_fi F ∨ g ∈ r.rl i) F x y (r.rl i) := by
    refine ⟨hcore, h.G, h.nd, fun g hg => ?_, h.core.ndl i, fun p hp => (hrl p).1 hp,
      fun g hg hA => (hrl g).2 ⟨hg, hA⟩, fun T hT => h.lv hX hT⟩
    exact or_iff_right (not_not.2 hg)
  obtain ⟨a1, A', a2, a3, a4, a5, a6, a7⟩ := pE_lifts hxy hlt.2 _ hL
  set r2 := (r0.close i x y).lift (r.rl i) y with hr2
  set F' := F.map (pE_cuts y (r.rl i)) with hF'
  have hpk : r0.pick i x y = { r2 with q := r2.q ++ [x] } := rfl
  have hP2 : r2.P = r.P ++ [(x, y)] := a3.P
  have hrem2 : r2.rem = Function.update r.rem x (r.rem x + (r.rl i).length) := a3.rem
  have hfb2 : r2.fb = Function.update r.fb x (r.fb x + 1) := a3.fb
  have hTF : ∀ T ∈ redL r.P Ts, ∃ U ∈ F, U.er = T := fun T hT => by
    rw [← h.er] at hT; exact List.mem_map.1 hT
  have hFT : ∀ U ∈ F, U.er ∈ redL r.P Ts := fun U hU => by
    rw [← h.er]; exact List.mem_map.2 ⟨U, hU, rfl⟩
  have her1 : ∀ U ∈ F, (pE_cuts y (r.rl i) U).er = pick x y U.er := by
    intro U hU
    rw [← a5 U hU, pick_of_not hxy]
    intro hh
    have hU' : pE_cuts y (r.rl i) U ∈ F' := List.mem_map.2 ⟨U, hU, rfl⟩
    obtain ⟨g, hg, hA⟩ := (pE_ch_iff hxy (a2.G _ hU') (a2.lv _ hU')).1 hh
    simpa using a2.cov g (pE_mem_fi.2 ⟨_, hU', hg⟩) hA
  have her : F'.map pE_T.er = redL r2.P Ts := by
    rw [hP2, redL_snoc, ← h.er, hF', List.map_map, List.map_map]
    exact List.map_congr_left her1
  have hcnt := pE_cnt hX h hxy
  rw [← hi] at hcnt
  have hremx : ∀ z < n, r2.rem z = (redL r2.P Ts).countP fun T => decide (z ∉ T.leaves) := by
    intro z hz
    rw [hrem2, hP2, redL_snoc, List.countP_map]
    by_cases hzx : z = x
    · subst hzx
      rw [Function.update_self, h.rem z hz, hcnt]
      have key : ∀ L : List (PlaneTree ℕ), (∀ T ∈ L, T.leaves.Nodup) →
          L.countP (fun T => decide (z ∉ T.leaves)) + L.countP (fun T => decide (IsCherry z y T)) =
            L.countP ((fun T => decide (z ∉ T.leaves)) ∘ pick z y) := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons T L ih =>
          intro hL
          have h1 := ih fun T hT => hL T (List.mem_cons_of_mem _ hT)
          have h2 := mem_leaves_pick (a := z) (hL T (by simp)) hxy
          simp only [List.countP_cons, Function.comp_apply]
          simp only [Function.comp_def] at h1
          by_cases hc : IsCherry z y T
          · have h3 := hc.mem.1
            simp only [hc, h3, h2, not_true_eq_false, and_self, and_false, not_false_eq_true,
              decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
            rw [Function.comp_def, ← h1]; omega
          · simp only [hc, h2, and_false, not_false_eq_true, and_true, decide_false,
              Bool.false_eq_true, ite_false]
            rw [Function.comp_def, ← h1]; omega
      exact key _ fun T hT => (pE_red_nodup hX hT).1
    · rw [Function.update_of_ne hzx, h.rem z hz]
      refine List.countP_congr fun T hT => ?_
      have h2 := mem_leaves_pick (a := z) (pE_red_nodup hX hT).1 hxy
      simp only [Function.comp_apply, decide_eq_true_eq, h2, hzx, false_and, not_false_eq_true,
        and_true]
  have hsum : ∑ z ∈ Finset.range n, r2.rem z =
      ∑ z ∈ Finset.range n, r.rem z + (r.rl i).length := by
    rw [hrem2, Finset.sum_update_of_mem (Finset.mem_range.2 hlt.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hlt.1), Finset.sdiff_singleton_eq_erase]
    omega
  have hm : 1 ≤ (r.rl i).length := List.length_pos_iff.2 hen.1
  have hq2 : ∀ z ∈ q0, z ∈ r2.q := a3.q
  have hI : pE_I n Ts { r2 with q := r2.q ++ [x] } A' F' := by
    refine ⟨a2.core.congr (fun g a b hA => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl, her, a2.G,
      a2.nd,
      hremx, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hg hg'
        simpa using (a2.z g hg').1 hg
      · intro hg
        by_contra hh
        rw [not_or, not_not] at hh
        exact hg (a7 g hh.1 hh.2)
    · intro z
      change r2.fb z = (r2.P.map Prod.fst).count z
      rw [hfb2, hP2, List.map_append, List.count_append, ← h.fb]
      by_cases hz : z = x
      · subst hz; simp
      · rw [Function.update_of_ne hz]; simp [Ne.symm hz]
    · change EffP Ts r2.P
      rw [hP2]; exact pE_effP h.eff hyP hc
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (a3.qn z hz).elim (hq0n z) id
      · rw [List.mem_singleton.1 hz]; exact hlt.1
    · intro a b hab hb
      change a ∈ r2.q ++ [x]
      change TrivialCherry (redL r2.P Ts) a b at hab
      change b ∉ forbidden r2.P at hb
      rw [hP2, forbidden_append, Finset.mem_union, not_or] at hb
      have hbx : b ≠ x := by
        rintro rfl; exact hb.2 (by simp [forbidden])
      by_cases hax : a = x
      · simp [hax]
      refine List.mem_append_left _ ?_
      by_contra hq
      have hback : ∀ U ∈ F, IsCherry a b (pE_cuts y (r.rl i) U).er → IsCherry a b U.er := by
        intro U hU hh
        have hU' : pE_cuts y (r.rl i) U ∈ F' := List.mem_map.2 ⟨U, hU, rfl⟩
        obtain ⟨g, hg, hA⟩ := (pE_ch_iff hh.1 (a2.G _ hU') (a2.lv _ hU')).1 hh
        refine (pE_ch_iff hh.1 (h.G U hU) (h.lv hX hU)).2 ⟨g, a6 U hU g hg, ?_⟩
        rcases hA with hA | hA
        · exact (a3.new g a b hA).elim .inl fun hh => absurd hh.1 hq
        · exact (a3.new g b a hA).elim .inr fun hh => absurd hh.2 hq
      have h3 : TrivialCherry (redL r.P Ts) a b := by
        obtain ⟨⟨T, hT, hc1⟩, h4⟩ := hab
        rw [← her] at hT h4
        obtain ⟨U', hU', rfl⟩ := List.mem_map.1 hT
        obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hU'
        refine ⟨⟨U.er, hFT U hU, hback U hU hc1⟩, fun T hT ha' hb' => ?_⟩
        obtain ⟨V, hV, rfl⟩ := hTF T hT
        refine hback V hV (h4 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl⟩) ?_ ?_)
        · rw [her1 V hV]
          exact (mem_leaves_pick (h.lv hX hV) hxy).2 ⟨ha', fun hh => hax hh.1⟩
        · rw [her1 V hV]
          exact (mem_leaves_pick (h.lv hX hV) hxy).2 ⟨hb', fun hh => hbx hh.1⟩
      rcases hq0 a (h.q a b h3 hb.1) with hh | hh
      · exact hax hh
      · exact hq (hq2 a hh)
    · change r2.P.length ≤ ∑ z ∈ Finset.range n, r2.rem z
      rw [hP2, hsum, List.length_append, List.length_singleton]
      have := h.len
      omega
  refine ⟨⟨hlt.1, hlt.2, hxy, he, a1⟩, ⟨A', F', by rw [hpk]; exact hI⟩, hP2, ?_⟩
  have h1 := pE_sum_rem hX hI
  change ∑ z ∈ Finset.range n, r2.rem z ≤ _ at h1
  have h2 := a3.ql
  have h3 := a3.nr
  change r2.q.length ≤ q0.length + _ at h2
  change r2.nr ≤ r.nr + _ at h3
  change 8 * ((n - 1) * Ts.length - ∑ z ∈ Finset.range n, r2.rem z) + (r2.q ++ [x]).length +
    r2.nr + _ + _ + 1 ≤ _
  rw [pot, List.length_append, List.length_singleton]
  rw [hsum] at h1 ⊢
  omega

private theorem pE_pick (_hn : 2 ≤ n) (hX : OnX n Ts) {r : RunState} (h : Inv n Ts r) {x y : ℕ}
    (hc : ∃ T ∈ redL r.P Ts, IsCherry x y T) (hy : y ∉ forbidden r.P) :
    PickOK n r (r.en x y) x y ∧ Inv n Ts (r.pick (r.en x y) x y) ∧
      (r.pick (r.en x y) x y).P = r.P ++ [(x, y)] ∧
      pot n Ts.length (r.pick (r.en x y) x y) + (r.rl (r.en x y)).length + 1 ≤
        pot n Ts.length r := by
  obtain ⟨A, F, h⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := pE_pickI hX h hc hy (q0 := r.q) (fun _ hz => .inr hz) h.qn
  refine ⟨h1, h2, h3, ?_⟩
  change pot n Ts.length (r.pick (r.en x y) x y) + _ + _ + 1 ≤ _ at h4
  omega

/-! #### The other properties -/

private theorem pE_end (_hn : 2 ≤ n) (_hX : OnX n Ts) {r : RunState} (h : Inv n Ts r)
    (hq : r.q = []) {x y : ℕ}
    (hc : TrivialCherry (redL r.P Ts) x y) : y ∈ forbidden r.P := by
  obtain ⟨A, F, h⟩ := h
  by_contra hy
  have := h.q x y hc hy
  rw [hq] at this
  simp at this

private theorem pE_eff {r : RunState} (h : Inv n Ts r) : EffP Ts r.P :=
    h.choose_spec.choose_spec.eff

private theorem pE_fb {r : RunState} (h : Inv n Ts r) (x : ℕ) : r.fb x =
    (r.P.map Prod.fst).count x :=
  h.choose_spec.choose_spec.fb x

private theorem pE_len (hX : OnX n Ts) {r : RunState} (h : Inv n Ts r) : r.P.length ≤
    n * Ts.length := by
  obtain ⟨A, F, h⟩ := h
  exact (h.len.trans (pE_sum_rem hX h)).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- The live records are cherries. -/
private theorem pE_rec (hX : OnX n Ts) {r : RunState} (h : Inv n Ts r) {i : ℕ} (hi : r.rl i ≠ []) :
    1 ≤ i ∧ i ≤ r.nr ∧ r.rx i < n ∧ r.ry i < n ∧
      ∃ T ∈ redL r.P Ts, IsCherry (r.rx i) (r.ry i) T := by
  obtain ⟨A, F, h⟩ := h
  obtain ⟨h1, h2, h3, g, hg, hA⟩ := h.core.of_ne hi
  rw [not_not] at hg
  obtain ⟨U, hU, hgU⟩ := pE_mem_fi.1 hg
  have hne : r.rx i ≠ r.ry i := by
    have := (h.core.en (r.rx i) (r.ry i) (by omega)).2.2.1
    exact this
  have hc : IsCherry (r.rx i) (r.ry i) U.er :=
    (pE_ch_iff hne (h.G U hU) (h.lv hX hU)).2 ⟨g, hgU, hA⟩
  have hT : U.er ∈ redL r.P Ts := by rw [← h.er]; exact List.mem_map.2 ⟨U, hU, rfl⟩
  have hlt := (pE_red_nodup hX hT).2
  exact ⟨h1, h2, hlt _ hc.mem.1, hlt _ hc.mem.2, _, hT, hc⟩

/-- Every cherry has a live record. -/
private theorem pE_cov (hX : OnX n Ts) {r : RunState} (h : Inv n Ts r) {x y : ℕ}
    (hc : ∃ T ∈ redL r.P Ts, IsCherry x y T) :
    ∃ i, r.rl i ≠ [] ∧ (r.rx i = x ∧ r.ry i = y ∨ r.rx i = y ∧ r.ry i = x) := by
  obtain ⟨A, F, h⟩ := h
  have := h.core.en x y (pE_en_ne hX h hc)
  exact ⟨_, this.1, this.2.2.2⟩

private theorem pE_al (hX : OnX n Ts) {r : RunState} (h : Inv n Ts r) :
    r.al = (collectionCherries (redL r.P Ts)).card := by
  have h' := h
  obtain ⟨A, F, h⟩ := h
  rw [h.core.al]
  refine Finset.card_bij (fun i _ => {r.rx i, r.ry i}) ?_ ?_ ?_
  · intro i hi
    obtain ⟨-, -, -, -, T, hT, hc⟩ := pE_rec hX h' (Finset.mem_filter.1 hi).2
    exact mem_collectionCherries.2 ⟨T, hT, _, _, rfl, hc⟩
  · intro i hi j hj hij
    have h1 := (h.core.of_ne (Finset.mem_filter.1 hi).2).2.2.1
    have h2 := (h.core.of_ne (Finset.mem_filter.1 hj).2).2.2.1
    rcases pair_eq_iff.1 hij with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h1, ← h2, h3, h4]
    · rw [← h1, ← h2, h3, h4, h.core.sym]
  · intro C hC
    obtain ⟨T, hT, x, y, rfl, hc⟩ := mem_collectionCherries.1 hC
    obtain ⟨i, hi, hh⟩ := pE_cov hX h' ⟨T, hT, hc⟩
    have h1 := pE_rec hX h' hi
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1.1, h1.2.1⟩, hi⟩, pair_eq_iff.2 hh⟩

/-! #### Checks -/

private theorem pE_forb {r : RunState} {A : ℕ → List ℕ} {F : List pE_T} (h : pE_I n Ts r A F)
    {y : ℕ} :
    r.fb y = 0 ↔ y ∉ forbidden r.P := by
  rw [h.fb, List.count_eq_zero]
  simp [forbidden]

private theorem pE_safe_iff (hX : OnX n Ts) {r : RunState} {A : ℕ → List ℕ} {F : List pE_T}
    (h : pE_I n Ts r A F) {x : ℕ} (hx : x < n) :
    (r.safe Ts.length x → r.en x (r.mate x) = r.sm x ∧
      TrivialCherry (redL r.P Ts) x (r.mate x) ∧ r.mate x ∉ forbidden r.P) ∧
    ((∃ y, TrivialCherry (redL r.P Ts) x y ∧ y ∉ forbidden r.P) → r.safe Ts.length x) := by
  have hlen : (redL r.P Ts).length = Ts.length := by simp [redL]
  have hcover : ∀ y, x ≠ y → (Ts.length ≤ (r.rl (r.en x y)).length + r.rem x ↔
      ∀ T ∈ redL r.P Ts, IsCherry x y T ∨ x ∉ T.leaves) := by
    intro y hxy
    rw [pE_cnt hX h hxy, h.rem x hx, ← hlen, pE_countP_cover]
    · simp only [decide_eq_true_eq]
    · intro T _ hh
      simp only [decide_eq_true_eq] at hh
      exact hh.2 hh.1.mem.1
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h.core.deg, Finset.card_eq_one] at h1
    obtain ⟨i, hi⟩ := h1
    have hsm : r.sm x = i := by rw [h.core.sm, hi, Finset.sum_singleton]
    have hmem : i ∈ pE_live r x := by rw [hi]; simp
    simp only [pE_live, Finset.mem_filter] at hmem
    obtain ⟨-, h4, h5⟩ := hmem
    obtain ⟨h6, -, h7, -⟩ := h.core.of_ne h4
    have h8 := (h.core.en (r.rx i) (r.ry i) (by omega)).2.2.1
    obtain ⟨-, -, -, -, T, hT, hc⟩ := pE_rec hX ⟨A, F, h⟩ h4
    have hm : r.en x (r.mate x) = i ∧ x ≠ r.mate x ∧ IsCherry x (r.mate x) T := by
      rw [RunState.mate, hsm]
      rcases h5 with h5 | h5
      · rw [h5] at h7 h8 hc ⊢
        rw [Nat.add_sub_cancel_left]
        exact ⟨h7, h8, hc⟩
      · rw [h5] at h7 h8 hc ⊢
        rw [Nat.add_sub_cancel]
        exact ⟨by rw [h.core.sym]; exact h7, h8.symm, hc.symm⟩
    refine ⟨by rw [hm.1, hsm], ⟨⟨T, hT, hm.2.2⟩, fun U hU hxU _ => ?_⟩, (pE_forb h).1 h3⟩
    rw [hsm, ← hm.1] at h2
    exact ((hcover _ hm.2.1).1 h2 U hU).resolve_right (not_not.2 hxU)
  · rintro ⟨y, ⟨⟨T, hT, hc⟩, h4⟩, hy⟩
    have he := pE_en_ne hX h ⟨T, hT, hc⟩
    have h5 := h.core.en x y he
    have hyn : y < n := (pE_red_nodup hX hT).2 y hc.mem.2
    have hall : ∀ U ∈ redL r.P Ts, x ∈ U.leaves → IsCherry x y U := fun U hU hxU =>
      h4 U hU hxU (pE_red_mem hX hU hyn hy)
    have hlive : pE_live r x = {r.en x y} := by
      ext j
      simp only [pE_live, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h6, h7⟩
        obtain ⟨-, -, h8, -⟩ := h.core.of_ne h6
        obtain ⟨-, -, -, -, U, hU, hcU⟩ := pE_rec hX ⟨A, F, h⟩ h6
        have hUn := (pE_red_nodup hX hU).1
        rcases h7 with h7 | h7
        · rw [h7] at hcU h8
          rw [← pE_mate_uniq hUn (hall U hU hcU.mem.1) hcU] at h8
          exact h8.symm
        · rw [h7] at hcU h8
          rw [← pE_mate_uniq hUn (hall U hU hcU.mem.2) hcU.symm] at h8
          rw [← h8, h.core.sym]
      · rintro rfl
        exact ⟨⟨by omega, h5.2.1⟩, h5.1, by omega⟩
    have hsm : r.sm x = r.en x y := by rw [h.core.sm, hlive, Finset.sum_singleton]
    have hm : r.mate x = y := by
      rw [RunState.mate, hsm]
      have := h5.2.2
      omega
    refine ⟨by rw [h.core.deg, hlive]; rfl, ?_, by rw [hm]; exact (pE_forb h).2 hy⟩
    rw [hsm]
    exact (hcover y hc.1).2 fun U hU => by
      by_cases hxU : x ∈ U.leaves
      · exact .inl (hall U hU hxU)
      · exact .inr hxU

private theorem pE_check (_hn : 2 ≤ n) (hX : OnX n Ts) {r : RunState} (h : Inv n Ts r) {x : ℕ}
    {q : List ℕ}
    (hq : r.q = x :: q) :
    x < n ∧
    (r.safe Ts.length x →
      PickOK n { r with q := q } (r.sm x) x (r.mate x) ∧
      TrivialCherry (redL r.P Ts) x (r.mate x) ∧ r.mate x ∉ forbidden r.P ∧
      (r.check Ts.length x q).P = r.P ++ [(x, r.mate x)] ∧
      pot n Ts.length (r.check Ts.length x q) + (r.rl (r.sm x)).length + 1 ≤
        pot n Ts.length r) ∧
    (¬ r.safe Ts.length x →
      (r.check Ts.length x q).P = r.P ∧
      pot n Ts.length (r.check Ts.length x q) + 1 ≤ pot n Ts.length r) ∧
    Inv n Ts (r.check Ts.length x q) := by
  obtain ⟨A, F, h⟩ := h
  have hx : x < n := h.qn x (by rw [hq]; simp)
  obtain ⟨hs1, hs2⟩ := pE_safe_iff hX h hx
  refine ⟨hx, ?_⟩
  by_cases hs : r.safe Ts.length x
  · obtain ⟨h1, h2, h3⟩ := hs1 hs
    have h4 := pE_pickI hX h h2.1 h3 (q0 := q) (fun z hz => by rw [hq] at hz; simpa using hz)
      fun z hz => h.qn z (by rw [hq]; simp [hz])
    rw [h1] at h4
    have h5 : r.check Ts.length x q = ({ r with q := q } : RunState).pick (r.sm x) x (r.mate x) :=
        by
      rw [RunState.check, ite_eq_left hs]
    rw [h5]
    refine ⟨fun _ => ⟨h4.1, h2, h3, h4.2.2.1, ?_⟩, fun hh => absurd hs hh, h4.2.1⟩
    have h6 := h4.2.2.2
    have h7 : r.q.length = q.length + 1 := by rw [hq]; rfl
    omega
  · have h5 : r.check Ts.length x q = { r with q := q } := by rw [RunState.check, ite_eq_right hs]
    rw [h5]
    refine ⟨fun hh => absurd hh hs, fun _ => ⟨rfl, ?_⟩, A, F, ?_⟩
    · simp only [pot, hq, List.length_cons]; omega
    · refine ⟨h.core.congr (fun _ _ _ _ => Iff.rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl, h.er, h.G,
        h.nd, h.rem, h.fb, h.eff, fun z hz => h.qn z (by rw [hq]; simp [show z ∈ q from hz]), ?_,
        h.len⟩
      intro a b hab hb
      have := h.q a b hab hb
      rw [hq] at this
      rcases List.mem_cons.1 this with rfl | hh
      · exact absurd (hs2 ⟨b, hab, hb⟩) hs
      · exact hh

/-! #### Reading the trees -/

/-- The tree `T` with the positions of its nodes when its code starts at `o`. -/
private def pE_dec : ℕ → PlaneTree ℕ → pE_T
  | _, .leaf x => .leaf x
  | o, .node l h => .node o (pE_dec (o + 1) l) (pE_dec (o + 1 + len l) h)

private theorem pE_len_node (l h : PlaneTree ℕ) : len (.node l h) = 1 + len l + len h := by
  simp [len, encodeTree]; omega

private theorem pE_dec_er : ∀ (T : PlaneTree ℕ) (o : ℕ), (pE_dec o T).er = T
  | .leaf _, _ => rfl
  | .node l h, o => by rw [pE_dec, pE_T.er, pE_dec_er l, pE_dec_er h]

private theorem pE_dec_ids : ∀ (T : PlaneTree ℕ) (o : ℕ), (pE_dec o T).ids.Nodup ∧
    ∀ g ∈ (pE_dec o T).ids, o ≤ g ∧ g < o + len T
  | .leaf _, _ => by simp [pE_dec, pE_T.ids]
  | .node l h, o => by
    obtain ⟨a1, a2⟩ := pE_dec_ids l (o + 1)
    obtain ⟨b1, b2⟩ := pE_dec_ids h (o + 1 + len l)
    simp only [pE_dec, pE_T.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append,
      List.mem_cons, pE_len_node]
    refine ⟨⟨⟨fun hh => ?_, fun hh => ?_⟩, a1, b1, fun a ha b hb hab => ?_⟩, ?_⟩
    · have := a2 _ hh; omega
    · have := b2 _ hh; omega
    · have := a2 _ ha; have := b2 _ hb; omega
    · rintro g (rfl | hg | hg)
      · omega
      · have := a2 _ hg; omega
      · have := b2 _ hg; omega

/-- What the reading of one tree does. -/
private structure pE_Rd (n : ℕ) (r r' : RunState) (A A' : ℕ → List ℕ) (g o : ℕ) (T : PlaneTree ℕ) :
    Prop where
  core : pE_Core n r' A' fun _ => False
  gt : ∀ v, o + len T ≤ v → A' v = []
  lt : ∀ v < o, v ≠ g → A' v = A v
  hg : A' g = if g = 0 then A g else A g ++ (pE_dec o T).ll
  G : (pE_dec o T).G r'.par A' g
  par : ∀ v < o, r'.par v = r.par v
  ids : ∀ v, o ≤ v → A' v ≠ [] → v ∈ (pE_dec o T).ids
  post : pE_Post n T.leaves.card r r' A A'

private theorem pE_post_refl (n m : ℕ) (r : RunState) (A : ℕ → List ℕ) : pE_Post n m r r A A :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ _ _ h => .inl h, by omega, by omega⟩

private theorem pE_pt : ∀ (T : PlaneTree ℕ) {r : RunState} {g o : ℕ} {A : ℕ → List ℕ},
    pE_Core n r A (fun _ => False) → (∀ v, o ≤ v → A v = []) → g < o → T.leaves.Nodup →
    (∀ a ∈ T.leaves, a < n) →
    (∀ x, T = .leaf x → g ≠ 0 → A g = [] ∨ ∃ a, A g = [a] ∧ a ≠ x) →
    ParseOK n r g o T ∧ ∃ A', pE_Rd n r (r.parseT g o T) A A' g o T
  | .leaf x, r, g, o, A, hc, hA, hg, hn, hl, hx => by
    have hxn : x < n := hl x (by simp [PlaneTree.leaves])
    by_cases hg0 : g = 0
    · have hr : r.arrive g x = r := by rw [RunState.arrive, ite_eq_left hg0]
      refine ⟨⟨hxn, fun hh => absurd hg0 hh⟩, A, ?_⟩
      rw [RunState.parseT, hr]
      exact ⟨hc, fun v hv => hA v (by omega), fun _ _ _ => rfl, by rw [ite_eq_left hg0], trivial,
        fun _ _ => rfl, fun v hv hh => absurd (hA v hv) hh, pE_post_refl _ _ _ _⟩
    · obtain ⟨a1, a2, a3, a4⟩ := pE_arr hc (pend := []) hg0 (fun hh => hh) hxn (hx x rfl hg0)
        fun hh => by simp at hh
      refine ⟨a1, _, ⟨a2, fun v hv => ?_, fun v _ hvg => Function.update_of_ne hvg _ _, ?_, trivial,
        fun v _ => by rw [RunState.parseT, a4], fun v hv hh => ?_, ?_⟩⟩
      · rw [Function.update_of_ne (by omega)]; exact hA v (by omega)
      · rw [Function.update_self, ite_eq_right hg0]; rfl
      · rw [Function.update_of_ne (by omega)] at hh; exact absurd (hA v hv) hh
      · rw [PlaneTree.leaves, Multiset.card_singleton]; exact a3
  | .node l h, r, g, o, A, hc, hA, hg, hn, hl, _ => by
    obtain ⟨n1, n2, n3⟩ := leaves_nodup_node hn
    simp only [PlaneTree.leaves, Multiset.mem_add] at hl
    have hc1 : pE_Core n { r with par := Function.update r.par o g } A fun _ => False :=
      hc.congr (fun _ _ _ _ => Iff.rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨a1, A1, a2⟩ := pE_pt l (g := o) (o := o + 1) hc1 (fun v hv => hA v (by omega))
      (by omega) n1 (fun a ha => hl a (.inl ha)) fun x _ _ => .inl (hA o le_rfl)
    have ho : o ≠ 0 := by omega
    have hA1 : A1 o = (pE_dec (o + 1) l).ll := by
      rw [a2.hg, ite_eq_right ho, hA o le_rfl, List.nil_append]
    obtain ⟨b1, A2, b2⟩ := pE_pt h (g := o) (o := o + 1 + len l) a2.core a2.gt (by omega) n2
      (fun a ha => hl a (.inr ha)) fun x hx _ => by
        rw [hA1]
        cases l with
        | node c d => exact .inl rfl
        | leaf a =>
          refine .inr ⟨a, rfl, ?_⟩
          rintro rfl
          exact n3 a (by simp [PlaneTree.leaves]) (by rw [hx]; simp [PlaneTree.leaves])
    have hidl := (pE_dec_ids l (o + 1)).2
    refine ⟨⟨a1, b1⟩, A2, ?_⟩
    rw [RunState.parseT]
    refine ⟨b2.core, fun v hv => b2.gt v (by rw [pE_len_node] at hv; omega), fun v hv hvg => ?_,
      ?_, ⟨?_, ho, ?_, ?_, b2.G⟩, fun v hv => ?_, fun v hv hh => ?_, ?_⟩
    · rw [b2.lt v (by omega) (by omega), a2.lt v (by omega) (by omega)]
    · rw [b2.lt g (by omega) (by omega), a2.lt g (by omega) (by omega)]
      simp [pE_dec, pE_T.ll]
    · rw [b2.par o (by omega), a2.par o (by omega)]
      exact Function.update_self _ _ _
    · rw [b2.hg, ite_eq_right ho, hA1]
    · refine pE_G_congr a2.G fun v hv => ?_
      have := hidl v hv
      exact ⟨b2.par v (by omega), b2.lt v (by omega) (by omega)⟩
    · rw [b2.par v (by omega), a2.par v (by omega)]
      exact Function.update_of_ne (by omega) _ _
    · simp only [pE_dec, pE_T.ids, List.mem_cons, List.mem_append]
      by_cases h1 : v = o
      · exact .inl h1
      · by_cases h2 : o + 1 + len l ≤ v
        · exact .inr (.inr (b2.ids v h2 hh))
        · rw [b2.lt v (by omega) h1] at hh
          exact .inr (.inl (a2.ids v (by omega) hh))
    · have h1 := a2.post
      have h2 : pE_Post n l.leaves.card r (({ r with par := Function.update r.par o g } :
          RunState).parseT o (o + 1) l) A A1 :=
        ⟨h1.rem, h1.fb, h1.P, h1.q, h1.qn, h1.new, h1.ql, h1.nr⟩
      rw [PlaneTree.leaves, Multiset.card_add]
      exact h2.trans b2.post

/-- The forest with the positions of its nodes. -/
private def pE_decF : ℕ → List (PlaneTree ℕ) → List pE_T
  | _, [] => []
  | o, T :: Ts => pE_dec o T :: pE_decF (o + len T) Ts

private theorem pE_decF_er : ∀ (Ts : List (PlaneTree ℕ)) (o : ℕ), (pE_decF o Ts).map pE_T.er = Ts
  | [], _ => rfl
  | T :: Ts, o => by rw [pE_decF, List.map_cons, pE_dec_er, pE_decF_er Ts]

private theorem pE_decF_ids : ∀ (Ts : List (PlaneTree ℕ)) (o : ℕ), (pE_fi (pE_decF o Ts)).Nodup ∧
    ∀ g ∈ pE_fi (pE_decF o Ts), o ≤ g
  | [], _ => by simp [pE_decF, pE_fi]
  | T :: Ts, o => by
    obtain ⟨a1, a2⟩ := pE_dec_ids T o
    obtain ⟨b1, b2⟩ := pE_decF_ids Ts (o + len T)
    rw [pE_decF, pE_fi, List.flatMap_cons, List.nodup_append]
    refine ⟨⟨a1, b1, fun a ha b hb hab => ?_⟩, fun g hg => ?_⟩
    · have := a2 a ha; have := b2 b hb; omega
    · rcases List.mem_append.1 hg with hg | hg
      · exact (a2 g hg).1
      · have := b2 g hg; omega

private theorem pE_pf : ∀ (Ts : List (PlaneTree ℕ)) {r : RunState} {o : ℕ} {A : ℕ → List ℕ},
    pE_Core n r A (fun _ => False) → (∀ v, o ≤ v → A v = []) → 0 < o →
    (∀ T ∈ Ts, T.leaves.Nodup ∧ ∀ a ∈ T.leaves, a < n) →
    ParseFOK n r o Ts ∧ ∃ A', pE_Core n (r.parseF o Ts) A' (fun _ => False) ∧
      (∀ v < o, A' v = A v ∧ (r.parseF o Ts).par v = r.par v) ∧
      (∀ T ∈ pE_decF o Ts, T.G (r.parseF o Ts).par A' 0) ∧
      (∀ v, o ≤ v → A' v ≠ [] → v ∈ pE_fi (pE_decF o Ts)) ∧
      pE_Post n (Ts.map fun T => T.leaves.card).sum r (r.parseF o Ts) A A'
  | [], r, o, A, hc, hA, _, _ => ⟨trivial, A, hc, fun _ _ => ⟨rfl, rfl⟩, by simp [pE_decF],
      fun v hv hh => absurd (hA v hv) hh, pE_post_refl _ _ _ _⟩
  | T :: Ts, r, o, A, hc, hA, ho, hT => by
    obtain ⟨h1, h2⟩ := hT T (by simp)
    obtain ⟨a1, A1, a2⟩ := pE_pt T hc hA ho h1 h2 fun _ _ hh => absurd rfl hh
    obtain ⟨b1, A2, b2, b3, b4, b5, b6⟩ := pE_pf Ts a2.core a2.gt (by omega)
      fun U hU => hT U (List.mem_cons_of_mem _ hU)
    refine ⟨⟨a1, b1⟩, A2, b2, fun v hv => ?_, ?_, fun v hv hh => ?_, a2.post.trans b6⟩
    · obtain ⟨b7, b8⟩ := b3 v (by omega)
      refine ⟨b7.trans ?_, b8.trans (a2.par v hv)⟩
      by_cases hv0 : v = 0
      · subst hv0; rw [a2.hg, ite_eq_left rfl]
      · exact a2.lt v hv hv0
    · intro U hU
      rcases List.mem_cons.1 hU with rfl | hU
      · refine pE_G_congr a2.G fun v hv => ?_
        have := ((pE_dec_ids T o).2 v hv).2
        exact ⟨(b3 v this).2, (b3 v this).1⟩
      · exact b4 U hU
    · rw [pE_decF, pE_fi, List.flatMap_cons, List.mem_append]
      by_cases h3 : o + len T ≤ v
      · exact .inr (b5 v h3 hh)
      · rw [(b3 v (by omega)).1] at hh
        exact .inl (a2.ids v hv hh)

private theorem pE_core_init : pE_Core n RunState.init (fun _ => []) fun _ => False := by
  constructor
  all_goals simp [RunState.init, pE_hd, pE_live]

private theorem pE_leaves (hX : OnX n Ts) : ∀ T ∈ Ts, T.leaves.Nodup ∧ ∀ a ∈ T.leaves, a < n :=
  fun T hT => pE_red_nodup hX (P := []) (by rwa [redL_nil])

private theorem pE_parseOK (_hn : 2 ≤ n) (hX : OnX n Ts) : ParseFOK n RunState.init 4 Ts :=
  (pE_pf Ts pE_core_init (fun _ _ => rfl) (by decide : 0 < 4) (pE_leaves hX)).1

private theorem pE_parse (_hn : 2 ≤ n) (hX : OnX n Ts) :
    Inv n Ts (RunState.init.parseF 4 Ts) ∧ (RunState.init.parseF 4 Ts).P = [] ∧
      pot n Ts.length (RunState.init.parseF 4 Ts) ≤ 11 * (n * Ts.length) := by
  obtain ⟨-, A, a1, a2, a3, a4, a5⟩ :=
    pE_pf Ts pE_core_init (fun _ _ => rfl) (by decide : 0 < 4) (pE_leaves hX)
  have hP : (RunState.init.parseF 4 Ts).P = [] := a5.P
  have hrem : (RunState.init.parseF 4 Ts).rem = fun _ => 0 := a5.rem
  have hsum : (Ts.map fun T => T.leaves.card).sum = n * Ts.length := by
    clear a1 a2 a3 a4 a5 hP hrem
    induction Ts with
    | nil => simp
    | cons T Ts ih =>
      rw [List.map_cons, List.sum_cons, ih fun T hT => hX T (List.mem_cons_of_mem _ hT),
        hX T (by simp), List.length_cons, Nat.mul_succ]
      simp [add_comm]
  have hmem : ∀ g a b, A g = [a, b] → g ∈ pE_fi (pE_decF 4 Ts) := by
    intro g a b hg
    refine a4 g ?_ (by rw [hg]; simp)
    by_contra hlt
    rw [(a2 g (by omega)).1] at hg
    simp at hg
  refine ⟨⟨A, pE_decF 4 Ts, a1.congr (fun g a b hg => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_,
    a3, (pE_decF_ids Ts 4).1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hP, ?_⟩
  · simp [hmem g a b hg]
  · rw [pE_decF_er, hP, redL_nil]
  · intro x hx
    rw [hrem, hP, redL_nil, eq_comm, List.countP_eq_zero]
    intro T hT
    rw [hX T hT]
    simpa using hx
  · intro x
    rw [a5.fb, hP]; rfl
  · intro B x y C hB
    rw [hP] at hB
    simp at hB
  · intro x hx
    exact (a5.qn x hx).elim (fun hh => by simp [RunState.init] at hh) id
  · intro x y hc _
    obtain ⟨⟨T, hT, hc⟩, -⟩ := hc
    rw [hP, redL_nil] at hT
    have hT' := hT
    rw [← pE_decF_er Ts 4] at hT'
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hT'
    obtain ⟨g, -, hA⟩ := (pE_ch_iff hc.1 (a3 U hU) (pE_leaves hX _ hT).1).1 hc
    rcases hA with hA | hA
    · exact (a5.new g x y hA).elim (fun hh => by simp at hh) And.left
    · exact (a5.new g y x hA).elim (fun hh => by simp at hh) And.right
  · rw [hP]; simp
  · have h1 := a5.ql
    have h2 := a5.nr
    rw [hsum] at h1 h2
    simp only [RunState.init, List.length_nil, zero_add] at h1 h2
    have h3 : (n - 1) * Ts.length ≤ n * Ts.length := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    simp only [pot, hrem, Finset.sum_const_zero, Nat.sub_zero]
    simp only [RunState.init] at h1 h2 ⊢
    omega

end PureAlgorithm

section Language

/-! ### A small language with clearable arrays -/

/-- Operand: a variable or a constant. -/
private inductive Opd where
  | v : ℕ → Opd
  | c : ℕ → Opd

private inductive Op where
  /-- `x := a` -/
  | mov (x : ℕ) (a : Opd)
  /-- `x := a + b` -/
  | add (x : ℕ) (a b : Opd)
  /-- `x := a - b`, truncated -/
  | sub (x : ℕ) (a b : Opd)
  /-- `x := A_j[a + b]` -/
  | get (x j : ℕ) (a b : Opd)
  /-- `A_j[a + b] := e` -/
  | put (j : ℕ) (a b e : Opd)
  /-- `x :=` the input word `a`, for a position between `KR` and the input length -/
  | raw (x : ℕ) (a : Opd)
  /-- set the arrays with numbers from `8` on to zero -/
  | clr

private inductive ArrayCmd where
  | op : Op → ArrayCmd
  | seq : ArrayCmd → ArrayCmd → ArrayCmd
  /-- if variable `x` is zero then the first else the second -/
  | ite : ℕ → ArrayCmd → ArrayCmd → ArrayCmd
  /-- while variable `x` is not zero -/
  | whl : ℕ → ArrayCmd → ArrayCmd

/-- Number of variables. -/
private def NVar : ℕ := 48
/-- Number of arrays. -/
private def NArr : ℕ := 32
/-- Number of low registers: the variables and the registers of the compiler. -/
private def KR : ℕ := 64

private structure St where
  v : ℕ → ℕ
  a : ℕ → ℕ → ℕ

private def Opd.ev (s : St) : Opd → ℕ
  | .v i => s.v i
  | .c n => n

private def St.setV (s : St) (x n : ℕ) : St := { s with v := Function.update s.v x n }
private def St.setA (s : St) (j i n : ℕ) : St :=
  { s with a := Function.update s.a j (Function.update (s.a j) i n) }

/-- When the operation may run on the input `w`. -/
private def Op.ok (w : List ℕ) (s : St) : Op → Prop
  | .raw _ a => KR ≤ a.ev s ∧ a.ev s < w.length
  | _ => True

private def Op.ev (w : List ℕ) (s : St) : Op → St
  | .mov x a => s.setV x (a.ev s)
  | .add x a b => s.setV x (a.ev s + b.ev s)
  | .sub x a b => s.setV x (a.ev s - b.ev s)
  | .get x j a b => s.setV x (s.a j (a.ev s + b.ev s))
  | .put j a b e => s.setA j (a.ev s + b.ev s) (e.ev s)
  | .raw x a => s.setV x (w.getD (a.ev s) 0)
  | .clr => { s with a := fun j => if 8 ≤ j then fun _ => 0 else s.a j }

/-- `Big w c s m s'`: on the input `w`, the command `c` leads from `s` to `s'` in `m` units. -/
private inductive Big (w : List ℕ) : ArrayCmd → St → ℕ → St → Prop where
  | op {o : Op} {s : St} (h : o.ok w s) : Big w (.op o) s 1 (o.ev w s)
  | seq {c d : ArrayCmd} {s s' s'' : St} {m m' : ℕ} (h : Big w c s m s') (h' : Big w d s' m' s'') :
      Big w (.seq c d) s (m + m') s''
  | ite0 {x : ℕ} {c d : ArrayCmd} {s s' : St} {m : ℕ} (hx : s.v x = 0) (h : Big w c s m s') :
      Big w (.ite x c d) s (m + 1) s'
  | ite1 {x : ℕ} {c d : ArrayCmd} {s s' : St} {m : ℕ} (hx : s.v x ≠ 0) (h : Big w d s m s') :
      Big w (.ite x c d) s (m + 1) s'
  | whl0 {x : ℕ} {c : ArrayCmd} {s : St} (hx : s.v x = 0) : Big w (.whl x c) s 1 s
  | whl1 {x : ℕ} {c : ArrayCmd} {s s' s'' : St} {m m' : ℕ} (hx : s.v x ≠ 0) (h : Big w c s m s')
      (h' : Big w (.whl x c) s' m' s'') : Big w (.whl x c) s (m + m' + 1) s''

/-- `WP w c s Q`: `c` ends from `s` in a state `s'` after `m` units with `Q s' m`. -/
private def WP (w : List ℕ) (c : ArrayCmd) (s : St) (Q : St → ℕ → Prop) : Prop :=
  ∃ m s', Big w c s m s' ∧ Q s' m

private theorem WP.mono {w : List ℕ} {c : ArrayCmd} {s : St} {Q Q' : St → ℕ → Prop} (h : WP w c s Q)
    (hQ : ∀ s' m, Q s' m → Q' s' m) : WP w c s Q' := by
  obtain ⟨m, s', hb, hq⟩ := h
  exact ⟨m, s', hb, hQ _ _ hq⟩

private theorem WP.op {w : List ℕ} {o : Op} {s : St} {Q : St → ℕ → Prop} (h : o.ok w s)
    (hQ : Q (o.ev w s) 1) : WP w (.op o) s Q := ⟨_, _, .op h, hQ⟩

private theorem WP.seq {w : List ℕ} {c d : ArrayCmd} {s : St} {Q : St → ℕ → Prop}
    (h : WP w c s fun s' m => WP w d s' fun s'' m' => Q s'' (m + m')) :
    WP w (.seq c d) s Q := by
  obtain ⟨m, s', hb, m', s'', hb', hq⟩ := h
  exact ⟨_, _, .seq hb hb', hq⟩

private theorem WP.ite {w : List ℕ} {x : ℕ} {c d : ArrayCmd} {s : St} {Q : St → ℕ → Prop}
    (h0 : s.v x = 0 → WP w c s fun s' m => Q s' (m + 1))
    (h1 : s.v x ≠ 0 → WP w d s fun s' m => Q s' (m + 1)) : WP w (.ite x c d) s Q := by
  by_cases hx : s.v x = 0
  · obtain ⟨m, s', hb, hq⟩ := h0 hx
    exact ⟨_, _, .ite0 hx hb, hq⟩
  · obtain ⟨m, s', hb, hq⟩ := h1 hx
    exact ⟨_, _, .ite1 hx hb, hq⟩

/-- Loop rule: `I s p` is the invariant with the budget `p` that is left. -/
private theorem WP.whl {w : List ℕ} {x : ℕ} {c : ArrayCmd} (I : St → ℕ → Prop)
    (hstep : ∀ s p, I s p → s.v x ≠ 0 →
      WP w c s fun s' m => ∃ p', I s' p' ∧ m + 1 + p' ≤ p)
    {s : St} {p : ℕ} (hI : I s p) {Q : St → ℕ → Prop}
    (hQ : ∀ s' p' m, I s' p' → s'.v x = 0 → m + p' ≤ p + 1 → Q s' m) :
    WP w (.whl x c) s Q := by
  have key : ∀ p s, I s p →
      WP w (.whl x c) s fun s' m => ∃ p', I s' p' ∧ s'.v x = 0 ∧ m + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro s hs
      by_cases hx : s.v x = 0
      · exact ⟨1, s, .whl0 hx, p, hs, hx, by omega⟩
      · obtain ⟨m, s', hb, p', hI', hp⟩ := hstep s p hs hx
        obtain ⟨m', s'', hb', p'', hI'', hx'', hp'⟩ := ih p' (by omega) s' hI'
        exact ⟨_, _, .whl1 hx hb hb', p'', hI'', hx'', by omega⟩
  obtain ⟨m, s', hb, p', hI', hx, hp⟩ := key p s hI
  exact ⟨m, s', hb, hQ s' p' m hI' hx hp⟩

/-- Variables below `NVar` and arrays below `NArr` only. -/
private def Opd.wf : Opd → Bool
  | .v i => decide (i < NVar)
  | .c _ => true

private def Op.wf : Op → Bool
  | .mov x a => decide (x < NVar) && a.wf
  | .add x a b => decide (x < NVar) && a.wf && b.wf
  | .sub x a b => decide (x < NVar) && a.wf && b.wf
  | .get x j a b => decide (x < NVar) && decide (j < NArr) && a.wf && b.wf
  | .put j a b e => decide (j < NArr) && a.wf && b.wf && e.wf
  | .raw x a => decide (x < NVar) && a.wf
  | .clr => true

private def ArrayCmd.wf : ArrayCmd → Bool
  | .op o => o.wf
  | .seq c d => c.wf && d.wf
  | .ite x c d => decide (x < NVar) && c.wf && d.wf
  | .whl x c => decide (x < NVar) && c.wf

/-- State in which the compiled command starts: all variables are zero, and array `0` holds the
first `KR` input words. -/
private def St.start (w : List ℕ) : St :=
  { v := fun _ => 0
    a := fun j i => if j = 0 ∧ i < KR then w.getD i 0 else 0 }

end Language

section Compiler

/-! ### Compilation to the random-access machine -/

/-! #### Execution of straight-line code -/

/-- The value of an operand for the register contents `m`. -/
private def pD_val (m : ℕ → ℕ) : RAMAddr → ℕ
  | .imm n => n
  | .dir r => m r
  | .ind r => m (m r)

/-- The accumulator and the registers after a list of instructions without jumps. -/
private def pD_ex : List RAMInstr → ℕ → (ℕ → ℕ) → ℕ × (ℕ → ℕ)
  | .load u :: l, _, m => pD_ex l (pD_val m u) m
  | .add u :: l, a, m => pD_ex l (a + pD_val m u) m
  | .sub u :: l, a, m => pD_ex l (a - pD_val m u) m
  | .store (.dir r) :: l, a, m => pD_ex l a (Function.update m r a)
  | .store (.ind r) :: l, a, m => pD_ex l a (Function.update m (m r) a)
  | _, a, m => (a, m)

/-- No jump and no halt. -/
private def pD_str : RAMInstr → Bool
  | .load _ => true
  | .add _ => true
  | .sub _ => true
  | .store _ => true
  | _ => false

/-- The code `l` is found in `p` from position `q` on. -/
private def pD_at (p : List RAMInstr) (q : ℕ) (l : List RAMInstr) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), p[q + i]? = some l[i]

private theorem pD_at_cons {p : List RAMInstr} {q : ℕ} {i : RAMInstr} {l : List RAMInstr} :
    pD_at p q (i :: l) ↔ p[q]? = some i ∧ pD_at p (q + 1) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun k hk => ?_⟩
    have := h (k + 1) (by simpa using hk)
    rw [show q + 1 + k = q + (k + 1) by omega]
    simpa using this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      have := h k (by simpa using hk)
      rw [show q + 1 + k = q + (k + 1) by omega] at this
      simpa using this

private theorem pD_at_append {p : List RAMInstr} {q : ℕ} {l l' : List RAMInstr} :
    pD_at p q (l ++ l') ↔ pD_at p q l ∧ pD_at p (q + l.length) l' := by
  induction l generalizing q with
  | nil => simp [pD_at]
  | cons i l ih =>
    rw [List.cons_append, pD_at_cons, pD_at_cons, ih, List.length_cons, and_assoc,
      show q + 1 + l.length = q + (l.length + 1) by omega]

private theorem pD_at_self (p : List RAMInstr) : pD_at p 0 p := fun i h => by simp [h]

private theorem pD_exec_add (p : List RAMInstr) (a b : ℕ) (s : RAMState) :
    ramExecN p (a + b) s = ramExecN p b (ramExecN p a s) := by
  rw [ramExecN, Nat.add_comm, Function.iterate_add_apply]; rfl

private theorem pD_exec_succ (p : List RAMInstr) (b : ℕ) (s : RAMState) :
    ramExecN p (b + 1) s = ramExecN p b (ramStep p s) := rfl

private theorem pD_run {p : List RAMInstr} {q : ℕ} {l : List RAMInstr} (h : pD_at p q l)
    (hl : l.all pD_str = true) (a : ℕ) (m : ℕ → ℕ) :
    ramExecN p l.length ⟨q, a, m⟩ = ⟨q + l.length, (pD_ex l a m).1, (pD_ex l a m).2⟩ := by
  induction l generalizing q a m with
  | nil => rfl
  | cons i l ih =>
    rw [pD_at_cons] at h
    rw [List.all_cons, Bool.and_eq_true] at hl
    rw [List.length_cons, pD_exec_succ, show q + (l.length + 1) = q + 1 + l.length by omega]
    cases i with
    | load u => rw [show ramStep p ⟨q, a, m⟩ = ⟨q + 1, pD_val m u, m⟩ by
        cases u <;> simp [ramStep, h.1, ramResolve, pD_val]]; exact ih h.2 hl.2 _ _
    | add u => rw [show ramStep p ⟨q, a, m⟩ = ⟨q + 1, a + pD_val m u, m⟩ by
        cases u <;> simp [ramStep, h.1, ramResolve, pD_val]]; exact ih h.2 hl.2 _ _
    | sub u => rw [show ramStep p ⟨q, a, m⟩ = ⟨q + 1, a - pD_val m u, m⟩ by
        cases u <;> simp [ramStep, h.1, ramResolve, pD_val]]; exact ih h.2 hl.2 _ _
    | store d =>
      cases d with
      | dir r => rw [show ramStep p ⟨q, a, m⟩ = ⟨q + 1, a, Function.update m r a⟩ by
          simp [ramStep, h.1, ramDestIndex]]; exact ih h.2 hl.2 _ _
      | ind r => rw [show ramStep p ⟨q, a, m⟩ = ⟨q + 1, a, Function.update m (m r) a⟩ by
          simp [ramStep, h.1, ramDestIndex]]; exact ih h.2 hl.2 _ _
    | jump r => simp [pD_str] at hl
    | jz r => simp [pD_str] at hl
    | halt => simp [pD_str] at hl

private theorem pD_ex_append {l : List RAMInstr} (hl : l.all pD_str = true) (l' : List RAMInstr)
    (a : ℕ)
    (m : ℕ → ℕ) : pD_ex (l ++ l') a m = pD_ex l' (pD_ex l a m).1 (pD_ex l a m).2 := by
  induction l generalizing a m with
  | nil => simp [pD_ex]
  | cons i l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    cases i with
    | load u => exact ih hl.2 _ _
    | add u => exact ih hl.2 _ _
    | sub u => exact ih hl.2 _ _
    | store d => cases d <;> exact ih hl.2 _ _
    | jump r => simp [pD_str] at hl
    | jz r => simp [pD_str] at hl
    | halt => simp [pD_str] at hl

/-- A block of code that is repeated with a parameter. -/
private theorem pD_unroll (b : ℕ → List RAMInstr) (hb : ∀ k, (b k).all pD_str = true)
    (I : ℕ → (ℕ → ℕ) → Prop) (K : ℕ)
    (hI : ∀ k < K, ∀ a m, I k m → I (k + 1) (pD_ex (b k) a m).2) {a : ℕ} {m : ℕ → ℕ}
    (h0 : I 0 m) : ((List.range K).flatMap b).all pD_str = true ∧
      I K (pD_ex ((List.range K).flatMap b) a m).2 := by
  induction K with
  | zero => exact ⟨rfl, h0⟩
  | succ K ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => hI k (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.all_append, h1, hb]; rfl, ?_⟩
    rw [pD_ex_append h1]
    exact hI K (by omega) _ _ h2

/-! #### The compiler -/

/-- An operand as an addressing mode. -/
private def pD_o : Opd → RAMAddr
  | .v i => .dir i
  | .c n => .imm n

/-- The register of the epoch of the array `j`. -/
private def pD_ep (j : ℕ) : ℕ := if j < 8 then 52 else 53

/-- Put the address of the stamp of cell `a + b` of the array `j` in register `49`, and the
address of its value in register `50`. -/
private def pD_addr (j : ℕ) (a b : Opd) : List RAMInstr :=
  [.load (pD_o a), .add (pD_o b),
    .store (.dir 48), .add (.dir 48), .store (.dir 48), .add (.dir 48),
    .store (.dir 48), .add (.dir 48), .store (.dir 48), .add (.dir 48),
    .store (.dir 48), .add (.dir 48), .store (.dir 48), .add (.dir 48),
    .add (.imm (2 * j)), .add (.dir 51), .store (.dir 49), .add (.imm 1), .store (.dir 50)]

/-- Code of an operation at position `q`. -/
private def pD_op (q : ℕ) : Op → List RAMInstr
  | .mov x a => [.load (pD_o a), .store (.dir x)]
  | .add x a b => [.load (pD_o a), .add (pD_o b), .store (.dir x)]
  | .sub x a b => [.load (pD_o a), .sub (pD_o b), .store (.dir x)]
  | .get x j a b => (pD_addr j a b ++ [.load (.dir (pD_ep j)), .sub (.ind 49)]) ++
      ([.jz (q + 24), .load (.imm 0), .jump (q + 25)] ++ [.load (.ind 50), .store (.dir x)])
  | .put j a b e => pD_addr j a b ++
      [.load (.dir (pD_ep j)), .store (.ind 49), .load (pD_o e), .store (.ind 50)]
  | .raw x a => [.load (pD_o a), .store (.dir 48), .load (.ind 48), .store (.dir x)]
  | .clr => [.load (.dir 53), .add (.imm 1), .store (.dir 53)]

/-- Length of the code of a command. -/
private def pD_len : ArrayCmd → ℕ
  | .op o => (pD_op 0 o).length
  | .seq c d => pD_len c + pD_len d
  | .ite _ c d => 2 + pD_len d + 1 + pD_len c
  | .whl _ c => 2 + pD_len c + 1

/-- Code of a command at position `q`. -/
private def pD_code (q : ℕ) : ArrayCmd → List RAMInstr
  | .op o => pD_op q o
  | .seq c d => pD_code q c ++ pD_code (q + pD_len c) d
  | .ite x c d => [.load (.dir x), .jz (q + 2 + pD_len d + 1)] ++ pD_code (q + 2) d ++
      [.jump (q + 2 + pD_len d + 1 + pD_len c)] ++ pD_code (q + 2 + pD_len d + 1) c
  | .whl x c => [.load (.dir x), .jz (q + 2 + pD_len c + 1)] ++ pD_code (q + 2) c ++ [.jump q]

private theorem pD_code_length (q : ℕ) (c : ArrayCmd) : (pD_code q c).length = pD_len c := by
  induction c generalizing q with
  | op o => cases o <;> rfl
  | seq c d hc hd => simp [pD_code, pD_len, hc, hd]
  | ite x c d hc hd => simp [pD_code, pD_len, hc, hd]; omega
  | whl x c hc => simp [pD_code, pD_len, hc]; omega

/-! #### The memory of the compiled code -/

/-- The registers `m` hold the state `s` on the input `w`. -/
private structure pD_Rel (w : List ℕ) (s : St) (m : ℕ → ℕ) : Prop where
  v : ∀ i < 48, m i = s.v i
  one : m 52 = 1
  ep : 1 ≤ m 53
  lo : 64 ≤ m 51
  len : w.length ≤ m 51
  arr : ∀ j < 32, ∀ i, m (m 51 + 64 * i + 2 * j) ≤ m (pD_ep j) ∧
    s.a j i = if m (m 51 + 64 * i + 2 * j) = m (pD_ep j) then m (m 51 + 64 * i + 2 * j + 1) else 0
  per : ∀ j < 8, ∀ i, m (m 51 + 64 * i + 2 * j + 1) = s.a j i
  raw : ∀ i, 64 ≤ i → i < w.length → m i = w.getD i 0

private theorem pD_ep_cases (j : ℕ) : pD_ep j = 52 ∨ pD_ep j = 53 := by
  unfold pD_ep; split_ifs <;> simp

private theorem pD_val_o {w : List ℕ} {s : St} {m : ℕ → ℕ} (h : pD_Rel w s m) {a : Opd}
    (ha : a.wf = true) : pD_val m (pD_o a) = a.ev s := by
  cases a with
  | v i => exact h.v i (of_decide_eq_true ha)
  | c n => rfl

/-- The registers `48`, `49` and `50` do not matter. -/
private theorem pD_Rel.congr {w : List ℕ} {s : St} {m m' : ℕ → ℕ} (h : pD_Rel w s m)
    (hm : ∀ r, r ≠ 48 → r ≠ 49 → r ≠ 50 → m' r = m r) : pD_Rel w s m' := by
  have hB : m' 51 = m 51 := hm _ (by omega) (by omega) (by omega)
  have hlo := h.lo
  have hE : ∀ j, m' (pD_ep j) = m (pD_ep j) := fun j => by
    rcases pD_ep_cases j with e | e <;> rw [e] <;> exact hm _ (by omega) (by omega) (by omega)
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, fun j hj i => ?_, fun j hj i => ?_, fun i hi hi' => ?_⟩
  · rw [hm i (by omega) (by omega) (by omega)]; exact h.v i hi
  · rw [hm _ (by omega) (by omega) (by omega)]; exact h.one
  · rw [hm _ (by omega) (by omega) (by omega)]; exact h.ep
  · rw [hB]; exact h.lo
  · rw [hB]; exact h.len
  · rw [hB, hE, hm _ (by omega) (by omega) (by omega), hm _ (by omega) (by omega) (by omega)]
    exact h.arr j hj i
  · rw [hB, hm _ (by omega) (by omega) (by omega)]; exact h.per j hj i
  · rw [hm i (by omega) (by omega) (by omega)]; exact h.raw i hi hi'

private theorem pD_Rel.setV {w : List ℕ} {s : St} {m : ℕ → ℕ} (h : pD_Rel w s m) {x : ℕ}
    (hx : x < 48)
    (e : ℕ) : pD_Rel w (s.setV x e) (Function.update m x e) := by
  have hlo := h.lo
  have hm : ∀ r, 48 ≤ r → Function.update m x e r = m r := fun r hr =>
    Function.update_of_ne (by omega) _ _
  have hE : ∀ j, Function.update m x e (pD_ep j) = m (pD_ep j) := fun j => by
    rcases pD_ep_cases j with e | e <;> rw [e] <;> exact hm _ (by omega)
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, fun j hj i => ?_, fun j hj i => ?_, fun i hi hi' => ?_⟩
  · simp only [St.setV, Function.update_apply]
    split_ifs
    · rfl
    · exact h.v i hi
  · rw [hm _ (by omega)]; exact h.one
  · rw [hm _ (by omega)]; exact h.ep
  · rw [hm _ (by omega)]; exact h.lo
  · rw [hm _ (by omega)]; exact h.len
  · rw [hm 51 (by omega), hE, hm _ (by omega), hm _ (by omega)]
    exact h.arr j hj i
  · rw [hm 51 (by omega), hm _ (by omega)]; exact h.per j hj i
  · rw [hm i (by omega)]; exact h.raw i hi hi'

private theorem pD_Rel.setA {w : List ℕ} {s : St} {m : ℕ → ℕ} (h : pD_Rel w s m) {j : ℕ}
    (hj : j < 32)
    (i e : ℕ) : pD_Rel w (s.setA j i e)
      (Function.update (Function.update m (m 51 + 64 * i + 2 * j) (m (pD_ep j)))
        (m 51 + 64 * i + 2 * j + 1) e) := by
  have hlo := h.lo
  have hlen := h.len
  generalize hA : m 51 + 64 * i + 2 * j = A
  set m' := Function.update (Function.update m A (m (pD_ep j))) (A + 1) e with hm'
  have hA1 : m' (A + 1) = e := Function.update_self _ _ _
  have hA0 : m' A = m (pD_ep j) := by
    rw [hm', Function.update_of_ne (by omega), Function.update_self]
  have hm : ∀ r, r ≠ A → r ≠ A + 1 → m' r = m r := fun r h1 h2 => by
    rw [hm', Function.update_of_ne h2, Function.update_of_ne h1]
  have hB : m' 51 = m 51 := hm _ (by omega) (by omega)
  have hE : ∀ j, m' (pD_ep j) = m (pD_ep j) := fun j => by
    rcases pD_ep_cases j with e | e <;> rw [e] <;> exact hm _ (by omega) (by omega)
  have ha : ∀ j' i', (s.setA j i e).a j' i' = if j' = j ∧ i' = i then e else s.a j' i' := by
    intro j' i'
    simp only [St.setA, Function.update_apply]
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i' = i <;> simp [h2]
    · simp [h1]
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, fun j' hj' i' => ?_, fun j' hj' i' => ?_,
    fun i' hi hi' => ?_⟩
  · rw [hm i (by omega) (by omega)]; exact h.v i hi
  · rw [hm _ (by omega) (by omega)]; exact h.one
  · rw [hm _ (by omega) (by omega)]; exact h.ep
  · rw [hB]; exact h.lo
  · rw [hB]; exact h.len
  · rw [hB, hE, ha]
    by_cases hc : j' = j ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := hc
      rw [hA, hA0, hA1]
      simp
    · rw [ite_eq_right hc, hm _ (by omega) (by omega), hm _ (by omega) (by omega)]
      exact h.arr j' hj' i'
  · rw [hB, ha]
    by_cases hc : j' = j ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := hc
      rw [hA, hA1, ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right hc, hm _ (by omega) (by omega)]
      exact h.per j' hj' i'
  · rw [hm i' (by omega) (by omega)]; exact h.raw i' hi hi'

private theorem pD_Rel.clr {w : List ℕ} {s : St} {m : ℕ → ℕ} (h : pD_Rel w s m) :
    pD_Rel w (Op.ev w s .clr) (Function.update m 53 (m 53 + 1)) := by
  have hlo := h.lo
  have hm : ∀ r, r ≠ 53 → Function.update m 53 (m 53 + 1) r = m r := fun r hr =>
    Function.update_of_ne hr _ _
  have h53 : Function.update m 53 (m 53 + 1) 53 = m 53 + 1 := Function.update_self _ _ _
  have hep := h.ep
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, fun j hj i => ?_, fun j hj i => ?_, fun i hi hi' => ?_⟩
  · rw [hm i (by omega)]; exact h.v i hi
  · rw [hm _ (by omega)]; exact h.one
  · rw [h53]; omega
  · rw [hm _ (by omega)]; exact h.lo
  · rw [hm _ (by omega)]; exact h.len
  · rw [hm 51 (by omega), hm (m 51 + 64 * i + 2 * j) (by omega),
      hm (m 51 + 64 * i + 2 * j + 1) (by omega)]
    have := h.arr j hj i
    by_cases hj8 : j < 8
    · have e : pD_ep j = 52 := by simp [pD_ep, hj8]
      rw [e] at this ⊢
      rw [hm 52 (by omega)]
      simpa [Op.ev, show ¬ 8 ≤ j by omega] using this
    · have e : pD_ep j = 53 := by simp [pD_ep, hj8]
      rw [e] at this ⊢
      rw [h53]
      refine ⟨by omega, ?_⟩
      rw [ite_eq_right (by omega)]
      simp [Op.ev, show 8 ≤ j by omega]
  · rw [hm 51 (by omega), hm _ (by omega)]
    simpa [Op.ev, show ¬ 8 ≤ j by omega] using h.per j hj i
  · rw [hm i (by omega)]; exact h.raw i hi hi'

/-! #### Correctness of the compiler -/

private theorem pD_addr_str (j : ℕ) (a b : Opd) : (pD_addr j a b).all pD_str = true := rfl

private theorem pD_addr_ex {w : List ℕ} {s : St} {m : ℕ → ℕ} (h : pD_Rel w s m) (j : ℕ) {a b : Opd}
    (ha : a.wf = true) (hb : b.wf = true) (x : ℕ) :
    (pD_ex (pD_addr j a b) x m).2 49 = m 51 + 64 * (a.ev s + b.ev s) + 2 * j ∧
    (pD_ex (pD_addr j a b) x m).2 50 = m 51 + 64 * (a.ev s + b.ev s) + 2 * j + 1 ∧
    ∀ r, r ≠ 48 → r ≠ 49 → r ≠ 50 → (pD_ex (pD_addr j a b) x m).2 r = m r := by
  simp only [pD_addr, pD_ex, pD_val_o h ha, pD_val_o h hb]
  generalize a.ev s + b.ev s = i
  refine ⟨?_, ?_, fun r h1 h2 h3 => ?_⟩
  · simp [pD_val]; omega
  · simp [pD_val]; omega
  · simp [pD_val, h1, h2, h3]

private theorem pD_op_ok {w : List ℕ} {o : Op} {s : St} (ho : o.wf = true) (hok : o.ok w s)
    {p : List RAMInstr} {q a : ℕ} {m : ℕ → ℕ} (h : pD_Rel w s m) (hp : pD_at p q (pD_op q o)) :
    ∃ N ≤ 30, ∃ a' m', ramExecN p N ⟨q, a, m⟩ = ⟨q + (pD_op 0 o).length, a', m'⟩ ∧
      pD_Rel w (o.ev w s) m' := by
  cases o with
  | mov x e =>
    simp only [Op.wf, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine ⟨2, by omega, _, _, pD_run hp rfl a m, ?_⟩
    simp only [pD_op, pD_ex, pD_val_o h ho.2]
    exact h.setV ho.1 _
  | add x e f =>
    simp only [Op.wf, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine ⟨3, by omega, _, _, pD_run hp rfl a m, ?_⟩
    simp only [pD_op, pD_ex, pD_val_o h ho.1.2, pD_val_o h ho.2]
    exact h.setV ho.1.1 _
  | sub x e f =>
    simp only [Op.wf, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine ⟨3, by omega, _, _, pD_run hp rfl a m, ?_⟩
    simp only [pD_op, pD_ex, pD_val_o h ho.1.2, pD_val_o h ho.2]
    exact h.setV ho.1.1 _
  | get x j e f =>
    simp only [Op.wf, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hx, hj⟩, he⟩, hf⟩ := ho
    obtain ⟨h1, h2, h3⟩ := pD_addr_ex h j he hf a
    have hR := h.congr h3
    simp only [pD_op, pD_at_append (l' := [RAMInstr.jz _, _, _] ++ _)] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [pD_at_append] at hp2
    obtain ⟨hp2, hp3⟩ := hp2
    have r1 := pD_run hp1 (by rw [List.all_append, pD_addr_str]; rfl) a m
    rw [pD_ex_append (pD_addr_str _ _ _)] at r1
    generalize hM : (pD_ex (pD_addr j e f) a m).2 = M at *
    have hB : M 51 = m 51 := h3 _ (by omega) (by omega) (by omega)
    obtain ⟨har1, har2⟩ := hR.arr j hj (e.ev s + f.ev s)
    rw [hB, ← h1] at har1 har2
    rw [show M 49 + 1 = M 50 by rw [h1, h2]] at har2
    simp only [pD_ex, pD_val] at r1
    have hlen : (pD_addr j e f ++ [RAMInstr.load (.dir (pD_ep j)), .sub (.ind 49)]).length = 21 :=
      rfl
    rw [hlen] at r1 hp2 hp3
    rw [pD_at_cons, pD_at_cons, pD_at_cons] at hp2
    obtain ⟨c1, c2, c3, -⟩ := hp2
    change pD_at p (q + 24) _ at hp3
    have hfin : ∀ y, y = s.a j (e.ev s + f.ev s) →
        ramExecN p 1 ⟨q + 25, y, M⟩ = ⟨q + 26, y, Function.update M x y⟩ ∧
        pD_Rel w (Op.ev w s (.get x j e f)) (Function.update M x y) := by
      intro y hy
      have c := (pD_at_cons.1 (pD_at_cons.1 hp3).2).1
      refine ⟨by simp [ramExecN, ramStep, c, ramDestIndex], ?_⟩
      rw [hy]
      exact hR.setV hx _
    by_cases hst : M (M 49) = M (pD_ep j)
    · rw [ite_eq_left hst] at har2
      obtain ⟨g1, g2⟩ := hfin _ har2.symm
      refine ⟨21 + (1 + (1 + 1)), by omega, M (M 50), _, ?_, g2⟩
      rw [pD_exec_add, r1, pD_exec_add, pD_exec_add]
      have e1 : ramExecN p 1 ⟨q + 21, M (pD_ep j) - M (M 49), M⟩ =
          ⟨q + 24, M (pD_ep j) - M (M 49), M⟩ := by
        simp [ramExecN, ramStep, c1, hst]
      have c4 := (pD_at_cons.1 hp3).1
      have e2 : ∀ z, ramExecN p 1 ⟨q + 24, z, M⟩ = ⟨q + 25, M (M 50), M⟩ := fun z => by
        simp [ramExecN, ramStep, c4, ramResolve]
      rw [e1, e2, g1]
      rfl
    · rw [ite_eq_right hst] at har2
      obtain ⟨g1, g2⟩ := hfin _ har2.symm
      refine ⟨21 + (1 + (1 + (1 + 1))), by omega, 0, _, ?_, g2⟩
      rw [pD_exec_add, r1, pD_exec_add, pD_exec_add, pD_exec_add]
      have e1 : ramExecN p 1 ⟨q + 21, M (pD_ep j) - M (M 49), M⟩ =
          ⟨q + 21 + 1, M (pD_ep j) - M (M 49), M⟩ := by
        simp [ramExecN, ramStep, c1, show M (pD_ep j) - M (M 49) ≠ 0 by omega]
      have e2 : ∀ z, ramExecN p 1 ⟨q + 21 + 1, z, M⟩ = ⟨q + 21 + 1 + 1, 0, M⟩ := fun z => by
        simp [ramExecN, ramStep, c2, ramResolve]
      have e3 : ∀ z, ramExecN p 1 ⟨q + 21 + 1 + 1, z, M⟩ = ⟨q + 25, z, M⟩ := fun z => by
        simp [ramExecN, ramStep, c3]
      rw [e1, e2, e3, g1]
      rfl
  | put j e f g =>
    simp only [Op.wf, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hj, he⟩, hf⟩, hg⟩ := ho
    obtain ⟨h1, h2, h3⟩ := pD_addr_ex h j he hf a
    have hR := h.congr h3
    refine ⟨23, by omega, _, _,
      pD_run hp (by rw [pD_op, List.all_append, pD_addr_str]; rfl) a m, ?_⟩
    rw [pD_op, pD_ex_append (pD_addr_str _ _ _)]
    generalize hM : (pD_ex (pD_addr j e f) a m).2 = M at *
    have hB : M 51 = m 51 := h3 _ (by omega) (by omega) (by omega)
    have hlo := h.lo
    have hu : ∀ y, pD_val (Function.update M (M 49) y) (pD_o g) = g.ev s := by
      intro y
      rw [← pD_val_o hR hg]
      cases g with
      | v i =>
        have : i < 48 := of_decide_eq_true hg
        exact Function.update_of_ne (by omega) _ _
      | c n => rfl
    simp only [pD_ex, hu]
    rw [Function.update_of_ne (by omega : 50 ≠ M 49), h2, h1]
    simp only [pD_val]
    rw [← hB]
    exact hR.setA hj _ _
  | raw x e =>
    simp only [Op.wf, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine ⟨4, by omega, _, _, pD_run hp rfl a m, ?_⟩
    have hlen := h.len
    obtain ⟨hk1, hk2⟩ : 64 ≤ e.ev s ∧ e.ev s < w.length := hok
    simp only [pD_op, pD_ex, pD_val_o h ho.2]
    have hv : pD_val (Function.update m 48 (e.ev s)) (.ind 48) = w.getD (e.ev s) 0 := by
      simp only [pD_val, Function.update_self]
      rw [Function.update_of_ne (by omega)]
      exact h.raw _ hk1 hk2
    rw [hv]
    exact pD_Rel.setV (h.congr fun r h1 _ _ => Function.update_of_ne h1 _ _) ho.1 _
  | clr =>
    refine ⟨3, by omega, _, _, pD_run hp rfl a m, ?_⟩
    exact h.clr

private theorem pD_cmd_ok {w : List ℕ} {c : ArrayCmd} {s s' : St} {k : ℕ} (hb : Big w c s k s')
    (hc : c.wf = true) {p : List RAMInstr} {q a : ℕ} {m : ℕ → ℕ} (h : pD_Rel w s m)
    (hp : pD_at p q (pD_code q c)) :
    ∃ N ≤ 30 * k, ∃ a' m', ramExecN p N ⟨q, a, m⟩ = ⟨q + pD_len c, a', m'⟩ ∧
      pD_Rel w s' m' := by
  induction hb generalizing q a m with
  | op ho => exact pD_op_ok hc ho h hp
  | @seq c d s s' s'' k k' _ _ ih ih' =>
    simp only [ArrayCmd.wf, Bool.and_eq_true] at hc
    rw [pD_code, pD_at_append, pD_code_length] at hp
    obtain ⟨N, hN, a1, m1, e1, h1⟩ := ih hc.1 (a := a) h hp.1
    obtain ⟨N', hN', a2, m2, e2, h2⟩ := ih' hc.2 (a := a1) h1 hp.2
    exact ⟨N + N', by omega, a2, m2, by rw [pD_exec_add, e1, e2, pD_len, Nat.add_assoc], h2⟩
  | @ite0 x c d s s' k hx _ ih =>
    simp only [ArrayCmd.wf, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [pD_code, pD_at_append, pD_at_cons, pD_code_length, List.length_append,
      List.length_cons, List.length_nil] at hp
    obtain ⟨⟨⟨⟨c1, c2, -⟩, -⟩, -⟩, hp⟩ := hp
    have hv : m x = 0 := by rw [h.v x hc.1.1, hx]
    obtain ⟨N, hN, a1, m1, e1, h1⟩ := ih hc.1.2 (q := q + 2 + pD_len d + 1) (a := m x) h
      (by simpa [Nat.add_assoc] using hp)
    refine ⟨1 + (1 + N), by omega, a1, m1, ?_, h1⟩
    rw [pD_exec_add, pD_exec_add]
    have g1 : ramExecN p 1 ⟨q, a, m⟩ = ⟨q + 1, m x, m⟩ := by
      simp [ramExecN, ramStep, c1, ramResolve]
    have g2 : ramExecN p 1 ⟨q + 1, m x, m⟩ = ⟨q + 2 + pD_len d + 1, m x, m⟩ := by
      simp [ramExecN, ramStep, c2, hv]
    rw [g1, g2, e1, pD_len]
    simp only [Nat.add_assoc]
  | @ite1 x c d s s' k hx _ ih =>
    simp only [ArrayCmd.wf, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [pD_code, pD_at_append, pD_at_cons, pD_code_length, List.length_append,
      List.length_cons, List.length_nil] at hp
    obtain ⟨⟨⟨⟨c1, c2, -⟩, hp⟩, c3, -⟩, -⟩ := hp
    have hv : m x ≠ 0 := by rw [h.v x hc.1.1]; exact hx
    obtain ⟨N, hN, a1, m1, e1, h1⟩ := ih hc.2 (q := q + 2) (a := m x) h hp
    refine ⟨1 + (1 + (N + 1)), by omega, a1, m1, ?_, h1⟩
    rw [pD_exec_add, pD_exec_add, pD_exec_add]
    have g1 : ramExecN p 1 ⟨q, a, m⟩ = ⟨q + 1, m x, m⟩ := by
      simp [ramExecN, ramStep, c1, ramResolve]
    have g2 : ramExecN p 1 ⟨q + 1, m x, m⟩ = ⟨q + 2, m x, m⟩ := by
      simp [ramExecN, ramStep, c2, hv]
    have c3' : p[q + 2 + pD_len d]? = some (.jump (q + 2 + pD_len d + 1 + pD_len c)) := by
      rw [← c3]; congr 1; omega
    have g3 : ramExecN p 1 ⟨q + 2 + pD_len d, a1, m1⟩ =
        ⟨q + 2 + pD_len d + 1 + pD_len c, a1, m1⟩ := by
      simp [ramExecN, ramStep, c3']
    rw [g1, g2, e1, g3, pD_len]
    simp only [Nat.add_assoc]
  | @whl0 x c s hx =>
    simp only [ArrayCmd.wf, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [pD_code, pD_at_append, pD_at_cons] at hp
    obtain ⟨⟨⟨c1, c2, -⟩, -⟩, -⟩ := hp
    have hv : m x = 0 := by rw [h.v x hc.1, hx]
    refine ⟨1 + 1, by omega, m x, m, ?_, h⟩
    rw [pD_exec_add]
    have g1 : ramExecN p 1 ⟨q, a, m⟩ = ⟨q + 1, m x, m⟩ := by
      simp [ramExecN, ramStep, c1, ramResolve]
    rw [g1]
    simp [ramExecN, ramStep, c2, hv, pD_len, Nat.add_assoc]
  | @whl1 x c s s' s'' k k' hx _ _ ih ih' =>
    have hp0 := hp
    have hc0 := hc
    simp only [ArrayCmd.wf, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [pD_code, pD_at_append, pD_at_cons, pD_code_length, List.length_append,
      List.length_cons, List.length_nil] at hp
    obtain ⟨⟨⟨c1, c2, -⟩, hp⟩, c3, -⟩ := hp
    have hv : m x ≠ 0 := by rw [h.v x hc.1]; exact hx
    obtain ⟨N, hN, a1, m1, e1, h1⟩ := ih hc.2 (q := q + 2) (a := m x) h hp
    obtain ⟨N', hN', a2, m2, e2, h2⟩ := ih' hc0 (a := a1) h1 hp0
    refine ⟨1 + (1 + (N + (1 + N'))), by omega, a2, m2, ?_, h2⟩
    rw [pD_exec_add, pD_exec_add, pD_exec_add, pD_exec_add]
    have g1 : ramExecN p 1 ⟨q, a, m⟩ = ⟨q + 1, m x, m⟩ := by
      simp [ramExecN, ramStep, c1, ramResolve]
    have g2 : ramExecN p 1 ⟨q + 1, m x, m⟩ = ⟨q + 2, m x, m⟩ := by
      simp [ramExecN, ramStep, c2, hv]
    have c3' : p[q + 2 + pD_len c]? = some (.jump q) := by
      rw [← c3]; congr 1; omega
    have g3 : ramExecN p 1 ⟨q + 2 + pD_len c, a1, m1⟩ = ⟨q, a1, m1⟩ := by
      simp [ramExecN, ramStep, c3']
    rw [g1, g2, e1, g3, e2]

/-! #### Prologue -/

/-- Register `4` becomes `4 * t + 64`, register `2` becomes `n`. -/
private def pD_pre : List RAMInstr :=
  [.load (.dir 1), .add (.dir 1), .add (.dir 1), .add (.dir 1), .add (.imm 64), .store (.dir 4),
    .load (.dir 0), .store (.dir 2)]

/-- Double register `4` as often as register `2` says. -/
private def pD_lp (q : ℕ) : List RAMInstr :=
  [.load (.dir 2), .jz (q + 8), .sub (.imm 1), .store (.dir 2), .load (.dir 4), .add (.dir 4),
    .store (.dir 4), .jump q]

/-- The input word `k`, for `k < 64`: the words `2` and `4` are known. -/
private def pD_sv (k : ℕ) : RAMAddr := if k = 2 then .imm 0 else if k = 4 then .imm 1 else .dir k

/-- Save the input word `k` in the array `0`. -/
private def pD_sb (k : ℕ) : List RAMInstr :=
  [.load (.dir 4), .add (.imm (64 * k)), .store (.dir 2), .load (.imm 1), .store (.ind 2),
    .load (.dir 4), .add (.imm (64 * k + 1)), .store (.dir 2), .load (pD_sv k), .store (.ind 2)]

/-- Set the registers of the compiler. -/
private def pD_fin : List RAMInstr :=
  [.load (.dir 4), .store (.dir 51), .load (.imm 1), .store (.dir 52), .store (.dir 53)]

/-- Variable `k` becomes zero. -/
private def pD_zb (k : ℕ) : List RAMInstr := [.load (.imm 0), .store (.dir k)]

private def pD_pro (q : ℕ) : List RAMInstr :=
  pD_pre ++ (pD_lp (q + 8) ++
    ((List.range 64).flatMap pD_sb ++ (pD_fin ++ (List.range 48).flatMap pD_zb)))

private theorem pD_lp_ok {p : List RAMInstr} {q : ℕ} (hp : pD_at p q (pD_lp q)) (k : ℕ) (a : ℕ)
    (m : ℕ → ℕ) (hk : m 2 = k) :
    ∃ a' m', ramExecN p (8 * k + 2) ⟨q, a, m⟩ = ⟨q + 8, a', m'⟩ ∧ m' 2 = 0 ∧
      m' 4 = 2 ^ k * m 4 ∧ ∀ r, r ≠ 2 → r ≠ 4 → m' r = m r := by
  induction k generalizing a m with
  | zero =>
    simp only [pD_lp, pD_at_cons] at hp
    refine ⟨0, m, ?_, hk, by simp, fun _ _ _ => rfl⟩
    simp [ramExecN, ramStep, hp, hk, ramResolve]
  | succ k ih =>
    have hp0 := hp
    simp only [pD_lp, pD_at_cons, Nat.add_assoc, Nat.reduceAdd] at hp
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, -⟩ := hp
    set m1 := Function.update (Function.update m 2 k) 4 (m 4 + m 4) with hm1
    have e1 : ramExecN p 8 ⟨q, a, m⟩ = ⟨q, m 4 + m 4, m1⟩ := by
      simp [ramExecN, ramStep, c0, c1, c2, c3, c4, c5, c6, c7, hk, ramResolve, ramDestIndex, hm1,
        Nat.add_assoc]
    obtain ⟨a', m', e2, h1, h2, h3⟩ := ih (m 4 + m 4) m1 (by simp [hm1])
    refine ⟨a', m', ?_, h1, ?_, fun r hr hr' => ?_⟩
    · rw [show 8 * (k + 1) + 2 = 8 + (8 * k + 2) by omega, pD_exec_add, e1, e2]
    · rw [h2, hm1, Function.update_self, pow_succ]; ring
    · rw [h3 r hr hr', hm1, Function.update_of_ne hr', Function.update_of_ne hr]

private theorem pD_sav_ok {W m : ℕ → ℕ} {B : ℕ} (hB : m 4 = B) (hB' : 64 ≤ B)
    (hW : ∀ i < 64, i ≠ 2 → i ≠ 4 → m i = W i) (h2 : W 2 = 0) (h4 : W 4 = 1) (a : ℕ) :
    ((List.range 64).flatMap pD_sb).all pD_str = true ∧
    ∃ m', (pD_ex ((List.range 64).flatMap pD_sb) a m).2 = m' ∧
      (∀ i < 64, m' (B + 64 * i) = 1 ∧ m' (B + 64 * i + 1) = W i) ∧ m' 4 = B ∧
      ∀ r ≥ 64, (∀ i < 64, r ≠ B + 64 * i ∧ r ≠ B + 64 * i + 1) → m' r = m r := by
  have key := pD_unroll pD_sb (fun _ => rfl) (fun k M => (∀ r < 64, r ≠ 2 → M r = m r) ∧
    (∀ i < k, M (B + 64 * i) = 1 ∧ M (B + 64 * i + 1) = W i) ∧
    ∀ r ≥ 64, (∀ i < k, r ≠ B + 64 * i ∧ r ≠ B + 64 * i + 1) → M r = m r) 64
    (fun k hk a M ⟨i1, i2, i3⟩ => by
      have hM4 : M 4 = B := by rw [i1 4 (by omega) (by omega), hB]
      have hsv : pD_val (Function.update (Function.update (Function.update M 2 (B + 64 * k))
          (B + 64 * k) 1) 2 (B + (64 * k + 1))) (pD_sv k) = W k := by
        unfold pD_sv
        by_cases k2 : k = 2
        · rw [ite_eq_left k2, k2, h2]; rfl
        by_cases k4 : k = 4
        · rw [ite_eq_right k2, ite_eq_left k4, k4, h4]; rfl
        rw [ite_eq_right k2, ite_eq_right k4, pD_val, Function.update_of_ne k2,
          Function.update_of_ne (by omega), Function.update_of_ne k2, i1 k hk k2, hW k hk k2 k4]
      have e : (pD_ex (pD_sb k) a M).2 = Function.update (Function.update (Function.update
          (Function.update M 2 (B + 64 * k)) (B + 64 * k) 1) 2 (B + (64 * k + 1)))
          (B + (64 * k + 1)) (W k) := by
        simp only [pD_sb, pD_ex]
        rw [← hsv]
        simp only [pD_val, hM4, Function.update_self, Function.update_of_ne (show 4 ≠ 2 by omega),
          Function.update_of_ne (show 4 ≠ B + 64 * k by omega)]
      rw [e]
      refine ⟨fun r hr hr2 => ?_, fun i hi => ?_, fun r hr hr' => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hr2,
          Function.update_of_ne (by omega), Function.update_of_ne hr2, i1 r hr hr2]
      · by_cases hik : i = k
        · subst hik
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          · rw [show B + 64 * i + 1 = B + (64 * i + 1) by omega, Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact i2 i (by omega)
      · have := hr' k (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact i3 r hr fun i hi => hr' i (by omega))
    (a := a) (m := m) ⟨fun _ _ _ => rfl, fun i hi => by omega, fun _ _ _ => rfl⟩
  exact ⟨key.1, _, rfl, key.2.2.1, by rw [key.2.1 4 (by omega) (by omega), hB], key.2.2.2⟩

private theorem pD_zer_ok (m : ℕ → ℕ) (a : ℕ) :
    ((List.range 48).flatMap pD_zb).all pD_str = true ∧
    (∀ r < 48, (pD_ex ((List.range 48).flatMap pD_zb) a m).2 r = 0) ∧
      ∀ r ≥ 48, (pD_ex ((List.range 48).flatMap pD_zb) a m).2 r = m r :=
  pD_unroll pD_zb (fun _ => rfl) (fun k M => (∀ r < k, M r = 0) ∧ ∀ r ≥ 48, M r = m r) 48
    (fun k hk a M ⟨i1, i2⟩ => by
      simp only [pD_zb, pD_ex, pD_val]
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · by_cases h : r = k
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]; exact i1 r (by omega)
      · rw [Function.update_of_ne (by omega)]; exact i2 r hr)
    ⟨fun r hr => by omega, fun _ _ => rfl⟩

private theorem pD_flat_len (b : ℕ → List RAMInstr) (c K : ℕ) (hb : ∀ k, (b k).length = c) :
    ((List.range K).flatMap b).length = K * c := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hb]
    ring

private theorem pD_sb_len : ((List.range 64).flatMap pD_sb).length = 640 :=
  pD_flat_len pD_sb 10 64 fun _ => rfl

private theorem pD_zb_len : ((List.range 48).flatMap pD_zb).length = 96 :=
  pD_flat_len pD_zb 2 48 fun _ => rfl

private theorem pD_pro_len (q : ℕ) : (pD_pro q).length = 757 := by
  have h1 : pD_pre.length = 8 := rfl
  have h2 : (pD_lp (q + 8)).length = 8 := rfl
  have h3 : pD_fin.length = 5 := rfl
  simp only [pD_pro, List.length_append, pD_sb_len, pD_zb_len, h1, h2, h3]

private theorem pD_pro_ok {p : List RAMInstr} {q : ℕ} (hp : pD_at p q (pD_pro q)) {n t ka : ℕ}
    {r' : List ℕ} (hr : (1 :: r').length ≤ 3 * n * t) (a : ℕ) :
    ∃ N ≤ 8 * n + 1000, ∃ a' m',
      ramExecN p N ⟨q, a, fun i => (n :: t :: 0 :: ka :: 1 :: r').getD i 0⟩ = ⟨q + 757, a', m'⟩ ∧
      pD_Rel (n :: t :: 0 :: ka :: 1 :: r') (St.start (n :: t :: 0 :: ka :: 1 :: r')) m' := by
  set w := n :: t :: 0 :: ka :: 1 :: r' with hw
  have hwl : w.length ≤ 3 * n * t + 4 := by simp [hw] at hr ⊢; omega
  set W : ℕ → ℕ := fun i => w.getD i 0 with hWd
  simp only [pD_pro, pD_at_append] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have hlp : (pD_lp (q + 8)).length = 8 := rfl
  have hpl : pD_pre.length = 8 := rfl
  rw [hpl] at hp2
  rw [hpl, hlp] at hp3
  rw [← pD_at_append, ← pD_at_append] at hp3
  have r1 := pD_run hp1 rfl a W
  set m1 := (pD_ex pD_pre a W).2 with hm1
  have m12 : m1 2 = n := by simp [hm1, pD_pre, pD_ex, pD_val, hWd, hw]
  have m14 : m1 4 = 4 * t + 64 := by simp [hm1, pD_pre, pD_ex, pD_val, hWd, hw]; omega
  have m1r : ∀ r, r ≠ 2 → r ≠ 4 → m1 r = W r := fun r h2 h4 => by
    simp only [hm1, pD_pre, pD_ex]
    rw [Function.update_of_ne h2, Function.update_of_ne h4]
  obtain ⟨a2, m2, r2, m22, m24, m2r⟩ := pD_lp_ok hp2 n (pD_ex pD_pre a W).1 m1 m12
  set B := m2 4 with hBd
  have hB1 : 64 ≤ B ∧ w.length ≤ B := by
    have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2 : (n + 1) * (4 * t + 64) ≤ 2 ^ n * (4 * t + 64) := Nat.mul_le_mul_right _ h1
    have h3 : (n + 1) * (4 * t + 64) = 4 * (n * t) + 64 * n + 4 * t + 64 := by ring
    rw [Nat.mul_assoc] at hwl
    rw [m24, m14]
    omega
  obtain ⟨s1, m3, e3, m3a, m34, m3r⟩ := pD_sav_ok (W := W) (m := m2) (B := B) rfl hB1.1
    (fun i hi h2 h4 => by rw [m2r i h2 h4, m1r i h2 h4]) rfl rfl a2
  set a3 := (pD_ex ((List.range 64).flatMap pD_sb) a2 m2).1 with ha3
  set m4 := (pD_ex pD_fin a3 m3).2 with hm4
  have m451 : m4 51 = B := by simp [hm4, pD_fin, pD_ex, pD_val, m34]
  have m452 : m4 52 = 1 := by simp [hm4, pD_fin, pD_ex, pD_val]
  have m453 : m4 53 = 1 := by simp [hm4, pD_fin, pD_ex, pD_val]
  have m4r : ∀ r ≥ 64, m4 r = m3 r := fun r hr => by
    simp only [hm4, pD_fin, pD_ex]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  obtain ⟨z1, z2, z3⟩ := pD_zer_ok m4 (pD_ex pD_fin a3 m3).1
  set l := (List.range 64).flatMap pD_sb ++ (pD_fin ++ (List.range 48).flatMap pD_zb) with hl
  have hls : l.all pD_str = true := by rw [hl, List.all_append, s1, List.all_append, z1]; rfl
  have r3 := pD_run hp3 hls a2 m2
  have hll : l.length = 741 := by
    have h3 : pD_fin.length = 5 := rfl
    simp only [hl, List.length_append, pD_sb_len, pD_zb_len, h3]
  have he : (pD_ex l a2 m2).2 = (pD_ex ((List.range 48).flatMap pD_zb) (pD_ex pD_fin a3 m3).1
      m4).2 := by
    rw [hl, pD_ex_append s1, e3, pD_ex_append (l := pD_fin) rfl]
  rw [he] at r3
  set m5 := (pD_ex ((List.range 48).flatMap pD_zb) (pD_ex pD_fin a3 m3).1 m4).2 with hm5
  refine ⟨8 + (8 * n + 2 + 741), by omega, (pD_ex l a2 m2).1, m5, ?_, ?_⟩
  · rw [pD_exec_add, show ramExecN p 8 ⟨q, a, W⟩ = ⟨q + 8, (pD_ex pD_pre a W).1, m1⟩ from r1,
      pD_exec_add, r2, ← hll, r3, hll]
  · have m551 : m5 51 = B := by rw [z3 51 (by omega), m451]
    have hhi : ∀ r ≥ 64, m5 r = m3 r := fun r hr => by rw [z3 r (by omega), m4r r hr]
    have h0 : ∀ r ≥ B, (∀ i < 64, r ≠ B + 64 * i ∧ r ≠ B + 64 * i + 1) → m5 r = 0 := by
      intro r hr hi
      rw [hhi r (by omega), m3r r (by omega) hi, m2r r (by omega) (by omega),
        m1r r (by omega) (by omega)]
      exact List.getD_eq_default _ _ (by omega)
    have hst : ∀ j < 32, ∀ i, m5 (B + 64 * i + 2 * j) = if j = 0 ∧ i < 64 then 1 else 0 := by
      intro j hj i
      split_ifs with hc
      · obtain ⟨rfl, hi⟩ := hc
        rw [Nat.mul_zero, Nat.add_zero, hhi _ (by omega), (m3a i hi).1]
      · exact h0 _ (by omega) fun i' hi' => by omega
    have hvl : ∀ j < 32, ∀ i, m5 (B + 64 * i + 2 * j + 1) = (St.start w).a j i := by
      intro j hj i
      change _ = if j = 0 ∧ i < 64 then w.getD i 0 else 0
      by_cases hc : j = 0 ∧ i < 64
      · rw [ite_eq_left hc]
        obtain ⟨rfl, hi⟩ := hc
        rw [Nat.mul_zero, Nat.add_zero, hhi _ (by omega), (m3a i hi).2]
      · rw [ite_eq_right hc]
        exact h0 _ (by omega) fun i' hi' => by omega
    have hE : ∀ j, m5 (pD_ep j) = 1 := fun j => by
      rcases pD_ep_cases j with e | e <;> rw [e, z3 _ (by omega)]
      · exact m452
      · exact m453
    refine ⟨fun i hi => z2 i hi, by rw [z3 52 (by omega), m452], by rw [z3 53 (by omega), m453],
      by rw [m551]; exact hB1.1, by rw [m551]; exact hB1.2, fun j hj i => ?_, fun j hj i => ?_,
      fun i hi hi' => ?_⟩
    · rw [m551, hE, hst j hj, hvl j hj]
      rw [show (St.start w).a j i = if j = 0 ∧ i < 64 then w.getD i 0 else 0 from rfl]
      by_cases hc : j = 0 ∧ i < 64 <;> simp [hc]
    · rw [m551]; exact hvl j (by omega) i
    · rw [hhi i hi, m3r i hi fun j hj => by omega, m2r i (by omega) (by omega),
        m1r i (by omega) (by omega)]

/-! #### Epilogue -/

/-- Register `63` gets an address `B + 64 * (L + 64) + 4` behind all cells that are needed. -/
private def pD_e1 : List RAMInstr :=
  [.load (.dir 1), .add (.imm 64), .store (.dir 48), .add (.dir 48), .store (.dir 48),
    .add (.dir 48), .store (.dir 48), .add (.dir 48), .store (.dir 48), .add (.dir 48),
    .store (.dir 48), .add (.dir 48), .store (.dir 48), .add (.dir 48), .add (.dir 51),
    .add (.imm 4), .store (.dir 63)]

/-- Hold the output word `k` back, behind register `63`. -/
private def pD_hb (k : ℕ) : List RAMInstr :=
  [.load (.dir 51), .add (.imm (64 * k + 3)), .store (.dir 62), .load (.ind 62), .store (.dir 61),
    .load (.dir 63), .add (.imm k), .store (.dir 62), .load (.dir 61), .store (.ind 62)]

/-- Registers of the copy loop: the number of words, the target and the source. -/
private def pD_e2 : List RAMInstr :=
  [.load (.dir 1), .sub (.imm 63), .store (.dir 60), .load (.imm 64), .store (.dir 61),
    .load (.dir 51), .add (.imm 4099), .store (.dir 62)]

/-- Copy the output words from `64` on. -/
private def pD_cp (q : ℕ) : List RAMInstr :=
  [.load (.dir 60), .jz (q + 13), .sub (.imm 1), .store (.dir 60), .load (.ind 62),
    .store (.ind 61), .load (.dir 61), .add (.imm 1), .store (.dir 61), .load (.dir 62),
    .add (.imm 64), .store (.dir 62), .jump q]

/-- Bring the output word `k` back. -/
private def pD_bb (k : ℕ) : List RAMInstr :=
  [.load (.ind 63), .store (.dir k), .load (.dir 63), .add (.imm 1), .store (.dir 63)]

private def pD_e3 : List RAMInstr := [.load (.ind 63), .store (.dir 63), .load (.imm 1)]

private def pD_epi (q : ℕ) : List RAMInstr :=
  [.load (.dir 0), .jz (q + 3), .jump (q + 4), .halt] ++
    ((pD_e1 ++ ((List.range 64).flatMap pD_hb ++ pD_e2)) ++ (pD_cp (q + 669) ++
      (((List.range 63).flatMap pD_bb ++ pD_e3) ++ [.halt])))

private theorem pD_hb_len : ((List.range 64).flatMap pD_hb).length = 640 :=
  pD_flat_len pD_hb 10 64 fun _ => rfl

private theorem pD_bb_len : ((List.range 63).flatMap pD_bb).length = 315 :=
  pD_flat_len pD_bb 5 63 fun _ => rfl

private theorem pD_hb_ok {m O : ℕ → ℕ} {B Z : ℕ} (hB : m 51 = B) (hZ : m 63 = Z) (hB' : 64 ≤ B)
    (hZ' : B + 4099 ≤ Z) (hO : ∀ i < 64, m (B + 64 * i + 3) = O i) (a : ℕ) :
    ((List.range 64).flatMap pD_hb).all pD_str = true ∧
    (∀ r < Z, r ≠ 61 → r ≠ 62 → (pD_ex ((List.range 64).flatMap pD_hb) a m).2 r = m r) ∧
      ∀ i < 64, (pD_ex ((List.range 64).flatMap pD_hb) a m).2 (Z + i) = O i :=
  pD_unroll pD_hb (fun _ => rfl) (fun k M => (∀ r < Z, r ≠ 61 → r ≠ 62 → M r = m r) ∧
    ∀ i < k, M (Z + i) = O i) 64
    (fun k hk a M ⟨i1, i2⟩ => by
      have h51 : M 51 = B := by rw [i1 _ (by omega) (by omega) (by omega), hB]
      have h63 : M 63 = Z := by rw [i1 _ (by omega) (by omega) (by omega), hZ]
      have hv : M (B + (64 * k + 3)) = O k := by
        rw [i1 _ (by omega) (by omega) (by omega), ← hO k hk, Nat.add_assoc]
      have e : (pD_ex (pD_hb k) a M).2 = Function.update (Function.update (Function.update
          (Function.update M 62 (B + (64 * k + 3))) 61 (O k)) 62 (Z + k)) (Z + k) (O k) := by
        simp only [pD_hb, pD_ex, pD_val, h51, Function.update_self,
          Function.update_of_ne (show 63 ≠ 61 by omega),
          Function.update_of_ne (show 63 ≠ 62 by omega),
          Function.update_of_ne (show 61 ≠ 62 by omega), h63,
          Function.update_of_ne (show B + (64 * k + 3) ≠ 62 by omega), hv]
      rw [e]
      refine ⟨fun r hr h1 h2 => ?_, fun i hi => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne h2,
          Function.update_of_ne h1, Function.update_of_ne h2, i1 r hr h1 h2]
      · by_cases hik : i = k
        · rw [hik, Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact i2 i (by omega))
    ⟨fun _ _ _ _ => rfl, fun i hi => by omega⟩

private theorem pD_cp_ok {p : List RAMInstr} {q : ℕ} (hp : pD_at p q (pD_cp q)) {O : ℕ → ℕ}
    {B Z L : ℕ} (hB : 64 ≤ B) (hZ : L < Z) (d : ℕ) (a i : ℕ) (m : ℕ → ℕ) (h60 : m 60 = d)
    (h61 : m 61 = i) (h62 : m 62 = B + 64 * i + 3) (h63 : m 63 = Z) (hi : 64 ≤ i)
    (hd : d = L + 1 - i) (hs : ∀ j, i ≤ j → j ≤ L → m (B + 64 * j + 3) = O j)
    (hc : ∀ j < 64, m (Z + j) = O j) (hdone : ∀ j, 64 ≤ j → j < i → j ≤ L → m j = O j) :
    ∃ a' m', ramExecN p (13 * d + 2) ⟨q, a, m⟩ = ⟨q + 13, a', m'⟩ ∧ m' 63 = Z ∧
      (∀ j < 64, m' (Z + j) = O j) ∧ ∀ j, 64 ≤ j → j ≤ L → m' j = O j := by
  induction d generalizing a i m with
  | zero =>
    simp only [pD_cp, pD_at_cons] at hp
    refine ⟨0, m, ?_, h63, hc, fun j hj hj' => hdone j hj (by omega) hj'⟩
    simp [ramExecN, ramStep, hp, h60, ramResolve]
  | succ d ih =>
    have hp0 := hp
    simp only [pD_cp, pD_at_cons, Nat.add_assoc, Nat.reduceAdd] at hp
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, -⟩ := hp
    have hv : m (B + (64 * i + 3)) = O i := by
      rw [← Nat.add_assoc]; exact hs i le_rfl (by omega)
    set m1 := Function.update (Function.update (Function.update (Function.update m 60 d) i (O i))
      61 (i + 1)) 62 (B + (64 * i + (3 + 64))) with hm1
    have n1 : ¬ B + (64 * i + 3) = 60 := by omega
    have n2 : ¬ 61 = i := by omega
    have n3 : ¬ 62 = i := by omega
    have e1 : ramExecN p 13 ⟨q, a, m⟩ = ⟨q, B + (64 * i + (3 + 64)), m1⟩ := by
      simp [ramExecN, ramStep, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, h60, h61,
        h62, ramResolve, ramDestIndex, hm1, Nat.add_assoc, hv, n1, n2, n3]
    have hne : ∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ i → m1 r = m r := fun r a1 a2 a3 a4 => by
      rw [hm1, Function.update_of_ne a3, Function.update_of_ne a2, Function.update_of_ne a4,
        Function.update_of_ne a1]
    obtain ⟨a', m', e2, g⟩ := ih (B + (64 * i + (3 + 64))) (i + 1) m1
      (by rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self])
      (by rw [hm1, Function.update_of_ne (by omega), Function.update_self])
      (by rw [hm1, Function.update_self]; omega)
      (by rw [hne _ (by omega) (by omega) (by omega) (by omega), h63]) (by omega) (by omega)
      (fun j h1 h2 => by
        rw [hne _ (by omega) (by omega) (by omega) (by omega)]; exact hs j (by omega) h2)
      (fun j hj => by
        rw [hne _ (by omega) (by omega) (by omega) (by omega)]; exact hc j hj)
      (fun j h1 h2 h3 => by
        by_cases hj : j = i
        · rw [hj, hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · rw [hne _ (by omega) (by omega) (by omega) hj]; exact hdone j h1 (by omega) h3)
    refine ⟨a', m', ?_, g⟩
    rw [show 13 * (d + 1) + 2 = 13 + (13 * d + 2) by omega, pD_exec_add, e1, e2]

private theorem pD_bb_ok {m O : ℕ → ℕ} {Z : ℕ} (hZ : m 63 = Z) (hZ' : 128 ≤ Z)
    (hO : ∀ i < 64, m (Z + i) = O i) (a : ℕ) :
    ((List.range 63).flatMap pD_bb).all pD_str = true ∧
    ((pD_ex ((List.range 63).flatMap pD_bb) a m).2 63 = Z + 63 ∧
      (∀ i < 63, (pD_ex ((List.range 63).flatMap pD_bb) a m).2 i = O i) ∧
      ∀ r ≥ 64, (pD_ex ((List.range 63).flatMap pD_bb) a m).2 r = m r) :=
  pD_unroll pD_bb (fun _ => rfl) (fun k M => M 63 = Z + k ∧ (∀ i < k, M i = O i) ∧
    ∀ r ≥ 64, M r = m r) 63
    (fun k hk a M ⟨i1, i2, i3⟩ => by
      have e : (pD_ex (pD_bb k) a M).2 =
          Function.update (Function.update M k (O k)) 63 (Z + k + 1) := by
        simp only [pD_bb, pD_ex, pD_val, i1, Function.update_of_ne (show 63 ≠ k by omega)]
        rw [i3 _ (by omega), hO k (by omega)]
      rw [e]
      refine ⟨by rw [Function.update_self, Nat.add_assoc], fun i hi => ?_, fun r hr => ?_⟩
      · rw [Function.update_of_ne (by omega)]
        by_cases hik : i = k
        · rw [hik, Function.update_self]
        · rw [Function.update_of_ne hik]; exact i2 i (by omega)
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact i3 r hr)
    ⟨by simp [hZ], fun i hi => by omega, fun _ _ => rfl⟩

private theorem pD_epi_ok {p : List RAMInstr} {q : ℕ} (hp : pD_at p q (pD_epi q)) {w : List ℕ}
    {s : St}
    {m : ℕ → ℕ} (h : pD_Rel w s m) (a : ℕ) :
    ∃ N ≤ 13 * s.v 1 + 1100, p.length ≤ (ramExecN p N ⟨q, a, m⟩).pc ∧
      (s.v 0 = 0 → (ramExecN p N ⟨q, a, m⟩).acc = 0) ∧
      (s.v 0 ≠ 0 → (ramExecN p N ⟨q, a, m⟩).acc = 1 ∧
        ∀ i ≤ s.v 1, (ramExecN p N ⟨q, a, m⟩).regs i = s.a 1 i) := by
  have h0 : m 0 = s.v 0 := h.v 0 (by omega)
  have h1 : m 1 = s.v 1 := h.v 1 (by omega)
  have hB := h.lo
  have hO : ∀ i, m (m 51 + 64 * i + 3) = s.a 1 i := fun i => h.per 1 (by omega) i
  rw [pD_epi, pD_at_append] at hp
  obtain ⟨hp1, hp2⟩ := hp
  simp only [pD_at_cons, Nat.add_assoc, Nat.reduceAdd] at hp1
  obtain ⟨c0, c1, c2, c3, -⟩ := hp1
  change pD_at p (q + 4) _ at hp2
  by_cases hv : s.v 0 = 0
  · refine ⟨3, by omega, ?_⟩
    simp [ramExecN, ramStep, c0, c1, c3, h0, hv, ramResolve]
  generalize hL : s.v 1 = L at *
  generalize hBd : m 51 = B at *
  generalize hOd : s.a 1 = O at *
  rw [pD_at_append] at hp2
  obtain ⟨hp2, hp3⟩ := hp2
  have r0 : ramExecN p 3 ⟨q, a, m⟩ = ⟨q + 4, m 0, m⟩ := by
    simp [ramExecN, ramStep, c0, c1, c2, h0, hv, ramResolve]
  -- the straight part
  set m1 := (pD_ex pD_e1 (m 0) m).2 with hm1
  have m163 : m1 63 = B + 64 * (L + 64) + 4 := by
    simp [hm1, pD_e1, pD_ex, pD_val, h1, hBd]; omega
  have m1r : ∀ r, r ≠ 48 → r ≠ 63 → m1 r = m r := fun r h2 h4 => by
    simp only [hm1, pD_e1, pD_ex]
    simp only [Function.update_of_ne h2, Function.update_of_ne h4]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = B + 64 * (L + 64) + 4 := ⟨_, rfl⟩
  rw [← hZ] at m163
  obtain ⟨s2, m2a, m2b⟩ := pD_hb_ok (m := m1) (O := O) (B := B) (Z := Z)
    (by rw [m1r _ (by omega) (by omega), hBd]) m163 hB (by omega)
    (fun i hi => by rw [m1r _ (by omega) (by omega)]; exact hO i) (pD_ex pD_e1 (m 0) m).1
  set a2 := (pD_ex ((List.range 64).flatMap pD_hb) (pD_ex pD_e1 (m 0) m).1 m1).1 with ha2
  set m2 := (pD_ex ((List.range 64).flatMap pD_hb) (pD_ex pD_e1 (m 0) m).1 m1).2 with hm2
  have m2r : ∀ r < Z, r ≠ 48 → r ≠ 61 → r ≠ 62 → r ≠ 63 → m2 r = m r := fun r a1 a2 a3 a4 a5 => by
    rw [m2a r a1 a3 a4, m1r r a2 a5]
  set m3 := (pD_ex pD_e2 a2 m2).2 with hm3
  have m21 : m2 1 = L := by
    rw [m2r _ (by omega) (by omega) (by omega) (by omega) (by omega), h1]
  have m251 : m2 51 = B := by
    rw [m2r _ (by omega) (by omega) (by omega) (by omega) (by omega), hBd]
  have m360 : m3 60 = L - 63 := by simp [hm3, pD_e2, pD_ex, pD_val, m21]
  have m361 : m3 61 = 64 := by simp [hm3, pD_e2, pD_ex, pD_val]
  have m362 : m3 62 = B + 64 * 64 + 3 := by simp [hm3, pD_e2, pD_ex, pD_val, m251]
  have m3r : ∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → m3 r = m2 r := fun r a1 a2 a3 => by
    simp only [hm3, pD_e2, pD_ex]
    rw [Function.update_of_ne a3, Function.update_of_ne a2, Function.update_of_ne a1]
  set l := pD_e1 ++ ((List.range 64).flatMap pD_hb ++ pD_e2) with hl
  have hls : l.all pD_str = true := by rw [hl, List.all_append, List.all_append, s2]; rfl
  have hll : l.length = 665 := by
    have g1 : pD_e1.length = 17 := rfl
    have g2 : pD_e2.length = 8 := rfl
    simp only [hl, List.length_append, pD_hb_len, g1, g2]
  have r1 := pD_run hp2 hls (m 0) m
  have he : (pD_ex l (m 0) m).2 = m3 := by
    rw [hl, pD_ex_append (l := pD_e1) rfl, pD_ex_append s2]
  rw [he, hll] at r1
  -- the loop
  rw [hll, pD_at_append] at hp3
  obtain ⟨hp3, hp4⟩ := hp3
  obtain ⟨a4, m4, r2, m463, m4a, m4b⟩ := pD_cp_ok (p := p) (q := q + 669) hp3 (O := O) (B := B)
    (Z := Z) (L := L) hB (by omega) (L - 63) (pD_ex l (m 0) m).1 64 m3 m360 m361 m362
    (by rw [m3r _ (by omega) (by omega) (by omega), m2a _ (by omega) (by omega) (by omega), m163])
    le_rfl (by omega)
    (fun j h2 h3 => by
      rw [m3r _ (by omega) (by omega) (by omega),
        m2r _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hO j)
    (fun j hj => by rw [m3r _ (by omega) (by omega) (by omega)]; exact m2b j hj)
    (fun j h2 h3 => by omega)
  -- the words that were held back
  obtain ⟨s5, m563, m5a, m5b⟩ := pD_bb_ok m463 (by omega) m4a a4
  set a5 := (pD_ex ((List.range 63).flatMap pD_bb) a4 m4).1 with ha5
  set m5 := (pD_ex ((List.range 63).flatMap pD_bb) a4 m4).2 with hm5
  change pD_at p (q + 669 + 13) _ at hp4
  rw [pD_at_append] at hp4
  obtain ⟨hp4, hp5⟩ := hp4
  set l' := (List.range 63).flatMap pD_bb ++ pD_e3 with hl'
  have hls' : l'.all pD_str = true := by rw [hl', List.all_append, s5]; rfl
  have hll' : l'.length = 318 := by
    have g1 : pD_e3.length = 3 := rfl
    simp only [hl', List.length_append, pD_bb_len, g1]
  have r3 := pD_run hp4 hls' a4 m4
  have he' : pD_ex l' a4 m4 = (1, Function.update m5 63 (O 63)) := by
    rw [hl', pD_ex_append s5]
    simp only [pD_e3, pD_ex, pD_val]
    rw [← hm5, m563, m5b _ (by omega), m4a 63 (by omega)]
  rw [he', hll'] at r3
  rw [hll', pD_at_cons] at hp5
  have r4 : ramExecN p (3 + (665 + (13 * (L - 63) + 2 + (318 + 1)))) ⟨q, a, m⟩ =
      ⟨p.length, 1, Function.update m5 63 (O 63)⟩ := by
    rw [pD_exec_add, r0, pD_exec_add, r1, pD_exec_add, show q + 4 + 665 = q + 669 by omega, r2,
      pD_exec_add, r3]
    simp [ramExecN, ramStep, hp5.1]
  refine ⟨_, ?_, by rw [r4], fun e => absurd e hv, fun _ => ⟨by rw [r4], fun i hi => ?_⟩⟩
  · omega
  · rw [r4]
    change Function.update m5 63 (O 63) i = O i
    by_cases h63 : i = 63
    · rw [h63, Function.update_self]
    · rw [Function.update_of_ne h63]
      by_cases hi' : i < 63
      · exact m5a i hi'
      · rw [m5b i (by omega)]; exact m4b i (by omega) hi

/-! #### The whole program -/

/-- Reject negative parameters; answer for one taxon. -/
private def pD_head : List RAMInstr :=
  [.load (.dir 2), .jz 4, .load (.imm 0), .halt, .load (.dir 0), .sub (.imm 1), .jz 8, .jump 20,
    .load (.imm 7), .store (.dir 0), .load (.imm 0), .store (.dir 1), .store (.dir 2),
    .store (.dir 4), .store (.dir 5), .store (.dir 7), .load (.imm 1), .store (.dir 3),
    .store (.dir 6), .halt]

private def pD_prog (c : ArrayCmd) : List RAMInstr :=
  pD_head ++ (pD_pro 20 ++ (pD_code 777 c ++ pD_epi (777 + pD_len c)))

/-- In the intermediate language, variable `0` holds the answer and variable `1` the output
length; on acceptance the halted RAM sets `acc = 1` and copies the output to `regs 0..v 1` (for
`n = 1`, `acc = 1` and `Outputs [0, 0, 1, 0, 0, 1, 0]`, so `regs 0 = 7`). The prologue rejects
negative parameters (`sg ≠ 0`) and handles one taxon directly. -/
private theorem pD_ram (c : ArrayCmd) (hc : c.wf = true) :
    ∃ (prog : List RAMInstr) (C : ℕ), 0 < C ∧
      ∀ (n t sg ka : ℕ) (rest : List ℕ), 0 < n → (2 ≤ n → ∃ r', rest = 1 :: r') →
        rest.length ≤ 3 * n * t →
        (sg ≠ 0 ∨ n = 1 → ∃ steps ≤ C,
          let s := ramExecN prog steps (ramInit (n :: t :: sg :: ka :: rest))
          prog.length ≤ s.pc ∧ (sg ≠ 0 → s.acc = 0) ∧
            (sg = 0 → s.acc = 1 ∧ Outputs s [0, 0, 1, 0, 0, 1, 0])) ∧
        (sg = 0 → 2 ≤ n → ∀ (M : ℕ) (s' : St),
          Big (n :: t :: sg :: ka :: rest) c (St.start (n :: t :: sg :: ka :: rest)) M s' →
          ∃ steps ≤ C * (M + n + s'.v 1 + 1),
            let s := ramExecN prog steps (ramInit (n :: t :: sg :: ka :: rest))
            prog.length ≤ s.pc ∧ (s'.v 0 = 0 → s.acc = 0) ∧
              (s'.v 0 ≠ 0 → s.acc = 1 ∧ ∀ i ≤ s'.v 1, s.regs i = s'.a 1 i)) := by
  have hp := pD_at_self (pD_prog c)
  generalize hprog : pD_prog c = p at hp
  have hp' : pD_at p 0 (pD_prog c) := by rw [hprog]; exact hp
  rw [pD_prog, pD_at_append] at hp'
  obtain ⟨hh, hp1⟩ := hp'
  change pD_at p (0 + 20) _ at hp1
  rw [Nat.zero_add, pD_at_append, pD_pro_len, pD_at_append, pD_code_length] at hp1
  obtain ⟨hp1, hp2, hp3⟩ := hp1
  simp only [pD_head, pD_at_cons, Nat.zero_add, Nat.reduceAdd] at hh
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    -⟩ := hh
  refine ⟨p, 2200, by omega, fun n t sg ka rest hn hr hlen => ⟨fun hs => ?_, fun hsg hn2 M s' hb =>
    ?_⟩⟩
  · by_cases hsg : sg = 0
    · obtain rfl : n = 1 := hs.resolve_left (by omega)
      subst hsg
      have e : ramExecN p 17 (ramInit (1 :: t :: 0 :: ka :: rest)) = ⟨p.length, 1,
          Function.update (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update
              (fun i => (1 :: t :: 0 :: ka :: rest).getD i 0) 0 7) 1 0) 2 0) 4 0) 5 0) 7 0) 3 1)
              6 1⟩ := by
        simp [ramExecN, ramStep, c0, c1, c4, c5, c6, c8, c9, c10, c11, c12, c13, c14, c15, c16,
          c17, c18, c19, ramInit, ramResolve, ramDestIndex]
      refine ⟨17, by omega, ?_⟩
      rw [e]
      refine ⟨le_rfl, fun h => absurd rfl h, fun _ => ⟨rfl, rfl, fun i => ?_⟩⟩
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => rfl
    · refine ⟨4, by omega, ?_⟩
      simp [ramExecN, ramStep, c0, c1, c2, c3, ramInit, ramResolve, hsg]
  · subst hsg
    obtain ⟨r', rfl⟩ := hr hn2
    have e0 : ramExecN p 6 (ramInit (n :: t :: 0 :: ka :: 1 :: r')) =
        ⟨20, n - 1, fun i => (n :: t :: 0 :: ka :: 1 :: r').getD i 0⟩ := by
      simp [ramExecN, ramStep, c0, c1, c4, c5, c6, c7, ramInit, ramResolve,
        show n - 1 ≠ 0 by omega]
    obtain ⟨N1, hN1, a1, m1, e1, h1⟩ := pD_pro_ok hp1 hlen (n - 1)
    obtain ⟨N2, hN2, a2, m2, e2, h2⟩ := pD_cmd_ok hb hc (a := a1) h1 hp2
    obtain ⟨N3, hN3, h3⟩ := pD_epi_ok hp3 h2 a2
    refine ⟨6 + (N1 + (N2 + N3)), by omega, ?_⟩
    simp only [pD_exec_add, e0, e1]
    rw [e2]
    exact h3

end Compiler

section Program

/-! ### The program -/

/-- Sequence of commands. -/
private def cs : List ArrayCmd → ArrayCmd
  | [] => .op (.mov 47 (.c 0))
  | [c] => c
  | c :: l => .seq c (cs l)

/-! Variables -/
private abbrev vAns := 0
private abbrev vL := 1
private abbrev vN := 2
private abbrev vT := 3
private abbrev vK := 4
private abbrev vF := 5
private abbrev vH := 6
private abbrev vPS := 7
private abbrev vPC := 8
private abbrev vNR := 9
private abbrev vAL := 10
private abbrev vQH := 11
private abbrev vQT := 12
private abbrev vNP := 13
private abbrev vNC := 14
private abbrev vIP := 15
private abbrev vSP := 16
private abbrev vG := 17
private abbrev vY := 18
private abbrev vA := 19
private abbrev vX := 20
private abbrev vI := 21
private abbrev vPP := 22
private abbrev vPN := 23
private abbrev vT0 := 24
private abbrev vT1 := 25
private abbrev vT2 := 26
private abbrev vT3 := 27
private abbrev vT4 := 28
private abbrev vT5 := 29
private abbrev vT6 := 30
private abbrev vW := 31
private abbrev vD := 32
private abbrev vJ := 33
private abbrev vH1 := 34
private abbrev vCP := 35
private abbrev vFD := 36
private abbrev vGO := 37
private abbrev vNV := 38
private abbrev vNA := 39

/-! Arrays. Those below `8` survive `clr`. -/
private abbrev aINP := 0
private abbrev aOUT := 1
private abbrev aROW := 2
private abbrev aFR := 3
private abbrev aFP := 4
private abbrev aFL := 5
private abbrev aFC := 6
private abbrev aFS := 7
private abbrev aPAR := 8
private abbrev aWT := 9
private abbrev aNX := 10
private abbrev aREM := 11
private abbrev aDEG := 12
private abbrev aSM := 13
private abbrev aFB := 14
private abbrev aEN := 15
private abbrev aRX := 16
private abbrev aRY := 17
private abbrev aRC := 18
private abbrev aRH := 19
private abbrev aQ := 20
private abbrev aSTK := 21
private abbrev aCU := 22
private abbrev aRT := 23

private abbrev skp : ArrayCmd := .op (.mov 47 (.c 0))
private abbrev mov (x : ℕ) (a : Opd) : ArrayCmd := .op (.mov x a)
private abbrev add (x : ℕ) (a b : Opd) : ArrayCmd := .op (.add x a b)
private abbrev sub (x : ℕ) (a b : Opd) : ArrayCmd := .op (.sub x a b)
private abbrev get (x j : ℕ) (a b : Opd) : ArrayCmd := .op (.get x j a b)
private abbrev put (j : ℕ) (a b e : Opd) : ArrayCmd := .op (.put j a b e)

/-- `A_j[a] := A_j[a] + e` -/
private def incA (j : ℕ) (a e : Opd) : ArrayCmd :=
  cs [get vT4 j a (.c 0), add vT4 (.v vT4) e, put j a (.c 0) (.v vT4)]
/-- `A_j[a] := A_j[a] - e` -/
private def decA (j : ℕ) (a e : Opd) : ArrayCmd :=
  cs [get vT4 j a (.c 0), sub vT4 (.v vT4) e, put j a (.c 0) (.v vT4)]

/-- `vT3 :=` the record of `{vA, vY}`, opened if there is none. -/
private def openC : ArrayCmd := cs [
  get vT1 aROW (.v vA) (.c 0),
  get vT2 aROW (.v vY) (.c 0),
  get vT3 aEN (.v vT1) (.v vY),
  .ite vT3 (cs [
    add vNR (.v vNR) (.c 1),
    mov vT3 (.v vNR),
    put aEN (.v vT1) (.v vY) (.v vT3),
    put aEN (.v vT2) (.v vA) (.v vT3),
    put aRX (.v vT3) (.c 0) (.v vA),
    put aRY (.v vT3) (.c 0) (.v vY),
    incA aDEG (.v vA) (.c 1),
    incA aDEG (.v vY) (.c 1),
    incA aSM (.v vA) (.v vT3),
    incA aSM (.v vY) (.v vT3),
    add vAL (.v vAL) (.c 1)]) skp]

/-- `R.form` at the node `vG` with the taxa `vA` and `vY`. -/
private def formC : ArrayCmd := cs [
  openC,
  incA aRC (.v vT3) (.c 1),
  get vT4 aRH (.v vT3) (.c 0),
  put aNX (.v vG) (.c 0) (.v vT4),
  put aRH (.v vT3) (.c 0) (.v vG),
  put aQ (.v vQT) (.c 0) (.v vA),
  put aQ (.v vQT) (.c 1) (.v vY),
  add vQT (.v vQT) (.c 2)]

/-- `R.arrive` at the node `vG` with the taxon `vY`. -/
private def arriveC : ArrayCmd :=
  .ite vG skp (cs [
    get vT0 aWT (.v vG) (.c 0),
    .ite vT0
      (cs [add vT1 (.v vY) (.c 1), put aWT (.v vG) (.c 0) (.v vT1)])
      (cs [sub vA (.v vT0) (.c 1), formC])])

/-- `x :=` the input word `i`. -/
private def rdC (x i : ℕ) : ArrayCmd := cs [
  sub vT6 (.v i) (.c 63),
  .ite vT6 (get x aINP (.v i) (.c 0)) (.op (.raw x (.v i)))]

private def parseBody : ArrayCmd := cs [
  get vG aSTK (.v vSP) (.c 0),
  sub vSP (.v vSP) (.c 1),
  rdC vW vIP,
  .ite vW
    (cs [add vT5 (.v vIP) (.c 1), rdC vY vT5, add vIP (.v vIP) (.c 2), arriveC])
    (cs [put aPAR (.v vIP) (.c 0) (.v vG),
      put aSTK (.v vSP) (.c 1) (.v vIP),
      put aSTK (.v vSP) (.c 2) (.v vIP),
      add vSP (.v vSP) (.c 2),
      add vIP (.v vIP) (.c 1)])]

/-- `R.parseF` on the whole input. -/
private def parseC : ArrayCmd := cs [mov vIP (.c 4), mov vSP (.v vT), .whl vSP parseBody]

/-- `R.close` for the record `vI` of `{vX, vY}`. -/
private def closeC : ArrayCmd := cs [
  incA aFB (.v vX) (.c 1),
  put aOUT (.v vNP) (.c 0) (.v vX),
  put aOUT (.v vNP) (.c 1) (.v vY),
  add vNP (.v vNP) (.c 2),
  add vNC (.v vNC) (.c 1),
  get vT1 aRC (.v vI) (.c 0),
  incA aREM (.v vX) (.v vT1),
  decA aDEG (.v vX) (.c 1),
  decA aDEG (.v vY) (.c 1),
  decA aSM (.v vX) (.v vI),
  decA aSM (.v vY) (.v vI),
  get vT1 aROW (.v vX) (.c 0),
  put aEN (.v vT1) (.v vY) (.c 0),
  get vT1 aROW (.v vY) (.c 0),
  put aEN (.v vT1) (.v vX) (.c 0),
  sub vAL (.v vAL) (.c 1),
  get vPP aRH (.v vI) (.c 0),
  put aRC (.v vI) (.c 0) (.c 0),
  put aRH (.v vI) (.c 0) (.c 0)]

private def liftC : ArrayCmd := .whl vPP (cs [
  get vPN aNX (.v vPP) (.c 0),
  get vG aPAR (.v vPP) (.c 0),
  arriveC,
  mov vPP (.v vPN)])

/-- `R.pick` for the record `vI` of `{vX, vY}`. -/
private def pickC : ArrayCmd := cs [closeC, liftC,
  put aQ (.v vQT) (.c 0) (.v vX), add vQT (.v vQT) (.c 1)]

/-- Pick the pairs of the prefix: `vPC` pairs that start at `vPS` in `aFR`. -/
private def preC : ArrayCmd := .whl vPC (cs [
  get vX aFR (.v vPS) (.c 0),
  get vY aFR (.v vPS) (.c 1),
  get vT1 aROW (.v vX) (.c 0),
  get vI aEN (.v vT1) (.v vY),
  pickC,
  add vPS (.v vPS) (.c 2),
  sub vPC (.v vPC) (.c 1)])

/-- `R.check` for the taxon `vX`, already taken from the queue. -/
private def checkC : ArrayCmd := cs [
  get vT0 aDEG (.v vX) (.c 0),
  .ite vT0 skp (cs [
    sub vT0 (.v vT0) (.c 1),
    .ite vT0 (cs [
      get vI aSM (.v vX) (.c 0),
      get vT1 aRC (.v vI) (.c 0),
      get vT2 aREM (.v vX) (.c 0),
      add vT1 (.v vT1) (.v vT2),
      sub vT1 (.v vT) (.v vT1),
      .ite vT1 (cs [
        get vT1 aRX (.v vI) (.c 0),
        get vT2 aRY (.v vI) (.c 0),
        add vT1 (.v vT1) (.v vT2),
        sub vY (.v vT1) (.v vX),
        get vT1 aFB (.v vY) (.c 0),
        .ite vT1 pickC skp]) skp]) skp])]

/-- Empty the queue. -/
private def drainC : ArrayCmd := cs [
  sub vD (.v vQT) (.v vQH),
  .whl vD (cs [
    get vX aQ (.v vQH) (.c 0),
    add vQH (.v vQH) (.c 1),
    checkC,
    sub vD (.v vQT) (.v vQH)])]

/-- One run: read the trees, pick the pairs of the prefix, then all safe pairs. -/
private def runC : ArrayCmd := cs [
  .op .clr, mov vNR (.c 0), mov vAL (.c 0), mov vQH (.c 0), mov vQT (.c 0), mov vNP (.c 3),
  mov vNC (.c 0), parseC, preC, drainC]

/-- Write a candidate `(a, b)` if `b` is not a first entry. -/
private def candC (a b : ℕ) : ArrayCmd := cs [
  get vT1 aFB (.v b) (.c 0),
  .ite vT1 (cs [
    add vT2 (.v a) (.c 1),
    put aFR (.v vF) (.c 0) (.v vT2),
    put aFR (.v vF) (.c 1) (.v b),
    add vF (.v vF) (.c 2)]) skp]

/-- Open a new frame: the pairs of this run, a slot for one more pair, and the candidates, each
as `x + 1, y`, with a zero word at the end. -/
private def expandC : ArrayCmd := cs [
  put aFP (.v vH) (.c 0) (.v vF),
  mov vJ (.c 3),
  sub vD (.v vNP) (.v vJ),
  .whl vD (cs [
    get vT0 aOUT (.v vJ) (.c 0),
    put aFR (.v vF) (.c 0) (.v vT0),
    add vF (.v vF) (.c 1),
    add vJ (.v vJ) (.c 1),
    sub vD (.v vNP) (.v vJ)]),
  add vT0 (.v vNC) (.c 1),
  put aFL (.v vH) (.c 0) (.v vT0),
  put aFS (.v vH) (.c 0) (.v vF),
  add vF (.v vF) (.c 2),
  put aFC (.v vH) (.c 0) (.v vF),
  mov vJ (.v vNR),
  .whl vJ (cs [
    get vT0 aRC (.v vJ) (.c 0),
    .ite vT0 skp (cs [
      get vX aRX (.v vJ) (.c 0),
      get vY aRY (.v vJ) (.c 0),
      candC vX vY,
      candC vY vX]),
    sub vJ (.v vJ) (.c 1)]),
  add vF (.v vF) (.c 1),
  add vH (.v vH) (.c 1)]

/-- Find the next prefix to run; `vGO` is `0` if there is none. -/
private def nextC : ArrayCmd := cs [
  mov vGO (.c 0),
  mov vFD (.v vH),
  .whl vFD (cs [
    sub vH1 (.v vH) (.c 1),
    get vCP aFC (.v vH1) (.c 0),
    get vX aFR (.v vCP) (.c 0),
    .ite vX
      (cs [mov vH (.v vH1), mov vFD (.v vH)])
      (cs [
        get vY aFR (.v vCP) (.c 1),
        sub vX (.v vX) (.c 1),
        add vCP (.v vCP) (.c 2),
        put aFC (.v vH1) (.c 0) (.v vCP),
        get vPS aFP (.v vH1) (.c 0),
        get vPC aFL (.v vH1) (.c 0),
        get vT0 aFS (.v vH1) (.c 0),
        put aFR (.v vT0) (.c 0) (.v vX),
        put aFR (.v vT0) (.c 1) (.v vY),
        mov vGO (.c 1),
        mov vFD (.c 0)])])]

/-- Write the network of the sequence behind it. -/
private def netC : ArrayCmd := cs [
  mov vNV (.v vN),
  mov vNA (.c 0),
  add vW (.v vNP) (.c 3),
  mov vJ (.c 3),
  sub vD (.v vNP) (.v vJ),
  .whl vD (cs [
    get vX aOUT (.v vJ) (.c 0),
    get vY aOUT (.v vJ) (.c 1),
    get vT0 aCU (.v vX) (.c 0),
    .ite vT0 (mov vT0 (.v vX)) skp,
    get vT3 aCU (.v vY) (.c 0),
    .ite vT3 (mov vT3 (.v vY)) skp,
    get vT1 aFB (.v vX) (.c 0),
    sub vT1 (.v vT1) (.c 1),
    .ite vT1 skp (cs [
      get vT2 aRT (.v vX) (.c 0),
      .ite vT2 (cs [
        mov vT2 (.v vNV),
        add vNV (.v vNV) (.c 1),
        put aRT (.v vX) (.c 0) (.v vT2),
        put aOUT (.v vW) (.c 0) (.v vT2),
        put aOUT (.v vW) (.c 1) (.v vT0),
        add vW (.v vW) (.c 2),
        add vNA (.v vNA) (.c 1)]) skp,
      mov vT0 (.v vT2)]),
    put aOUT (.v vW) (.c 0) (.v vNV),
    put aOUT (.v vW) (.c 1) (.v vT3),
    put aOUT (.v vW) (.c 2) (.v vNV),
    put aOUT (.v vW) (.c 3) (.v vT0),
    add vW (.v vW) (.c 4),
    add vNA (.v vNA) (.c 2),
    put aCU (.v vY) (.c 0) (.v vNV),
    add vNV (.v vNV) (.c 1),
    add vJ (.v vJ) (.c 2),
    sub vD (.v vNP) (.v vJ)])]

/-- Write the other output words. -/
private def outC : ArrayCmd := cs [
  put aOUT (.c 1) (.c 0) (.v vNC),
  sub vT0 (.v vNP) (.c 1),
  get vT0 aOUT (.v vT0) (.c 0),
  put aOUT (.c 2) (.c 0) (.v vT0),
  put aOUT (.v vNP) (.c 0) (.v vNV),
  sub vT0 (.v vNV) (.c 1),
  put aOUT (.v vNP) (.c 1) (.v vT0),
  put aOUT (.v vNP) (.c 2) (.v vNA),
  put aOUT (.v vW) (.c 0) (.v vN),
  add vW (.v vW) (.c 1),
  mov vJ (.c 0),
  sub vD (.v vN) (.v vJ),
  .whl vD (cs [
    put aOUT (.v vW) (.c 0) (.v vJ),
    add vW (.v vW) (.c 1),
    add vJ (.v vJ) (.c 1),
    sub vD (.v vN) (.v vJ)]),
  sub vL (.v vW) (.c 1),
  put aOUT (.c 0) (.c 0) (.v vL)]

/-- Read the header and write the table of the multiples of `n`. -/
private def headC : ArrayCmd := cs [
  get vN aINP (.c 0) (.c 0),
  get vT aINP (.c 1) (.c 0),
  get vK aINP (.c 3) (.c 0),
  mov vJ (.v vN),
  mov vD (.c 0),
  mov vT0 (.c 0),
  .whl vJ (cs [
    put aROW (.v vD) (.c 0) (.v vT0),
    add vT0 (.v vT0) (.v vN),
    add vD (.v vD) (.c 1),
    sub vJ (.v vJ) (.c 1)])]

/-- One node of the search. -/
private def nodeC : ArrayCmd := cs [
  runC,
  .ite vAL
    (cs [mov vAns (.c 1), mov vGO (.c 0)])
    (cs [
      sub vD (.v vK) (.v vH),
      add vT0 (.v vK) (.v vK),
      add vT0 (.v vT0) (.v vT0),
      sub vT1 (.v vAL) (.v vT0),
      .ite vD skp (.ite vT1 expandC skp),
      nextC])]

private def mainC : ArrayCmd := cs [
  headC,
  mov vGO (.c 1),
  .whl vGO nodeC,
  .ite vAns (mov vL (.c 0)) (cs [netC, outC])]

private theorem mainC_wf : mainC.wf = true := by decide

end Program

section Memory

/-! ### Relations between the memory and the pure objects -/

/-- The list that starts at `h` with the successor function `nx` is `l`. -/
private def Linked (nx : ℕ → ℕ) : ℕ → List ℕ → Prop
  | h, [] => h = 0
  | h, p :: l => h = p ∧ p ≠ 0 ∧ Linked nx (nx p) l

/-- The array holds the pairs of `P` from position `b` on. -/
private def PairsAt (f : ℕ → ℕ) (b : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (h : i < P.length), f (b + 2 * i) = P[i].1 ∧ f (b + 2 * i + 1) = P[i].2

/-- The memory `s` holds the state `r` of a run. -/
private structure Sim (n : ℕ) (r : RunState) (s : St) : Prop where
  nr : s.v vNR = r.nr
  al : s.v vAL = r.al
  np : s.v vNP = 3 + 2 * r.P.length
  nc : s.v vNC = r.P.length
  par : s.a aPAR = r.par
  wt : s.a aWT = r.wt
  rem : s.a aREM = r.rem
  deg : s.a aDEG = r.deg
  sm : s.a aSM = r.sm
  fb : s.a aFB = r.fb
  en : ∀ x < n, ∀ y < n, s.a aEN (x * n + y) = r.en x y
  rx : s.a aRX = r.rx
  ry : s.a aRY = r.ry
  rc : ∀ i, s.a aRC i = (r.rl i).length
  rl : ∀ i, Linked (s.a aNX) (s.a aRH i) (r.rl i)
  qt : s.v vQT = s.v vQH + r.q.length
  q : ∀ (i : ℕ) (h : i < r.q.length), s.a aQ (s.v vQH + i) = r.q[i]
  P : PairsAt (s.a aOUT) 3 r.P

/-- What never changes after `headC`. -/
private structure Ctx (w : List ℕ) (n t k : ℕ) (s : St) : Prop where
  hn : s.v vN = n
  ht : s.v vT = t
  hk : s.v vK = k
  inp : ∀ i < KR, s.a aINP i = w.getD i 0
  row : ∀ x < n, s.a aROW x = x * n

/-- The prefix `pl` of the next run is in place. -/
private def Pre (pl : List (ℕ × ℕ)) (s : St) : Prop :=
  s.v vPC = pl.length ∧ PairsAt (s.a aFR) (s.v vPS) pl

/-- `P'` comes from `P` by safe picks. -/
private inductive SafeExt (Ts : List (PlaneTree ℕ)) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) → Prop where
  | refl : SafeExt Ts P P
  | step {P' : List (ℕ × ℕ)} {x y : ℕ} (h : SafeExt Ts P P')
      (hc : TrivialCherry (redL P' Ts) x y) (hy : y ∉ forbidden P') :
      SafeExt Ts P (P' ++ [(x, y)])

/-- A frame of the search: the pairs of a run and the candidates that are left. -/
private structure Frame where
  P : List (ℕ × ℕ)
  C : List (ℕ × ℕ)

/-- Frame number `h` lies in the part `[lo, hi)` of `aFR`. -/
private structure FrameAt (s : St) (h lo hi : ℕ) (f : Frame) : Prop where
  fp : lo ≤ s.a aFP h
  fl : s.a aFL h = f.P.length + 1
  fs : s.a aFS h = s.a aFP h + 2 * f.P.length
  fc : s.a aFS h + 2 ≤ s.a aFC h
  hi : s.a aFC h + 2 * f.C.length + 1 ≤ hi
  P : PairsAt (s.a aFR) (s.a aFP h) f.P
  C : ∀ (i : ℕ) (hi : i < f.C.length), s.a aFR (s.a aFC h + 2 * i) = f.C[i].1 + 1 ∧
    s.a aFR (s.a aFC h + 2 * i + 1) = f.C[i].2
  z : s.a aFR (s.a aFC h + 2 * f.C.length) = 0

/-- The frames, the top one first, lie below `hi`. -/
private def StackAt (s : St) : ℕ → List Frame → Prop
  | _, [] => True
  | hi, f :: fs => ∃ lo, FrameAt s fs.length lo hi f ∧ StackAt s lo fs

private structure Stack (s : St) (fs : List Frame) : Prop where
  h : s.v vH = fs.length
  at_ : StackAt s (s.v vF) fs
  z : ∀ i ≥ s.v vF, s.a aFR i = 0

/-- The candidates of a run, in the order in which `expandC` writes them. -/
private def candL (r : RunState) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 =>
      (if r.rl (i + 1) = [] then [] else
        (if r.fb (r.ry (i + 1)) = 0 then [(r.rx (i + 1), r.ry (i + 1))] else []) ++
        (if r.fb (r.rx (i + 1)) = 0 then [(r.ry (i + 1), r.rx (i + 1))] else [])) ++ candL r i

/-- The next prefix to run, and the frames after it is taken. -/
private def nextF : List Frame → List Frame × Option (List (ℕ × ℕ))
  | [] => ([], none)
  | ⟨_, []⟩ :: fs => nextF fs
  | ⟨P, c :: C⟩ :: fs => (⟨P, C⟩ :: fs, some (P ++ [c]))

end Memory

section Frames

/-! ### Header, frames and output -/

/-- Evaluate the reads and writes of a straight-line step. -/
local macro "pH_ev" : tactic => `(tactic|
  simp only [Op.ev, Opd.ev, St.setV, St.setA, Function.update_apply, vAns, vL, vN, vT, vK, vF, vH,
    vPS, vPC, vNR, vAL, vQH, vQT, vNP, vNC, vIP, vSP, vG, vY, vA, vX, vI, vPP, vPN, vT0, vT1, vT2,
    vT3, vT4, vT5, vT6, vW, vD, vJ, vH1, vCP, vFD, vGO, vNV, vNA, aINP, aOUT, aROW, aFR, aFP, aFL,
    aFC, aFS, aPAR, aWT, aNX, aREM, aDEG, aSM, aFB, aEN, aRX, aRY, aRC, aRH, aQ, aSTK, aCU, aRT,
    Nat.reduceEqDiff, reduceIte, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one,
    OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, Nat.add_zero])

/-- The same as `pH_ev`, at a hypothesis. -/
local macro "pH_eva" h:ident : tactic => `(tactic|
  simp only [Op.ev, Opd.ev, St.setV, St.setA, Function.update_apply, vAns, vL, vN, vT, vK, vF, vH,
    vPS, vPC, vNR, vAL, vQH, vQT, vNP, vNC, vIP, vSP, vG, vY, vA, vX, vI, vPP, vPN, vT0, vT1, vT2,
    vT3, vT4, vT5, vT6, vW, vD, vJ, vH1, vCP, vFD, vGO, vNV, vNA, aINP, aOUT, aROW, aFR, aFP, aFL,
    aFC, aFS, aPAR, aWT, aNX, aREM, aDEG, aSM, aFB, aEN, aRX, aRY, aRC, aRH, aQ, aSTK, aCU, aRT,
    Nat.reduceEqDiff, reduceIte, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one,
    OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, Nat.add_zero] at $h:ident)

/-- One operation of a sequence. -/
local macro "pH_op" : tactic => `(tactic| (refine WP.seq (WP.op trivial ?_); pH_ev))
/-- The last operation of a sequence. -/
local macro "pH_last" : tactic => `(tactic| (refine WP.op trivial ?_; pH_ev))

/-- Invariant of the loop in `headC` after `i` rounds. -/
private def pH_headI (w : List ℕ) (n t k : ℕ) (s : St) (p : ℕ) : Prop :=
  ∃ i ≤ n, p = 5 * (n - i) ∧ s.v vN = n ∧ s.v vT = t ∧ s.v vK = k ∧ s.v vJ = n - i ∧
    s.v vD = i ∧ s.v vT0 = i * n ∧ s.v vH = 0 ∧ s.v vF = 0 ∧ s.v vPC = 0 ∧ s.v vAns = 0 ∧
    (∀ j < KR, s.a aINP j = w.getD j 0) ∧ (∀ j, s.a aFR j = 0) ∧ ∀ x < i, s.a aROW x = x * n

private theorem pH_head {n t k : ℕ} {rest : List ℕ} :
    WP (n :: t :: 0 :: k :: rest) headC (St.start (n :: t :: 0 :: k :: rest)) fun s m =>
      Ctx (n :: t :: 0 :: k :: rest) n t k s ∧ Stack s [] ∧ Pre [] s ∧ s.v vAns = 0 ∧
      m ≤ 20 * n + 20 := by
  simp only [headC, cs, St.start]
  generalize hw : n :: t :: 0 :: k :: rest = w
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  refine WP.whl (pH_headI w n t k) ?_ (p := 5 * n) ⟨0, Nat.zero_le _, by simp, ?_⟩ ?_
  · rintro s p ⟨i, hi, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ hx
    pH_op
    pH_op
    pH_op
    pH_last
    simp only [pH_headI]
    have hin : i < n := by
      by_contra hh
      exact hx (by rw [h4]; omega)
    refine ⟨5 * (n - (i + 1)), ⟨i + 1, hin, rfl, ?_⟩, by omega⟩
    pH_ev
    simp only [vN, vT, vK, vJ, vD, vT0, vH, vF, vPC, vAns, aINP, aFR, aROW] at *
    refine ⟨h1, h2, h3, by omega, by omega, by rw [h6, h1]; ring, h7, h8, h9, h10, h11, h12, ?_⟩
    intro x hx'
    rw [h5, h6]
    split_ifs with h
    · rw [h]
    · exact h13 x (by omega)
  · subst hw
    pH_ev
    simp only [true_and, List.getD_eq_getElem?_getD, KR]
    simp +contextual
  · rintro s p m ⟨i, hi, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ hx hm
    have hin : n - i = 0 := h4.symm.trans hx
    obtain rfl : i = n := by omega
    refine ⟨⟨h1, h2, h3, h11, h13⟩, ⟨h7, trivial, fun i _ => h12 i⟩, ⟨h9, ?_⟩, h10, by omega⟩
    intro i hi'
    simp at hi'

private theorem pH_pairs_snoc {f : ℕ → ℕ} {b : ℕ} {P : List (ℕ × ℕ)} {c : ℕ × ℕ} (h : PairsAt f b P)
    (h1 : f (b + 2 * P.length) = c.1) (h2 : f (b + 2 * P.length + 1) = c.2) :
    PairsAt f b (P ++ [c]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hh : i < P.length
  · rw [List.getElem_append_left hh]
    exact h i hh
  · obtain rfl : i = P.length := by omega
    simpa using ⟨h1, h2⟩

private theorem pH_pairs_congr {f g : ℕ → ℕ} {b : ℕ} {P : List (ℕ × ℕ)} (h : PairsAt f b P)
    (hg : ∀ i, b ≤ i → i < b + 2 * P.length → g i = f i) : PairsAt g b P := by
  intro i hi
  rw [hg _ (by omega) (by omega), hg _ (by omega) (by omega)]
  exact h i hi

private theorem pH_frame_congr {s s' : St} {h lo hi : ℕ} {f : Frame} (hf : FrameAt s h lo hi f)
    (hp : s'.a aFP h = s.a aFP h) (hl : s'.a aFL h = s.a aFL h) (hs : s'.a aFS h = s.a aFS h)
    (hc : s'.a aFC h = s.a aFC h) (hr : ∀ i, lo ≤ i → i < hi → s'.a aFR i = s.a aFR i) :
    FrameAt s' h lo hi f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
  refine ⟨by rw [hp]; exact h1, by rw [hl]; exact h2, by rw [hs, hp]; exact h3,
    by rw [hs, hc]; exact h4, by rw [hc]; exact h5, ?_, ?_, ?_⟩
  · rw [hp]
    exact pH_pairs_congr h6 fun i hi1 hi2 => hr i (by omega) (by omega)
  · intro i hi
    rw [hc, hr _ (by omega) (by omega), hr _ (by omega) (by omega)]
    exact h7 i hi
  · rw [hc, hr _ (by omega) (by omega)]
    exact h8

private theorem pH_stack_congr {s s' : St} {fs : List Frame} {hi : ℕ} (hf : StackAt s hi fs)
    (hp : ∀ h < fs.length, s'.a aFP h = s.a aFP h) (hl : ∀ h < fs.length, s'.a aFL h = s.a aFL h)
    (hs : ∀ h < fs.length, s'.a aFS h = s.a aFS h) (hc : ∀ h < fs.length, s'.a aFC h = s.a aFC h)
    (hr : ∀ i < hi, s'.a aFR i = s.a aFR i) : StackAt s' hi fs := by
  induction fs generalizing hi with
  | nil => trivial
  | cons f fs ih =>
    obtain ⟨lo, h1, h2⟩ := hf
    have hlt : fs.length < (f :: fs).length := by simp
    have hlo : lo ≤ hi := by
      have := h1.fp; have := h1.fs; have := h1.fc; have := h1.hi
      omega
    refine ⟨lo, pH_frame_congr h1 (hp _ hlt) (hl _ hlt) (hs _ hlt) (hc _ hlt)
      fun i _ hi => hr i hi, ih h2 ?_ ?_ ?_ ?_ fun i hi => hr i (by omega)⟩
    · exact fun h hh => hp h (hh.trans hlt)
    · exact fun h hh => hl h (hh.trans hlt)
    · exact fun h hh => hs h (hh.trans hlt)
    · exact fun h hh => hc h (hh.trans hlt)

private theorem pH_stack_mono {s : St} {fs : List Frame} {hi hi' : ℕ} (hf : StackAt s hi fs)
    (h : hi ≤ hi') : StackAt s hi' fs := by
  cases fs with
  | nil => trivial
  | cons f fs =>
    obtain ⟨lo, h1, h2⟩ := hf
    exact ⟨lo, { h1 with hi := h1.hi.trans h }, h2⟩

private theorem pH_stack_a {s s' : St} {fs : List Frame} {hi : ℕ} (hf : StackAt s hi fs)
    (h : s'.a = s.a) : StackAt s' hi fs :=
  pH_stack_congr hf (by simp [h]) (by simp [h]) (by simp [h]) (by simp [h]) (by simp [h])

private theorem pH_nextF_len (fs : List Frame) : (nextF fs).1.length ≤ fs.length := by
  induction fs with
  | nil => simp [nextF]
  | cons f fs ih =>
    obtain ⟨P, C⟩ := f
    cases C with
    | nil => simp only [nextF, List.length_cons]; omega
    | cons c C => simp [nextF]

/-- The end state of `nextC`. -/
private def pH_nextQ (w : List ℕ) (n t k ans : ℕ) (fs : List Frame) (s : St) : Prop :=
  Ctx w n t k s ∧ Stack s (nextF fs).1 ∧ s.v vAns = ans ∧
    (match (nextF fs).2 with
      | none => s.v vGO = 0
      | some pl => s.v vGO = 1 ∧ Pre pl s)

/-- Invariant of the loop of `nextC`: the frames `fs'` are left, or the search has ended. -/
private def pH_nextI (w : List ℕ) (n t k ans : ℕ) (fs : List Frame) (s : St) (p : ℕ) : Prop :=
  (s.v vFD = 0 ∧ pH_nextQ w n t k ans fs s) ∨
  ∃ fs', nextF fs' = nextF fs ∧ Ctx w n t k s ∧ Stack s fs' ∧ s.v vAns = ans ∧ s.v vGO = 0 ∧
    s.v vFD = s.v vH ∧ p = 16 * (fs'.length - (nextF fs).1.length) + 16

private theorem pH_next : ∃ C : ℕ, ∀ {w : List ℕ} {n t k : ℕ} {s : St} {fs : List Frame},
    Ctx w n t k s → Stack s fs →
    WP w nextC s fun s' m => Ctx w n t k s' ∧ Stack s' (nextF fs).1 ∧ s'.v vAns = s.v vAns ∧
      (match (nextF fs).2 with
        | none => s'.v vGO = 0
        | some pl => s'.v vGO = 1 ∧ Pre pl s') ∧
      m ≤ C * (fs.length - (nextF fs).1.length + 1) := by
  refine ⟨20, fun {w n t k s fs} hctx hst => ?_⟩
  simp only [nextC, cs]
  pH_op
  pH_op
  refine WP.whl (pH_nextI w n t k (s.v vAns) fs) ?_
    (p := 16 * (fs.length - (nextF fs).1.length) + 16) (.inr ⟨fs, rfl, ?_⟩) ?_
  · rintro s1 p (⟨h, -⟩ | ⟨fs', hfs, hc, hs, ha, hg, hd, rfl⟩) hx
    · exact absurd h hx
    have hh := hs.h
    cases fs' with
    | nil => exact absurd (hd.trans hh) hx
    | cons f fs' =>
      obtain ⟨P, C⟩ := f
      obtain ⟨lo, hf, hs'⟩ := hs.at_
      have hz := hs.z
      have hlen := pH_nextF_len fs'
      have hH1 : s1.v 6 - 1 = fs'.length := by
        rw [show s1.v 6 = _ from hh]; simp
      simp only [List.length_cons] at hh
      pH_op
      pH_op
      pH_op
      cases C with
      | nil =>
        have h0 : s1.a 3 (s1.a 6 (s1.v 6 - 1)) = 0 := by rw [hH1]; simpa using hf.z
        refine WP.ite (fun _ => ?_) fun h => absurd (by simpa using h0) h
        pH_op
        pH_last
        have hhi : lo ≤ s1.v vF := by
          have := hf.fp; have := hf.fs; have := hf.fc; have := hf.hi
          omega
        refine ⟨16 * (fs'.length - (nextF fs).1.length) + 16, .inr ⟨fs', by rw [← hfs]; rfl,
          ⟨hc.hn, hc.ht, hc.hk, hc.inp, hc.row⟩, ⟨?_, pH_stack_a (pH_stack_mono hs' hhi) rfl, hz⟩,
          ha, hg, ?_, rfl⟩,
          ?_⟩
        · simpa using hH1
        · simp
        · rw [nextF] at hfs
          rw [← hfs]
          simp only [List.length_cons]
          omega
      | cons c C =>
        obtain ⟨hC1, hC2⟩ := hf.C 0 (by simp)
        have hfp := hf.fp; have hfl := hf.fl; have hfss := hf.fs; have hfc := hf.fc
        have hhi := hf.hi
        have hz' : ∀ i ≥ s1.v 5, s1.a 3 i = 0 := hz
        have hP := hf.P
        have hCC := hf.C
        have hzz := hf.z
        simp only [aFP, aFL, aFS, aFC, aFR, vF, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero,
          List.length_cons] at hC1 hC2 hfp hfl hfss hfc hhi hP hCC hzz
        refine WP.ite (fun h => ?_) fun _ => ?_
        · simp only [Function.update_apply, reduceIte, Nat.reduceEqDiff, hH1, hC1] at h
        pH_op
        pH_op
        pH_op
        pH_op
        pH_op
        pH_op
        pH_op
        pH_op
        pH_op
        pH_op
        pH_last
        simp only [hH1, hC1, hC2, Nat.add_sub_cancel]
        rw [nextF] at hfs
        refine ⟨0, .inl ⟨rfl, ?_⟩, by omega⟩
        rw [pH_nextQ, ← hfs]
        generalize hfpv : s1.a 4 fs'.length = fp at *
        generalize hflv : s1.a 5 fs'.length = fl at *
        generalize hfsv : s1.a 7 fs'.length = sl at *
        generalize hfcv : s1.a 6 fs'.length = fc at *
        have hPP : PairsAt (Function.update (Function.update (s1.a 3) sl c.1) (sl + 1) c.2) fp
            P := by
          refine pH_pairs_congr hP fun i h1 h2 => ?_
          simp only [Function.update_apply]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        refine ⟨⟨hc.hn, hc.ht, hc.hk, hc.inp, hc.row⟩, ⟨?_, ?_, ?_⟩, ha, ?_, ?_, ?_⟩
        · simpa using hh
        · refine ⟨lo, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, pH_stack_congr hs' ?_ ?_ ?_ ?_ ?_⟩
          all_goals pH_ev
          · rw [hfpv]; exact hfp
          · rw [hflv]; exact hfl
          · rw [hfsv, hfpv]; exact hfss
          · rw [hfsv]; omega
          · omega
          · rw [hfpv]; exact hPP
          · intro i hi
            obtain ⟨h1, h2⟩ := hCC (i + 1) (by omega)
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), show fc + 2 + 2 * i = fc + 2 * (i + 1) by ring, h1, h2]
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right (by omega), ite_eq_right (by omega),
              show fc + 2 + 2 * C.length = fc + 2 * (C.length + 1) by ring, hzz]
          · exact fun _ _ => trivial
          · exact fun _ _ => trivial
          · exact fun _ _ => trivial
          · intro h hh
            rw [ite_eq_right (by omega)]
          · intro i hi
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · pH_ev
          intro i hi
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hz' i hi
        · rfl
        · pH_ev
          rw [hfl]; simp
        · pH_ev
          refine pH_pairs_snoc hPP ?_ ?_
          · simp only [Function.update_apply]
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          · simp only [Function.update_apply]
            rw [ite_eq_left (by omega)]
  · refine ⟨⟨hctx.hn, hctx.ht, hctx.hk, hctx.inp, hctx.row⟩, ⟨hst.h, pH_stack_a hst.at_ rfl,
      hst.z⟩, rfl, rfl, rfl, rfl⟩
  · rintro s1 p m (⟨-, h1, h2, h3, h4⟩ | ⟨fs', hfs, hc, hs, ha, hg, hd, rfl⟩) hx hm
    · refine ⟨h1, h2, h3, h4, ?_⟩
      omega
    · obtain rfl : fs' = [] := List.length_eq_zero_iff.1 (hs.h.symm.trans (hd.symm.trans hx))
      rw [← hfs]
      refine ⟨hc, hs, ha, hg, ?_⟩
      simp only [nextF, List.length_nil]
      rw [← hfs] at hm
      simp only [nextF, List.length_nil] at hm
      omega

/-- The candidate array after a possible candidate `(x, y)`, written if `d` is zero. -/
private def pH_wr (d : ℕ) (f : ℕ → ℕ) (i x y : ℕ) : ℕ → ℕ :=
  if d = 0 then Function.update (Function.update f i (x + 1)) (i + 1) y else f

private theorem pH_cand {w : List ℕ} {s : St} {a b : ℕ} (h : a = 20 ∧ b = 18 ∨ a = 18 ∧ b = 20) :
    WP w (candC a b) s fun s' m =>
      s'.a = Function.update s.a 3
        (pH_wr (s.a aFB (s.v b)) (s.a 3) (s.v 5) (s.v a) (s.v b)) ∧
      s'.v 5 = s.v 5 + (if s.a aFB (s.v b) = 0 then 2 else 0) ∧
      (∀ i, i ≠ 5 → i ≠ 25 → i ≠ 26 → i ≠ 47 → s'.v i = s.v i) ∧ m ≤ 6 := by
  simp only [candC, cs, skp]
  pH_op
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine WP.ite (fun h => ?_) fun h => ?_
    all_goals simp only [Function.update_apply, reduceIte] at h
    · pH_op
      pH_op
      pH_op
      pH_last
      simp only [h, reduceIte, pH_wr]
      refine ⟨?_, trivial, ?_, by omega⟩
      · funext j
        by_cases hj : j = 3 <;> simp [hj]
      · intro i h1 h2 h3 h4
        simp [h1, h2, h3]
    · pH_last
      simp only [h, reduceIte, pH_wr]
      refine ⟨by simp, rfl, ?_, by omega⟩
      intro i h1 h2 h3 h4
      simp [h2, h4]
  · refine WP.ite (fun h => ?_) fun h => ?_
    all_goals simp only [Function.update_apply, reduceIte] at h
    · pH_op
      pH_op
      pH_op
      pH_last
      simp only [h, reduceIte, pH_wr]
      refine ⟨?_, trivial, ?_, by omega⟩
      · funext j
        by_cases hj : j = 3 <;> simp [hj]
      · intro i h1 h2 h3 h4
        simp [h1, h2, h3]
    · pH_last
      simp only [h, reduceIte, pH_wr]
      refine ⟨by simp, rfl, ?_, by omega⟩
      intro i h1 h2 h3 h4
      simp [h2, h4]

/-- The candidate list `C` is stored from position `b` on. -/
private def pH_CandAt (f : ℕ → ℕ) (b : ℕ) (C : List (ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i < C.length), f (b + 2 * i) = C[i].1 + 1 ∧ f (b + 2 * i + 1) = C[i].2

private theorem pH_wr_ok {d : ℕ} {f : ℕ → ℕ} {b x y : ℕ} {C : List (ℕ × ℕ)}
    (h : pH_CandAt f b C) (hz : ∀ i ≥ b + 2 * C.length, f i = 0) :
    pH_CandAt (pH_wr d f (b + 2 * C.length) x y) b (C ++ if d = 0 then [(x, y)] else []) ∧
    (∀ i ≥ b + 2 * (C ++ if d = 0 then [(x, y)] else []).length,
      pH_wr d f (b + 2 * C.length) x y i = 0) ∧
    (∀ i < b, pH_wr d f (b + 2 * C.length) x y i = f i) ∧
    b + 2 * C.length + (if d = 0 then 2 else 0) =
      b + 2 * (C ++ if d = 0 then [(x, y)] else []).length := by
  by_cases hd : d = 0
  · simp only [pH_wr, hd, reduceIte, List.length_append, List.length_singleton]
    refine ⟨?_, ?_, ?_, by ring⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hh : i < C.length
      · rw [List.getElem_append_left hh]
        simp only [Function.update_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact h i hh
      · obtain rfl : i = C.length := by omega
        simp
    · intro i hi
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hz i (by omega)
    · intro i hi
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [pH_wr, hd, reduceIte, List.append_nil, Nat.add_zero]
    exact ⟨h, hz, fun _ _ => trivial, trivial⟩

/-- What `expandC` keeps while it writes the array `3`. -/
private def pH_keep (s0 s : St) : Prop :=
  (∀ i, i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 9 ∨ i = 13 ∨ i = 14 ∨ i = 37 →
    s.v i = s0.v i) ∧ ∀ j ≠ 3, s.a j = s0.a j

/-- Invariant of the copy loop of `expandC` after `i` words. -/
private def pH_copyI (s0 : St) (f0 l : ℕ) (s : St) (p : ℕ) : Prop :=
  pH_keep s0 s ∧ ∃ i ≤ l, p = 6 * (l - i) ∧ s.v 33 = 3 + i ∧ s.v 5 = f0 + i ∧ s.v 32 = l - i ∧
    ∀ j, s.a 3 j = if f0 ≤ j ∧ j < f0 + i then s0.a 1 (3 + (j - f0)) else s0.a 3 j

/-- Invariant of the record loop of `expandC`: the records from `j` down are left. -/
private def pH_recI (s0 : St) (r : RunState) (c : ℕ) (s : St) (p : ℕ) : Prop :=
  pH_keep s0 s ∧ ∃ C : List (ℕ × ℕ), candL r r.nr = C ++ candL r (s.v 33) ∧ s.v 33 ≤ r.nr ∧
    p = 22 * s.v 33 ∧ s.v 5 = c + 2 * C.length ∧ pH_CandAt (s.a 3) c C ∧
    (∀ i ≥ c + 2 * C.length, s.a 3 i = 0) ∧ ∀ i < c, s.a 3 i = s0.a 3 i

private theorem pH_expand : ∃ C : ℕ, ∀ {w : List ℕ} {n t k : ℕ} {r : RunState} {s : St}
    {fs : List Frame},
    Ctx w n t k s → Sim n r s → Stack s fs →
    WP w expandC s fun s' m => Ctx w n t k s' ∧ Stack s' (⟨r.P, candL r r.nr⟩ :: fs) ∧
      s'.v vAns = s.v vAns ∧ s'.v vGO = s.v vGO ∧ m ≤ C * (r.P.length + r.nr + 1) := by
  refine ⟨40, fun {w n t k r s fs} hctx hsim hst => ?_⟩
  have hnp : s.v 13 = 3 + 2 * r.P.length := hsim.np
  have hnc : s.v 14 = r.P.length := hsim.nc
  have hnr : s.v 9 = r.nr := hsim.nr
  have hzz : ∀ i ≥ s.v 5, s.a 3 i = 0 := hst.z
  simp only [expandC, cs]
  pH_op
  pH_op
  pH_op
  refine WP.seq (WP.whl (pH_copyI ⟨s.v, Function.update s.a 4 (Function.update (s.a 4) (s.v 6)
    (s.v 5))⟩ (s.v 5) (2 * r.P.length)) ?_ (p := 6 * (2 * r.P.length)) ?_ ?_)
  · rintro s1 p ⟨hk, i, hi, rfl, h1, h2, h3, h4⟩ hx
    have hk13 : s1.v 13 = 3 + 2 * r.P.length := by rw [hk.1 13 (by simp)]; exact hnp
    have hil : i < 2 * r.P.length := by
      by_contra hh
      exact hx (by rw [h3]; omega)
    pH_op
    pH_op
    pH_op
    pH_op
    pH_last
    refine ⟨6 * (2 * r.P.length - (i + 1)), ⟨⟨?_, ?_⟩, i + 1, hil, rfl, ?_, ?_, ?_, ?_⟩, by omega⟩
    · intro i hi
      rw [← hk.1 i hi]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> pH_ev
    · intro j hj
      rw [← hk.2 j hj]
      simp [hj]
    · pH_ev
      omega
    · pH_ev
      omega
    · pH_ev
      omega
    · intro j
      pH_ev
      rw [h4 j, hk.2 1 (by simp), h1, h2]
      pH_ev
      by_cases hj : j = s.v 5 + i
      · subst hj
        simp
      · rw [ite_eq_right hj]
        congr 1
        simp only [eq_iff_iff]
        omega
  · refine ⟨⟨?_, ?_⟩, 0, Nat.zero_le _, by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> pH_ev
    · intro j hj
      rfl
    · pH_ev
    · pH_ev
    · pH_ev
      omega
    · intro j
      pH_ev
      rw [ite_eq_right (by omega)]
  rintro s1 p m1 ⟨hk, i, hi, rfl, h1, h2, h3, h4⟩ hx hm1
  have hil : i = 2 * r.P.length := by
    have : 2 * r.P.length - i = 0 := h3.symm.trans hx
    omega
  subst hil
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  generalize hs2 : (St.mk _ _) = s2
  have hv : ∀ i, i ≠ 24 → i ≠ 5 → i ≠ 33 → s2.v i = s1.v i := by
    intro i h1 h2 h3
    rw [← hs2]
    simp [h1, h2, h3]
  have hv5 : s2.v 5 = s.v 5 + 2 * r.P.length + 2 := by rw [← hs2, ← h2]; simp
  have hv33 : s2.v 33 = r.nr := by
    rw [← hs2, ← hnr]
    exact hk.1 9 (by simp)
  have hv6 : s1.v 6 = s.v 6 := hk.1 6 (by simp)
  have ha : ∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 6 → j ≠ 7 → s2.a j = s.a j := by
    intro j h1 h2 h3 h4 h5
    rw [← hs2]
    simp only [Function.update_apply, h3, h4, h5, reduceIte]
    rw [hk.2 j h1]
    simp [h2]
  have ha3 : s2.a 3 = s1.a 3 := by rw [← hs2]; simp
  have ha4 : s2.a 4 = Function.update (s.a 4) (s.v 6) (s.v 5) := by
    rw [← hs2]
    simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]
    rw [hk.2 4 (by simp)]
    simp
  have ha5 : s2.a 5 = Function.update (s.a 5) (s.v 6) (r.P.length + 1) := by
    rw [← hs2]
    simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]
    rw [hk.2 5 (by simp), hv6, hk.1 14 (by simp)]
    simp [hnc]
  have ha7 : s2.a 7 = Function.update (s.a 7) (s.v 6) (s.v 5 + 2 * r.P.length) := by
    rw [← hs2]
    simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]
    rw [hk.2 7 (by simp), hv6, h2]
    simp
  have ha6 : s2.a 6 = Function.update (s.a 6) (s.v 6) (s.v 5 + 2 * r.P.length + 2) := by
    rw [← hs2]
    simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]
    rw [hk.2 6 (by simp), hv6, h2]
    simp
  clear hs2
  refine WP.seq (WP.whl (pH_recI s2 r (s.v 5 + 2 * r.P.length + 2)) ?_ (p := 22 * r.nr) ?_ ?_)
  · rintro s3 p ⟨hk3, C, h1, h2, rfl, h3, h4, h5, h6⟩ hx
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hx
    rw [hi] at h1 h2
    have hr18 : s3.a 18 = fun i => (r.rl i).length := by
      rw [hk3.2 18 (by simp), ha 18 (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact funext hsim.rc
    have hr16 : s3.a 16 = r.rx := by
      rw [hk3.2 16 (by simp), ha 16 (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact hsim.rx
    have hr17 : s3.a 17 = r.ry := by
      rw [hk3.2 17 (by simp), ha 17 (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact hsim.ry
    have hr14 : s3.a 14 = r.fb := by
      rw [hk3.2 14 (by simp), ha 14 (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact hsim.fb
    pH_op
    refine WP.seq (WP.ite (fun h => ?_) fun h => ?_)
    · simp only [Function.update_apply, reduceIte, hr18, hi, List.length_eq_zero_iff] at h
      pH_last
      pH_last
      refine ⟨22 * i, ⟨⟨?_, hk3.2⟩, C, ?_, ?_, ?_, ?_, h4, h5, h6⟩, by omega⟩
      · intro i hi
        rw [← hk3.1 i hi]
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> pH_ev
      · rw [h1, candL, ite_eq_left h]
        pH_ev
        rw [hi]
        simp
      · pH_ev
        omega
      · pH_ev
        omega
      · pH_ev
        exact h3
    · simp only [Function.update_apply, reduceIte, hr18, hi] at h
      have hrl : r.rl (i + 1) ≠ [] := fun hh => h (by simp [hh])
      pH_op
      pH_op
      refine WP.seq (WP.mono (pH_cand (.inl ⟨rfl, rfl⟩)) ?_)
      rintro s4 m4 ⟨e1, e2, e3, e4⟩
      pH_eva e1
      pH_eva e2
      simp only [hi, hr16, hr17, hr14, h3] at e1 e2
      refine WP.mono (pH_cand (.inr ⟨rfl, rfl⟩)) ?_
      rintro s5 m5 ⟨g1, g2, g3, g4⟩
      have e18 : s4.v 18 = r.ry (i + 1) := by
        rw [e3 18 (by simp) (by simp) (by simp) (by simp)]
        pH_ev
        rw [hr17, hi]
      have e20 : s4.v 20 = r.rx (i + 1) := by
        rw [e3 20 (by simp) (by simp) (by simp) (by simp)]
        pH_ev
        rw [hr16, hi]
      have e14 : s4.a 14 = r.fb := by
        rw [e1]
        pH_ev
        exact hr14
      have e43 := congrFun e1 3
      pH_eva e43
      obtain ⟨u1, u2, u3, u4⟩ := pH_wr_ok (d := r.fb (r.ry (i + 1))) (x := r.rx (i + 1))
        (y := r.ry (i + 1)) h4 h5
      rw [u4] at e2
      obtain ⟨t1, t2, t3, t4⟩ := pH_wr_ok (d := r.fb (r.rx (i + 1))) (x := r.ry (i + 1))
        (y := r.rx (i + 1)) u1 u2
      simp only [aFB, e18, e20, e14, e43, e2, t4] at g1 g2
      have hv5' : ∀ i, i ≠ 5 → i ≠ 18 → i ≠ 20 → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 47 →
          s5.v i = s3.v i := by
        intro i h1 h2 h3 h4 h5 h6 h7
        rw [g3 i h1 h5 h6 h7, e3 i h1 h5 h6 h7]
        simp [h2, h3, h4]
      have ha5' : ∀ j ≠ 3, s5.a j = s3.a j := by
        intro j hj
        rw [g1]
        simp only [Function.update_apply, hj, reduceIte]
        rw [e1]
        simp [hj]
      have h53 := congrFun g1 3
      pH_eva h53
      pH_last
      refine ⟨22 * i, ⟨⟨?_, ?_⟩, _, ?_, ?_, ?_, g2, ?_, ?_, ?_⟩, by omega⟩
      · intro i hi
        rw [← hk3.1 i hi]
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> pH_ev <;>
          exact hv5' _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      · intro j hj
        rw [← hk3.2 j hj]
        exact ha5' j hj
      · rw [h1, candL, ite_eq_right hrl]
        pH_ev
        rw [hv5' 33 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi]
        simp
      · pH_ev
        rw [hv5' 33 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi]
        omega
      · pH_ev
        rw [hv5' 33 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi]
        omega
      · pH_ev
        rw [h53]
        exact t1
      · pH_ev
        rw [h53]
        exact t2
      · intro j hj
        pH_ev
        rw [h53, t3 j hj, u3 j hj]
        exact h6 j hj
  · refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, [], by rw [hv33]; rfl, hv33.le, by rw [hv33],
      by rw [hv5]; rfl, ?_, ?_, fun _ _ => rfl⟩
    · intro i hi
      simp at hi
    · intro i hi
      rw [ha3, h4]
      simp only [List.length_nil] at hi
      rw [ite_eq_right (by omega)]
      exact hzz i (by omega)
  rintro s3 p m3 ⟨hk3, C, h7, h8, rfl, h9, h10, h11, h12⟩ hx hm3
  pH_op
  pH_last
  have hC : C = candL r r.nr := by
    rw [h7, hx]
    simp [candL]
  subst hC
  have hb : ∀ j, j ≠ 3 → s3.a j = s2.a j := hk3.2
  have h6 : s.v 6 = fs.length := hst.h
  have h36 : s3.v 6 = fs.length := by
    rw [hk3.1 6 (by simp), hv 6 (by simp) (by simp) (by simp), hv6, h6]
  have hs3 : ∀ j < s.v 5, s3.a 3 j = s.a 3 j := by
    intro j hj
    rw [h12 j (by omega), ha3, h4, ite_eq_right (by omega)]
    pH_ev
  have hc : ∀ j, j = 0 ∨ j = 2 → s3.a j = s.a j := by
    rintro j (rfl | rfl) <;> rw [hb _ (by simp)] <;> exact ha _ (by simp) (by simp) (by simp)
      (by simp) (by simp)
  have hvv : ∀ i, i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 37 → s3.v i = s.v i := by
    rintro i (rfl | rfl | rfl | rfl | rfl) <;>
      rw [hk3.1 _ (by simp), hv _ (by simp) (by simp) (by simp), hk.1 _ (by simp)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ⟨s.v 5, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    pH_stack_congr hst.at_ ?_ ?_ ?_ ?_ ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  all_goals try pH_ev
  · rw [hvv 2 (by simp)]
    exact hctx.hn
  · rw [hvv 3 (by simp)]
    exact hctx.ht
  · rw [hvv 4 (by simp)]
    exact hctx.hk
  · rw [hc 0 (by simp)]
    exact hctx.inp
  · rw [hc 2 (by simp)]
    exact hctx.row
  · simp [h36]
  · rw [hb 4 (by simp), ha4, h6]
    simp
  · rw [hb 5 (by simp), ha5, h6]
    simp
  · rw [hb 7 (by simp), hb 4 (by simp), ha7, ha4, h6]
    simp
  · rw [hb 7 (by simp), hb 6 (by simp), ha7, ha6, h6]
    simp
  · rw [hb 6 (by simp), ha6, h6, h9]
    simp
  · rw [hb 4 (by simp), ha4, h6]
    simp only [Function.update_self]
    intro i hi
    have hi' : i < r.P.length := hi
    rw [h12 _ (by omega), h12 _ (by omega), ha3, h4, h4, ite_eq_left (by omega),
      ite_eq_left (by omega)]
    obtain ⟨q1, q2⟩ := hsim.P i hi
    simp only [aOUT] at q1 q2
    pH_ev
    rw [← q1, ← q2]
    constructor <;> congr 1 <;> omega
  · rw [hb 6 (by simp), ha6, h6]
    simp only [Function.update_self]
    exact h10
  · rw [hb 6 (by simp), ha6, h6]
    simp only [Function.update_self]
    exact h11 _ (by omega)
  · intro h hh
    rw [hb 4 (by simp), ha4, Function.update_of_ne (by omega)]
  · intro h hh
    rw [hb 5 (by simp), ha5, Function.update_of_ne (by omega)]
  · intro h hh
    rw [hb 7 (by simp), ha7, Function.update_of_ne (by omega)]
  · intro h hh
    rw [hb 6 (by simp), ha6, Function.update_of_ne (by omega)]
  · exact hs3
  · intro i hi
    exact h11 _ (by omega)
  · exact hvv 0 (by simp)
  · exact hvv 37 (by simp)
  · omega

/-- The memory holds the partial network `b`, the pairs `P` and the counts `c`. -/
private structure pH_Net (n ans : ℕ) (P : List (ℕ × ℕ)) (c : ℕ → ℕ) (b : NB) (s : St) : Prop where
  an : s.v 0 = ans
  n : s.v 2 = n
  np : s.v 13 = 3 + 2 * P.length
  nc : s.v 14 = P.length
  w : s.v 31 = 6 + 2 * P.length + 2 * b.ar.length
  nv : s.v 38 = b.nv
  na : s.v 39 = b.ar.length
  cu : s.a 22 = b.cu
  rt : s.a 23 = b.rt
  fb : s.a 14 = c
  pr : PairsAt (s.a 1) 3 P
  ar : PairsAt (s.a 1) (6 + 2 * P.length) b.ar

/-- Two states agree on the variables that carry the network, and on all arrays. -/
private theorem pH_Net.congr {n ans : ℕ} {P : List (ℕ × ℕ)} {c : ℕ → ℕ} {b : NB} {s s' : St}
    (h : pH_Net n ans P c b s) (ha : s'.a = s.a)
    (hv : ∀ i, i = 0 ∨ i = 2 ∨ i = 13 ∨ i = 14 ∨ i = 31 ∨ i = 38 ∨ i = 39 → s'.v i = s.v i) :
    pH_Net n ans P c b s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | rwa [hv _ (by simp)]
      | rwa [ha]

/-- `i := x` if the variable `i` is zero, that is `NB.top`. -/
private theorem pH_top {w : List ℕ} {s : St} {i x : ℕ} (hi : i ≠ 47) :
    WP w (.ite i (mov i (.v x)) skp) s fun s' m => s'.a = s.a ∧
      s'.v i = (if s.v i = 0 then s.v x else s.v i) ∧ (∀ j, j ≠ i → j ≠ 47 → s'.v j = s.v j) ∧
      m ≤ 2 := by
  refine WP.ite (fun h => ?_) fun h => ?_
  · refine WP.op trivial ?_
    simp only [Op.ev, Opd.ev, St.setV, h, reduceIte, Function.update_self]
    refine ⟨trivial, trivial, fun j h1 h2 => Function.update_of_ne h1 _ _, by omega⟩
  · refine WP.op trivial ?_
    simp only [Op.ev, Opd.ev, St.setV, h, reduceIte]
    refine ⟨trivial, Function.update_of_ne hi _ _, fun j h1 h2 => Function.update_of_ne h2 _ _,
      by omega⟩

/-- The network after the possible new reticulation. -/
private def pH_mid (c : ℕ → ℕ) (b : NB) (x : ℕ) : NB := if c x = 1 then b else b.ret x

/-- The target of the arc to the chain of `x`. -/
private def pH_tgt (c : ℕ → ℕ) (b : NB) (x : ℕ) : ℕ := if c x = 1 then b.top x else (b.ret x).rt x

private theorem pH_step_eq (c : ℕ → ℕ) (b : NB) (x y : ℕ) :
    nbStep c b (x, y) = { pH_mid c b x with
      cu := Function.update b.cu y (pH_mid c b x).nv
      nv := (pH_mid c b x).nv + 1
      ar := (pH_mid c b x).ar ++
        [((pH_mid c b x).nv, b.top y), ((pH_mid c b x).nv, pH_tgt c b x)] } := by
  by_cases h : c x = 1 <;> simp [nbStep, pH_mid, pH_tgt, h]

private theorem pH_mid_cu (c : ℕ → ℕ) (b : NB) (x : ℕ) : (pH_mid c b x).cu = b.cu := by
  unfold pH_mid NB.ret
  split_ifs <;> rfl

private theorem pH_mid_len (c : ℕ → ℕ) (b : NB) (x : ℕ) :
    (pH_mid c b x).ar.length ≤ b.ar.length + 1 := by
  unfold pH_mid NB.ret
  split_ifs <;> simp

private theorem pH_step_len (c : ℕ → ℕ) (b : NB) (p : ℕ × ℕ) :
    (nbStep c b p).ar.length ≤ b.ar.length + 3 := by
  obtain ⟨x, y⟩ := p
  rw [pH_step_eq]
  have := pH_mid_len c b x
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem pH_fold_len (c : ℕ → ℕ) (P : List (ℕ × ℕ)) (b : NB) :
    (P.foldl (nbStep c) b).ar.length ≤ b.ar.length + 3 * P.length := by
  induction P generalizing b with
  | nil => simp
  | cons p P ih =>
    have h1 := ih (nbStep c b p)
    have h2 := pH_step_len c b p
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- The reticulation block of `netC`. -/
private def pH_retC : ArrayCmd := .ite vT1 skp (cs [
      get vT2 aRT (.v vX) (.c 0),
      .ite vT2 (cs [
        mov vT2 (.v vNV),
        add vNV (.v vNV) (.c 1),
        put aRT (.v vX) (.c 0) (.v vT2),
        put aOUT (.v vW) (.c 0) (.v vT2),
        put aOUT (.v vW) (.c 1) (.v vT0),
        add vW (.v vW) (.c 2),
        add vNA (.v vNA) (.c 1)]) skp,
      mov vT0 (.v vT2)])

private theorem pH_ret {w : List ℕ} {n ans : ℕ} {P : List (ℕ × ℕ)} {c : ℕ → ℕ} {b : NB} {s : St}
    (h : pH_Net n ans P c b s) {x : ℕ} (hx : s.v 20 = x) (h1 : 1 ≤ c x)
    (h25 : s.v 25 = c x - 1) (h24 : s.v 24 = b.top x) :
    WP w pH_retC s fun s' m => pH_Net n ans P c (pH_mid c b x) s' ∧
      s'.v 24 = pH_tgt c b x ∧ (∀ i, i = 18 ∨ i = 27 ∨ i = 33 → s'.v i = s.v i) ∧ m ≤ 12 := by
  simp only [pH_retC, cs]
  refine WP.ite (fun h0 => ?_) fun h0 => ?_
  · have hc : c x = 1 := by
      have : c x - 1 = 0 := h25.symm.trans h0
      omega
    pH_last
    simp only [pH_mid, pH_tgt, hc, reduceIte]
    refine ⟨h.congr rfl ?_, h24, ?_, by omega⟩
    · rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> pH_ev
    · rintro i (rfl | rfl | rfl) <;> pH_ev
  · have hc : c x ≠ 1 := by
      intro hh
      exact h0 (h25.trans (by omega))
    pH_op
    refine WP.seq (WP.ite (fun h2 => ?_) fun h2 => ?_)
    · simp only [Function.update_apply, reduceIte, hx, h.rt] at h2
      pH_op
      pH_op
      pH_op
      pH_op
      pH_op
      pH_op
      pH_last
      pH_last
      simp only [pH_mid, pH_tgt, hc, reduceIte, NB.ret, h2, Function.update_self]
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g6, ?_, by omega⟩
      all_goals try pH_ev
      · exact g1
      · exact g2
      · exact g3
      · exact g4
      · rw [g5, List.length_append, List.length_singleton]
        ring
      · rw [g6]
      · rw [g7, List.length_append, List.length_singleton]
      · exact g8
      · rw [hx, g9, g6]
      · exact g10
      · refine pH_pairs_congr g11 fun i hi hi' => ?_
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · refine pH_pairs_snoc (pH_pairs_congr g12 fun i hi hi' => ?_) ?_ ?_
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · rw [← g5, Function.update_of_ne (by omega), Function.update_self, g6]
        · rw [← g5, Function.update_self, h24]
      · rintro i (rfl | rfl | rfl) <;> pH_ev
    · simp only [Function.update_apply, reduceIte, hx, h.rt] at h2
      pH_last
      pH_last
      simp only [pH_mid, pH_tgt, hc, reduceIte, NB.ret, h2]
      refine ⟨h.congr rfl ?_, by rw [h.rt, hx], ?_, by omega⟩
      · rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> pH_ev
      · rintro i (rfl | rfl | rfl) <;> pH_ev

/-- The last block of a round of `netC`. -/
private theorem pH_tail {w : List ℕ} {n ans : ℕ} {P : List (ℕ × ℕ)} {c : ℕ → ℕ} {b : NB} {s : St}
    {x y : ℕ} (h : pH_Net n ans P c (pH_mid c b x) s) (hy : s.v 18 = y)
    (h27 : s.v 27 = b.top y) (h24 : s.v 24 = pH_tgt c b x) :
    WP w (cs [
      put aOUT (.v vW) (.c 0) (.v vNV),
      put aOUT (.v vW) (.c 1) (.v vT3),
      put aOUT (.v vW) (.c 2) (.v vNV),
      put aOUT (.v vW) (.c 3) (.v vT0),
      add vW (.v vW) (.c 4),
      add vNA (.v vNA) (.c 2),
      put aCU (.v vY) (.c 0) (.v vNV),
      add vNV (.v vNV) (.c 1),
      add vJ (.v vJ) (.c 2),
      sub vD (.v vNP) (.v vJ)]) s fun s' m => pH_Net n ans P c (nbStep c b (x, y)) s' ∧
        s'.v 33 = s.v 33 + 2 ∧ s'.v 32 = s'.v 13 - s'.v 33 ∧ m ≤ 10 := by
  simp only [cs]
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_last
  rw [pH_step_eq, ← pH_mid_cu c b x]
  generalize pH_mid c b x = d at *
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, by omega⟩
  all_goals pH_ev
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · rw [g5, List.length_append, List.length_cons, List.length_singleton]
    ring
  · rw [g6]
  · rw [g7, List.length_append, List.length_cons, List.length_singleton]
  · rw [hy, g8, g6]
  · exact g9
  · exact g10
  · refine pH_pairs_congr g11 fun i hi hi' => ?_
    simp only [Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · rw [show ∀ (l : List (ℕ × ℕ)) (p q : ℕ × ℕ), l ++ [p, q] = (l ++ [p]) ++ [q] by simp]
    refine pH_pairs_snoc (pH_pairs_snoc (pH_pairs_congr g12 fun i hi hi' => ?_) ?_ ?_) ?_ ?_
    all_goals simp only [Function.update_apply, List.length_append, List.length_singleton, ← g5]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · simp [g6]
    · simp [h27]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), g6]
    · rw [ite_eq_left (by omega), h24]

/-- Invariant of the loop of `netC` after `i` pairs. -/
private def pH_netI (n ans : ℕ) (P : List (ℕ × ℕ)) (c : ℕ → ℕ) (s : St) (p : ℕ) : Prop :=
  ∃ i ≤ P.length, p = 40 * (P.length - i) ∧ s.v 33 = 3 + 2 * i ∧ s.v 32 = s.v 13 - s.v 33 ∧
    pH_Net n ans P c ((P.take i).foldl (nbStep c) (nbInit n)) s

private theorem pH_net {w : List ℕ} {n t k : ℕ} {r : RunState} {s : St} (hctx : Ctx w n t k s)
    (hsim : Sim n r s) {c : ℕ → ℕ} (hc : ∀ x, r.fb x = c x) (hc1 : ∀ p ∈ r.P, 1 ≤ c p.1)
    (hcu : s.a aCU = fun _ => 0) (hrt : s.a aRT = fun _ => 0) :
    WP w netC s fun s' m => pH_Net n (s.v 0) r.P c (r.P.foldl (nbStep c) (nbInit n)) s' ∧
      m ≤ 40 * r.P.length + 6 := by
  simp only [netC, cs]
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  refine WP.whl (pH_netI n (s.v 0) r.P c) ?_ (p := 40 * r.P.length) ?_ ?_
  · rintro s1 p ⟨i, hi, rfl, h1, h2, h3⟩ hx
    generalize hb : (r.P.take i).foldl (nbStep c) (nbInit n) = b at h3
    have hil : i < r.P.length := by
      by_contra hh
      exact hx (by rw [h2, h3.np, h1]; omega)
    obtain ⟨q1, q2⟩ := h3.pr i hil
    have hstep : (r.P.take (i + 1)).foldl (nbStep c) (nbInit n) =
        nbStep c b (r.P[i].1, r.P[i].2) := by
      rw [List.take_add_one, List.foldl_append, hb]
      simp [hil]
    have hcp := hc1 _ (List.getElem_mem hil)
    generalize r.P[i].1 = x at *
    generalize r.P[i].2 = y at *
    pH_op
    pH_op
    pH_op
    simp only [h1, q1, q2]
    refine WP.seq (WP.mono (pH_top (by simp)) ?_)
    rintro s2 m2 ⟨a1, a2, a3, a4⟩
    pH_op
    refine WP.seq (WP.mono (pH_top (by simp)) ?_)
    rintro s3 m3 ⟨b1, b2, b3, b4⟩
    pH_op
    pH_op
    pH_eva a1
    pH_eva a2
    pH_eva b1
    pH_eva b2
    have w1 : ∀ j, j ≠ 18 → j ≠ 20 → j ≠ 24 → j ≠ 47 → s2.v j = s1.v j := by
      intro j j1 j2 j3 j4
      rw [a3 j j3 j4]
      simp [j1, j2, j3]
    have w2 : ∀ j, j ≠ 27 → j ≠ 47 → s3.v j = s2.v j := by
      intro j j1 j2
      rw [b3 j j1 j2]
      simp [j1]
    have w20 : s2.v 20 = x := by
      rw [a3 20 (by simp) (by simp)]
      pH_ev
    have w18 : s2.v 18 = y := by
      rw [a3 18 (by simp) (by simp)]
      pH_ev
    have w3 : s3.a = s1.a := b1.trans a1
    have w24 : s3.v 24 = b.top x := by
      rw [w2 24 (by simp) (by simp), a2, h3.cu]
      rfl
    have w27 : s3.v 27 = b.top y := by
      rw [b2, w18, a1, h3.cu]
      rfl
    have hN : pH_Net n (s.v 0) r.P c b ⟨Function.update (Function.update s3.v 25
        (s3.a 14 (s3.v 20))) 25 (s3.a 14 (s3.v 20) - 1), s3.a⟩ := by
      refine h3.congr w3 ?_
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> pH_ev <;>
        rw [w2 _ (by simp) (by simp), w1 _ (by simp) (by simp) (by simp) (by simp)]
    refine WP.seq (WP.mono (pH_ret hN (x := x) ?_ hcp ?_ ?_) ?_)
    · pH_ev
      rw [w2 20 (by simp) (by simp), w20]
    · pH_ev
      rw [w2 20 (by simp) (by simp), w20, w3, h3.fb]
    · pH_ev
      exact w24
    rintro s4 m4 ⟨c1, c2, c3, c4⟩
    refine WP.mono (pH_tail c1 (y := y) ?_ ?_ c2) ?_
    · rw [c3 18 (by simp)]
      pH_ev
      rw [w2 18 (by simp) (by simp), w18]
    · rw [c3 27 (by simp)]
      pH_ev
      exact w27
    rintro s5 m5 ⟨d1, d2, d3, d4⟩
    refine ⟨40 * (r.P.length - (i + 1)), ⟨i + 1, hil, rfl, ?_, d3, ?_⟩, by omega⟩
    · rw [d2, c3 33 (by simp)]
      pH_ev
      rw [w2 33 (by simp) (by simp), w1 33 (by simp) (by simp) (by simp) (by simp), h1]
      ring
    · rw [hstep]
      exact d1
  · refine ⟨0, Nat.zero_le _, rfl, ?_, ?_, ?_⟩
    · pH_ev
    · pH_ev
    · have hnp : s.v 13 = 3 + 2 * r.P.length := hsim.np
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals pH_ev
      · exact hctx.hn
      · exact hnp
      · exact hsim.nc
      · rw [hnp, List.take_zero, List.foldl_nil, nbInit, List.length_nil]
        ring
      · exact hctx.hn
      · rfl
      · exact hcu
      · exact hrt
      · rw [← funext hc]
        exact hsim.fb
      · exact hsim.P
      · intro i hi
        simp [nbInit] at hi
  · rintro s1 p m ⟨i, hi, rfl, h1, h2, h3⟩ hx hm
    have hil : i = r.P.length := by
      have h4 : s1.v 13 - s1.v 33 = 0 := h2.symm.trans hx
      rw [h3.np, h1] at h4
      omega
    subst hil
    rw [List.take_length] at h3
    exact ⟨h3, by omega⟩

/-- The array holds the list `l` from position `b` on. -/
private def pH_At (f : ℕ → ℕ) (b : ℕ) (l : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), f (b + i) = l[i]

private theorem pH_At_append {f : ℕ → ℕ} {b b' : ℕ} {l l' : List ℕ} (h : pH_At f b l)
    (h' : pH_At f b' l') (hb : b' = b + l.length) : pH_At f b (l ++ l') := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hh : i < l.length
  · rw [List.getElem_append_left hh]
    exact h i hh
  · rw [List.getElem_append_right (by omega), ← h' (i - l.length) (by omega)]
    congr 1
    omega

private theorem pH_len_pairs (P : List (ℕ × ℕ)) : (encodePairs P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [show encodePairs (p :: P) = p.1 :: p.2 :: encodePairs P from rfl]
    simp only [List.length_cons, ih]
    ring

private theorem pH_At_pairs {f : ℕ → ℕ} {b : ℕ} {P : List (ℕ × ℕ)} (h : PairsAt f b P) :
    pH_At f b (encodePairs P) := by
  induction P generalizing b with
  | nil =>
    intro i hi
    simp [encodePairs] at hi
  | cons p P ih =>
    rw [show encodePairs (p :: P) = [p.1, p.2] ++ encodePairs P from rfl]
    refine pH_At_append (b' := b + 2) ?_ (ih ?_) rfl
    · intro i hi
      have h0 := h 0 (by simp)
      simp only [List.length_cons, List.length_nil] at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact h0.1
      · exact h0.2
    · intro i hi
      have h0 := h (i + 1) (by simpa using hi)
      rw [show b + 2 * (i + 1) = b + 2 + 2 * i by ring] at h0
      simpa using h0

/-- Invariant of the loop of `outC` after `i` labels; `f` is the output array before it. -/
private def pH_outI (n ans W : ℕ) (f : ℕ → ℕ) (s : St) (p : ℕ) : Prop :=
  ∃ i ≤ n, p = 5 * (n - i) ∧ s.v 0 = ans ∧ s.v 2 = n ∧ s.v 33 = i ∧ s.v 31 = W + i ∧
    s.v 32 = n - i ∧ ∀ j, s.a 1 j = if W ≤ j ∧ j < W + i then j - W else f j

private theorem pH_outC {w : List ℕ} {n ans : ℕ} {P : List (ℕ × ℕ)} (hP0 : P ≠ []) {c : ℕ → ℕ}
    {b : NB}
    {s : St} (h : pH_Net n ans P c b s) :
    WP w outC s fun s' m => s'.v 0 = ans ∧
      s'.v 1 = 7 + 2 * P.length + 2 * b.ar.length + n - 1 ∧ s'.a 1 0 = s'.v 1 ∧
      pH_At (s'.a 1) 1 ([P.length, (P.getLast hP0).2] ++ encodePairs P ++
        [b.nv, b.nv - 1, b.ar.length] ++ encodePairs b.ar ++ [n] ++ List.range n) ∧
      m ≤ 5 * n + 20 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h
  have hl : 0 < P.length := List.length_pos_iff.2 hP0
  have hlast : s.a 1 (s.v 13 - 1) = (P.getLast hP0).2 := by
    rw [g3, List.getLast_eq_getElem, ← (g11 (P.length - 1) (by omega)).2]
    congr 1
    omega
  simp only [outC, cs]
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  pH_op
  rw [ite_eq_right (show ¬ s.v 13 - 1 = 1 by omega), hlast]
  generalize hf : Function.update _ (s.v 31) _ = f
  refine WP.seq (WP.whl (pH_outI n ans (s.v 31 + 1) f) ?_ (p := 5 * n) ?_ ?_)
  · rintro s1 p ⟨i, hi, rfl, h0, h1, h2, h3, h4, h5⟩ hx
    pH_op
    pH_op
    pH_op
    pH_last
    refine ⟨5 * (n - (i + 1)), ⟨i + 1, ?_, rfl, ?_⟩, ?_⟩
    · by_contra hh
      exact hx (by rw [h4]; omega)
    · pH_ev
      refine ⟨h0, h1, by omega, by omega, by omega, ?_⟩
      intro j
      rw [h2, h3]
      by_cases hj : j = s.v 31 + 1 + i
      · rw [ite_eq_left hj, ite_eq_left (by omega)]
        omega
      · rw [ite_eq_right hj, h5 j]
        congr 1
        simp only [eq_iff_iff]
        omega
    · have : i < n := by
        by_contra hh
        exact hx (by rw [h4]; omega)
      omega
  · refine ⟨0, Nat.zero_le _, rfl, ?_⟩
    pH_ev
    refine ⟨g1, g2, trivial, trivial, g2, ?_⟩
    intro j
    rw [ite_eq_right (by omega)]
  rintro s1 p m1 ⟨i, hi, rfl, h0, h1, h2, h3, h4, h5⟩ hx hm1
  have hin : i = n := by
    have : n - i = 0 := h4.symm.trans hx
    omega
  subst hin
  pH_op
  pH_last
  refine ⟨h0, by omega, trivial, ?_, by omega⟩
  have hfv : ∀ j, j ≠ 0 → j < s.v 31 + 1 → Function.update (s1.a 1) 0 (s1.v 31 - 1) j = f j := by
    intro j j1 j2
    rw [Function.update_of_ne j1, h5 j, ite_eq_right (by omega)]
  refine pH_At_append (b' := s.v 31 + 1) (pH_At_append (b' := s.v 31) (pH_At_append
    (b' := 6 + 2 * P.length) (pH_At_append (b' := 3 + 2 * P.length) (pH_At_append (b' := 3)
    ?_ ?_ rfl) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [hfv _ (by omega) (by omega), ← hf]
    simp only [Function.update_apply]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact g4
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
      rfl
  · refine pH_At_pairs (pH_pairs_congr g11 fun j j1 j2 => ?_)
    rw [hfv _ (by omega) (by omega), ← hf]
    simp only [Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [hfv _ (by omega) (by omega), ← hf]
    simp only [Function.update_apply]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      exact g6
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), g6]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact g7
  · simp only [List.length_append, pH_len_pairs, List.length_cons, List.length_nil]
    omega
  · refine pH_At_pairs (pH_pairs_congr g12 fun j j1 j2 => ?_)
    rw [hfv _ (by omega) (by omega), ← hf]
    simp only [Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [List.length_append, pH_len_pairs, List.length_cons, List.length_nil]
    omega
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    rw [hfv _ (by omega) (by omega), ← hf]
    simp [g2]
  · simp only [List.length_append, pH_len_pairs, List.length_cons, List.length_nil]
    omega
  · intro i hi
    rw [List.length_range] at hi
    rw [Function.update_of_ne (by omega), h5, ite_eq_left (by omega), List.getElem_range]
    omega
  · simp only [List.length_append, pH_len_pairs, List.length_cons, List.length_nil]
    omega

/-- The output for the picked pairs and their network. -/
private theorem pH_out : ∃ C : ℕ, ∀ {w : List ℕ} {n t k : ℕ} {r : RunState} {s : St},
    Ctx w n t k s → Sim n r s → 2 ≤ n → (hP0 : r.P ≠ []) →
    (∀ x, r.fb x = (r.P.map Prod.fst).count x) →
    s.a aCU = (fun _ => 0) → s.a aRT = (fun _ => 0) →
    WP w (cs [netC, outC]) s fun s' m => s'.v vAns = s.v vAns ∧
      s'.v vL = (encodeCertificates ⟨r.P, (r.P.getLast hP0).2⟩ (buildNet n r.P)).length ∧
      s'.a aOUT 0 = (encodeCertificates ⟨r.P, (r.P.getLast hP0).2⟩ (buildNet n r.P)).length ∧
      (∀ i : Fin (encodeCertificates ⟨r.P, (r.P.getLast hP0).2⟩ (buildNet n r.P)).length,
        s'.a aOUT (i.val + 1) =
          (encodeCertificates ⟨r.P, (r.P.getLast hP0).2⟩ (buildNet n r.P)).get i) ∧
      m + s'.v vL ≤ C * (r.P.length + n + 1) := by
  refine ⟨100, fun {w n t k r s} hctx hsim hn hP0 hfb hcu hrt => ?_⟩
  change WP w (.seq netC outC) s _
  refine WP.seq (WP.mono (pH_net hctx hsim hfb (fun p hp => List.one_le_count_iff.2
    (List.mem_map_of_mem hp)) hcu hrt) ?_)
  rintro s1 m1 ⟨h1, h2⟩
  refine WP.mono (pH_outC hP0 h1) ?_
  rintro s2 m2 ⟨q1, q2, q3, q4, q5⟩
  have hlen := pH_fold_len (fun x => (r.P.map Prod.fst).count x) r.P (nbInit n)
  have he : encodeCertificates ⟨r.P, (r.P.getLast hP0).2⟩ (buildNet n r.P) =
      [r.P.length, (r.P.getLast hP0).2] ++ encodePairs r.P ++
        [(nbRun n r.P).nv, (nbRun n r.P).nv - 1, (nbRun n r.P).ar.length] ++
        encodePairs (nbRun n r.P).ar ++ [n] ++ List.range n := by
    simp [encodeCertificates, buildNet]
  have hL : s2.v 1 = (encodeCertificates ⟨r.P, (r.P.getLast hP0).2⟩ (buildNet n r.P)).length := by
    rw [he, q2]
    simp only [List.length_append, pH_len_pairs, List.length_cons, List.length_nil,
      List.length_range, nbRun]
    omega
  refine ⟨q1, hL, q3.trans hL, fun i => ?_, ?_⟩
  · have hi := i.2
    rw [List.get_eq_getElem, Nat.add_comm]
    simp only [he] at hi ⊢
    exact q4 i.1 hi
  · have : (nbInit n).ar.length = 0 := rfl
    change m1 + m2 + s2.v 1 ≤ _
    omega

end Frames

section Runs

/-! ### The program of one run -/

/-! #### Symbolic execution -/

private theorem pG_op {w : List ℕ} {o : Op} {s : St} {Q : St → ℕ → Prop} :
    WP w (.op o) s Q ↔ o.ok w s ∧ Q (o.ev w s) 1 := by
  constructor
  · rintro ⟨m, s', h, hQ⟩
    cases h with
    | op h => exact ⟨h, hQ⟩
  · rintro ⟨h, hQ⟩
    exact WP.op h hQ

private theorem pG_seq {w : List ℕ} {c d : ArrayCmd} {s : St} {Q : St → ℕ → Prop} :
    WP w (.seq c d) s Q ↔ WP w c s fun s' m => WP w d s' fun s'' m' => Q s'' (m + m') := by
  constructor
  · rintro ⟨m, s', h, hQ⟩
    cases h with
    | seq h h' => exact ⟨_, _, h, _, _, h', hQ⟩
  · exact WP.seq

private theorem pG_ite {w : List ℕ} {x : ℕ} {c d : ArrayCmd} {s : St} {Q : St → ℕ → Prop} :
    WP w (.ite x c d) s Q ↔ if s.v x = 0 then WP w c s fun s' m => Q s' (m + 1)
      else WP w d s fun s' m => Q s' (m + 1) := by
  constructor
  · rintro ⟨m, s', h, hQ⟩
    cases h with
    | ite0 hx h => rw [ite_eq_left hx]; exact ⟨_, _, h, hQ⟩
    | ite1 hx h => rw [ite_eq_right hx]; exact ⟨_, _, h, hQ⟩
  · intro h
    split_ifs at h with hx
    · exact WP.ite (fun _ => h) fun h' => absurd hx h'
    · exact WP.ite (fun h' => absurd h' hx) fun _ => h

private theorem pG_vV (s : St) (x n i : ℕ) : (s.setV x n).v i = if i = x then n else s.v i := by
  simp [St.setV, Function.update_apply]

private theorem pG_aV (s : St) (x n : ℕ) : (s.setV x n).a = s.a := rfl

private theorem pG_vA (s : St) (j i n : ℕ) : (s.setA j i n).v = s.v := rfl

private theorem pG_aA (s : St) (j i n j' : ℕ) :
    (s.setA j i n).a j' = if j' = j then Function.update (s.a j) i n else s.a j' := by
  by_cases h : j' = j
  · subst h; simp [St.setA]
  · simp [St.setA, h]

private theorem pG_key {n x y a b : ℕ} (hy : y < n) (hb : b < n) :
    x * n + y = a * n + b ↔ x = a ∧ y = b := by
  constructor
  · intro h
    have h1 : x = a := by
      have hx := congrArg (· / n) h
      simpa [Nat.add_div_of_dvd_right, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hb,
        Nat.pos_of_ne_zero (by omega : n ≠ 0)] using hx
    subst h1
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem pG_linked {nx : ℕ → ℕ} {g v : ℕ} : ∀ {l : List ℕ} {h : ℕ}, g ∉ l → Linked nx h l →
    Linked (Function.update nx g v) h l
  | [], _, _, h => h
  | p :: l, h, hg, hl => by
    obtain ⟨h1, h2, h3⟩ := hl
    have hp : p ≠ g := fun h' => hg (by simp [h'])
    refine ⟨h1, h2, ?_⟩
    rw [Function.update_of_ne hp]
    exact pG_linked (fun h' => hg (List.mem_cons_of_mem _ h')) h3

/-- Symbolic execution of straight-line code. -/
local macro "pG_x" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (decide := true) only [cs, pG_seq, pG_op, pG_ite, Op.ok, Op.ev, Opd.ev, pG_vV,
    pG_aV, pG_vA, pG_aA, Nat.add_zero, true_and, and_true, implies_true, ite_true, ite_false,
    $h,*])

/-! #### `RunState.arrive` -/

private theorem pG_upd2 {f : ℕ → ℕ} {a b : ℕ} (hab : a ≠ b) (F : ℕ → ℕ) :
    Function.update (Function.update f a (F (f a))) b (F (Function.update f a (F (f a)) b)) =
      upd2 f a b F := by
  funext z
  by_cases hz : z = b
  · subst hz; simp [upd2, Function.update_of_ne hab.symm]
  · by_cases hz' : z = a
    · subst hz'; simp [upd2, Function.update_of_ne hz]
    · simp [upd2, hz, hz']

/-- The variables in `V` and the arrays in `A` are unchanged. -/
private def pG_K (V A : ℕ → Prop) (s s' : St) : Prop :=
  (∀ i, V i → s'.v i = s.v i) ∧ (∀ j, A j → s'.a j = s.a j)

private theorem pG_K.trans {V A V' A' V'' A'' : ℕ → Prop} {s s' s'' : St} (h : pG_K V A s s')
    (h' : pG_K V' A' s' s'') (hV : ∀ i, V'' i → V i ∧ V' i) (hA : ∀ i, A'' i → A i ∧ A' i) :
    pG_K V'' A'' s s'' :=
  ⟨fun i hi => (h'.1 i (hV i hi).2).trans (h.1 i (hV i hi).1),
    fun j hj => (h'.2 j (hA j hj).2).trans (h.2 j (hA j hj).1)⟩

private theorem pG_K.mono {V A V' A' : ℕ → Prop} {s s' : St} (h : pG_K V A s s')
    (hV : ∀ i, V' i → V i) (hA : ∀ i, A' i → A i) : pG_K V' A' s s' :=
  ⟨fun i hi => h.1 i (hV i hi), fun i hi => h.2 i (hA i hi)⟩

private theorem pG_K.setV {V A : ℕ → Prop} {s s' : St} {x c : ℕ} (h : pG_K V A (s.setV x c) s')
    (hx : ∀ i, V i → i ≠ x) : pG_K V A s s' :=
  ⟨fun i hi => (h.1 i hi).trans (by rw [pG_vV, ite_eq_right (hx i hi)]), h.2⟩

private theorem pG_K.setA {V A : ℕ → Prop} {s s' : St} {j i c : ℕ} (h : pG_K V A (s.setA j i c) s')
    (hx : ∀ i, A i → i ≠ j) : pG_K V A s s' :=
  ⟨h.1, fun k hk => (h.2 k hk).trans (by rw [pG_aA, ite_eq_right (hx k hk)])⟩

/-- What the commands for `RunState.arrive` leave unchanged. -/
private abbrev pG_Keep : St → St → Prop :=
  pG_K (fun i => i < 9 ∨ (12 < i ∧ i < 19) ∨ (19 < i ∧ i < 24) ∨ i = 11 ∨ (28 < i ∧ i < 47))
    fun j => j < 9 ∨ j = 11 ∨ j = 14 ∨ 20 < j

private theorem pG_vV' {s : St} {x n i : ℕ} (h : i ≠ x) : (s.setV x n).v i = s.v i := by
  rw [pG_vV, ite_eq_right h]

private theorem pG_aA' {s : St} {j i n j' : ℕ} (h : j' ≠ j) : (s.setA j i n).a j' = s.a j' := by
  rw [pG_aA, ite_eq_right h]

/-- `omega` after the names of variables and arrays are replaced by numbers. -/
local macro "pG_o" : tactic =>
  `(tactic| (simp only [vN, vT, vNR, vAL, vQH, vQT, vNP, vNC, vIP, vSP, vG, vY, vA, vX, vI, vPP,
    vPN, vT0,
    vT1, vT2, vT3, vT4, vT5, vT6, vW, vD, vH, vPS, vPC, aINP, aOUT, aROW, aFR, aPAR, aWT, aNX, aREM,
    aDEG, aSM, aFB, aEN, aRX, aRY, aRC, aRH, aQ, aSTK, aCU, aRT, ne_eq,
    true_or, or_true] at * <;> omega))

/-- Closes `pG_Keep` goals after straight-line code. -/
local macro "pG_k" : tactic =>
  `(tactic| exact ⟨fun i hi => by simp (disch := pG_o) only [pG_vV', pG_vA],
      fun j hj => by simp (disch := pG_o) only [pG_aV, pG_aA']⟩)

private theorem pG_open {w : List ℕ} {n : ℕ} {r : RunState} {s : St} {a b : ℕ} (hs : Sim n r s)
    (hrow : ∀ x < n, s.a aROW x = x * n) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hva : s.v vA = a) (hvb : s.v vY = b) :
    WP w openC s fun s' m => Sim n (r.open a b) s' ∧ s'.v vT3 = (r.open a b).en a b ∧
      s'.v vA = a ∧ s'.v vQT = s.v vQT ∧ pG_Keep s s' ∧ s'.a aNX = s.a aNX ∧ m ≤ 40 := by
  have e1 : s.a aEN (a * n + b) = r.en a b := hs.en a ha b hb
  have e2 := hrow a ha
  have e3 := hrow b hb
  by_cases h0 : r.en a b = 0
  · pG_x [openC, incA, hva, hvb, e1, e2, e3, h0]
    simp only [RunState.open, h0, ite_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by pG_k⟩
    all_goals pG_x [hs.nr, hs.al, hs.np, hs.nc, hs.par, hs.wt, hs.rem, hs.deg, hs.sm, hs.fb, hs.rx,
      hs.ry, hs.rc, hs.qt]
    · exact pG_upd2 hab (· + 1)
    · exact pG_upd2 hab (· + (r.nr + 1))
    · intro x hx y hy
      simp only [Function.update_apply, pG_key hy hb, pG_key hy ha, updE]
      by_cases h1 : x = a ∧ y = b
      · simp [h1]
      · by_cases h2 : x = b ∧ y = a
        · simp [h2]
        · simp [h1, h2, hs.en x hx y hy]
    · exact hs.rl
    · exact hs.q
    · exact hs.P
    · simp [updE]
  · pG_x [openC, incA, hva, hvb, e1, e2, e3, h0]
    have ho : r.open a b = r := by rw [RunState.open, ite_eq_right h0]
    rw [ho]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, by pG_k⟩
    all_goals pG_x [hs.nr, hs.al, hs.np, hs.nc, hs.par, hs.wt, hs.rem, hs.deg, hs.sm, hs.fb, hs.rx,
      hs.ry, hs.rc, hs.qt]
    · exact hs.en
    · exact hs.rl
    · exact hs.q
    · exact hs.P

private theorem pG_q {n : ℕ} {r : RunState} {s : St} (hs : Sim n r s) (q : List ℕ) {f : ℕ → ℕ}
    (hf : ∀ i, f i = if h : s.v vQT ≤ i ∧ i - s.v vQT < q.length then q[i - s.v vQT] else
      s.a aQ i) (i : ℕ) (h : i < (r.q ++ q).length) : f (s.v vQH + i) = (r.q ++ q)[i] := by
  have e := hs.qt
  rw [hf, List.getElem_append]
  rw [List.length_append] at h
  split_ifs with h1 h2 h2
  · omega
  · congr 1; omega
  · exact hs.q i h2
  · omega

private theorem pG_form {w : List ℕ} {n : ℕ} {r : RunState} {s : St} {g a b : ℕ} (hs : Sim n r s)
    (hrow : ∀ x < n, s.a aROW x = x * n) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hva : s.v vA = a) (hvb : s.v vY = b) (hvg : s.v vG = g) (hg : g ≠ 0)
    (hgr : ∀ i, g ∉ r.rl i) :
    WP w formC s fun s' m => Sim n (r.form g a b) s' ∧ pG_Keep s s' ∧
      (∀ h l, g ∉ l → Linked (s.a aNX) h l → Linked (s'.a aNX) h l) ∧ m ≤ 60 := by
  simp only [formC, cs]
  refine WP.seq ((pG_open hs hrow ha hb hab hva hvb).mono ?_)
  rintro s1 m1 ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have e1 : s1.v vY = b := by rw [h5.1 vY (by pG_o), hvb]
  have e2 : s1.v vG = g := by rw [h5.1 vG (by pG_o), hvg]
  have hrl : (r.open a b).rl = r.rl := by rw [RunState.open]; split_ifs <;> rfl
  have hq : (r.open a b).q = r.q := by rw [RunState.open]; split_ifs <;> rfl
  pG_x [incA, h2, h3, e1, e2]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    h5.trans (by pG_k) (fun _ h => ⟨h, h⟩) (fun _ h => ⟨h, h⟩), ?_, by omega⟩
  all_goals try pG_x
      [h1.nr, h1.al, h1.np, h1.nc, h1.par, h1.wt, h1.rem, h1.deg, h1.sm, h1.fb, h1.rx,
    h1.ry, h1.rc, h1.qt, RunState.form]
  · exact h1.en
  · intro i
    by_cases hi : i = (r.open a b).en a b
    · subst hi; simp
    · simp [hi, h1.rc]
  · intro i
    by_cases hi : i = (r.open a b).en a b
    · subst hi
      simp only [Function.update_self, Linked]
      exact ⟨trivial, hg, pG_linked (by rw [hrl]; exact hgr _) (h1.rl _)⟩
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact pG_linked (by rw [hrl]; exact hgr _) (h1.rl _)
  · rw [hq]; simp; omega
  · have := pG_q h1 [a, b] (f := Function.update (Function.update (s1.a aQ) (s1.v vQT) a)
      (s1.v vQT + 1) b) ?_
    · rw [hq, h1.qt] at this; rw [h1.qt] at *; exact this
    · intro i
      simp only [Function.update_apply, List.length_cons, List.length_nil]
      split_ifs with h8 h9 h9 h10 h10
      · subst h8; simp
      · omega
      · subst h9; simp
      · omega
      · omega
      · rfl
  · exact h1.P
  · intro h l hl hh
    rw [h6]
    exact pG_linked hl hh

private theorem pG_simV {n : ℕ} {r : RunState} {s : St} (hs : Sim n r s) {x c : ℕ}
    (hx : x < 9 ∨ 14 < x) :
    Sim n r (s.setV x c) := by
  constructor
  all_goals simp (disch := pG_o) only [pG_vV', pG_aV]
  · exact hs.nr
  · exact hs.al
  · exact hs.np
  · exact hs.nc
  · exact hs.par
  · exact hs.wt
  · exact hs.rem
  · exact hs.deg
  · exact hs.sm
  · exact hs.fb
  · exact hs.en
  · exact hs.rx
  · exact hs.ry
  · exact hs.rc
  · exact hs.rl
  · exact hs.qt
  · exact hs.q
  · exact hs.P

private theorem pG_arrive {w : List ℕ} {n : ℕ} {r : RunState} {s : St} {pend : List ℕ} {g y : ℕ}
    (hs : Sim n r s) (hrow : ∀ x < n, s.a aROW x = x * n) (hvg : s.v vG = g) (hvy : s.v vY = y)
    (hok : ArrOK n r pend g y) :
    WP w arriveC s fun s' m => Sim n (r.arrive g y) s' ∧ pG_Keep s s' ∧
      (∀ h, Linked (s.a aNX) h pend → Linked (s'.a aNX) h pend) ∧ m ≤ 80 := by
  by_cases hg : g = 0
  · pG_x [arriveC, hvg, hg]
    rw [RunState.arrive, ite_eq_left rfl]
    exact ⟨pG_simV hs (by omega), by pG_k, fun _ h => h⟩
  · by_cases hw : r.wt g = 0
    · pG_x [arriveC, hvg, hvy, hg, hs.wt, hw]
      rw [RunState.arrive, ite_eq_right hg, ite_eq_left hw]
      refine ⟨?_, by pG_k, fun _ h => h⟩
      have h1 := pG_simV (x := vT1) (c := y + 1) (pG_simV (x := vT0) (c := 0) hs (by pG_o))
        (by pG_o)
      refine ⟨h1.nr, h1.al, h1.np, h1.nc, h1.par, ?_, h1.rem, h1.deg, h1.sm, h1.fb, h1.en, h1.rx,
        h1.ry, h1.rc, h1.rl, h1.qt, h1.q, h1.P⟩
      pG_x [h1.wt]
    · obtain ⟨hy, hok⟩ := hok
      obtain ⟨h1, h2, h3, h4⟩ := hok hg hw
      pG_x [arriveC, hvg, hg, hs.wt, hw]
      rw [RunState.arrive, ite_eq_right hg, ite_eq_right hw]
      refine (pG_form (pG_simV (pG_simV hs (by pG_o)) (by pG_o)) hrow h3 hy h4 ?_ ?_ ?_ hg
        h2).mono ?_
      · pG_x []
      · pG_x [hvy]
      · pG_x [hvg]
      · rintro s' m ⟨h5, h6, h7, h8⟩
        exact ⟨h5, (h6.setV fun i hi => by pG_o).setV fun i hi => by pG_o,
          fun h => h7 h _ h1, by omega⟩

/-! #### Reading the input -/

private theorem pG_rd {w : List ℕ} {s : St} {x i : ℕ} {Q : St → ℕ → Prop} (hi : i ≠ vT6)
    (hinp : ∀ j < KR, s.a aINP j = w.getD j 0) (hw : s.v i < w.length)
    (hQ : Q ((s.setV vT6 (s.v i - 63)).setV x (w.getD (s.v i) 0)) 3) : WP w (rdC x i) s Q := by
  by_cases h : s.v i - 63 = 0
  · have h1 : s.v i < KR := by simp only [KR]; omega
    simpa only [rdC, cs, pG_seq, pG_op, pG_ite, Op.ok, Op.ev, Opd.ev, pG_vV, pG_aV, ite_true, h,
      true_and, ite_eq_right hi, Nat.add_zero, hinp _ h1] using hQ
  · have h1 : KR ≤ s.v i := by simp only [KR]; omega
    simpa only [rdC, cs, pG_seq, pG_op, pG_ite, Op.ok, Op.ev, Opd.ev, pG_vV, pG_aV, ite_true, h,
      true_and, ite_eq_right hi, Nat.add_zero, ite_false, h1, hw] using hQ

/-- Read the pending subtrees, each with its parent node. -/
private def pG_go (r : RunState) (o : ℕ) : List (ℕ × PlaneTree ℕ) → RunState
  | [] => r
  | (g, T) :: l => pG_go (r.parseT g o T) (o + len T) l

private def pG_goOK (n : ℕ) (r : RunState) (o : ℕ) : List (ℕ × PlaneTree ℕ) → Prop
  | [] => True
  | (g, T) :: l => ParseOK n r g o T ∧ pG_goOK n (r.parseT g o T) (o + len T) l

private theorem pG_go_parseF (r : RunState) (o : ℕ) (Ts : List (PlaneTree ℕ)) :
    pG_go r o (Ts.map fun T => (0, T)) = r.parseF o Ts := by
  induction Ts generalizing r o with
  | nil => rfl
  | cons T Ts ih => exact ih _ _

private theorem pG_goOK_parseF {n : ℕ} {r : RunState} {o : ℕ} {Ts : List (PlaneTree ℕ)}
    (h : ParseFOK n r o Ts) : pG_goOK n r o (Ts.map fun T => (0, T)) := by
  induction Ts generalizing r o with
  | nil => trivial
  | cons T Ts ih => exact ⟨h.1, ih h.2⟩

private theorem pG_drop {w : List ℕ} {i a : ℕ} {b : List ℕ} (h : w.drop i = a :: b) :
    i < w.length ∧ w.getD i 0 = a ∧ w.drop (i + 1) = b := by
  have hi : i < w.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
  exact ⟨hi, by rw [List.getD_eq_getElem _ _ hi]; exact h.1, h.2⟩

/-- What `parseC` leaves unchanged. -/
private abbrev pG_KeepP : St → St → Prop :=
  pG_K (fun i => i < 9 ∨ i = 11 ∨ i = 13 ∨ i = 14) fun j => j < 8 ∨ j = 11 ∨ j = 14 ∨ 21 < j

private structure pG_PI (w : List ℕ) (n : ℕ) (s0 : St) (rf : RunState) (s : St) (p : ℕ) : Prop where
  keep : pG_KeepP s0 s
  ex : ∃ r pend, Sim n r s ∧ s.v vSP = pend.length ∧
    (∀ (i : ℕ) (h : i < pend.length), s.a aSTK (pend.length - i) = (pend[i]).1) ∧
    w.drop (s.v vIP) = pend.flatMap (fun q => encodeTree q.2) ∧
    pG_go r (s.v vIP) pend = rf ∧ pG_goOK n r (s.v vIP) pend ∧
    120 * (pend.flatMap fun q => encodeTree q.2).length ≤ p

private theorem pG_parseBody {w : List ℕ} {n : ℕ} {s0 : St} {rf : RunState}
    (hinp : ∀ j < KR, s0.a aINP j = w.getD j 0) (hrow : ∀ x < n, s0.a aROW x = x * n) (s : St)
    (p : ℕ) (hI : pG_PI w n s0 rf s p) (hx : s.v vSP ≠ 0) :
    WP w parseBody s fun s' m => ∃ p', pG_PI w n s0 rf s' p' ∧ m + 1 + p' ≤ p := by
  obtain ⟨hk, r, pend, h1, h2, h3, h4, h5, h6, h7⟩ := hI
  have hinp' : ∀ j < KR, s.a aINP j = w.getD j 0 := fun j hj => by
    rw [hk.2 aINP (by pG_o)]; exact hinp j hj
  have hrow' : ∀ x < n, s.a aROW x = x * n := fun j hj => by
    rw [hk.2 aROW (by pG_o)]; exact hrow j hj
  match pend with
  | [] => exact absurd h2 hx
  | (g, .leaf x) :: pend =>
    simp only [List.flatMap_cons, encodeTree, List.cons_append, List.nil_append] at h4
    obtain ⟨h8, h9, h10⟩ := pG_drop h4
    obtain ⟨h11, h12, h13⟩ := pG_drop h10
    have h14 := h3 0 (by simp)
    simp only [List.length_cons, Nat.sub_zero, List.getElem_cons_zero] at h14 h2
    simp only [List.flatMap_cons, encodeTree, List.length_append, List.length_cons,
      List.length_nil] at h7
    simp only [parseBody, cs]
    pG_x []
    refine pG_rd (by pG_o) hinp' (by pG_x []; exact h8) ?_
    pG_x [h9]
    refine pG_rd (by pG_o) hinp' (by pG_x []; exact h11) ?_
    pG_x [h2, h14, h12]
    refine (pG_arrive (r := r) (pend := []) (g := g) (y := x) (n := n) ?_ ?_ ?_ ?_
      h6.1).mono ?_
    · repeat refine pG_simV ?_ (by pG_o)
      exact h1
    · exact hrow'
    · pG_x []
    · pG_x []
    rintro s' m ⟨a1, a2, -, a4⟩
    have b1 : s'.v vSP = pend.length := by
      rw [a2.1 vSP (by pG_o)]; pG_x []; omega
    have b2 : s'.v vIP = s.v vIP + 2 := by rw [a2.1 vIP (by pG_o)]; pG_x []
    have b3 : s'.a aSTK = s.a aSTK := by rw [a2.2 aSTK (by pG_o)]; rfl
    refine ⟨p - (m + 20), ⟨hk.trans (V' := fun i => i < 9 ∨ i = 11 ∨ i = 13 ∨ i = 14)
      (A' := fun j => j < 8 ∨ j = 11 ∨ j = 14 ∨ 21 < j) ?_ (fun _ h => ⟨h, h⟩)
      (fun _ h => ⟨h, h⟩), _, pend, a1, b1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have a3 : pG_KeepP _ s' := a2.mono (fun i hi => by pG_o) fun i hi => by pG_o
      iterate 8 replace a3 := a3.setV fun i hi => by pG_o
      exact a3
    · intro i hi
      have := h3 (i + 1) (by simpa using hi)
      rw [b3]
      simpa using this
    · rw [b2]; exact h13
    · rw [b2]; exact h5
    · rw [b2]; exact h6.2
    · omega
    · omega
  | (g, .node l h) :: pend =>
    simp only [List.flatMap_cons, encodeTree, List.cons_append] at h4
    obtain ⟨h8, h9, h10⟩ := pG_drop h4
    have h14 := h3 0 (by simp)
    simp only [List.length_cons, Nat.sub_zero, List.getElem_cons_zero] at h14 h2
    simp only [List.flatMap_cons, encodeTree, List.length_append, List.length_cons] at h7
    simp only [parseBody, cs]
    pG_x []
    refine pG_rd (by pG_o) hinp' (by pG_x []; exact h8) ?_
    pG_x [h9, h2, h14, Nat.add_sub_cancel]
    refine ⟨p - 60, ⟨hk.trans (V' := fun i => i < 9 ∨ i = 11 ∨ i = 13 ∨ i = 14)
      (A' := fun j => j < 8 ∨ j = 11 ∨ j = 14 ∨ 21 < j) (by pG_k) (fun _ h => ⟨h, h⟩)
      (fun _ h => ⟨h, h⟩), { r with par := Function.update r.par (s.v vIP) g },
      (s.v vIP, l) :: (s.v vIP, h) :: pend, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · constructor
      all_goals pG_x [h1.par]
      · exact h1.nr
      · exact h1.al
      · exact h1.np
      · exact h1.nc
      · exact h1.wt
      · exact h1.rem
      · exact h1.deg
      · exact h1.sm
      · exact h1.fb
      · exact h1.en
      · exact h1.rx
      · exact h1.ry
      · exact h1.rc
      · exact h1.rl
      · exact h1.qt
      · exact h1.q
      · exact h1.P
    · pG_x []; simp
    · intro i hi
      pG_x []
      match i with
      | 0 => simp
      | 1 => simp
      | i + 2 =>
        have := h3 (i + 1) (by simpa using hi)
        simp only [List.length_cons, List.getElem_cons_succ] at this hi ⊢
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ← this]
        congr 1; omega
    · pG_x []
      rw [h10]; simp
    · pG_x []
      rw [← h5]
      simp only [pG_go, RunState.parseT, pE_len_node]
      congr 1; omega
    · pG_x []
      simp only [pG_goOK, ParseOK, pE_len_node] at h6 ⊢
      have h15 : s.v vIP + (1 + len l + len h) = s.v vIP + 1 + len l + len h := by omega
      rw [h15] at h6
      exact ⟨h6.1.1, h6.1.2, h6.2⟩
    · simp only [List.flatMap_cons, List.length_append]
      exact Nat.le_sub_of_add_le (by omega)
    · omega

private theorem pG_len_leaves (T : PlaneTree ℕ) : len T + 1 = 3 * T.leaves.card := by
  induction T with
  | leaf a => simp [len, encodeTree, PlaneTree.leaves]
  | node l r hl hr => rw [pE_len_node, PlaneTree.leaves, Multiset.card_add]; omega

private theorem pG_len_input {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) :
    (Ts.flatMap encodeTree).length ≤ 3 * (n * Ts.length) := by
  induction Ts with
  | nil => simp
  | cons T Ts ih =>
    have h1 := ih fun T hT => hX T (List.mem_cons_of_mem _ hT)
    have h2 := pG_len_leaves T
    rw [hX T (by simp)] at h2
    simp only [Finset.range_val, Multiset.card_range, len] at h2
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

private theorem pG_parse {w : List ℕ} {n k : ℕ} {s : St} {Ts : List (PlaneTree ℕ)}
    (hw : w = [n, Ts.length, 0, k] ++ Ts.flatMap encodeTree) (hX : OnX n Ts)
    (hinp : ∀ j < KR, s.a aINP j = w.getD j 0) (hrow : ∀ x < n, s.a aROW x = x * n)
    (ht : s.v vT = Ts.length) (hs : Sim n RunState.init s) (hstk : s.a aSTK = fun _ => 0)
    (hok : ParseFOK n RunState.init 4 Ts) :
    WP w parseC s fun s' m => Sim n (RunState.init.parseF 4 Ts) s' ∧ pG_KeepP s s' ∧
      m ≤ 360 * (n * Ts.length) + 10 := by
  simp only [parseC, cs]
  pG_x [ht]
  refine WP.whl (pG_PI w n s (RunState.init.parseF 4 Ts))
      (fun s p h hx => pG_parseBody hinp hrow s p h hx)
    (p := 360 * (n * Ts.length)) ⟨by pG_k, RunState.init,
      Ts.map fun T => (0, T), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ ?_
  · exact pG_simV (pG_simV hs (by pG_o)) (by pG_o)
  · pG_x [List.length_map]
  · intro i hi
    pG_x [hstk]
    simp
  · pG_x [hw]
    simp [List.flatMap_map]
  · pG_x []
    exact pG_go_parseF _ _ _
  · pG_x []
    exact pG_goOK_parseF hok
  · have := pG_len_input hX
    rw [List.flatMap_map]
    change 120 * (Ts.flatMap encodeTree).length ≤ _
    omega
  · rintro s' p' m ⟨h1, r, pend, h2, h3, h4, h5, h6, h7, h8⟩ hx hm
    rw [hx] at h3
    obtain rfl : pend = [] := List.eq_nil_of_length_eq_zero h3.symm
    obtain rfl : r = _ := h6
    exact ⟨h2, h1, by omega⟩

/-! #### `RunState.pick` -/

private theorem pG_close {w : List ℕ} {n : ℕ} {r : RunState} {s : St} {i x y : ℕ} (hs : Sim n r s)
    (hrow : ∀ x < n, s.a aROW x = x * n) (hvi : s.v vI = i) (hvx : s.v vX = x) (hvy : s.v vY = y)
    (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    WP w closeC s fun s' m => Sim n (r.close i x y) s' ∧ Linked (s'.a aNX) (s'.v vPP) (r.rl i) ∧
      pG_K (fun j => j < 9 ∨ j = 11 ∨ (17 < j ∧ j < 22) ∨ (28 < j ∧ j < 47))
        (fun j => (j < 8 ∧ j ≠ 1) ∨ j = 8 ∨ 20 < j) s s' ∧ s'.v vQT = s.v vQT ∧ m ≤ 60 := by
  have e2 := hrow x hx
  have e3 := hrow y hy
  simp only [closeC, incA, decA]
  pG_x [hvi, hvx, hvy, e2, e3]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by pG_k⟩
  all_goals try pG_x [hs.nr, hs.al, hs.np, hs.nc, hs.par, hs.wt, hs.rem, hs.deg, hs.sm, hs.fb,
    hs.rx, hs.ry, hs.rc, hs.qt, RunState.close]
  · simp; omega
  · simp
  · exact pG_upd2 hxy (· - 1)
  · exact pG_upd2 hxy (· - i)
  · intro a ha b hb
    simp only [Function.update_apply, pG_key hb hx, pG_key hb hy, updE]
    by_cases h1 : a = x ∧ b = y
    · simp [h1]
    · by_cases h2 : a = y ∧ b = x
      · simp [h2]
      · simp [h1, h2, hs.en a ha b hb]
  · intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hs.rc]
  · intro j
    by_cases hj : j = i
    · subst hj; simp [Linked]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hs.rl j
  · exact hs.q
  · intro j hj
    have h1 := hs.P
    rw [List.length_append, List.length_singleton] at hj
    by_cases h2 : j < r.P.length
    · obtain ⟨h3, h4⟩ := h1 j h2
      rw [List.getElem_append_left h2, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact ⟨h3, h4⟩
    · obtain rfl : j = r.P.length := by omega
      simp
  · exact hs.rl i

private theorem pG_lift {w : List ℕ} {n y : ℕ} {s0 : St} (hrow : ∀ x < n, s0.a aROW x = x * n)
    (hy : s0.v vY = y) : ∀ (l : List ℕ) {r : RunState} {s : St}, Sim n r s →
    pG_K (fun j => j < 9 ∨ j = 11 ∨ j = 18 ∨ j = 20 ∨ j = 21 ∨ (28 < j ∧ j < 47))
      (fun j => j < 9 ∨ 20 < j) s0 s → Linked (s.a aNX) (s.v vPP) l → LiftOK n r y l →
    WP w liftC s fun s' m => Sim n (r.lift l y) s' ∧
      pG_K (fun j => j < 9 ∨ j = 11 ∨ j = 18 ∨ j = 20 ∨ j = 21 ∨ (28 < j ∧ j < 47))
        (fun j => j < 9 ∨ 20 < j) s0 s' ∧ m ≤ 100 * l.length + 1
  | [], r, s, hs, hk, hl, _ => ⟨1, s, .whl0 hl, hs, hk, by simp⟩
  | p :: l, r, s, hs, hk, hl, hok => by
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h4, h5, h6, h7⟩ := hok
    have key : WP w (cs [get vPN aNX (.v vPP) (.c 0), get vG aPAR (.v vPP) (.c 0), arriveC,
        mov vPP (.v vPN)]) s fun s' m => Sim n (r.arrive (r.par p) y) s' ∧
          pG_K (fun j => j < 9 ∨ j = 11 ∨ j = 18 ∨ j = 20 ∨ j = 21 ∨ (28 < j ∧ j < 47))
            (fun j => j < 9 ∨ 20 < j) s0 s' ∧ Linked (s'.a aNX) (s'.v vPP) l ∧ m ≤ 90 := by
      simp only [cs]
      pG_x [h1, hs.par]
      refine (pG_arrive (pend := l) (y := y) (n := n)
        (pG_simV (pG_simV hs (by pG_o)) (by pG_o)) ?_ (by pG_x []) ?_ h6).mono ?_
      · intro x hx
        pG_x [hk.2 aROW (by pG_o)]
        exact hrow x hx
      · pG_x []
        rw [hk.1 vY (by pG_o), hy]
      · rintro s' m ⟨a1, a2, a3, a4⟩
        have a5 : s'.v vPN = s.a aNX p := by rw [a2.1 vPN (by pG_o)]; pG_x []
        pG_x [a5]
        refine ⟨pG_simV a1 (by pG_o), ?_, a3 _ h3, by omega⟩
        refine hk.trans (V' := fun j => j < 9 ∨ j = 11 ∨ j = 18 ∨ j = 20 ∨ j = 21 ∨
          (28 < j ∧ j < 47)) (A' := fun j => j < 9 ∨ 20 < j) ?_ (fun _ h => ⟨h, h⟩)
          fun _ h => ⟨h, h⟩
        have a6 := (a2.mono (V' := fun j => j < 9 ∨ j = 11 ∨ j = 18 ∨ j = 20 ∨ j = 21 ∨
          (28 < j ∧ j < 47)) (A' := fun j => j < 9 ∨ 20 < j) (fun i hi => by pG_o)
          fun i hi => by pG_o).setV fun i hi => by pG_o
        have a7 := a6.setV fun i hi => by pG_o
        exact ⟨fun i hi => by rw [pG_vV' (by pG_o)]; exact a7.1 i hi, a7.2⟩
    obtain ⟨m1, s1, b1, b2, b3, b4, b5⟩ := key
    obtain ⟨m2, s2, c1, c2, c3, c4⟩ := pG_lift hrow hy l b2 b3 b4 h7
    refine ⟨m1 + m2 + 1, s2, .whl1 (by rw [h1]; exact h2) b1 c1, c2, c3, ?_⟩
    rw [List.length_cons]; omega

private theorem pG_pick {w : List ℕ} {n : ℕ} {r : RunState} {s : St} {i x y : ℕ} (hs : Sim n r s)
    (hrow : ∀ x < n, s.a aROW x = x * n) (hvi : s.v vI = i) (hvx : s.v vX = x) (hvy : s.v vY = y)
    (hok : PickOK n r i x y) :
    WP w pickC s fun s' m => Sim n (r.pick i x y) s' ∧
      pG_K (fun j => j < 9 ∨ j = 11 ∨ (28 < j ∧ j < 47))
        (fun j => (j < 8 ∧ j ≠ 1) ∨ 20 < j) s s' ∧ m ≤ 100 * (r.rl i).length + 70 := by
  obtain ⟨hx, hy, hxy, -, hok⟩ := hok
  simp only [pickC, cs]
  refine WP.seq ((pG_close hs hrow hvi hvx hvy hx hy hxy).mono ?_)
  rintro s1 m1 ⟨a1, a2, a3, -, a5⟩
  refine WP.seq ((pG_lift (y := y) (s0 := s1) ?_ ?_ (r.rl i) a1 ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    a2 hok).mono ?_)
  · intro x hx; rw [a3.2 aROW (by pG_o)]; exact hrow x hx
  · rw [a3.1 vY (by pG_o), hvy]
  · rintro s2 m2 ⟨b1, b2, b3⟩
    have b4 : s2.v vX = x := by rw [b2.1 vX (by pG_o), a3.1 vX (by pG_o), hvx]
    pG_x [b4]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals try pG_x [b1.nr, b1.al, b1.np, b1.nc, b1.par, b1.wt, b1.rem, b1.deg, b1.sm, b1.fb,
      b1.rx, b1.ry, b1.rc, RunState.pick]
    · exact b1.en
    · exact b1.rl
    · rw [b1.qt]; simp; omega
    · refine pG_q b1 [x] ?_
      intro i
      simp only [Function.update_apply, List.length_cons, List.length_nil]
      split_ifs with h8 h9 h9
      · subst h8; simp
      · omega
      · omega
      · rfl
    · exact b1.P
    · refine ((a3.mono (V' := fun j => j < 9 ∨ j = 11 ∨ (28 < j ∧ j < 47))
        (A' := fun j => (j < 8 ∧ j ≠ 1) ∨ 20 < j) (fun i hi => by pG_o) fun i hi => by pG_o).trans
        (b2.mono (V' := fun j => j < 9 ∨ j = 11 ∨ (28 < j ∧ j < 47))
        (A' := fun j => (j < 8 ∧ j ≠ 1) ∨ 20 < j) (fun i hi => by pG_o) fun i hi => by pG_o)
        (fun _ h => ⟨h, h⟩) fun _ h => ⟨h, h⟩).trans (V' := fun j => j < 9 ∨ j = 11 ∨
          (28 < j ∧ j < 47)) (A' := fun j => (j < 8 ∧ j ≠ 1) ∨ 20 < j) (by pG_k)
        (fun _ h => ⟨h, h⟩) fun _ h => ⟨h, h⟩
    · omega

/-! #### The prefix -/

/-- What a run leaves unchanged. -/
private abbrev pG_KeepR : St → St → Prop :=
  pG_K (fun i => i < 7) fun j => (j < 8 ∧ j ≠ 1) ∨ 21 < j

private structure pG_PreI (n : ℕ) (Ts : List (PlaneTree ℕ)) (pl : List (ℕ × ℕ)) (s0 s : St)
    (p : ℕ) :
    Prop where
  keep : pG_KeepR s0 s
  ex : ∃ r d e, pl = d ++ e ∧ r.P = d ∧ Sim n r s ∧ Inv n Ts r ∧ s.v vPC = e.length ∧
    s.v vPS = s0.v vPS + 2 * d.length ∧ 200 * pot n Ts.length r ≤ p

private theorem pG_pre {w : List ℕ} {n : ℕ} {Ts : List (PlaneTree ℕ)} {pl : List (ℕ × ℕ)} {s0 : St}
    {r0 : RunState} (hn : 2 ≤ n) (hX : OnX n Ts) (hrow : ∀ x < n, s0.a aROW x = x * n)
        (hpl : EffP Ts pl)
    (hpre : Pre pl s0) (hs : Sim n r0 s0) (hr : Inv n Ts r0) (hP : r0.P = []) :
    WP w preC s0 fun s' m => ∃ r, Sim n r s' ∧ Inv n Ts r ∧ r.P = pl ∧ pG_KeepR s0 s' ∧
      m + 200 * pot n Ts.length r ≤ 200 * pot n Ts.length r0 + 1 := by
  refine WP.whl (pG_PreI n Ts pl s0) ?_ (p := 200 * pot n Ts.length r0)
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, r0, [], pl, rfl, hP, hs, hr, hpre.1, by simp, le_rfl⟩ ?_
  · rintro s p ⟨hk, r, d, e, h1, h2, h3, h4, h5, h6, h7⟩ hx
    match e with
    | [] => exact absurd h5 hx
    | (x, y) :: e =>
      obtain ⟨h8, h9⟩ := hpl d x y e h1
      rw [← h2] at h8 h9
      obtain ⟨h10, h11, h12, h13⟩ := pE_pick hn hX h4 h9 h8
      have hrow' : ∀ x < n, s.a aROW x = x * n := fun a ha => by
        rw [hk.2 aROW (by pG_o)]; exact hrow a ha
      have h14 := hpre.2 d.length (by rw [h1]; simp)
      simp only [h1, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at h14
      rw [← h6, ← hk.2 aFR (by pG_o)] at h14
      have h15 := h3.en x h10.1 y h10.2.1
      simp only [cs]
      pG_x [h14.1, h14.2, hrow' x h10.1, h15]
      refine (pG_pick (r := r) (n := n) (i := r.en x y) (x := x) (y := y) ?_ ?_ ?_ ?_ ?_
        h10).mono ?_
      · exact pG_simV (pG_simV (pG_simV (pG_simV h3 (by pG_o)) (by pG_o)) (by pG_o)) (by pG_o)
      · exact hrow'
      · pG_x []
      · pG_x []
      · pG_x []
      · rintro s' m ⟨a1, a2, a3⟩
        have a4 : s'.v vPC = e.length + 1 := by
          rw [a2.1 vPC (by pG_o)]; pG_x [h5, List.length_cons]
        have a5 : s'.v vPS = s.v vPS := by rw [a2.1 vPS (by pG_o)]; pG_x []
        have a6 : pG_KeepR _ s' := a2.mono (fun i hi => by pG_o) fun i hi => by pG_o
        iterate 4 replace a6 := a6.setV fun i hi => by pG_o
        refine ⟨p - (m + 20), ⟨hk.trans (V' := fun i => i < 7)
          (A' := fun j => (j < 8 ∧ j ≠ 1) ∨ 21 < j)
          ⟨fun i hi => ?_, a6.2⟩ (fun _ h => ⟨h, h⟩) fun _ h => ⟨h, h⟩, r.pick (r.en x y) x y,
          d ++ [(x, y)], e, by rw [h1]; simp, by rw [h12, h2],
          pG_simV (pG_simV a1 (by pG_o)) (by pG_o), h11, ?_, ?_, by omega⟩, by omega⟩
        · simp (disch := pG_o) only [pG_vV']; exact a6.1 i hi
        · pG_x [a4]; rfl
        · pG_x [a5, h6]; simp; omega
  · rintro s' p m ⟨hk, r, d, e, h1, h2, h3, h4, h5, h6, h7⟩ hx hm
    rw [hx] at h5
    obtain rfl : e = [] := List.eq_nil_of_length_eq_zero h5.symm
    exact ⟨r, h3, h4, by rw [h1, h2]; simp, hk, by omega⟩

/-! #### The queue -/

private theorem pG_check {w : List ℕ} {n t x : ℕ} {r : RunState} {q : List ℕ} {s : St}
    (hs : Sim n { r with q := q } s) (hrow : ∀ x < n, s.a aROW x = x * n) (hvx : s.v vX = x)
    (ht : s.v vT = t)
    (hok : r.safe t x → PickOK n { r with q := q } (r.sm x) x (r.mate x)) :
    WP w checkC s fun s' m => Sim n (r.check t x q) s' ∧
      pG_K (fun j => j < 9 ∨ j = 11 ∨ (28 < j ∧ j < 47))
        (fun j => (j < 8 ∧ j ≠ 1) ∨ 20 < j) s s' ∧
      (r.safe t x → m ≤ 100 * (r.rl (r.sm x)).length + 100) ∧ (¬ r.safe t x → m ≤ 40) := by
  have hrc : s.a aRC (r.sm x) = (r.rl (r.sm x)).length := hs.rc _
  have hdeg : s.a aDEG x = r.deg x := by rw [hs.deg]
  have hsm : s.a aSM x = r.sm x := by rw [hs.sm]
  have hrem : s.a aREM x = r.rem x := by rw [hs.rem]
  have hrx : s.a aRX (r.sm x) = r.rx (r.sm x) := by rw [hs.rx]
  have hry : s.a aRY (r.sm x) = r.ry (r.sm x) := by rw [hs.ry]
  have hfb : s.a aFB (r.mate x) = r.fb (r.mate x) := by rw [hs.fb]
  have hmate : r.rx (r.sm x) + r.ry (r.sm x) - x = r.mate x := rfl
  by_cases hsafe : r.safe t x
  · have hok' := hok hsafe
    obtain ⟨h1, h2, h3⟩ := id hsafe
    have h4 : t - ((r.rl (r.sm x)).length + r.rem x) = 0 := by omega
    simp only [checkC]
    pG_x [hvx, ht, hdeg, h1, hsm, hrc, hrem, h4, hrx, hry, hmate, hfb, h3, Nat.sub_self]
    refine (pG_pick (n := n) (i := r.sm x) (x := x) (y := r.mate x) (r := { r with q := q })
      ?_ ?_ ?_ ?_ ?_ hok').mono ?_
    · repeat refine pG_simV ?_ (by pG_o)
      exact hs
    · exact hrow
    · pG_x []
    · pG_x [hvx]
    · pG_x []
    · rintro s' m ⟨a1, a2, a3⟩
      iterate 12 replace a2 := a2.setV fun i hi => by pG_o
      rw [RunState.check, ite_eq_left hsafe]
      exact ⟨a1, a2, fun _ => by have : m ≤ 100 * (r.rl (r.sm x)).length + 70 := a3
                                 omega, fun h => absurd hsafe h⟩
  · rw [RunState.check, ite_eq_right hsafe]
    simp only [checkC]
    by_cases h1 : r.deg x = 0
    · pG_x [hvx, hdeg, h1]
      exact ⟨pG_simV (pG_simV hs (by pG_o)) (by pG_o), by pG_k, fun h => absurd h hsafe⟩
    · by_cases h2 : r.deg x - 1 = 0
      · by_cases h3 : t - ((r.rl (r.sm x)).length + r.rem x) = 0
        · have h4 : r.fb (r.mate x) ≠ 0 := fun h => hsafe ⟨by omega, by omega, h⟩
          pG_x [hvx, ht, hdeg, h1, h2, hsm, hrc, hrem, h3, hrx, hry, hmate, hfb, h4]
          refine ⟨?_, by pG_k, fun h => absurd h hsafe⟩
          repeat refine pG_simV ?_ (by pG_o)
          exact hs
        · pG_x [hvx, ht, hdeg, h1, h2, hsm, hrc, hrem, h3]
          refine ⟨?_, by pG_k, fun h => absurd h hsafe⟩
          repeat refine pG_simV ?_ (by pG_o)
          exact hs
      · pG_x [hvx, hdeg, h1, h2]
        exact ⟨pG_simV (pG_simV (pG_simV hs (by pG_o)) (by pG_o)) (by pG_o), by pG_k,
          fun h => absurd h hsafe⟩

private structure pG_DrI (n : ℕ) (Ts : List (PlaneTree ℕ)) (pl : List (ℕ × ℕ)) (s0 s : St) (p : ℕ) :
    Prop where
  keep : pG_KeepR s0 s
  ex : ∃ r, Sim n r s ∧ Inv n Ts r ∧ SafeExt Ts pl r.P ∧ s.v vD = r.q.length ∧
    200 * pot n Ts.length r ≤ p

private theorem pG_drain {w : List ℕ} {n : ℕ} {Ts : List (PlaneTree ℕ)} {pl : List (ℕ × ℕ)}
    {s0 : St}
    {r0 : RunState} (hn : 2 ≤ n) (hX : OnX n Ts) (hrow : ∀ x < n, s0.a aROW x = x * n)
    (ht : s0.v vT = Ts.length) (hs : Sim n r0 s0) (hr : Inv n Ts r0) (hP : r0.P = pl) :
    WP w drainC s0 fun s' m => ∃ r, Sim n r s' ∧ Inv n Ts r ∧ r.q = [] ∧ SafeExt Ts pl r.P ∧
      pG_KeepR s0 s' ∧ m + 200 * pot n Ts.length r ≤ 200 * pot n Ts.length r0 + 2 := by
  simp only [drainC, cs]
  pG_x []
  refine WP.whl (pG_DrI n Ts pl s0) ?_ (p := 200 * pot n Ts.length r0)
    ⟨by pG_k, r0, pG_simV hs (by pG_o), hr, by rw [hP]; exact .refl, ?_, le_rfl⟩ ?_
  · rintro s p ⟨hk, r, h3, h4, h5, h6, h7⟩ hx
    obtain ⟨x, q, hq⟩ : ∃ x q, r.q = x :: q := by
      cases hq : r.q with
      | nil => rw [hq] at h6; exact absurd h6 hx
      | cons x q => exact ⟨x, q, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := pE_check hn hX h4 hq
    have hrow' : ∀ x < n, s.a aROW x = x * n := fun a ha => by
      rw [hk.2 aROW (by pG_o)]; exact hrow a ha
    have b5 : s.a aQ (s.v vQH) = x := by
      have := h3.q 0 (by rw [hq]; simp)
      simpa [hq] using this
    have b6 : Sim n { r with q := q } ((s.setV vX x).setV vQH (s.v vQH + 1)) := by
      constructor
      all_goals pG_x [h3.nr, h3.al, h3.np, h3.nc, h3.par, h3.wt, h3.rem, h3.deg, h3.sm, h3.fb,
        h3.rx, h3.ry, h3.rc]
      · exact h3.en
      · exact h3.rl
      · rw [h3.qt, hq, List.length_cons]; omega
      · intro i hi
        have := h3.q (i + 1) (by rw [hq]; simpa using hi)
        simp only [hq, List.getElem_cons_succ] at this
        rw [← this]; congr 1; omega
      · exact h3.P
    pG_x [b5]
    refine (pG_check (r := r) b6 (t := Ts.length) (x := x) ?_ ?_ ?_ fun h => (b2 h).1).mono ?_
    · exact hrow'
    · pG_x []
    · pG_x []
      rw [hk.1 vT (by pG_o), ht]
    · rintro s' m ⟨a1, a2, a3, a4⟩
      have a6 : pG_KeepR _ s' := a2.mono (fun i hi => by pG_o) fun i hi => by pG_o
      iterate 2 replace a6 := a6.setV fun i hi => by pG_o
      have a7 : pG_KeepR s0 (s'.setV vD (s'.v vQT - s'.v vQH)) :=
        hk.trans (V' := fun i => i < 7) (A' := fun j => (j < 8 ∧ j ≠ 1) ∨ 21 < j)
          ⟨fun i hi => by rw [pG_vV' (by pG_o)]; exact a6.1 i hi, a6.2⟩ (fun _ h => ⟨h, h⟩)
          fun _ h => ⟨h, h⟩
      have a8 : (s'.setV vD (s'.v vQT - s'.v vQH)).v vD = (r.check Ts.length x q).q.length := by
        pG_x [a1.qt, Nat.add_sub_cancel_left]
      by_cases hsafe : r.safe Ts.length x
      · obtain ⟨-, c1, c2, c3, c4⟩ := b2 hsafe
        have := a3 hsafe
        exact ⟨200 * pot n Ts.length (r.check Ts.length x q), ⟨a7, _, pG_simV a1 (by pG_o), b4,
          by rw [c3]; exact h5.step c1 c2, a8, le_rfl⟩, by omega⟩
      · obtain ⟨c3, c4⟩ := b3 hsafe
        have := a4 hsafe
        exact ⟨200 * pot n Ts.length (r.check Ts.length x q), ⟨a7, _, pG_simV a1 (by pG_o), b4,
          by rw [c3]; exact h5, a8, le_rfl⟩, by omega⟩
  · pG_x [hs.qt, Nat.add_sub_cancel_left]
  · rintro s' p m ⟨hk, r, h3, h4, h5, h6, h7⟩ hx hm
    rw [hx] at h6
    exact ⟨r, h3, h4, List.eq_nil_of_length_eq_zero h6.symm, h5, hk, by omega⟩

private theorem pG_run : ∃ C : ℕ, ∀ {w : List ℕ} {n k : ℕ} {Ts : List (PlaneTree ℕ)}
    {pl : List (ℕ × ℕ)} {s : St}, 2 ≤ n → OnX n Ts → Ts ≠ [] →
    w = [n, Ts.length, 0, k] ++ Ts.flatMap encodeTree → Ctx w n Ts.length k s → EffP Ts pl →
    Pre pl s →
    WP w runC s fun s' m => ∃ r, Sim n r s' ∧ Inv n Ts r ∧ r.q = [] ∧ SafeExt Ts pl r.P ∧
      r.nr ≤ 11 * (n * Ts.length) ∧
      (∀ j, j ≠ aOUT → j < 8 → s'.a j = s.a j) ∧ (∀ i ≤ vH, s'.v i = s.v i) ∧
      s'.a aCU = (fun _ => 0) ∧ s'.a aRT = (fun _ => 0) ∧ m ≤ C * (n * Ts.length) := by
  refine ⟨3000, ?_⟩
  intro w n k Ts pl s hn hX hne hw hc hpl hpre
  have hnt : 1 ≤ n * Ts.length :=
    Nat.mul_pos (by omega) (List.length_pos_iff.2 hne)
  simp only [runC, cs]
  pG_x []
  generalize hs1 : St.mk s.v (fun j => if 8 ≤ j then fun _ => 0 else s.a j) = s1
  have hv1 : s1.v = s.v := by rw [← hs1]
  have ha1 : ∀ j, 8 ≤ j → s1.a j = fun _ => 0 := fun j hj => by
    rw [← hs1]; exact ite_eq_left hj
  have ha2 : ∀ j, j < 8 → s1.a j = s.a j := fun j hj => by
    rw [← hs1]; exact ite_eq_right (by omega)
  generalize hs2 : (((((s1.setV vNR 0).setV vAL 0).setV vQH 0).setV vQT 0).setV vNP 3).setV vNC 0 =
    s2
  have hk2 : pG_K (fun i => i < 9) (fun _ => True) s1 s2 := by
    rw [← hs2]
    exact ⟨fun i hi => by simp (disch := pG_o) only [pG_vV'], fun _ _ => rfl⟩
  have hsim : Sim n RunState.init s2 := by
    rw [← hs2]
    have z1 := ha1 aPAR (by pG_o)
    have z2 := ha1 aWT (by pG_o)
    have z3 := ha1 aREM (by pG_o)
    have z4 := ha1 aDEG (by pG_o)
    have z5 := ha1 aSM (by pG_o)
    have z6 := ha1 aFB (by pG_o)
    have z7 := ha1 aEN (by pG_o)
    have z8 := ha1 aRX (by pG_o)
    have z9 := ha1 aRY (by pG_o)
    have z10 := ha1 aRC (by pG_o)
    have z11 := ha1 aRH (by pG_o)
    constructor
    all_goals pG_x [RunState.init, List.length_nil, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11]
    all_goals simp [Linked, PairsAt]
  refine (pG_parse hw hX ?_ ?_ ?_ hsim ?_ (pE_parseOK hn hX)).mono ?_
  · intro j hj
    rw [hk2.2 aINP trivial, ha2 _ (by pG_o)]; exact hc.inp j hj
  · intro j hj
    rw [hk2.2 aROW trivial, ha2 _ (by pG_o)]; exact hc.row j hj
  · rw [hk2.1 vT (by pG_o), hv1, hc.ht]
  · rw [hk2.2 aSTK trivial, ha1 _ (by pG_o)]
  rintro s3 m3 ⟨a1, a2, a3⟩
  obtain ⟨b1, b2, b3⟩ := pE_parse hn hX
  have hrow3 : ∀ x < n, s3.a aROW x = x * n := fun x hx => by
    rw [a2.2 aROW (by pG_o), hk2.2 aROW trivial, ha2 _ (by pG_o)]; exact hc.row x hx
  have hpre3 : Pre pl s3 := by
    rw [Pre, a2.1 vPC (by pG_o), hk2.1 vPC (by pG_o), a2.1 vPS (by pG_o), hk2.1 vPS (by pG_o),
      a2.2 aFR (by pG_o), hk2.2 aFR trivial, ha2 _ (by pG_o), hv1]
    exact hpre
  refine (pG_pre hn hX hrow3 hpl hpre3 a1 b1 b2).mono ?_
  rintro s4 m4 ⟨r4, c1, c2, c3, c4, c5⟩
  refine (pG_drain hn hX ?_ ?_ c1 c2 c3).mono ?_
  · intro x hx; rw [c4.2 aROW (by pG_o)]; exact hrow3 x hx
  · rw [c4.1 vT (by pG_o), a2.1 vT (by pG_o), hk2.1 vT (by pG_o), hv1, hc.ht]
  rintro s5 m5 ⟨r, d1, d2, d3, d4, d5, d6⟩
  refine ⟨r, d1, d2, d3, d4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : r.nr ≤ pot n Ts.length r := Nat.le_add_left _ _
    omega
  · intro j hj hj'
    rw [d5.2 j (by pG_o), c4.2 j (by pG_o), a2.2 j (by pG_o), hk2.2 j trivial, ha2 j hj']
  · intro i hi
    rw [d5.1 i (by pG_o), c4.1 i (by pG_o), a2.1 i (by pG_o), hk2.1 i (by pG_o), hv1]
  · rw [d5.2 aCU (by pG_o), c4.2 aCU (by pG_o), a2.2 aCU (by pG_o), hk2.2 aCU trivial,
      ha1 _ (by pG_o)]
  · rw [d5.2 aRT (by pG_o), c4.2 aRT (by pG_o), a2.2 aRT (by pG_o), hk2.2 aRT trivial,
      ha1 _ (by pG_o)]
  · omega

/-! ### The search -/

/-- Full-branching upper bound on the number of runs from a search node with `j` more levels. -/
private def pM_N (t k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => if t = 1 then 1 else 1 + 8 * k * pM_N t k j

private theorem pM_N_le {t k : ℕ} (ht : t ≠ 1) (hk : 1 ≤ k) : ∀ j, pM_N t k j + 1 ≤ 2 * (8 * k) ^ j
  | 0 => by simp [pM_N]
  | j + 1 => by
    have h := Nat.mul_le_mul_left (8 * k) (pM_N_le ht hk j)
    have h1 : 8 * k * (2 * (8 * k) ^ j) = 2 * (8 * k) ^ (j + 1) := by
      rw [pow_succ]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [pM_N, ite_eq_right ht]
    rw [h1, Nat.mul_add, Nat.mul_one] at h
    omega

private theorem pM_N_pos (t k : ℕ) : ∀ j, 1 ≤ pM_N t k j
  | 0 => le_rfl
  | j + 1 => by rw [pM_N]; split_ifs <;> omega

/-- Number of runs that the frames still allow. -/
private def pM_pot (t k : ℕ) : List Frame → ℕ
  | [] => 0
  | f :: fs => f.C.length * pM_N t k (k - (fs.length + 1)) + pM_pot t k fs

/-- The candidates of the frames are legal, and a frame at level `d` gives prefixes of excess
`d`. -/
private def pM_FV (n : ℕ) (Ts : List (PlaneTree ℕ)) : List Frame → Prop
  | [] => True
  | f :: fs => (∀ c ∈ f.C, EffP Ts (f.P ++ [c]) ∧ exc n Ts (f.P ++ [c]) = fs.length + 1) ∧
      pM_FV n Ts fs

/-- A completion of weight at most `k` can still be found. -/
private def pM_Ex (n : ℕ) (Ts : List (PlaneTree ℕ)) (k : ℕ) (fs : List Frame) : Prop :=
  ∃ f ∈ fs, ∃ c ∈ f.C, ExtW n Ts (f.P ++ [c]) k

private theorem pM_next (t k : ℕ) {n : ℕ} {Ts : List (PlaneTree ℕ)} : ∀ fs : List Frame,
    pM_FV n Ts fs →
    ((nextF fs).2 = none → ¬ pM_Ex n Ts k fs) ∧
    (∀ pl, (nextF fs).2 = some pl → EffP Ts pl ∧ exc n Ts pl = (nextF fs).1.length ∧
      pM_FV n Ts (nextF fs).1 ∧ (pM_Ex n Ts k fs → ExtW n Ts pl k ∨ pM_Ex n Ts k (nextF fs).1) ∧
      pM_N t k (k - (nextF fs).1.length) + pM_pot t k (nextF fs).1 = pM_pot t k fs) ∧
    (nextF fs).1.length ≤ fs.length
  | [], _ => by simp [nextF, pM_Ex]
  | ⟨P, []⟩ :: fs, h => by
    obtain ⟨h1, h2, h3⟩ := pM_next t k fs h.2
    have h4 : pM_Ex n Ts k (⟨P, []⟩ :: fs) → pM_Ex n Ts k fs := by
      rintro ⟨f, hf, c, hc, hh⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · simp at hc
      · exact ⟨f, hf, c, hc, hh⟩
    rw [nextF]
    refine ⟨fun hh he => h1 hh (h4 he), fun pl hpl => ?_, by simp only [List.length_cons]; omega⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := h2 pl hpl
    exact ⟨a1, a2, a3, fun he => a4 (h4 he), by rw [a5]; simp [pM_pot]⟩
  | ⟨P, c :: C⟩ :: fs, h => by
    refine ⟨fun hh => by simp [nextF] at hh, fun pl hpl => ?_, by simp [nextF]⟩
    simp only [nextF, Option.some.injEq] at hpl ⊢
    subst hpl
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := h1 c (by simp)
    refine ⟨h3, by rw [h4]; simp, ⟨fun d hd => h1 d (List.mem_cons_of_mem _ hd), h2⟩, ?_, ?_⟩
    · rintro ⟨f, hf, d, hd, hh⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact .inl hh
        · exact .inr ⟨⟨P, C⟩, by simp, d, hd, hh⟩
      · exact .inr ⟨f, List.mem_cons_of_mem _ hf, d, hd, hh⟩
    · simp only [pM_pot, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem pM_trivial_symm {Ts : List (PlaneTree ℕ)} {x y : ℕ} (h : TrivialCherry Ts x y) :
    TrivialCherry Ts y x :=
  ⟨h.1.imp fun _ hT => ⟨hT.1, hT.2.symm⟩, fun T hT hy hx => (h.2 T hT hx hy).symm⟩

/-- Safe picks change neither the excess nor the existence of a completion. -/
private theorem pM_safeExt {n : ℕ} {Ts : List (PlaneTree ℕ)} (hX : OnX n Ts) {P P' : List (ℕ × ℕ)}
    (h : SafeExt Ts P P') :
    exc n Ts P' = exc n Ts P ∧ ∀ k : ℤ, ExtW n Ts P k → ExtW n Ts P' k := by
  induction h with
  | refl => exact ⟨rfl, fun _ h => h⟩
  | step _ hc hy ih =>
    refine ⟨(pA_exc_safe hX hc hy).trans ih.1, fun k hk => ?_⟩
    obtain ⟨U, hU, hw⟩ := ih.2 k hk
    obtain ⟨S, hS, hS'⟩ := pA_safe hX ⟨U, hU⟩ hc hy
    exact ⟨S, hS, (hS' U hU).trans hw⟩

private theorem pM_cand_mem (r : RunState) : ∀ (m : ℕ) (c : ℕ × ℕ), c ∈ candL r m ↔
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ r.rl i ≠ [] ∧
      ((r.fb (r.ry i) = 0 ∧ c = (r.rx i, r.ry i)) ∨ (r.fb (r.rx i) = 0 ∧ c = (r.ry i, r.rx i)))
  | 0, c => by simp only [candL, List.not_mem_nil, false_iff]; rintro ⟨i, h1, h2, -⟩; omega
  | m + 1, c => by
    rw [candL, List.mem_append, pM_cand_mem r m]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · refine ⟨m + 1, by omega, le_rfl, ?_⟩
        split_ifs at h with h1 h2 h3 h3
        all_goals simp_all
      · exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      by_cases hi : i = m + 1
      · subst hi
        refine .inl ?_
        rw [ite_eq_right h3, List.mem_append]
        rcases h4 with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
        · exact .inl (by simp [h4])
        · exact .inr (by simp [h4])
      · exact .inr ⟨i, h1, by omega, h3, h4⟩

private theorem pM_cand_len (r : RunState) : ∀ m : ℕ, (candL r m).length ≤
    2 * ((Finset.Icc 1 m).filter fun i => r.rl i ≠ []).card
  | 0 => by simp [candL]
  | m + 1 => by
    have ih := pM_cand_len r m
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn : m + 1 ∉ (Finset.Icc 1 m).filter fun i => r.rl i ≠ [] := by simp
    rw [candL, List.length_append, hI, Finset.filter_insert]
    by_cases h : r.rl (m + 1) = []
    · rw [ite_eq_left h, ite_eq_right (by simpa using h)]
      simpa using ih
    · rw [ite_eq_right h, ite_eq_left h, Finset.card_insert_of_notMem hn, List.length_append]
      have h1 : (if r.fb (r.ry (m + 1)) = 0 then [(r.rx (m + 1), r.ry (m + 1))] else
        []).length ≤ 1 := by split_ifs <;> simp
      have h2 : (if r.fb (r.rx (m + 1)) = 0 then [(r.ry (m + 1), r.rx (m + 1))] else
        []).length ≤ 1 := by split_ifs <;> simp
      omega

/-- With one tree there is no cherry left after a run. -/
private theorem pM_one {n : ℕ} {T : PlaneTree ℕ} (hX : OnX n [T]) {P : List (ℕ × ℕ)}
    (hP : EffP [T] P)
    (h : ∀ x y, TrivialCherry (redL P [T]) x y → y ∈ forbidden P) :
    collectionCherries (redL P [T]) = ∅ := by
  have hT : T.leaves.Nodup := by rw [hX T (by simp)]; exact (Finset.range n).nodup
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨U, hU, x, y, -, hc⟩ := mem_collectionCherries.1 hC
  have hU' : U = reduceTree P T := by simpa [redL] using hU
  subst hU'
  have h1 : y ∈ forbidden P := by
    refine h x y ⟨⟨_, hU, hc⟩, fun V hV _ _ => ?_⟩
    have hV' : V = reduceTree P T := by simpa [redL] using hV
    rw [hV']; exact hc
  obtain ⟨b, hb⟩ := mem_forbidden.1 h1
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hb
  obtain ⟨-, V, hV, hcV⟩ := hP A y b B rfl
  have hV' : V = reduceTree A T := by simpa [redL] using hV
  subst hV'
  have h2 := Multiset.mem_of_le (leaves_reduce_le B (Multiset.nodup_of_le
    (leaves_pick_le y b (nodup_reduce A hT) hcV.1) (nodup_reduce A hT)))
    (by rw [reduceTree_append] at hc; exact hc.mem.2)
  exact ((mem_leaves_pick (nodup_reduce A hT) hcV.1).1 h2).2 ⟨rfl, hcV⟩

/-! ### The loop -/

/-- The state before a run of the prefix `pl` with the frames `fs`. -/
private structure pM_A (w : List ℕ) (n k : ℕ) (Ts : List (PlaneTree ℕ)) (fs : List Frame)
    (pl : List (ℕ × ℕ)) (s : St) : Prop where
  ctx : Ctx w n Ts.length k s
  st : Stack s fs
  pre : Pre pl s
  ans : s.v vAns = 0
  eff : EffP Ts pl
  exc : exc n Ts pl = fs.length
  le : fs.length ≤ k
  fv : pM_FV n Ts fs
  ex : ExtW n Ts [] k → ExtW n Ts pl k ∨ pM_Ex n Ts k fs

/-- The state after the search. -/
private def pM_D (w : List ℕ) (n k : ℕ) (Ts : List (PlaneTree ℕ)) (s : St) : Prop :=
  (s.v vAns = 0 ∧ ¬ ExtW n Ts [] k) ∨
  (s.v vAns = 1 ∧ ∃ r, Ctx w n Ts.length k s ∧ Sim n r s ∧ Inv n Ts r ∧
    collectionCherries (redL r.P Ts) = ∅ ∧ exc n Ts r.P ≤ k ∧
    s.a aCU = (fun _ => 0) ∧ s.a aRT = (fun _ => 0))

/-- Loop invariant with the budget `p`; `K` bounds the work of one run. -/
private def pM_I (w : List ℕ) (n k : ℕ) (Ts : List (PlaneTree ℕ)) (K c : ℕ) (s : St) (p : ℕ) :
    Prop :=
  (s.v vGO ≠ 0 ∧ ∃ fs pl, pM_A w n k Ts fs pl s ∧
    K * (pM_N Ts.length k (k - fs.length) + pM_pot Ts.length k fs) + c * fs.length ≤ p) ∨
  (s.v vGO = 0 ∧ pM_D w n k Ts s)

private theorem pM_ctxV {w : List ℕ} {n t k : ℕ} {s : St} (h : Ctx w n t k s) {x c : ℕ}
    (hx : x < 2 ∨ 4 < x) : Ctx w n t k (s.setV x c) := by
  have hv : ∀ i, 2 ≤ i → i ≤ 4 → (s.setV x c).v i = s.v i := fun i h1 h2 =>
    pG_vV' (by omega)
  exact ⟨(hv 2 (by omega) (by omega)).trans h.hn, (hv 3 (by omega) (by omega)).trans h.ht,
    (hv 4 (by omega) (by omega)).trans h.hk, h.inp, h.row⟩

/-- The frames only use some variables and arrays. -/
private theorem pM_stack {s s' : St} {fs : List Frame} (h : Stack s fs)
    (hv : ∀ i ≤ vH, s'.v i = s.v i)
    (ha : ∀ j, 3 ≤ j → j < 8 → s'.a j = s.a j) : Stack s' fs := by
  have e1 := ha aFR (by decide) (by decide)
  have e2 := ha aFP (by decide) (by decide)
  have e3 := ha aFL (by decide) (by decide)
  have e4 := ha aFC (by decide) (by decide)
  have e5 := ha aFS (by decide) (by decide)
  have key : ∀ (fs : List Frame) (hi : ℕ), StackAt s hi fs → StackAt s' hi fs := by
    intro fs
    induction fs with
    | nil => intro _ _; trivial
    | cons f fs ih =>
      rintro hi ⟨lo, hf, hs⟩
      refine ⟨lo, ?_, ih lo hs⟩
      constructor
      · rw [e2]; exact hf.fp
      · rw [e3]; exact hf.fl
      · rw [e5, e2]; exact hf.fs
      · rw [e5, e4]; exact hf.fc
      · rw [e4]; exact hf.hi
      · rw [e1, e2]; exact hf.P
      · rw [e1, e4]; exact hf.C
      · rw [e1, e4]; exact hf.z
  refine ⟨?_, ?_, ?_⟩
  · rw [hv vH (by decide)]; exact h.h
  · rw [hv vF (by decide)]; exact key _ _ h.at_
  · rw [hv vF (by decide), e1]; exact h.z

private theorem pM_stackV {s : St} {fs : List Frame} (h : Stack s fs) {x c : ℕ} (hx : 6 < x) :
    Stack (s.setV x c) fs :=
  pM_stack h (fun i hi => pG_vV' (by simp only [vH] at hi; omega)) fun _ _ _ => rfl

private theorem pM_node : ∃ K c : ℕ, ∀ {w : List ℕ} {n k : ℕ} {Ts : List (PlaneTree ℕ)}, 2 ≤ n →
    OnX n Ts → Ts ≠ [] → w = [n, Ts.length, 0, k] ++ Ts.flatMap encodeTree →
    ∀ s p, pM_I w n k Ts (K * (n * Ts.length)) c s p → s.v vGO ≠ 0 →
      WP w nodeC s fun s' m => ∃ p', pM_I w n k Ts (K * (n * Ts.length)) c s' p' ∧
        m + 1 + p' ≤ p := by
  obtain ⟨C1, h1⟩ := pG_run
  obtain ⟨C2, h2⟩ := pH_expand
  obtain ⟨C3, h3⟩ := pH_next
  refine ⟨C1 + 13 * C2 + 2 * C3 + 20, C3, ?_⟩
  intro w n k Ts hn hX hne hw s p hI hgo
  have hnt : 1 ≤ n * Ts.length := Nat.mul_pos (by omega) (List.length_pos_iff.2 hne)
  rcases hI with ⟨-, fs, pl, hA, hp⟩ | ⟨h0, -⟩
  swap
  · exact absurd h0 hgo
  have hK : C1 * (n * Ts.length) + C2 * (12 * (n * Ts.length) + 1) + 2 * C3 + 20 ≤
      (C1 + 13 * C2 + 2 * C3 + 20) * (n * Ts.length) := by
    generalize n * Ts.length = z at hnt
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    ring_nf; omega
  set K := (C1 + 13 * C2 + 2 * C3 + 20) * (n * Ts.length) with hKd
  -- the search for the next prefix
  have hfin : ∀ (s3 : St) (fs' : List Frame), Ctx w n Ts.length k s3 → Stack s3 fs' →
      s3.v vAns = 0 → pM_FV n Ts fs' → fs'.length ≤ k → (ExtW n Ts [] k → pM_Ex n Ts k fs') →
      WP w nextC s3 fun s' m => ∃ p', pM_I w n k Ts K C3 s' p' ∧
        m + p' ≤ K * pM_pot Ts.length k fs' + C3 * (fs'.length + 1) := by
    intro s3 fs' a1 a2 a3 a4 a5 a6
    refine (h3 a1 a2).mono ?_
    rintro s4 m ⟨b1, b2, b3, b4, b5⟩
    obtain ⟨c1, c2, c3⟩ := pM_next Ts.length k fs' a4
    have b6 : m + C3 * (nextF fs').1.length ≤ C3 * (fs'.length + 1) := by
      have : C3 * (fs'.length - (nextF fs').1.length + 1) + C3 * (nextF fs').1.length =
          C3 * (fs'.length + 1) := by rw [← Nat.mul_add]; congr 1; omega
      omega
    cases hnx : (nextF fs').2 with
    | none =>
      rw [hnx] at b4
      exact ⟨0, .inr ⟨b4, .inl ⟨b3.trans a3, fun he => c1 hnx (a6 he)⟩⟩, by omega⟩
    | some pl' =>
      rw [hnx] at b4
      obtain ⟨d1, d2, d3, d4, d5⟩ := c2 pl' hnx
      refine ⟨_, .inl ⟨by rw [b4.1]; omega, (nextF fs').1, pl', ⟨b1, b2, b4.2, b3.trans a3, d1, d2,
        c3.trans a5, d3, fun he => d4 (a6 he)⟩, le_rfl⟩, ?_⟩
      rw [d5]; omega
  simp only [nodeC, cs]
  refine WP.seq ((h1 hn hX hne hw hA.ctx hA.eff hA.pre).mono ?_)
  rintro s1 m1 ⟨r, hsim, hinv, hq, hsafe, hnr, harr, hvar, hcu, hrt, hm1⟩
  obtain ⟨hexc, hext⟩ := pM_safeExt hX hsafe
  rw [hA.exc] at hexc
  have hclosed : ∀ x y, TrivialCherry (redL r.P Ts) x y → y ∈ forbidden r.P :=
    fun x y hc => pE_end hn hX hinv hq hc
  have hctx : Ctx w n Ts.length k s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hvar vN (by decide)]; exact hA.ctx.hn
    · rw [hvar vT (by decide)]; exact hA.ctx.ht
    · rw [hvar vK (by decide)]; exact hA.ctx.hk
    · rw [harr aINP (by decide) (by decide)]; exact hA.ctx.inp
    · rw [harr aROW (by decide) (by decide)]; exact hA.ctx.row
  have hst : Stack s1 fs := pM_stack hA.st hvar fun j hj hj' => harr j (by
    simp only [aOUT, ne_eq]; omega) hj'
  have hans : s1.v vAns = 0 := by rw [hvar vAns (by decide)]; exact hA.ans
  have hvh : s1.v vH = fs.length := hst.h
  by_cases hal : r.al = 0
  · have hcc : collectionCherries (redL r.P Ts) = ∅ := by
      rw [pE_al hX hinv, Finset.card_eq_zero] at hal; exact hal
    pG_x [hsim.al, hal]
    refine ⟨0, .inr ⟨by pG_x [], .inr ⟨by pG_x [], r, ?_, ?_, hinv, hcc, ?_, hcu, hrt⟩⟩, ?_⟩
    · exact pM_ctxV (pM_ctxV hctx (by decide)) (by decide)
    · exact pG_simV (pG_simV hsim (by decide)) (by decide)
    · rw [hexc]; exact_mod_cast hA.le
    · have hN := pM_N_pos Ts.length k (k - fs.length)
      have : K * 1 ≤ K * (pM_N Ts.length k (k - fs.length) + pM_pot Ts.length k fs) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  · have hcc : collectionCherries (redL r.P Ts) ≠ ∅ := fun hh => hal (by
      rw [pE_al hX hinv, hh, Finset.card_empty])
    have ht1 : Ts.length ≠ 1 := by
      intro ht
      obtain ⟨T, rfl⟩ := List.length_eq_one_iff.1 ht
      exact hcc (pM_one hX (pE_eff hinv) hclosed)
    -- a completion goes through a candidate, and there are few cherries
    have hbr : ExtW n Ts r.P k → fs.length < k ∧ r.al ≤ 4 * k ∧
        ∃ c ∈ candL r r.nr, ExtW n Ts (r.P ++ [c]) k := by
      intro he
      obtain ⟨x, y, hc, hy, he'⟩ := pA_branch hX he hcc
      have hnt' : ¬ TrivialCherry (redL r.P Ts) x y := fun hh => hy (hclosed x y hh)
      have h4 := pA_exc_branch hX hc hnt'
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨S, hS, hw'⟩ := he'
        have := pA_exc_le hX hS
        rw [h4, hexc] at this
        omega
      · obtain ⟨S, hS, hw'⟩ := he
        have h5 := pA_bound hX hne hS hw' fun a b hab => ?_
        · rw [← pE_al hX hinv] at h5; exact_mod_cast h5
        · rcases pA_dead hX hS hab.1 with hh | hh
          · exact hh (hclosed b a (pM_trivial_symm hab))
          · exact hh (hclosed a b hab)
      · obtain ⟨i, hi, hxy⟩ := pE_cov hX hinv hc
        obtain ⟨i1, i2, -⟩ := pE_rec hX hinv hi
        have hfb : r.fb y = 0 := by
          rw [pE_fb hinv, List.count_eq_zero]; simpa [forbidden] using hy
        refine ⟨(x, y), (pM_cand_mem r _ _).2 ⟨i, i1, i2, hi, ?_⟩, he'⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨hfb, rfl⟩
        · exact .inr ⟨hfb, rfl⟩
    have hback : ExtW n Ts [] k → pM_Ex n Ts k fs ∨ ExtW n Ts r.P k := fun he =>
      (hA.ex he).elim (fun hh => .inr (hext k hh)) .inl
    have hN := pM_N_pos Ts.length k (k - fs.length)
    have hK1 : K * (pM_pot Ts.length k fs + 1) ≤
        K * (pM_N Ts.length k (k - fs.length) + pM_pot Ts.length k fs) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hK1
    pG_x [hsim.al, hal, hctx.hk, hvh]
    by_cases hD : k - fs.length = 0
    · pG_x [hD]
      refine (hfin _ fs ?_ ?_ ?_ hA.fv hA.le fun he =>
        (hback he).resolve_right fun hh => ?_).mono ?_
      · iterate 5 refine pM_ctxV ?_ (by decide)
        exact hctx
      · iterate 5 refine pM_stackV ?_ (by decide)
        exact hst
      · pG_x [hans]
      · have := (hbr hh).1; omega
      · rintro s' m ⟨p', g1, g2⟩
        exact ⟨p', g1, by rw [Nat.mul_add] at g2; omega⟩
    · by_cases hT : r.al - (k + k + (k + k)) = 0
      · pG_x [hD, hT]
        refine (h2 (r := r) (fs := fs) (n := n) (t := Ts.length) (k := k) ?_ ?_ ?_).mono ?_
        · iterate 4 refine pM_ctxV ?_ (by decide)
          exact hctx
        · iterate 4 refine pG_simV ?_ (by decide)
          exact hsim
        · iterate 4 refine pM_stackV ?_ (by decide)
          exact hst
        rintro s4 m4 ⟨e1, e2, e3, -, e5⟩
        have hans4 : s4.v vAns = 0 := by rw [e3]; pG_x [hans]
        have hlen : (candL r r.nr).length ≤ 8 * k := by
          have h5 := pM_cand_len r r.nr
          have h6 := hinv.choose_spec.choose_spec.core.al
          rw [← h6] at h5; omega
        have hfv : pM_FV n Ts (⟨r.P, candL r r.nr⟩ :: fs) := by
          refine ⟨fun c hc => ?_, hA.fv⟩
          obtain ⟨i, i1, i2, i3, i4⟩ := (pM_cand_mem r _ _).1 hc
          obtain ⟨-, -, -, -, T, hT', hcT⟩ := pE_rec hX hinv i3
          have hfb : ∀ y, r.fb y = 0 → y ∉ forbidden r.P := fun y hy => by
            rw [pE_fb hinv, List.count_eq_zero] at hy; simpa [forbidden] using hy
          rcases i4 with ⟨i4, rfl⟩ | ⟨i4, rfl⟩
          · refine ⟨pE_effP (pE_eff hinv) (hfb _ i4) ⟨T, hT', hcT⟩, ?_⟩
            change exc n Ts (r.P ++ [(r.rx i, r.ry i)]) = _
            rw [pA_exc_branch hX ⟨T, hT', hcT⟩ fun hh => hfb _ i4 (hclosed _ _ hh), hexc]
          · refine ⟨pE_effP (pE_eff hinv) (hfb _ i4) ⟨T, hT', hcT.symm⟩, ?_⟩
            change exc n Ts (r.P ++ [(r.ry i, r.rx i)]) = _
            rw [pA_exc_branch hX ⟨T, hT', hcT.symm⟩ fun hh => hfb _ i4 (hclosed _ _ hh), hexc]
        have hpot : pM_pot Ts.length k (⟨r.P, candL r r.nr⟩ :: fs) + 1 ≤
            pM_N Ts.length k (k - fs.length) + pM_pot Ts.length k fs := by
          obtain ⟨j, hj⟩ : ∃ j, k - fs.length = j + 1 := ⟨k - fs.length - 1, by omega⟩
          have hj' : k - (fs.length + 1) = j := by omega
          rw [pM_pot, hj, hj', pM_N, ite_eq_right ht1]
          have := Nat.mul_le_mul_right (pM_N Ts.length k j) hlen
          change (candL r r.nr).length * _ + _ + 1 ≤ _
          omega
        refine (hfin s4 _ e1 e2 hans4 hfv (by rw [List.length_cons]; omega) fun he => ?_).mono ?_
        · rcases hback he with ⟨f, hf, hh⟩ | hh
          · exact ⟨f, List.mem_cons_of_mem _ hf, hh⟩
          · obtain ⟨-, -, c, hc, hh⟩ := hbr hh
            exact ⟨⟨r.P, candL r r.nr⟩, by simp, c, hc, hh⟩
        · rintro s' m ⟨p', g1, g2⟩
          refine ⟨p', g1, ?_⟩
          have h5 : C2 * (r.P.length + r.nr + 1) ≤ C2 * (12 * (n * Ts.length) + 1) := by
            refine Nat.mul_le_mul_left _ ?_
            have := pE_len hX hinv
            omega
          have h6 := Nat.mul_le_mul_left K hpot
          rw [Nat.mul_add, Nat.mul_one] at h6
          rw [List.length_cons, Nat.mul_add, Nat.mul_add] at g2
          omega
      · pG_x [hD, hT]
        refine (hfin _ fs ?_ ?_ ?_ hA.fv hA.le fun he => (hback he).resolve_right fun hh => ?_).mono
          ?_
        · iterate 5 refine pM_ctxV ?_ (by decide)
          exact hctx
        · iterate 5 refine pM_stackV ?_ (by decide)
          exact hst
        · pG_x [hans]
        · have := (hbr hh).2.1; omega
        · rintro s' m ⟨p', g1, g2⟩
          exact ⟨p', g1, by rw [Nat.mul_add] at g2; omega⟩

/-- The whole program: it rejects or writes the certificates. -/
private theorem pM_main : ∃ C : ℕ, ∀ {w : List ℕ} {n k : ℕ} {Ts : List (PlaneTree ℕ)}, 2 ≤ n →
    OnX n Ts → Ts ≠ [] → w = [n, Ts.length, 0, k] ++ Ts.flatMap encodeTree →
    WP w mainC (St.start w) fun s' m =>
      ((s'.v 0 = 0 ∧ ¬ ExtW n Ts [] k) ∨
        (s'.v 0 = 1 ∧ ∃ (P : List (ℕ × ℕ)) (hP0 : P ≠ []), EffP Ts P ∧
          Comp n Ts P ⟨P, (P.getLast hP0).2⟩ ∧ weight n ⟨P, (P.getLast hP0).2⟩ ≤ k ∧
          s'.v 1 = (encodeCertificates ⟨P, (P.getLast hP0).2⟩ (buildNet n P)).length ∧
          s'.a 1 0 = (encodeCertificates ⟨P, (P.getLast hP0).2⟩ (buildNet n P)).length ∧
          ∀ i : Fin (encodeCertificates ⟨P, (P.getLast hP0).2⟩ (buildNet n P)).length,
            s'.a 1 (i.val + 1) =
              (encodeCertificates ⟨P, (P.getLast hP0).2⟩ (buildNet n P)).get i)) ∧
      m + s'.v 1 ≤ C * (n * Ts.length * pM_N Ts.length k k + n * Ts.length) := by
  obtain ⟨K, c, h1⟩ := pM_node
  obtain ⟨C4, h2⟩ := pH_out
  refine ⟨K + 2 * C4 + 60, ?_⟩
  intro w n k Ts hn hX hne hw
  have ht : 1 ≤ Ts.length := List.length_pos_iff.2 hne
  have hnt : n ≤ n * Ts.length := Nat.le_mul_of_pos_right _ ht
  have hN := pM_N_pos Ts.length k k
  subst hw
  simp only [mainC, cs]
  refine WP.seq (pH_head.mono ?_)
  rintro s1 m1 ⟨a1, a2, a3, a4, a5⟩
  refine WP.seq (WP.op trivial (WP.seq ?_))
  simp only [Op.ev, Opd.ev]
  refine WP.whl (pM_I _ n k Ts (K * (n * Ts.length)) c) (fun s p => h1 hn hX hne rfl s p)
    (p := K * (n * Ts.length) * pM_N Ts.length k k) ?_ ?_
  · refine .inl ⟨by pG_x [], [], [], ⟨pM_ctxV a1 (by decide), pM_stackV a2 (by decide), ?_, ?_, ?_,
      pA_exc_nil hX hne, Nat.zero_le _, trivial, .inl⟩, by simp [pM_pot]⟩
    · exact ⟨by pG_x [a3.1], a3.2⟩
    · pG_x [a4]
    · intro A x y B hB
      simp at hB
  rintro s2 p' m2 hI hgo hm
  have hbd : m2 ≤ K * (n * Ts.length * pM_N Ts.length k k) + 1 := by
    rw [← Nat.mul_assoc]; omega
  have hbd2 : (K + 2 * C4 + 60) * (n * Ts.length * pM_N Ts.length k k + n * Ts.length) =
      K * (n * Ts.length * pM_N Ts.length k k) + K * (n * Ts.length) +
      (2 * C4 + 60) * (n * Ts.length * pM_N Ts.length k k) + 2 * C4 * (n * Ts.length) +
        60 * (n * Ts.length) := by ring
  rcases hI with ⟨h0, -⟩ | ⟨-, hD⟩
  · exact absurd hgo h0
  rcases hD with ⟨b1, b2⟩ | ⟨b1, r, b2, b3, b4, b5, b6, b7, b8⟩
  · pG_x [b1]
    exact ⟨.inl b2, by omega⟩
  · rw [pG_ite, ite_eq_right (by rw [b1]; decide)]
    obtain ⟨hP0, d1, d2⟩ := pA_done hn hX hne (pE_eff b4) b5
    refine (h2 b2 b3 hn hP0 (pE_fb b4) b7 b8).mono ?_
    rintro s3 m3 ⟨e1, e2, e3, e4, e5⟩
    refine ⟨.inr ⟨e1.trans b1, r.P, hP0, pE_eff b4, d1, by rw [d2]; exact b6, e2, e3, e4⟩, ?_⟩
    have h3 := pE_len hX b4
    have h4 : C4 * (r.P.length + n + 1) ≤ C4 * (2 * (n * Ts.length) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h5 : C4 * 1 ≤ C4 * (n * Ts.length * pM_N Ts.length k k) :=
      Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) hN)
    have h6 : C4 * (2 * (n * Ts.length) + 1) = 2 * C4 * (n * Ts.length) + C4 := by ring
    have h7 : (2 * C4 + 60) * (n * Ts.length * pM_N Ts.length k k) =
      2 * (C4 * (n * Ts.length * pM_N Ts.length k k)) +
        60 * (n * Ts.length * pM_N Ts.length k k) := by ring
    change m3 + s3.v 1 ≤ _ at e5
    omega

private theorem pM_time {n t k : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    n * t * pM_N t k k + n * t ≤ 3 * timeBound n t k := by
  have hnt : 2 ≤ n * t := le_trans hn (Nat.le_mul_of_pos_right _ ht)
  have h1 : n * t ≤ n * t * Nat.log 2 (n * t) :=
    Nat.le_mul_of_pos_right _ (Nat.log_pos (by omega) hnt)
  rw [timeBound]
  by_cases h : t = 1
  · have h2 : pM_N t k k = 1 := by cases k <;> simp [pM_N, h]
    rw [h2]; omega
  · have h3 : 1 ≤ Nat.log 2 t := Nat.log_pos (by omega) (by omega)
    have h4 : pM_N t k k ≤ 2 * (8 * k) ^ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [pM_N]
      · have := pM_N_le h hk k; omega
    have h5 : n * t * pM_N t k k ≤ 2 * ((8 * k) ^ k * n * t * Nat.log 2 t) := by
      calc n * t * pM_N t k k ≤ n * t * (2 * (8 * k) ^ k) := Nat.mul_le_mul_left _ h4
        _ = 2 * ((8 * k) ^ k * n * t) := by ring
        _ ≤ 2 * ((8 * k) ^ k * n * t * Nat.log 2 t) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h3)
    omega

/-! ### One taxon -/

private theorem pM_single {trees : List (PlaneTree.On (Finset.range 1))} {k : ℤ} (hk : 0 ≤ k) :
    IsTreeChildSequence 1 trees ⟨[], 0⟩ ∧ weight 1 ⟨[], 0⟩ ≤ k ∧
      IsNetwork 1 ⟨1, 0, [], [0]⟩ ∧ TreeChild ⟨1, 0, [], [0]⟩ ∧
      (∀ T ∈ trees, Displays ⟨1, 0, [], [0]⟩ T.val) ∧
      (hybridization ⟨1, 0, [], [0]⟩ : ℤ) ≤ k := by
  have hT : ∀ T : PlaneTree.On (Finset.range 1), T.val = .leaf 0 := by
    rintro ⟨T, hT⟩
    change T = _
    cases T with
    | leaf a =>
      have : ({a} : Multiset ℕ) = {0} := hT
      rw [Multiset.singleton_inj.1 this]
    | node l r =>
      have h1 := congrArg Multiset.card hT
      have h2 := Multiset.card_pos.2 l.leaves_ne_zero
      have h3 := Multiset.card_pos.2 r.leaves_ne_zero
      simp only [PlaneTree.leaves, Multiset.card_add, Finset.range_one, Finset.singleton_val,
        Multiset.card_singleton] at h1
      omega
  refine ⟨⟨by simp, by simp, List.Pairwise.nil, fun T _ => hT T⟩, by simpa [weight] using hk, ?_,
    ?_, fun T _ => ?_, by simpa [hybridization, indegree] using hk⟩
  · refine ⟨by simp, by simp, by simp, rfl, by simp, by simp, fun v _ h => ?_, fun v hv => ?_, ?_⟩
    · rcases h with h | ⟨-, h⟩ <;> simp [Arc] at h
    · obtain rfl : v = 0 := by simpa using hv
      exact .refl
    · simp
  · intro v _ h
    simp [outdegree] at h
  · rw [hT T]
    exact ⟨0, ∅, .leaf 0 0 rfl⟩

private theorem pM_comp {n : ℕ} {trees : List (PlaneTree.On (Finset.range n))} {P : List (ℕ × ℕ)}
    {S : Sequence} : CompletesPrefix n trees P S ↔ Comp n (trees.map (·.val)) P S := by
  simp [CompletesPrefix, IsTreeChildSequence, Comp, reduceTree]

private theorem pM_red (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))) (P : List (ℕ × ℕ)) :
    reduceTrees n trees P = redL P (trees.map (·.val)) := by
  simp [reduceTrees, redL]

end Runs

/-- Given a nonempty finite collection of rooted binary trees on the same nonempty finite
taxon set and an integer `k`, one fixed deterministic RAM program decides whether their
tree-child hybridization number is at most `k`. On acceptance it outputs both a tree-child
cherry-picking sequence of weight at most `k` and a displaying tree-child network whose
reticulation number is at most `k`, in
`O((8k)^k n t log₂ t + n t log₂(n t))` time.

For any prefix admitting a tree-child completion, a trivial cherry `{x,y}` in the reduced
collection with non-forbidden `y` can be picked next by a completion whose total weight is
minimum among all completions of the original prefix. If a prefix admits a completion of
total weight at most `k` and its reduced collection has no trivial cherries, that collection
has at most `4k` distinct unordered cherries.

Taxa are numbered `0, …, n-1`; `PlaneTree.On` supplies an arbitrary planar representative of
each unordered phylogenetic tree. Section 2's semibinary network convention permits arbitrary
reticulation indegrees and treats a single taxon as a singleton tree/network. Time counts
actual dispatches of the existing addition/subtraction RAM with direct and indirect access;
input and certificate encodings use natural-number words. The source states its time bound
without fixing a machine model; it does not prove the bound for this machine or these encodings.
A single positive constant bounds all inputs and parameters. The additive unit in `timeBound`
handles the singleton input; negative parameters are rejected and use the zero-parameter bound.
Nonempty taxa follow Section 2, and the tree collection is nonempty.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh,
"A Practical Fixed-Parameter Algorithm for Constructing Tree-Child Networks from Multiple
Binary Trees", arXiv:1907.08474 (2019), Section 2, Theorem 3 and Corollary 4, with
Proposition 2 for network construction and Propositions 8–9 for the structural claims,
https://doi.org/10.48550/arXiv.1907.08474. -/
public theorem exists_treeChildHybridization_algorithm :
  (∃ prog : List RAMInstr, ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))) (k : ℤ),
      0 < n → trees ≠ [] →
      ∃ steps : ℕ,
        steps ≤ C * timeBound n trees.length k.toNat ∧
        let s := ramExecN prog steps (ramInit (encodeInput n trees k))
        prog.length ≤ s.pc ∧ (s.acc = 0 ∨ s.acc = 1) ∧
        (s.acc = 1 ↔ Feasible n trees k) ∧
        (s.acc = 1 → ∃ (S : Sequence) (N : Network),
          IsTreeChildSequence n trees S ∧ weight n S ≤ k ∧
          IsNetwork n N ∧ TreeChild N ∧ (∀ T ∈ trees, Displays N T.val) ∧
          (hybridization N : ℤ) ≤ k ∧ Outputs s (encodeCertificates S N))) ∧
  (∀ (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))),
    0 < n → trees ≠ [] →
    (∀ (P : List (ℕ × ℕ)) (x y : ℕ),
      (∃ S : Sequence, CompletesPrefix n trees P S) →
      TrivialCherry (reduceTrees n trees P) x y → y ∉ forbidden P →
      ∃ S : Sequence, CompletesPrefix n trees (P ++ [(x, y)]) S ∧
        ∀ U : Sequence, CompletesPrefix n trees P U → weight n S ≤ weight n U) ∧
    (∀ (P : List (ℕ × ℕ)) (k : ℤ),
      (∃ S : Sequence, CompletesPrefix n trees P S ∧ weight n S ≤ k) →
      (∀ x y : ℕ, ¬ TrivialCherry (reduceTrees n trees P) x y) →
      ((collectionCherries (reduceTrees n trees P)).card : ℤ) ≤ 4 * k)) := by
  have hOn : ∀ (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))),
      OnX n (trees.map (·.val)) := by
    intro n trees T hT
    obtain ⟨U, -, rfl⟩ := List.mem_map.1 hT
    exact U.2
  refine ⟨?_, fun n trees _ hne => ⟨fun P x y hS hc hy => ?_, fun P k hS hc => ?_⟩⟩
  · obtain ⟨prog, C, hC, hprog⟩ := pD_ram mainC mainC_wf
    obtain ⟨C', hmain⟩ := pM_main
    refine ⟨prog, C * (3 * C' + 4), Nat.mul_pos hC (by omega), ?_⟩
    intro n trees k hn hne
    set Ts := trees.map (·.val) with hTs
    have hX : OnX n Ts := hOn n trees
    have hlen : Ts.length = trees.length := by simp [hTs]
    have hne' : Ts ≠ [] := by simpa [hTs] using hne
    have hfm : trees.flatMap (fun T => encodeTree T.val) = Ts.flatMap encodeTree := by
      rw [hTs, List.flatMap_map]
    have hrest : 2 ≤ n → ∃ r', Ts.flatMap encodeTree = 1 :: r' := by
      intro hn2
      obtain ⟨T, Ts', hT⟩ := List.exists_cons_of_ne_nil hne'
      rw [hT, List.flatMap_cons]
      cases T with
      | leaf a =>
        have h1 := congrArg Multiset.card (hX (.leaf a) (by rw [hT]; simp))
        simp only [PlaneTree.leaves, Multiset.card_singleton, Finset.range_val,
          Multiset.card_range] at h1
        omega
      | node l h => exact ⟨_, rfl⟩
    obtain ⟨p1, p2⟩ := hprog n Ts.length (if k < 0 then 1 else 0) k.natAbs (Ts.flatMap encodeTree)
      hn hrest ((pG_len_input hX).trans (by rw [Nat.mul_assoc]))
    have henc : encodeInput n trees k =
        n :: Ts.length :: (if k < 0 then 1 else 0) :: k.natAbs :: Ts.flatMap encodeTree := by
      rw [encodeInput, hfm, hlen]; rfl
    rw [henc]
    have hT1 : 1 ≤ timeBound n trees.length k.toNat := by rw [timeBound]; omega
    have hsmall : ∀ steps ≤ C, steps ≤ C * (3 * C' + 4) * timeBound n trees.length k.toNat := by
      intro steps hs
      calc steps ≤ C * 1 := by omega
        _ ≤ C * ((3 * C' + 4) * timeBound n trees.length k.toNat) :=
          Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) hT1)
        _ = _ := by rw [Nat.mul_assoc]
    by_cases hk : k < 0
    · obtain ⟨steps, hs, q1, q2, -⟩ := p1 (.inl (by simp [hk]))
      have q3 := q2 (by simp [hk])
      refine ⟨steps, hsmall steps hs, q1, .inl q3, ?_, fun h => ?_⟩
      · rw [q3]
        refine ⟨fun h => by omega, ?_⟩
        rintro ⟨N, -, -, -, h⟩
        omega
      · rw [q3] at h; omega
    · have hsg : (if k < 0 then 1 else 0) = 0 := ite_eq_right hk
      by_cases hn1 : n = 1
      · subst hn1
        obtain ⟨steps, hs, q1, -, q2⟩ := p1 (.inr rfl)
        obtain ⟨q3, q4⟩ := q2 hsg
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pM_single (trees := trees) (by omega : 0 ≤ k)
        exact ⟨steps, hsmall steps hs, q1, .inr q3, ⟨fun _ => ⟨_, c3, c4, c5, c6⟩, fun _ => q3⟩,
          fun _ => ⟨_, _, c1, c2, c3, c4, c5, c6, q4⟩⟩
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨M, s', hbig, hres, hcost⟩ := hmain (k := k.toNat) hn2 hX hne' rfl
        have hw : [n, Ts.length, 0, k.toNat] ++ Ts.flatMap encodeTree = n :: Ts.length ::
            (if k < 0 then 1 else 0) :: k.natAbs :: Ts.flatMap encodeTree := by
          rw [hsg, show k.toNat = k.natAbs by omega]; rfl
        rw [hw] at hbig
        obtain ⟨steps, hs, q1, q2, q3⟩ := p2 hsg hn2 M s' hbig
        have hkk : ((k.toNat : ℕ) : ℤ) = k := by omega
        rw [hkk] at hres
        have ht1 : 1 ≤ Ts.length := List.length_pos_iff.2 hne'
        have htime := pM_time (k := k.toNat) hn2 ht1
        have hnb : n + 1 ≤ 3 * timeBound n Ts.length k.toNat := by
          have : n ≤ n * Ts.length := Nat.le_mul_of_pos_right _ ht1
          have h3 : 1 ≤ n * Ts.length * pM_N Ts.length k.toNat k.toNat :=
            Nat.mul_pos (by omega) (pM_N_pos _ _ _)
          omega
        have hstep : steps ≤ C * (3 * C' + 4) * timeBound n trees.length k.toNat := by
          rw [← hlen]
          have h4 := Nat.mul_le_mul_left C' htime
          have h5 : M + n + s'.v 1 + 1 ≤ (3 * C' + 4) * timeBound n Ts.length k.toNat := by
            rw [Nat.add_mul]
            have : C' * (3 * timeBound n Ts.length k.toNat) =
              3 * C' * timeBound n Ts.length k.toNat := by ring
            omega
          rw [Nat.mul_assoc]
          exact hs.trans (Nat.mul_le_mul_left _ h5)
        refine ⟨steps, hstep, q1, ?_⟩
        rcases hres with ⟨r1, r2⟩ | ⟨r1, P, hP0, r2, r3, r4, r5, r6, r7⟩
        · have q4 := q2 r1
          refine ⟨.inl q4, ⟨fun h => by omega, ?_⟩, fun h => by omega⟩
          rintro ⟨N, g1, g2, g3, g4⟩
          obtain ⟨S, g5, g6⟩ := pB_seq hn2 hX g1 g2 fun T hT => by
            obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hT
            exact g3 U hU
          exact absurd ⟨S, g5, g6.trans g4⟩ r2
        · obtain ⟨q4, q5⟩ := q3 (by omega)
          have hred : ∀ T ∈ redL P Ts, T = .leaf (P.getLast hP0).2 := by
            intro T hT
            obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hT
            exact r3.2.2.2.2 U hU
          obtain ⟨g1, g2, g3, g4⟩ := pC_net hn2 hX hne' r2 hred
          have g3' : ∀ T ∈ trees, Displays (buildNet n P) T.val := fun T hT =>
            g3 _ (List.mem_map.2 ⟨T, hT, rfl⟩)
          have g4' : (hybridization (buildNet n P) : ℤ) ≤ k := by rw [g4]; exact r4
          refine ⟨.inr q4, ⟨fun _ => ⟨_, g1, g2, g3', g4'⟩, fun _ => q4⟩, fun _ => ⟨_, _,
            (pM_comp.2 r3).2, r4, g1, g2, g3', g4', ?_, fun i => ?_⟩⟩
          · rw [q5 0 (Nat.zero_le _), r6]
          · rw [q5 (i.val + 1) (by rw [r5]; exact i.isLt), r7]
  · have hX := hOn n trees
    rw [pM_red] at hc
    obtain ⟨S, hS, hmin⟩ := pA_safe hX (hS.imp fun _ h => pM_comp.1 h) hc hy
    exact ⟨S, pM_comp.2 hS, fun U hU => hmin U (pM_comp.1 hU)⟩
  · have hX := hOn n trees
    obtain ⟨S, hS, hw⟩ := hS
    rw [pM_red] at hc ⊢
    exact pA_bound hX (by simpa using hne) (pM_comp.1 hS) hw hc

end WantedExt.Biology.TreeChildHybridizationWanted
