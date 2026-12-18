/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Permutation

/-!
# Linear-delay ranking of support trees

Vertices, taxa and arcs are numbered by finite initial segments. Relabelling accommodates
any finite taxon set. Support trees are spanning arborescences with precisely the network's
leaves; suppressing their vertices of indegree/outdegree `(1, 1)` gives the underlying binary
phylogenetic tree.

The arc array fixes an ordering and traversal of the maximal zig-zag trails. Local rankings
use descending likelihood, then lexicographically increasing 0/1 incidence vectors in trail
order. Global likelihood ties use lexicographically increasing vectors of local ranking
numbers, as in Hayamizu--Makino, Section 4.

Costs count instructions of a random-access machine extended with exact real multiplication,
division and comparison. Each output instruction writes one arc index or one tree delimiter.
The input consists only of the network's arc array, its root and its arc weights. Initialization
loads that representation; all subsequent preprocessing is charged. The trail decomposition
and local ranks below specify the output order and are not supplied as additional input.
These are arithmetic operation bounds, with unit-cost addressing, rather than bounds on bit
complexity.
-/

@[expose] public section

namespace WantedExt.Biology.SupportTreeRankingWanted

open Cslib.Decidability

/-- The digraph of an indexed arc set, retaining every vertex. -/
def arcGraph {n m : ℕ} (a : Fin m → Fin n × Fin n) (S : Finset (Fin m)) :
    Digraph (Fin n) where
  Adj u v := ∃ i ∈ S, a i = (u, v)

instance {n m : ℕ} (a : Fin m → Fin n × Fin n) (S : Finset (Fin m)) :
    DecidableRel (arcGraph a S).Adj := fun u v => by
  change Decidable (∃ i ∈ S, a i = (u, v))
  infer_instance

/-- The network containing all indexed arcs. -/
def networkGraph {n m : ℕ} (a : Fin m → Fin n × Fin n) : Digraph (Fin n) :=
  arcGraph a Finset.univ

instance {n m : ℕ} (a : Fin m → Fin n × Fin n) :
    DecidableRel (networkGraph a).Adj := fun u v =>
  inferInstanceAs (Decidable ((arcGraph a Finset.univ).Adj u v))

/-- Outdegree in the indexed network. Injectivity of the arc array excludes parallel arcs. -/
def outdegree {n m : ℕ} (a : Fin m → Fin n × Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i => (a i).1 = v).card

/-- A finite rooted binary phylogenetic network with bijectively labelled leaves.
The unordered internal degree pair `{1, 2}` means a tree vertex `(1, 2)` or a reticulation
vertex `(2, 1)`, as in Hayamizu--Makino, Definition 2.1. -/
def IsBinaryNetwork {n m x : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n)
    (label : Fin x → Fin n) : Prop :=
  Function.Injective a ∧ (networkGraph a).IsAcyclic ∧
    (networkGraph a).roots = {r} ∧ (outdegree a r = 1 ∨ outdegree a r = 2) ∧
    Function.Injective label ∧
    (∀ v, v ∈ (networkGraph a).leaves ↔ ∃ t, label t = v) ∧
    (∀ v ∈ (networkGraph a).leaves, ((networkGraph a).parentsOf v).card = 1) ∧
    ∀ v, v ≠ r → v ∉ (networkGraph a).leaves →
      (((networkGraph a).parentsOf v).card = 1 ∧ outdegree a v = 2) ∨
      (((networkGraph a).parentsOf v).card = 2 ∧ outdegree a v = 1)

/-- A support tree is a spanning arborescence with exactly the original labelled leaves. -/
def IsSupportTree {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n)
    (S : Finset (Fin m)) : Prop :=
  (arcGraph a S).IsRootedTree r ∧ (arcGraph a S).leaves = (networkGraph a).leaves

/-- Tree-basedness is existence of a support tree. -/
def IsTreeBased {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) : Prop :=
  ∃ S, IsSupportTree a r S

/-- The finite set of all support trees. -/
noncomputable def supportTrees {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter (IsSupportTree a r)

/-- Likelihood is the product of the selected arc weights. -/
def likelihood {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := ∏ i ∈ S, w i

/-- Adjacency of distinct arcs along a zig-zag trail: a common head or a common tail. -/
def ZigZagAdjacent {n m : ℕ} (a : Fin m → Fin n × Fin n) (i j : Fin m) : Prop :=
  i ≠ j ∧ ((a i).1 = (a j).1 ∨ (a i).2 = (a j).2)

/-- The arc components under zig-zag adjacency. -/
noncomputable def zigZagComponents {n m : ℕ} (a : Fin m → Fin n × Fin n) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.image fun i =>
    Finset.univ.filter fun j => Relation.ReflTransGen (ZigZagAdjacent a) i j

/-- The lexicographically least traversal of a component, among permutations whose
consecutive arcs share a head or tail, or the empty list when no such traversal exists. -/
noncomputable def trailOrder {n m : ℕ} (a : Fin m → Fin n × Fin n)
    (Z : Finset (Fin m)) : List (Fin m) := by
  classical
  let traversals := (Z.sort (· ≤ ·)).permutations.filter fun L : List (Fin m) =>
    L.IsChain (ZigZagAdjacent a)
  exact (traversals.mergeSort (fun L M => decide (L ≤ M))).headD []

/-- An ordered maximal zig-zag trail decomposition, fixed by the indexed network alone. -/
noncomputable def zigZagTrails {n m : ℕ} (a : Fin m → Fin n × Fin n) :
    List (List (Fin m)) :=
  ((zigZagComponents a).toList.map (trailOrder a)).mergeSort
    (fun L M => decide (L ≤ M))

/-- A selected arc set's 0/1 incidence vector in the traversal order of a trail. -/
def incidenceVector {m : ℕ} (Z : List (Fin m)) (S : Finset (Fin m)) : List ℕ :=
  Z.map fun i => if i ∈ S then 1 else 0

/-- Local choices are the distinct restrictions of support trees to a maximal trail.
For a tree-based network these are precisely the trail's local admissible arc sets
(Hayamizu and Makino, Theorem 3.1); this definition does not state that. -/
noncomputable def localChoices {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n)
    (Z : List (Fin m)) : Finset (Finset (Fin m)) :=
  (supportTrees a r).image fun S => S ∩ Z.toFinset

/-- Local ranking uses likelihood first, then lexicographic order on trail incidence vectors. -/
def LocalRanksBefore {m : ℕ} (w : Fin m → ℝ) (Z : List (Fin m))
    (S T : Finset (Fin m)) : Prop :=
  likelihood w T < likelihood w S ∨
    (likelihood w S = likelihood w T ∧
      List.Lex (· < ·) (incidenceVector Z S) (incidenceVector Z T))

/-- The one-based local ranking number of a support tree's restriction to a trail. -/
noncomputable def localRank {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n)
    (w : Fin m → ℝ) (Z : List (Fin m)) (S : Finset (Fin m)) : ℕ := by
  classical
  exact 1 + ((localChoices a r Z).filter fun T =>
    LocalRanksBefore w Z T (S ∩ Z.toFinset)).card

/-- The vector of local ranking numbers over the ordered maximal zig-zag trail decomposition. -/
noncomputable def localRankVector {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n)
    (w : Fin m → ℝ) (S : Finset (Fin m)) : List ℕ :=
  (zigZagTrails a).map fun Z => localRank a r w Z S

/-- Higher likelihood ranks first; equal likelihoods use lexicographic local-rank vectors. -/
def RanksBefore {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) (w : Fin m → ℝ)
    (S T : Finset (Fin m)) : Prop :=
  likelihood w T < likelihood w S ∨
    (likelihood w S = likelihood w T ∧
      List.Lex (· < ·) (localRankVector a r w S) (localRankVector a r w T))

/-- An arbitrary listing consists of distinct support trees. -/
def IsListing {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n)
    (L : List (Finset (Fin m))) : Prop :=
  L.Nodup ∧ ∀ S ∈ L, IsSupportTree a r S

/-- The top `k` distinct support trees, ordered, each preceding every omitted support tree. -/
def IsTopK {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) (w : Fin m → ℝ)
    (k : ℕ) (L : List (Finset (Fin m))) : Prop :=
  L.length = k ∧ IsListing a r L ∧ L.Pairwise (RanksBefore a r w) ∧
    ∀ S ∈ L, ∀ T, IsSupportTree a r T → T ∉ L → RanksBefore a r w S T

/-- Real-arithmetic and explicit-output extensions to the existing natural-number RAM. -/
inductive RankingInstr where
  | natural : RAMInstr → RankingInstr
  | one : RAMDest → RankingInstr
  | copy : RAMDest → RAMAddr → RankingInstr
  | mul : RAMDest → RAMAddr → RAMAddr → RankingInstr
  | div : RAMDest → RAMAddr → RAMAddr → RankingInstr
  | le : RAMAddr → RAMAddr → RankingInstr
  | arc : RAMAddr → RankingInstr
  | endTree : RankingInstr

/-- Natural RAM registers, real registers and a write-only reversed output stream. -/
structure RankingState extends RAMState where
  /-- Real registers, initially containing the arc weights. -/
  reals : ℕ → ℝ
  /-- One token per output instruction; `none` terminates a tree. -/
  outputRev : List (Option ℕ)

/-- The natural instruction skeleton, advancing the program counter for extension instructions. -/
def naturalPart : RankingInstr → RAMInstr
  | .natural i => i
  | _ => .add (.imm 0)

/-- Execute one instruction. Real operands address registers through the natural RAM;
real comparison writes `1` or `0` into its accumulator. Output appends at most one token.
Function updates model one random-access register write. -/
noncomputable def rankingStep (P : List RankingInstr) (s : RankingState) : RankingState := by
  classical
  let next : RankingState := { s with toRAMState := ramStep (P.map naturalPart) s.toRAMState }
  let value := fun a => s.reals (ramResolve s.toRAMState a)
  let write := fun d v =>
    { next with reals := Function.update s.reals (ramDestIndex s.toRAMState d) v }
  exact match P[s.pc]? with
  | none => s
  | some (.natural _) => next
  | some (.one d) => write d 1
  | some (.copy d a) => write d (value a)
  | some (.mul d a b) => write d (value a * value b)
  | some (.div d a b) => write d (value a / value b)
  | some (.le a b) => { next with acc := if value a ≤ value b then 1 else 0 }
  | some (.arc a) => { next with outputRev := some (ramResolve s.toRAMState a) :: s.outputRev }
  | some .endTree => { next with outputRev := none :: s.outputRev }

/-- Raw natural input: numbers of vertices and arcs, root, then tail/head pairs in arc order. -/
def networkInput {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) : List ℕ :=
  [n, m, r.val] ++ (List.ofFn a).flatMap fun e => [e.1.val, e.2.val]

/-- The zero-workspace initial state: only raw network data and weights are loaded. -/
def rankingInit {m : ℕ} (input : List ℕ) (w : Fin m → ℝ) : RankingState where
  toRAMState := ramInit input
  reals i := if h : i < m then w ⟨i, h⟩ else 0
  outputRev := []

/-- State after exactly `t` instruction steps; no arbitrary runtime annotation is supplied. -/
noncomputable def rankingRun {m : ℕ} (P : List RankingInstr) (input : List ℕ)
    (w : Fin m → ℝ) (t : ℕ) : RankingState :=
  (rankingStep P)^[t] (rankingInit input w)

/-- Explicit output lists each tree's arcs in increasing index order, then a delimiter. -/
def outputTokens {m : ℕ} (L : List (Finset (Fin m))) : List (Option ℕ) :=
  L.flatMap fun S => (S.sort (· ≤ ·)).map (fun i => some i.val) ++ [none]

/-- Actual completion steps for an output prefix. A positive completion step writes the last
token of that tree; no post-output waiting can be hidden in a timestamp. -/
def Completes {n m : ℕ} (P : List RankingInstr) (a : Fin m → Fin n × Fin n) (r : Fin n)
    (w : Fin m → ℝ) (L : List (Finset (Fin m))) (time : Fin (L.length + 1) → ℕ) : Prop :=
  time 0 = 0 ∧ StrictMono time ∧
    (∀ i, (rankingRun P (networkInput a r) w (time i)).outputRev.reverse =
      outputTokens (L.take i.val)) ∧
    (∀ i, 0 < i.val →
      (rankingRun P (networkInput a r) w (time i - 1)).outputRev.length + 1 =
        (rankingRun P (networkInput a r) w (time i)).outputRev.length) ∧
    ∀ t < time (Fin.last L.length), (rankingRun P (networkInput a r) w t).pc < P.length

/-- Uniform linear delay, including the first output and preprocessing, and linear total cost.
For the empty prefix the completion step is zero, so `k = 0` needs no special exclusion. -/
def HasLinearDelay {n m : ℕ} (C : ℕ) (P : List RankingInstr)
    (a : Fin m → Fin n × Fin n) (r : Fin n) (w : Fin m → ℝ)
    (L : List (Finset (Fin m))) : Prop :=
  ∃ time : Fin (L.length + 1) → ℕ, Completes P a r w L time ∧
    time (Fin.last L.length) ≤ C * L.length * m ∧
    ∀ i : Fin L.length, time i.succ ≤ time i.castSucc + C * m

/-- **Linear-delay top-`k` support-tree ranking.** A uniform real-arithmetic RAM algorithm
outputs the first `k` support trees in descending product likelihood, breaking local ties by
lexicographic trail incidence vectors and global ties by lexicographic local-rank vectors,
with delay `O(m)` and total cost `O(k m)`, where `m` is the number of network arcs.
The trail ordering and traversal are fixed canonically from the arc indices; Section 4 of the
source allows an ordered decomposition and a traversal of each trail. Arbitrary distinct
support-tree listing is achievable in total cost `O(k m)`. Every support tree has `Ω(m)` arcs,
so every algorithm writing `k` such trees explicitly takes `Ω(k m)` instructions. Together
these bounds give optimal `Θ(k m)` cost for both tasks. The programs and the positive
constant `C` of every bound precede every input binder.

Internal vertices have degree pairs `(1, 2)` or `(2, 1)`; the root has outdegree `1` or `2`.
Arc weights lie in `(0, 1]` and are independent input parameters, with no normalization
condition. The cost convention is exact unit-cost arithmetic and random access as specified
by `rankingStep`; the theorem makes no bit-complexity claim. The empty output prefix is included.

Sources: Momoko Hayamizu and Kazuhisa Makino, "Ranking Top-k Trees in Tree-Based Phylogenetic
Networks", IEEE/ACM Transactions on Computational Biology and Bioinformatics 20 (2023),
2349--2355, https://doi.org/10.1109/tcbb.2022.3229827. In the arXiv version,
https://doi.org/10.48550/arXiv.1904.12432, see Definitions 2.1--2.2, Section 4
(the ranking convention), and Theorem 5.5 with its closing optimality remark. -/
public theorem_wanted exists_linearDelay_supportTreeRanking :
    ∃ (ranking listing : List RankingInstr) (C : ℕ), 0 < C ∧
      ∀ (n m x : ℕ) (a : Fin m → Fin n × Fin n) (r : Fin n) (label : Fin x → Fin n),
        IsBinaryNetwork a r label → IsTreeBased a r →
        ∀ w : Fin m → ℝ, (∀ i, 0 < w i ∧ w i ≤ 1) →
          (∀ S, IsSupportTree a r S → m ≤ C * S.card) ∧
          ∀ k : ℕ, k ≤ (supportTrees a r).card →
            (∃ L, IsTopK a r w k L ∧ HasLinearDelay C ranking a r w L) ∧
            (∃ L, L.length = k ∧ IsListing a r L ∧
              ∃ time : Fin (L.length + 1) → ℕ, Completes listing a r w L time ∧
                time (Fin.last L.length) ≤ C * k * m) ∧
            ∀ (P : List RankingInstr) (t : ℕ) (L : List (Finset (Fin m))),
              IsListing a r L → L.length = k →
              (rankingRun P (networkInput a r) w t).outputRev.reverse = outputTokens L →
              k * m ≤ C * t

end WantedExt.Biology.SupportTreeRankingWanted
