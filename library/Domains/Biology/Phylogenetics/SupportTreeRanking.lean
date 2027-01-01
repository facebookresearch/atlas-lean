/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-delay ranking of the support trees of a tree-based network

A random-access machine with exact real arithmetic prints the support trees of a rooted binary
tree-based phylogenetic network in the order of descending likelihood, with a delay linear in the
number `m` of arcs. The delay before the first tree includes all preprocessing.

Vertices, taxa and arcs are numbered by finite initial segments. The arc array fixes an ordering
and a traversal of the maximal zig-zag trails. Equal likelihoods are ordered by the vectors of
local ranking numbers along these trails, and local ties by 0/1 incidence vectors in trail order.
Costs count instructions; natural-number and real registers hold exact values at unit cost, so
the bounds are arithmetic operation bounds and not bounds on bit complexity.

## Main definitions

* `WantedExt.Biology.SupportTreeRankingWanted.IsBinaryNetwork`,
  `WantedExt.Biology.SupportTreeRankingWanted.IsSupportTree`,
  `WantedExt.Biology.SupportTreeRankingWanted.IsTreeBased`: rooted binary phylogenetic networks
  given by arc arrays, their support trees, and tree-basedness.
* `WantedExt.Biology.SupportTreeRankingWanted.zigZagTrails`: the ordered decomposition into
  maximal zig-zag trails.
* `WantedExt.Biology.SupportTreeRankingWanted.RanksBefore`,
  `WantedExt.Biology.SupportTreeRankingWanted.IsTopK`: the ranking and its first `k` trees.
* `WantedExt.Biology.SupportTreeRankingWanted.RankingInstr`,
  `WantedExt.Biology.SupportTreeRankingWanted.rankingStep`: the machine.
* `WantedExt.Biology.SupportTreeRankingWanted.HasLinearDelay`: completion steps of the printed
  trees with delay linear in the number of arcs.

## Main results

* `WantedExt.Biology.SupportTreeRankingWanted.exists_linearDelay_supportTreeRanking`: for one
  pair of programs and one constant, the top `k` support trees are printed in order with linear
  delay, some `k` distinct support trees are printed in linear time per tree, every support tree
  has linearly many arcs, and every program that prints `k` distinct support trees needs a number
  of steps linear in `k * m`.

## Proof outline

Both programs of the theorem are the same one. It is written in a small structured language over
named arrays, whose compilation to machine code is proved correct with a bound on the number of
steps. All its loops run over the `m` arcs and none is nested, except for the endless outer loop
over the printed trees, so that preprocessing and each round take a number of steps linear in `m`.

* *Trails.* Each arc has at most one partner with the same tail and at most one with the same
  head. The program follows partners from the arcs without one of the two partners, which finds
  the trails that are paths. A second traversal adds the arcs that are left, which form cycles,
  and finds the trails in the order of the canonical decomposition.
* *Local choices.* An arc set is a support tree exactly when it contains exactly one of any two
  arcs with a common head, at least one of any two arcs with a common tail, and every arc that
  lacks a partner. On a trail with an odd number of arcs this leaves only the arcs at odd places,
  on a cycle the arcs at odd or those at even places, and on the other trails the arcs at odd
  places up to a threshold together with the arcs at even places after it. Prefix and suffix
  products give the likelihoods of all local choices.
* *Ranking.* For each trail the program keeps a table of the best selections of local choices from
  this trail and the later ones. Their next entry is the best of the products of a local choice
  with the first entry of the table of the next trail that was not yet combined with it. One
  pointer for each local choice therefore suffices, and comparing equal products needs only the
  likelihoods and the places of the two local choices. Each round adds one entry to every table,
  from the last trail to the first (using a zero sentinel once a suffix table is exhausted).
* *Lower bound.* At least half of the arcs belong to a support tree, and one instruction prints at
  most one arc.

## References

* Momoko Hayamizu and Kazuhisa Makino, "Ranking Top-k Trees in Tree-Based Phylogenetic Networks",
  IEEE/ACM Transactions on Computational Biology and Bioinformatics 20 (2023), 2349--2355,
  https://doi.org/10.1109/tcbb.2022.3229827; arXiv version
  https://doi.org/10.48550/arXiv.1904.12432, Definitions 2.1--2.2, Section 4 and Theorem 5.5.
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

/-! ### A structured language over named arrays -/

/-- A scalar operand: a constant, a scalar cell, or the number of arcs. -/
private inductive Opd where
  | c : ℕ → Opd
  | v : ℕ → Opd
  | m : Opd

/-- A store of named natural and real arrays, with the reversed output stream. -/
private structure St where
  a : ℕ → ℕ → ℕ
  r : ℕ → ℕ → ℝ
  o : List (Option ℕ)

/-- Write one natural cell. -/
private def St.sa (σ : St) (f i v : ℕ) : St :=
  { σ with a := fun g j => if g = f ∧ j = i then v else σ.a g j }

/-- Write one real cell. -/
private def St.sr (σ : St) (f i : ℕ) (v : ℝ) : St :=
  { σ with r := fun g j => if g = f ∧ j = i then v else σ.r g j }

/-- Emit one token. -/
private def St.so (σ : St) (v : Option ℕ) : St := { σ with o := v :: σ.o }

@[simp] private theorem St.sa_a (σ : St) (f i v g j : ℕ) :
    (σ.sa f i v).a g j = if g = f ∧ j = i then v else σ.a g j := rfl
@[simp] private theorem St.sa_r (σ : St) (f i v : ℕ) : (σ.sa f i v).r = σ.r := rfl
@[simp] private theorem St.sa_o (σ : St) (f i v : ℕ) : (σ.sa f i v).o = σ.o := rfl
@[simp] private theorem St.sr_r (σ : St) (f i : ℕ) (v : ℝ) (g j : ℕ) :
    (σ.sr f i v).r g j = if g = f ∧ j = i then v else σ.r g j := rfl
@[simp] private theorem St.sr_a (σ : St) (f i : ℕ) (v : ℝ) : (σ.sr f i v).a = σ.a := rfl
@[simp] private theorem St.sr_o (σ : St) (f i : ℕ) (v : ℝ) : (σ.sr f i v).o = σ.o := rfl
@[simp] private theorem St.so_a (σ : St) (v : Option ℕ) : (σ.so v).a = σ.a := rfl
@[simp] private theorem St.so_r (σ : St) (v : Option ℕ) : (σ.so v).r = σ.r := rfl
@[simp] private theorem St.so_o (σ : St) (v : Option ℕ) : (σ.so v).o = v :: σ.o := rfl

private theorem St.sa_ne (σ : St) {f g : ℕ} (i v : ℕ) (h : g ≠ f) : (σ.sa f i v).a g = σ.a g := by
  funext j; simp [h]

/-- The value of an operand. -/
private def Opd.ev (m : ℕ) (σ : St) : Opd → ℕ
  | .c n => n
  | .v x => σ.a x 0
  | .m => m

/-- Structured programs over named arrays. -/
private inductive Stmt where
  | skip : Stmt
  | add : ℕ → Opd → Opd → Stmt
  | sub : ℕ → Opd → Opd → Stmt
  | get : ℕ → ℕ → Opd → Stmt
  | put : ℕ → Opd → Opd → Stmt
  | rone : ℕ → Opd → Stmt
  | rget : ℕ → Opd → Opd → Stmt
  | rcopy : ℕ → Opd → ℕ → Opd → Stmt
  | rmul : ℕ → Opd → ℕ → Opd → ℕ → Opd → Stmt
  | rle : ℕ → ℕ → Opd → ℕ → Opd → Stmt
  | out : Opd → Stmt
  | seq : Stmt → Stmt → Stmt
  | ite : ℕ → Stmt → Stmt → Stmt
  | loop : ℕ → Stmt → Stmt

open scoped Classical in
/-- The meaning of a structured program with `m` arcs and weights `w`. -/
private noncomputable def exec (m : ℕ) (w : ℕ → ℝ) : Stmt → St → St
  | .skip, σ => σ
  | .add x p q, σ => σ.sa x 0 (p.ev m σ + q.ev m σ)
  | .sub x p q, σ => σ.sa x 0 (p.ev m σ - q.ev m σ)
  | .get x f p, σ => σ.sa x 0 (σ.a f (p.ev m σ))
  | .put f p q, σ => σ.sa f (p.ev m σ) (q.ev m σ)
  | .rone f p, σ => σ.sr f (p.ev m σ) 1
  | .rget f p q, σ => σ.sr f (p.ev m σ) (w (q.ev m σ - (q.ev m σ + 1 - m)))
  | .rcopy f p g q, σ => σ.sr f (p.ev m σ) (σ.r g (q.ev m σ))
  | .rmul f p g q h s, σ => σ.sr f (p.ev m σ) (σ.r g (q.ev m σ) * σ.r h (s.ev m σ))
  | .rle x f p g q, σ => σ.sa x 0 (if σ.r f (p.ev m σ) ≤ σ.r g (q.ev m σ) then 1 else 0)
  | .out p, σ => σ.so (some (p.ev m σ))
  | .seq s t, σ => exec m w t (exec m w s σ)
  | .ite x s t, σ => if σ.a x 0 = 0 then exec m w t σ else exec m w s σ
  | .loop x s, σ => (fun τ => (exec m w s τ).sa x 0 ((exec m w s τ).a x 0 + 1))^[m] (σ.sa x 0 0)

/-- Natural arrays that a program may write. -/
private def wr : Stmt → List ℕ
  | .add x _ _ | .sub x _ _ | .get x _ _ | .put x _ _ | .rle x _ _ _ _ => [x]
  | .seq s t | .ite _ s t => wr s ++ wr t
  | .loop x s => x :: wr s
  | _ => []

/-- Real arrays that a program may write. -/
private def wrR : Stmt → List ℕ
  | .rone f _ | .rget f _ _ | .rcopy f _ _ _ | .rmul f _ _ _ _ _ => [f]
  | .seq s t | .ite _ s t => wrR s ++ wrR t
  | .loop _ s => wrR s
  | _ => []

/-- Whether a program contains no output instruction. -/
private def quiet : Stmt → Bool
  | .out _ => false
  | .seq s t | .ite _ s t => quiet s && quiet t
  | .loop _ s => quiet s
  | _ => true

private theorem exec_frame (m : ℕ) (w : ℕ → ℝ) (f : ℕ) : ∀ (s : Stmt) (σ : St), f ∉ wr s →
    (exec m w s σ).a f = σ.a f := by
  intro s
  induction s with
  | seq s t hs ht =>
    intro σ h
    simp only [wr, List.mem_append, not_or] at h
    rw [exec, ht _ h.2, hs _ h.1]
  | ite x s t hs ht =>
    intro σ h
    simp only [wr, List.mem_append, not_or] at h
    rw [exec]
    split_ifs
    · exact ht _ h.2
    · exact hs _ h.1
  | loop x s hs =>
    intro σ h
    simp only [wr, List.mem_cons, not_or] at h
    rw [exec]
    have key : ∀ (k : ℕ) (τ : St), ((fun τ => (exec m w s τ).sa x 0
        ((exec m w s τ).a x 0 + 1))^[k] τ).a f = τ.a f := by
      intro k
      induction k with
      | zero => intro τ; rfl
      | succ k ih =>
        intro τ
        rw [Function.iterate_succ_apply, ih]
        funext j
        simp [h.1, hs _ h.2]
    rw [key]
    funext j
    simp [h.1]
  | _ =>
    intro σ h
    funext j
    simp_all [wr, exec]

private theorem exec_frameR (m : ℕ) (w : ℕ → ℝ) (f : ℕ) : ∀ (s : Stmt) (σ : St), f ∉ wrR s →
    (exec m w s σ).r f = σ.r f := by
  intro s
  induction s with
  | seq s t hs ht =>
    intro σ h
    simp only [wrR, List.mem_append, not_or] at h
    rw [exec, ht _ h.2, hs _ h.1]
  | ite x s t hs ht =>
    intro σ h
    simp only [wrR, List.mem_append, not_or] at h
    rw [exec]
    split_ifs
    · exact ht _ h.2
    · exact hs _ h.1
  | loop x s hs =>
    intro σ h
    simp only [wrR] at h
    rw [exec]
    have key : ∀ (k : ℕ) (τ : St), ((fun τ => (exec m w s τ).sa x 0
        ((exec m w s τ).a x 0 + 1))^[k] τ).r f = τ.r f := by
      intro k
      induction k with
      | zero => intro τ; rfl
      | succ k ih =>
        intro τ
        rw [Function.iterate_succ_apply, ih]
        funext j
        simp [hs _ h]
    rw [key]
    rfl
  | _ =>
    intro σ h
    funext j
    simp_all [wrR, exec]

private theorem exec_quiet (m : ℕ) (w : ℕ → ℝ) : ∀ (s : Stmt) (σ : St), quiet s = true →
    (exec m w s σ).o = σ.o := by
  intro s
  induction s with
  | seq s t hs ht =>
    intro σ h
    simp only [quiet, Bool.and_eq_true] at h
    rw [exec, ht _ h.2, hs _ h.1]
  | ite x s t hs ht =>
    intro σ h
    simp only [quiet, Bool.and_eq_true] at h
    rw [exec]
    split_ifs
    · exact ht _ h.2
    · exact hs _ h.1
  | loop x s hs =>
    intro σ h
    simp only [quiet] at h
    rw [exec]
    have key : ∀ (k : ℕ) (τ : St), ((fun τ => (exec m w s τ).sa x 0
        ((exec m w s τ).a x 0 + 1))^[k] τ).o = τ.o := by
      intro k
      induction k with
      | zero => intro τ; rfl
      | succ k ih =>
        intro τ
        rw [Function.iterate_succ_apply, ih]
        simp [hs _ h]
    rw [key]
    rfl
  | _ =>
    intro σ h
    simp_all [quiet, exec]

/-- An invariant of a loop whose body leaves the counter alone. -/
private theorem exec_loop {m : ℕ} {w : ℕ → ℝ} {x : ℕ} {s : Stmt} (hx : x ∉ wr s) (σ : St)
    (I : ℕ → St → Prop) (h0 : I 0 (σ.sa x 0 0))
    (hs : ∀ i < m, ∀ τ, τ.a x 0 = i → I i τ → I (i + 1) ((exec m w s τ).sa x 0 (i + 1))) :
    I m (exec m w (.loop x s) σ) := by
  rw [exec]
  have key : ∀ k ≤ m, I k ((fun τ => (exec m w s τ).sa x 0
      ((exec m w s τ).a x 0 + 1))^[k] (σ.sa x 0 0)) ∧
      ((fun τ => (exec m w s τ).sa x 0
      ((exec m w s τ).a x 0 + 1))^[k] (σ.sa x 0 0)).a x 0 = k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have h3 := hs k (by omega) _ h2 h1
      have h4 := congrFun (exec_frame m w x s ((fun τ => (exec m w s τ).sa x 0
        ((exec m w s τ).a x 0 + 1))^[k] (σ.sa x 0 0)) hx) 0
      rw [h2] at h4
      rw [h4]
      exact ⟨h3, by simp⟩
  exact (key m le_rfl).1

/-- The address operand of a scalar. -/
private def Opd.adr : Opd → RAMAddr
  | .c n => .imm n
  | .v x => .dir x
  | .m => .dir 1

/-- Load the address `64 * p + f` into register `t`. -/
private def cell (f : ℕ) (p : Opd) (t : ℕ) : List RankingInstr :=
  [.natural (.load p.adr), .natural (.store (.dir t)), .natural (.add (.dir t)),
   .natural (.store (.dir t)), .natural (.add (.dir t)),
   .natural (.store (.dir t)), .natural (.add (.dir t)),
   .natural (.store (.dir t)), .natural (.add (.dir t)),
   .natural (.store (.dir t)), .natural (.add (.dir t)),
   .natural (.store (.dir t)), .natural (.add (.dir t)),
   .natural (.add (.imm f)), .natural (.store (.dir t))]

/-- Load the address `m + (64 * p + f)` into register `t`, assuming `t ≠ 1` and register `1`
holds `m`. -/
private def cellR (f : ℕ) (p : Opd) (t : ℕ) : List RankingInstr :=
  cell f p t ++ [.natural (.add (.dir 1)), .natural (.store (.dir t))]

/-- Code for a structured program placed at address `b`. -/
private def comp : ℕ → Stmt → List RankingInstr
  | _, .skip => []
  | _, .add x p q =>
    [.natural (.load p.adr), .natural (.add q.adr), .natural (.store (.dir x))]
  | _, .sub x p q =>
    [.natural (.load p.adr), .natural (.sub q.adr), .natural (.store (.dir x))]
  | _, .get x f p => cell f p 0 ++ [.natural (.load (.ind 0)), .natural (.store (.dir x))]
  | _, .put f p q => cell f p 0 ++ [.natural (.load q.adr), .natural (.store (.ind 0))]
  | _, .rone f p => cellR f p 0 ++ [.one (.ind 0)]
  | _, .rget f p q => cellR f p 0 ++ [.natural (.load q.adr), .natural (.add (.imm 1)),
      .natural (.sub (.dir 1)), .natural (.store (.dir 2)), .natural (.load q.adr),
      .natural (.sub (.dir 2)), .natural (.store (.dir 2)), .copy (.ind 0) (.dir 2)]
  | _, .rcopy f p g q => cellR f p 0 ++ (cellR g q 2 ++ [.copy (.ind 0) (.dir 2)])
  | _, .rmul f p g q h s =>
      cellR f p 0 ++ (cellR g q 2 ++ (cellR h s 3 ++ [.mul (.ind 0) (.dir 2) (.dir 3)]))
  | _, .rle x f p g q =>
      cellR f p 0 ++ (cellR g q 2 ++ [.le (.dir 0) (.dir 2), .natural (.store (.dir x))])
  | _, .out p => [.arc p.adr]
  | b, .seq s t => comp b s ++ comp (b + (comp b s).length) t
  | b, .ite x s t =>
      let c := comp (b + 2) s
      let d := comp (b + 2 + c.length + 1) t
      [.natural (.load (.dir x)), .natural (.jz (b + 2 + c.length + 1))] ++ (c ++
        ([.natural (.jump (b + 2 + c.length + 1 + d.length))] ++ d))
  | b, .loop x s =>
      let c := comp (b + 5) s
      [.natural (.load (.imm 0)), .natural (.store (.dir x)), .natural (.load (.dir 1)),
        .natural (.sub (.dir x)), .natural (.jz (b + 5 + c.length + 4))] ++ (c ++
        [.natural (.load (.dir x)), .natural (.add (.imm 1)), .natural (.store (.dir x)),
          .natural (.jump (b + 2))])

/-- A step bound on the instructions executed by a well-formed program when `m > 0`. -/
private def cst (m : ℕ) : Stmt → ℕ
  | .seq s t => cst m s + cst m t
  | .ite _ s t => cst m s + cst m t + 3
  | .loop _ s => 5 + m * (cst m s + 7)
  | _ => 60

/-! ### Compilation to random-access code -/

/-- Array names in range. -/
private def okA (f : ℕ) : Bool := decide (4 ≤ f) && decide (f < 64)

/-- Operands naming a scalar in range. -/
private def Opd.ok : Opd → Bool
  | .v x => okA x
  | _ => true

/-- Programs whose names are in range and whose loop counters are not written by the bodies. -/
private def wf : Stmt → Bool
  | .skip => true
  | .add x p q | .sub x p q => okA x && p.ok && q.ok
  | .get x f p => okA x && okA f && p.ok
  | .put f p q => okA f && p.ok && q.ok
  | .rone f p => okA f && p.ok
  | .rget f p q => okA f && p.ok && q.ok
  | .rcopy f p g q => okA f && p.ok && okA g && q.ok
  | .rmul f p g q h s => okA f && p.ok && okA g && q.ok && okA h && s.ok
  | .rle x f p g q => okA x && okA f && p.ok && okA g && q.ok
  | .out p => p.ok
  | .seq s t => wf s && wf t
  | .ite x s t => okA x && wf s && wf t
  | .loop x s => okA x && wf s && !(wr s).contains x

/-- The machine state `s` represents the store `σ`. -/
private structure Rel (m : ℕ) (w : ℕ → ℝ) (σ : St) (s : RankingState) : Prop where
  hm : s.regs 1 = m
  ha : ∀ f i, 4 ≤ f → f < 64 → s.regs (64 * i + f) = σ.a f i
  hr : ∀ f i, f < 64 → s.reals (m + (64 * i + f)) = σ.r f i
  hw : ∀ i < m, s.reals i = w i
  ho : s.outputRev = σ.o

/-- Instructions that do not jump. -/
private def flat : RankingInstr → Bool
  | .natural (.jump _) | .natural (.jz _) | .natural .halt => false
  | _ => true

open scoped Classical in
/-- The effect of a non-jumping instruction. -/
private noncomputable def eff (s : RankingState) : RankingInstr → RankingState
  | .natural (.load a) => { s with pc := s.pc + 1, acc := ramResolve s.toRAMState a }
  | .natural (.store d) => { s with
      pc := s.pc + 1, regs := Function.update s.regs (ramDestIndex s.toRAMState d) s.acc }
  | .natural (.add a) => { s with pc := s.pc + 1, acc := s.acc + ramResolve s.toRAMState a }
  | .natural (.sub a) => { s with pc := s.pc + 1, acc := s.acc - ramResolve s.toRAMState a }
  | .natural _ => s
  | .one d => { s with
      pc := s.pc + 1, reals := Function.update s.reals (ramDestIndex s.toRAMState d) 1 }
  | .copy d a => { s with
      pc := s.pc + 1
      reals := Function.update s.reals (ramDestIndex s.toRAMState d)
        (s.reals (ramResolve s.toRAMState a)) }
  | .mul d a b => { s with
      pc := s.pc + 1
      reals := Function.update s.reals (ramDestIndex s.toRAMState d)
        (s.reals (ramResolve s.toRAMState a) * s.reals (ramResolve s.toRAMState b)) }
  | .div d a b => { s with
      pc := s.pc + 1
      reals := Function.update s.reals (ramDestIndex s.toRAMState d)
        (s.reals (ramResolve s.toRAMState a) / s.reals (ramResolve s.toRAMState b)) }
  | .le a b => { s with
      pc := s.pc + 1
      acc := if s.reals (ramResolve s.toRAMState a) ≤ s.reals (ramResolve s.toRAMState b)
        then 1 else 0 }
  | .arc a => { s with
      pc := s.pc + 1, outputRev := some (ramResolve s.toRAMState a) :: s.outputRev }
  | .endTree => { s with pc := s.pc + 1, outputRev := none :: s.outputRev }

private theorem step_eq {P : List RankingInstr} {s : RankingState} {i : RankingInstr}
    (h : P[s.pc]? = some i) (hi : flat i = true) : rankingStep P s = eff s i := by
  have h' : (P.map naturalPart)[s.pc]? = some (naturalPart i) := by
    rw [List.getElem?_map, h]; rfl
  unfold rankingStep
  simp only [h]
  cases i with
  | natural i => cases i <;> simp_all [flat, eff, ramStep, naturalPart]
  | _ => simp_all [flat, eff, ramStep, naturalPart, ramResolve]

/-- The code `c` sits in the program `P` at address `b`. -/
private def At (P : List RankingInstr) (b : ℕ) (c : List RankingInstr) : Prop :=
  ∀ i < c.length, P[b + i]? = c[i]?

private theorem At.left {P : List RankingInstr} {b : ℕ} {c d : List RankingInstr}
    (h : At P b (c ++ d)) : At P b c := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

private theorem At.right {P : List RankingInstr} {b : ℕ} {c d : List RankingInstr}
    (h : At P b (c ++ d)) : At P (b + c.length) d := by
  intro i hi
  rw [show b + c.length + i = b + (c.length + i) by omega, h _ (by simp; omega),
    List.getElem?_append_right (by omega)]
  simp

private theorem run_flat {P : List RankingInstr} : ∀ (c : List RankingInstr) (s : RankingState),
    At P s.pc c → c.all flat = true →
    (rankingStep P)^[c.length] s = c.foldl eff s ∧ (c.foldl eff s).pc = s.pc + c.length := by
  intro c
  induction c with
  | nil => intro s _ _; simp
  | cons i c ih =>
    intro s h hc
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have h0 : P[s.pc]? = some i := by simpa using h 0 (by simp)
    have hpc : (eff s i).pc = s.pc + 1 := by
      cases i with
      | natural i => cases i <;> simp_all [flat, eff]
      | _ => rfl
    have h1 : At P (eff s i).pc c := by
      intro j hj
      rw [hpc, show s.pc + 1 + j = s.pc + (j + 1) by omega, h (j + 1) (by simp; omega)]
      simp
    obtain ⟨h2, h3⟩ := ih _ h1 hc.2
    rw [List.length_cons, Function.iterate_succ_apply, step_eq h0 hc.1, List.foldl_cons]
    exact ⟨h2, by rw [h3, hpc]; omega⟩

private theorem Opd.adr_res {m : ℕ} {w : ℕ → ℝ} {σ : St} {s : RankingState} (h : Rel m w σ s)
    (p : Opd) (hp : p.ok = true) : ramResolve s.toRAMState p.adr = p.ev m σ := by
  cases p with
  | c n => rfl
  | v x =>
    simp only [Opd.ok, okA, Bool.and_eq_true, decide_eq_true_eq] at hp
    have := h.ha x 0 hp.1 hp.2
    simpa [Opd.adr, Opd.ev, ramResolve] using this
  | m => exact h.hm

private theorem foldl_cell (f : ℕ) (p : Opd) (t : ℕ) (s : RankingState) :
    (cell f p t).foldl eff s = { s with
      pc := s.pc + 15
      acc := 64 * ramResolve s.toRAMState p.adr + f
      regs := Function.update s.regs t (64 * ramResolve s.toRAMState p.adr + f) } := by
  have e : ∀ v : ℕ, v + v + (v + v) + (v + v + (v + v)) +
      (v + v + (v + v) + (v + v + (v + v))) + (v + v + (v + v) + (v + v + (v + v)) +
      (v + v + (v + v) + (v + v + (v + v)))) + (v + v + (v + v) + (v + v + (v + v)) +
      (v + v + (v + v) + (v + v + (v + v))) + (v + v + (v + v) + (v + v + (v + v)) +
      (v + v + (v + v) + (v + v + (v + v))))) = 64 * v := by intro v; ring
  simp [cell, eff, ramDestIndex, ramResolve, e]

private theorem foldl_cellR (f : ℕ) (p : Opd) (t : ℕ) (ht : t ≠ 1) (s : RankingState) :
    (cellR f p t).foldl eff s = { s with
      pc := s.pc + 17
      acc := s.regs 1 + (64 * ramResolve s.toRAMState p.adr + f)
      regs := Function.update s.regs t
        (s.regs 1 + (64 * ramResolve s.toRAMState p.adr + f)) } := by
  rw [cellR, List.foldl_append, foldl_cell]
  simp [eff, ramDestIndex, ramResolve, Function.update_of_ne ht.symm, add_comm]
  omega

/-- Scratch registers do not matter. -/
private theorem Rel.scratch {m : ℕ} {w : ℕ → ℝ} {σ : St} {s s' : RankingState} (h : Rel m w σ s)
    (hregs : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 3 → s'.regs i = s.regs i) (hreals : s'.reals = s.reals)
    (ho : s'.outputRev = s.outputRev) : Rel m w σ s' where
  hm := by rw [hregs 1 (by simp) (by simp) (by simp), h.hm]
  ha f i h1 h2 := by
    rw [hregs _ (by omega) (by omega) (by omega), h.ha f i h1 h2]
  hr f i h1 := by rw [hreals, h.hr f i h1]
  hw i hi := by rw [hreals, h.hw i hi]
  ho := by rw [ho, h.ho]

private theorem Rel.sa {m : ℕ} {w : ℕ → ℝ} {σ : St} {s s' : RankingState} (h : Rel m w σ s)
    {f i v : ℕ} (hf : okA f = true)
    (hregs : s'.regs = Function.update s.regs (64 * i + f) v) (hreals : s'.reals = s.reals)
    (ho : s'.outputRev = s.outputRev) : Rel m w (σ.sa f i v) s' := by
  simp only [okA, Bool.and_eq_true, decide_eq_true_eq] at hf
  constructor
  · rw [hregs, Function.update_of_ne (by omega), h.hm]
  · intro g j h1 h2
    rw [hregs, St.sa_a]
    split_ifs with hc
    · rw [hc.1, hc.2, Function.update_self]
    · rw [Function.update_of_ne (by omega), h.ha g j h1 h2]
  · intro g j h1
    rw [hreals, h.hr g j h1]; rfl
  · intro j hj; rw [hreals, h.hw j hj]
  · rw [ho, h.ho]; rfl

private theorem Rel.sr {m : ℕ} {w : ℕ → ℝ} {σ : St} {s s' : RankingState} (h : Rel m w σ s)
    {f i : ℕ} {v : ℝ} (hf : okA f = true)
    (hregs : s'.regs = s.regs)
    (hreals : s'.reals = Function.update s.reals (m + (64 * i + f)) v)
    (ho : s'.outputRev = s.outputRev) : Rel m w (σ.sr f i v) s' := by
  simp only [okA, Bool.and_eq_true, decide_eq_true_eq] at hf
  constructor
  · rw [hregs, h.hm]
  · intro g j h1 h2
    rw [hregs, h.ha g j h1 h2]; rfl
  · intro g j h1
    rw [hreals, St.sr_r]
    split_ifs with hc
    · rw [hc.1, hc.2, Function.update_self]
    · rw [Function.update_of_ne (by omega), h.hr g j h1]
  · intro j hj; rw [hreals, Function.update_of_ne (by omega), h.hw j hj]
  · rw [ho, h.ho]; rfl

/-- One address computation in a scratch register. -/
private theorem Rel.cell {m : ℕ} {w : ℕ → ℝ} {σ : St} {s : RankingState} (h : Rel m w σ s)
    (f : ℕ) (p : Opd) (hp : p.ok = true) (t : ℕ) (ht : t = 0 ∨ t = 2 ∨ t = 3) :
    ∃ s', (cell f p t).foldl eff s = s' ∧ Rel m w σ s' ∧ s'.regs t = 64 * p.ev m σ + f ∧
      (∀ i, i ≠ t → s'.regs i = s.regs i) := by
  refine ⟨_, rfl, h.scratch ?_ ?_ ?_, ?_, ?_⟩
  · intro i h0 h2 h3
    rw [foldl_cell]
    simp only
    rw [Function.update_of_ne (by omega)]
  · rw [foldl_cell]
  · rw [foldl_cell]
  · rw [foldl_cell]
    simp [Opd.adr_res h p hp]
  · intro i hi
    rw [foldl_cell]
    simp only
    rw [Function.update_of_ne hi]

private theorem Rel.cellR {m : ℕ} {w : ℕ → ℝ} {σ : St} {s : RankingState} (h : Rel m w σ s)
    (f : ℕ) (p : Opd) (hp : p.ok = true) (t : ℕ) (ht : t = 0 ∨ t = 2 ∨ t = 3) :
    ∃ s', (cellR f p t).foldl eff s = s' ∧ Rel m w σ s' ∧
      s'.regs t = m + (64 * p.ev m σ + f) ∧ (∀ i, i ≠ t → s'.regs i = s.regs i) := by
  have ht1 : t ≠ 1 := by omega
  refine ⟨_, rfl, h.scratch ?_ ?_ ?_, ?_, ?_⟩
  · intro i h0 h2 h3
    rw [foldl_cellR _ _ _ ht1]
    simp only
    rw [Function.update_of_ne (by omega)]
  · rw [foldl_cellR _ _ _ ht1]
  · rw [foldl_cellR _ _ _ ht1]
  · rw [foldl_cellR _ _ _ ht1]
    simp [Opd.adr_res h p hp, h.hm]
  · intro i hi
    rw [foldl_cellR _ _ _ ht1]
    simp only
    rw [Function.update_of_ne hi]

private theorem okA_pos {f : ℕ} (h : okA f = true) : 4 ≤ f ∧ f < 64 := by
  simpa only [okA, Bool.and_eq_true, decide_eq_true_eq] using h

/-- Well-formed straight-line statements are simulated by their code when `m > 0`. -/
private theorem prim_sim {m : ℕ} {w : ℕ → ℝ} (hm : 1 ≤ m) (s : Stmt) (hs : wf s = true) (b : ℕ)
    (σ : St)
    (ς : RankingState) (h : Rel m w σ ς)
    (hp : ∀ t u x, s ≠ .seq t u ∧ s ≠ .ite x t u ∧ s ≠ .loop x t) :
    (comp b s).all flat = true ∧ (comp b s).length ≤ 60 ∧
      Rel m w (exec m w s σ) ((comp b s).foldl eff ς) := by
  cases s with
  | seq t u => exact absurd rfl (hp t u 0).1
  | ite x t u => exact absurd rfl (hp t u x).2.1
  | loop x t => exact absurd rfl (hp t t x).2.2
  | skip => exact ⟨rfl, by simp [comp], h⟩
  | add x p q =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp], ?_⟩
    refine Rel.sa h hs.1.1 ?_ rfl rfl
    simp only [comp, List.foldl_cons, List.foldl_nil, eff, ramDestIndex]
    have e1 := Opd.adr_res h p hs.1.2
    have e2 := Opd.adr_res h q hs.2
    have e3 : ∀ (pc acc : ℕ),
        ramResolve ⟨pc, acc, ς.regs⟩ q.adr = ramResolve ς.toRAMState q.adr := by
      intro _ _; cases q <;> rfl
    rw [e3, e1, e2]; simp
  | sub x p q =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp], ?_⟩
    refine Rel.sa h hs.1.1 ?_ rfl rfl
    simp only [comp, List.foldl_cons, List.foldl_nil, eff, ramDestIndex]
    have e1 := Opd.adr_res h p hs.1.2
    have e2 := Opd.adr_res h q hs.2
    have e3 : ∀ (pc acc : ℕ),
        ramResolve ⟨pc, acc, ς.regs⟩ q.adr = ramResolve ς.toRAMState q.adr := by
      intro _ _; cases q <;> rfl
    rw [e3, e1, e2]; simp
  | get x f p =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp, cell], ?_⟩
    obtain ⟨s', e, h', h0, -⟩ := h.cell f p hs.2 0 (by simp)
    rw [comp, List.foldl_append, e]
    refine Rel.sa h' hs.1.1 ?_ rfl rfl
    simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, ramResolve, h0]
    rw [h'.ha _ _ (okA_pos hs.1.2).1 (okA_pos hs.1.2).2]; simp
  | put f p q =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp, cell], ?_⟩
    obtain ⟨s', e, h', h0, -⟩ := h.cell f p hs.1.2 0 (by simp)
    rw [comp, List.foldl_append, e]
    refine Rel.sa h' hs.1.1 ?_ rfl rfl
    simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, h0]
    rw [Opd.adr_res h' q hs.2]
  | rone f p =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp, cellR, cell], ?_⟩
    obtain ⟨s', e, h', h0, -⟩ := h.cellR f p hs.2 0 (by simp)
    rw [comp, List.foldl_append, e]
    refine Rel.sr h' hs.1 rfl ?_ rfl
    simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, h0]
  | rget f p q =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp, cellR, cell], ?_⟩
    obtain ⟨s', e, h', h0, -⟩ := h.cellR f p hs.1.2 0 (by simp)
    rw [comp, List.foldl_append, e]
    have e2 := Opd.adr_res h' q hs.2
    have e3 : ∀ (pc acc v : ℕ), ramResolve ⟨pc, acc, Function.update s'.regs 2 v⟩ q.adr =
        q.ev m σ := by
      intro _ _ v
      rw [← e2]
      have := hs.2
      cases q with
      | v x =>
        simp only [Opd.ok] at this
        have := okA_pos this
        simp only [ramResolve, Opd.adr]
        rw [Function.update_of_ne (by omega)]
      | _ => rfl
    have h1 := h'.hm
    refine Rel.sr (h'.scratch (s' := { s' with
      regs := Function.update s'.regs 2 (q.ev m σ - (q.ev m σ + 1 - m)) }) ?_ rfl rfl)
      hs.1.1 ?_ ?_ rfl
    · intro i _ h2 _
      simp only
      rw [Function.update_of_ne h2]
    · simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, e2, e3]
      simp [ramResolve, h1]
    · simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, e2, e3]
      simp only [ramResolve, h1, Function.update_self, Function.update_idem]
      rw [Function.update_of_ne (by simp), h0, h'.hw _ (by omega)]
  | rcopy f p g q =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp, cellR, cell], ?_⟩
    obtain ⟨s', e, h', h0, -⟩ := h.cellR f p hs.1.1.2 0 (by simp)
    obtain ⟨s2, e2, h2, h02, h03⟩ := h'.cellR g q hs.2 2 (by simp)
    rw [comp, List.foldl_append, e, List.foldl_append, e2]
    refine Rel.sr h2 hs.1.1.1 rfl ?_ rfl
    simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, ramResolve, h02,
      h03 0 (by simp), h0]
    rw [h2.hr _ _ (okA_pos hs.1.2).2]
  | rmul f p g q k s =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp, cellR, cell], ?_⟩
    obtain ⟨s', e, h', h0, -⟩ := h.cellR f p hs.1.1.1.1.2 0 (by simp)
    obtain ⟨s2, e2, h2, h02, h03⟩ := h'.cellR g q hs.1.1.2 2 (by simp)
    obtain ⟨s3, e3, h3, h04, h05⟩ := h2.cellR k s hs.2 3 (by simp)
    rw [comp, List.foldl_append, e, List.foldl_append, e2, List.foldl_append, e3]
    refine Rel.sr h3 hs.1.1.1.1.1 rfl ?_ rfl
    simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, ramResolve, h04,
      h05 0 (by simp), h05 2 (by simp), h02, h03 0 (by simp), h0]
    rw [h3.hr _ _ (okA_pos hs.1.1.1.2).2, h3.hr _ _ (okA_pos hs.1.2).2]
  | rle x f p g q =>
    simp only [wf, Bool.and_eq_true] at hs
    refine ⟨rfl, by simp [comp, cellR, cell], ?_⟩
    obtain ⟨s', e, h', h0, -⟩ := h.cellR f p hs.1.1.2 0 (by simp)
    obtain ⟨s2, e2, h2, h02, h03⟩ := h'.cellR g q hs.2 2 (by simp)
    rw [comp, List.foldl_append, e, List.foldl_append, e2]
    refine Rel.sa h2 hs.1.1.1.1 ?_ rfl rfl
    simp only [List.foldl_cons, List.foldl_nil, eff, ramDestIndex, ramResolve, h02,
      h03 0 (by simp), h0]
    rw [h2.hr _ _ (okA_pos hs.1.1.1.2).2, h2.hr _ _ (okA_pos hs.1.2).2]; simp
  | out p =>
    simp only [wf] at hs
    refine ⟨rfl, by simp [comp], ?_⟩
    simp only [comp, List.foldl_cons, List.foldl_nil, eff]
    rw [Opd.adr_res h p hs]
    exact ⟨h.hm, h.ha, h.hr, h.hw, by simp [exec, h.ho]⟩

private theorem step_jump {P : List RankingInstr} {s : RankingState} {q : ℕ}
    (h : P[s.pc]? = some (.natural (.jump q))) :
    rankingStep P s = { s with toRAMState := { s.toRAMState with pc := q } } := by
  unfold rankingStep
  simp [h, ramStep, naturalPart]

private theorem step_jz {P : List RankingInstr} {s : RankingState} {q : ℕ}
    (h : P[s.pc]? = some (.natural (.jz q))) :
    rankingStep P s = { s with
      toRAMState := { s.toRAMState with pc := if s.acc = 0 then q else s.pc + 1 } } := by
  unfold rankingStep
  simp [h, ramStep, naturalPart]

private theorem Rel.pc {m : ℕ} {w : ℕ → ℝ} {σ : St} {s : RankingState} (h : Rel m w σ s) (q : ℕ) :
    Rel m w σ { s with toRAMState := { s.toRAMState with pc := q } } :=
  ⟨h.hm, h.ha, h.hr, h.hw, h.ho⟩

private theorem at_one {P : List RankingInstr} {b : ℕ} {i : RankingInstr} (h : At P b [i]) :
    P[b]? = some i := by simpa using h 0 (by simp)

/-- **Simulation.** Well-formed structured programs are simulated by their code within `cst m s`
when `m > 0`. -/
private theorem sim {m : ℕ} {w : ℕ → ℝ} (hm : 1 ≤ m) (P : List RankingInstr) :
    ∀ (s : Stmt), wf s = true → ∀ (b : ℕ) (σ : St) (ς : RankingState),
    At P b (comp b s) → Rel m w σ ς → ς.pc = b →
    ∃ t ≤ cst m s, Rel m w (exec m w s σ) ((rankingStep P)^[t] ς) ∧
      ((rankingStep P)^[t] ς).pc = b + (comp b s).length := by
  intro s
  induction s with
  | seq s t hs ht =>
    intro hw b σ ς hP h hb
    simp only [wf, Bool.and_eq_true] at hw
    simp only [comp] at hP ⊢
    obtain ⟨t1, c1, r1, p1⟩ := hs hw.1 b σ ς hP.left h hb
    obtain ⟨t2, c2, r2, p2⟩ := ht hw.2 _ _ _ hP.right r1 p1
    refine ⟨t2 + t1, by simp only [cst]; omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply]; exact r2
    · rw [Function.iterate_add_apply, p2, List.length_append]; omega
  | ite x s t hs ht =>
    intro hw b σ ς hP h hb
    simp only [wf, Bool.and_eq_true] at hw
    simp only [comp] at hP ⊢
    have hx := okA_pos hw.1.1
    subst hb
    have r0 := run_flat [.natural (.load (.dir x))] ς
      (At.left (d := [_]) (by simpa using hP.left)) rfl
    have e0 : ([RankingInstr.natural (.load (.dir x))]).foldl eff ς =
        { ς with pc := ς.pc + 1, acc := σ.a x 0 } := by
      have := h.ha x 0 hx.1 hx.2
      simp [eff, ramResolve, ← this]
    rw [e0] at r0
    have h1 : Rel m w σ { ς with pc := ς.pc + 1, acc := σ.a x 0 } :=
      ⟨h.hm, h.ha, h.hr, h.hw, h.ho⟩
    have j1 : P[ς.pc + 1]? = _ := (hP.left 1 (by simp)).trans rfl
    have r1 := step_jz (s := { ς with pc := ς.pc + 1, acc := σ.a x 0 }) j1
    simp only [exec]
    split_ifs with hc
    · rw [ite_eq_left hc] at r1
      have h2 := h1.pc (ς.pc + 2 + (comp (ς.pc + 2) s).length + 1)
      have hP2 : At P (ς.pc + 2 + (comp (ς.pc + 2) s).length + 1) _ := hP.right.right.right
      obtain ⟨t2, c2, r2, p2⟩ := ht hw.2 _ _ _ hP2 h2 rfl
      refine ⟨t2 + 1 + 1, by simp only [cst]; omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        have := r0.1
        simp only [List.length_cons, List.length_nil, Function.iterate_succ_apply,
          Function.iterate_zero, id, zero_add] at this
        rw [this, Function.iterate_succ_apply, r1]
        exact r2
      · rw [Function.iterate_succ_apply]
        have := r0.1
        simp only [List.length_cons, List.length_nil, Function.iterate_succ_apply,
          Function.iterate_zero, id, zero_add] at this
        rw [this, Function.iterate_succ_apply, r1]
        rw [p2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · rw [ite_eq_right hc] at r1
      have h2 := h1.pc (ς.pc + 2)
      have hP2 : At P (ς.pc + 2) _ := hP.right.left
      obtain ⟨t2, c2, r2, p2⟩ := hs hw.1.2 _ _ _ hP2 h2 rfl
      have hP3 : P[ς.pc + 2 + (comp (ς.pc + 2) s).length]? = _ := at_one (hP.right.right.left)
      have r3 := step_jump (by rw [p2]; exact hP3)
      refine ⟨1 + t2 + 1 + 1, by simp only [cst]; omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        have := r0.1
        simp only [List.length_cons, List.length_nil, Function.iterate_succ_apply,
          Function.iterate_zero, id, zero_add] at this
        rw [this, Function.iterate_succ_apply, r1, Function.iterate_add_apply,
          Function.iterate_one, r3]
        exact r2.pc _
      · rw [Function.iterate_succ_apply]
        have := r0.1
        simp only [List.length_cons, List.length_nil, Function.iterate_succ_apply,
          Function.iterate_zero, id, zero_add] at this
        rw [this, Function.iterate_succ_apply, r1, Function.iterate_add_apply,
          Function.iterate_one, r3]
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | loop x s hs =>
    intro hw b σ ς hP h hb
    simp only [wf, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hw
    simp only [comp] at hP ⊢
    have hx := okA_pos hw.1.1
    subst hb
    -- initialisation
    have r0 := run_flat [.natural (.load (.imm 0)), .natural (.store (.dir x))] ς
      (At.left (d := [_, _, _]) (by simpa using hP.left)) rfl
    have h0 : Rel m w (σ.sa x 0 0)
        (([.natural (.load (.imm 0)), .natural (.store (.dir x))] : List _).foldl eff ς) := by
      refine h.sa hw.1.1 ?_ rfl rfl
      simp [eff, ramResolve, ramDestIndex]
    -- one test
    set b := ς.pc with hb
    set L := (comp (b + 5) s).length with hL
    set F : St → St := fun τ => (exec m w s τ).sa x 0 ((exec m w s τ).a x 0 + 1) with hF
    have hbody : At P (b + 5) (comp (b + 5) s) := hP.right.left
    have hinc : At P (b + 5 + L) [.natural (.load (.dir x)), .natural (.add (.imm 1)),
        .natural (.store (.dir x))] := At.left (d := [_]) (by simpa using hP.right.right)
    have hjump : P[b + 5 + L + 3]? = some (.natural (.jump (b + 2))) := by
      have := hP.right.right 3 (by simp)
      simpa using this
    have htest : At P (b + 2) [.natural (.load (.dir 1)), .natural (.sub (.dir x))] := by
      intro i hi
      have : i < 2 := by simpa using hi
      have h3 := hP.left (2 + i) (by simp; omega)
      rw [show b + 2 + i = b + (2 + i) by omega, h3]
      interval_cases i <;> rfl
    have hjz : P[b + 4]? = some (.natural (.jz (b + 5 + L + 4))) := by
      have := hP.left 4 (by simp)
      simpa using this
    have test : ∀ (τ : St) (s' : RankingState), Rel m w τ s' → s'.pc = b + 2 →
        ∃ s'', (rankingStep P)^[3] s' = s'' ∧ Rel m w τ s'' ∧
          s''.pc = if m - τ.a x 0 = 0 then b + 5 + L + 4 else b + 5 := by
      intro τ s' h1 h2
      have r1 := run_flat [.natural (.load (.dir 1)), .natural (.sub (.dir x))] s'
        (by rw [h2]; exact htest) rfl
      have ex := h1.ha x 0 hx.1 hx.2
      simp only [mul_zero, zero_add] at ex
      have e1 : ([.natural (.load (.dir 1)), .natural (.sub (.dir x))] : List _).foldl eff s' =
          { s' with pc := s'.pc + 1 + 1, acc := m - τ.a x 0 } := by
        simp [eff, ramResolve, h1.hm, ex]
      rw [e1] at r1
      have r2 := step_jz (s := { s' with pc := s'.pc + 1 + 1, acc := m - τ.a x 0 })
        (P := P) (q := b + 5 + L + 4) (by simp only [h2]; exact hjz)
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [show (3 : ℕ) = 1 + 2 from rfl, Function.iterate_add_apply, show (2 : ℕ) = _ from rfl]
        have := r1.1
        simp only [List.length_cons, List.length_nil, zero_add] at this
        rw [this, Function.iterate_one, r2]
        exact ⟨h1.hm, h1.ha, h1.hr, h1.hw, h1.ho⟩
      · rw [show (3 : ℕ) = 1 + 2 from rfl, Function.iterate_add_apply, show (2 : ℕ) = _ from rfl]
        have := r1.1
        simp only [List.length_cons, List.length_nil, zero_add] at this
        rw [this, Function.iterate_one, r2]
        simp [h2]
    have loop : ∀ k ≤ m, ∃ t ≤ 2 + k * (cst m s + 7),
        Rel m w (F^[k] (σ.sa x 0 0)) ((rankingStep P)^[t] ς) ∧
        ((rankingStep P)^[t] ς).pc = b + 2 ∧ (F^[k] (σ.sa x 0 0)).a x 0 = k := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨2, by omega, ?_, ?_, by simp⟩
        · have := r0.1
          simp only [List.length_cons, List.length_nil, zero_add] at this
          rw [this]; exact h0
        · have := r0
          simp only [List.length_cons, List.length_nil, zero_add] at this
          rw [this.1, this.2]
      | succ k ih =>
        intro hk
        obtain ⟨t, ct, rt, pt, xt⟩ := ih (by omega)
        obtain ⟨s'', e1, r1, p1⟩ := test _ _ rt pt
        rw [xt, ite_eq_right (by omega)] at p1
        obtain ⟨t2, c2, r2, p2⟩ := hs hw.1.2 _ _ _ hbody r1 p1
        have r3 := run_flat _ _ (by rw [p2]; exact hinc) rfl
        have fx : (exec m w s (F^[k] (σ.sa x 0 0))).a x 0 = k := by
          rw [exec_frame m w x s _ hw.2, xt]
        have e3 := r2.ha x 0 hx.1 hx.2
        simp only [mul_zero, zero_add, fx] at e3
        have h4 : Rel m w (F^[k + 1] (σ.sa x 0 0))
            (([.natural (.load (.dir x)), .natural (.add (.imm 1)),
              .natural (.store (.dir x))] : List _).foldl eff ((rankingStep P)^[t2] s'')) := by
          rw [Function.iterate_succ_apply', hF]
          rw [hF] at fx
          refine r2.sa hw.1.1 ?_ rfl rfl
          simp [eff, ramResolve, ramDestIndex, fx, e3]
        have r4 := step_jump (P := P) (q := b + 2) (s := ([.natural (.load (.dir x)),
          .natural (.add (.imm 1)),
          .natural (.store (.dir x))] : List _).foldl eff ((rankingStep P)^[t2] s''))
          (by rw [r3.2, p2]; exact hjump)
        have key : (rankingStep P)^[1 + (3 + (t2 + (3 + t)))] ς =
            rankingStep P (([.natural (.load (.dir x)), .natural (.add (.imm 1)),
              .natural (.store (.dir x))] : List _).foldl eff ((rankingStep P)^[t2] s'')) := by
          rw [Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_add_apply, e1]
          have := r3.1
          simp only [List.length_cons, List.length_nil, zero_add] at this
          rw [this, Function.iterate_one]
        rw [r4] at key
        refine ⟨1 + (3 + (t2 + (3 + t))), by rw [add_mul]; omega, ?_, ?_, ?_⟩
        · rw [key]; exact h4.pc _
        · rw [key]
        · rw [Function.iterate_succ_apply', hF]
          simp only [St.sa_a, and_self, ite_true]
          simpa using fx
    obtain ⟨t, ct, rt, pt, xt⟩ := loop m le_rfl
    obtain ⟨s'', e1, r1, p1⟩ := test _ _ rt pt
    rw [xt, ite_eq_left (by omega)] at p1
    refine ⟨3 + t, by simp only [cst]; omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply, e1]; exact r1
    · rw [Function.iterate_add_apply, e1, p1]
      simp only [List.length_append, List.length_cons, List.length_nil, ← hL]; omega
  | _ =>
    intro hw b σ ς hP h hb
    obtain ⟨h1, h2, h3⟩ := prim_sim hm _ hw b σ ς h (by simp)
    subst hb
    obtain ⟨h4, h5⟩ := run_flat _ _ hP h1
    exact ⟨_, h2, by rw [h4]; exact h3, by rw [h4]; exact h5⟩

/-! ### Relocation of the input -/

/-- Initial pointers of the relocation. -/
private def pre1 : List RankingInstr :=
  [.natural (.load (.dir 1)), .natural (.store (.dir 2)), .natural (.add (.dir 2)),
   .natural (.store (.dir 2)), .natural (.add (.imm 2)), .natural (.store (.dir 0)),
   .natural (.load (.dir 2)), .natural (.add (.dir 2)),
   .natural (.store (.dir 2)), .natural (.add (.dir 2)),
   .natural (.store (.dir 2)), .natural (.add (.dir 2)),
   .natural (.store (.dir 2)), .natural (.add (.dir 2)),
   .natural (.store (.dir 2)), .natural (.add (.dir 2)),
   .natural (.store (.dir 2)), .natural (.add (.dir 2)),
   .natural (.sub (.imm 60)), .natural (.store (.dir 2))]

/-- Move one input word. -/
private def pre2 : List RankingInstr :=
  [.natural (.load (.ind 0)), .natural (.store (.ind 2)), .natural (.load (.imm 0)),
   .natural (.store (.ind 0)), .natural (.load (.dir 0)), .natural (.sub (.imm 1)),
   .natural (.store (.dir 0)), .natural (.load (.dir 2)), .natural (.sub (.imm 64)),
   .natural (.store (.dir 2))]

/-- The relocation loop. -/
private def pre : List RankingInstr :=
  pre1 ++ ([.natural (.load (.dir 0)), .natural (.sub (.imm 2))] ++
    ([.natural (.jz 34)] ++ (pre2 ++ [.natural (.jump 20)])))

/-- The relocation invariant, with `j` words left to move. -/
private structure PInv (m : ℕ) (w : ℕ → ℝ) (I : ℕ → ℕ) (j : ℕ) (s : RankingState) : Prop where
  h0 : s.regs 0 = j + 2
  h1 : s.regs 1 = m
  h2 : s.regs 2 = 64 * j - 60
  hx : ∀ x, 3 ≤ x → s.regs x = if x < 3 + j then I (x - 3) else
    if x % 64 = 4 ∧ j ≤ x / 64 then I (x / 64) else 0
  hr : ∀ i, s.reals i = if i < m then w i else 0
  ho : s.outputRev = []

private theorem pre_step {m : ℕ} {w : ℕ → ℝ} {I : ℕ → ℕ} {P : List RankingInstr} (hP : At P 0 pre)
    {j : ℕ} {s : RankingState} (h : PInv m w I (j + 1) s) (hpc : s.pc = 20) :
    PInv m w I j ((rankingStep P)^[14] s) ∧ ((rankingStep P)^[14] s).pc = 20 := by
  have hP1 : At P 20 _ := hP.right.left
  have hP2 : P[22]? = _ := at_one hP.right.right.left
  have hP3 : At P 23 _ := hP.right.right.right.left
  have hP4 : P[33]? = _ := at_one hP.right.right.right.right
  have r1 := run_flat [.natural (.load (.dir 0)), .natural (.sub (.imm 2))] s
    (by rw [hpc]; exact hP1) rfl
  have e1 : ([.natural (.load (.dir 0)), .natural (.sub (.imm 2))] : List _).foldl eff s =
      { s with pc := 22, acc := j + 1 } := by
    simp [eff, ramResolve, h.h0, hpc]
  rw [e1] at r1
  have r2 := step_jz (s := { s with pc := 22, acc := j + 1 }) hP2
  rw [ite_eq_right (by simp)] at r2
  have r3 := run_flat pre2 { s with pc := 23, acc := j + 1 } hP3 rfl
  have h0 := h.h0
  have h2 := h.h2
  have hv : s.regs (j + 1 + 2) = I j := by
    rw [h.hx _ (by omega), ite_eq_left (by omega)]; congr 1
  have e3 : pre2.foldl eff { s with pc := 23, acc := j + 1 } =
      { s with
        pc := 33
        acc := 64 * j - 60
        regs := Function.update (Function.update (Function.update (Function.update s.regs
          (64 * j + 4) (I j)) (j + 3) 0) 0 (j + 2)) 2 (64 * j - 60) } := by
    have a1 : 64 * (j + 1) - 60 = 64 * j + 4 := by omega
    have a2 : 64 * j + 4 - 64 = 64 * j - 60 := by omega
    have a3 : Function.update s.regs (64 * j + 4) (I j) 0 = j + 1 + 2 := by
      rw [Function.update_of_ne (by omega), h0]
    have a4 : Function.update s.regs (64 * j + 4) (I j) 2 = 64 * j + 4 := by
      rw [Function.update_of_ne (by omega), h2, a1]
    have a5 : j + 1 + 2 = j + 3 := by omega
    simp only [pre2, List.foldl_cons, List.foldl_nil, eff, ramResolve, ramDestIndex, h0, h2, hv,
      a1, a3, a5]
    rw [Function.update_of_ne (show (0 : ℕ) ≠ j + 3 by omega), a3]
    simp only [show j + 1 + 2 - 1 = j + 2 by omega]
    rw [Function.update_of_ne (show (2 : ℕ) ≠ 0 by omega),
      Function.update_of_ne (show (2 : ℕ) ≠ j + 3 by omega), a4, a2]
  rw [e3] at r3
  have r4 := step_jump (P := P) (s := { s with
        pc := 33
        acc := 64 * j - 60
        regs := Function.update (Function.update (Function.update (Function.update s.regs
          (64 * j + 4) (I j)) (j + 3) 0) 0 (j + 2)) 2 (64 * j - 60) }) hP4
  have key : (rankingStep P)^[1 + (10 + (1 + 2))] s = { s with
        pc := 20
        acc := 64 * j - 60
        regs := Function.update (Function.update (Function.update (Function.update s.regs
          (64 * j + 4) (I j)) (j + 3) 0) 0 (j + 2)) 2 (64 * j - 60) } := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    have q1 := r1.1
    have q3 := r3.1
    simp only [List.length_cons, List.length_nil, zero_add, pre2] at q1 q3
    rw [q1, Function.iterate_one, r2]
    exact (congrArg _ q3).trans r4
  refine ⟨?_, by rw [key]⟩
  rw [show 14 = 1 + (10 + (1 + 2)) from rfl, key]
  constructor
  · simp
  · simp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), h.h1]
  · simp
  · intro x hx
    simp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hc : x = j + 3
    · subst hc
      rw [Function.update_self, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [Function.update_of_ne hc]
    by_cases hd : x = 64 * j + 4
    · subst hd
      rw [Function.update_self, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    rw [Function.update_of_ne hd, h.hx x hx]
    split_ifs <;> first | rfl | (exfalso; omega)
  · exact h.hr
  · exact h.ho

/-- The store after relocation: array `4` holds the arc words. -/
private def st0 (I : ℕ → ℕ) : St where
  a f i := if f = 4 then I i else 0
  r _ _ := 0
  o := []

private theorem pre_sim {m : ℕ} {w : ℕ → ℝ} {I : ℕ → ℕ} {P : List RankingInstr} (hP : At P 0 pre)
    {s : RankingState} (h1 : s.regs 1 = m) (hx : ∀ x, 3 ≤ x → s.regs x = I (x - 3))
    (hI : ∀ i, 2 * m ≤ i → I i = 0) (hr : ∀ i, s.reals i = if i < m then w i else 0)
    (ho : s.outputRev = []) (hpc : s.pc = 0) :
    ∃ t ≤ 28 * m + 23, Rel m w (st0 I) ((rankingStep P)^[t] s) ∧
      ((rankingStep P)^[t] s).pc = 34 := by
  have hP1 : At P 0 pre1 := hP.left
  have r1 := run_flat pre1 s (by rw [hpc]; exact hP1) rfl
  have e1 : pre1.foldl eff s = { s with
      pc := 20
      acc := 64 * (2 * m) - 60
      regs := Function.update (Function.update s.regs 0 (2 * m + 2)) 2 (64 * (2 * m) - 60) } := by
    simp only [pre1, List.foldl_cons, List.foldl_nil, eff, ramResolve, ramDestIndex, h1, hpc,
      Function.update_self, Function.update_idem, ← two_mul, ← mul_assoc, Nat.reduceMul,
      zero_add, Nat.reduceAdd]
    rw [Function.update_comm (by simp)]
    simp only [Function.update_self, Function.update_idem, ← mul_assoc, Nat.reduceMul]
  rw [e1] at r1
  have h0 : PInv m w I (2 * m) ((rankingStep P)^[20] s) ∧ ((rankingStep P)^[20] s).pc = 20 := by
    have := r1.1
    simp only [pre1, List.length_cons, List.length_nil, zero_add] at this
    refine ⟨?_, by rw [this]⟩
    rw [this]
    constructor
    · simp
    · simp [h1]
    · simp
    · intro x h3
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hx x h3]
      split_ifs
      · rfl
      · rw [hI _ (by omega), hI _ (by omega)]
      · rw [hI _ (by omega)]
    · exact hr
    · exact ho
  have loop : ∀ j s', PInv m w I j s' → s'.pc = 20 →
      ∃ t ≤ 14 * j, PInv m w I 0 ((rankingStep P)^[t] s') ∧ ((rankingStep P)^[t] s').pc = 20 := by
    intro j
    induction j with
    | zero => intro s' h h'; exact ⟨0, le_rfl, h, h'⟩
    | succ j ih =>
      intro s' h h'
      obtain ⟨h3, h4⟩ := pre_step hP h h'
      obtain ⟨t, ct, h5, h6⟩ := ih _ h3 h4
      refine ⟨t + 14, by omega, ?_, ?_⟩ <;> rw [Function.iterate_add_apply] <;> assumption
  obtain ⟨t, ct, h5, h6⟩ := loop _ _ h0.1 h0.2
  set s2 := (rankingStep P)^[t] ((rankingStep P)^[20] s) with hs2
  have hP1 : At P 20 _ := hP.right.left
  have hP2 : P[22]? = _ := at_one hP.right.right.left
  have r1 := run_flat [.natural (.load (.dir 0)), .natural (.sub (.imm 2))] s2
    (by rw [h6]; exact hP1) rfl
  have e1 : ([.natural (.load (.dir 0)), .natural (.sub (.imm 2))] : List _).foldl eff s2 =
      { s2 with pc := 22, acc := 0 } := by
    simp [eff, ramResolve, h5.h0, h6]
  rw [e1] at r1
  have r2 := step_jz (s := { s2 with pc := 22, acc := 0 }) hP2
  rw [ite_eq_left (by simp)] at r2
  have key : (rankingStep P)^[1 + (2 + (t + 20))] s = { s2 with pc := 34, acc := 0 } := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    have q1 := r1.1
    simp only [List.length_cons, List.length_nil, zero_add] at q1
    rw [q1, Function.iterate_one, r2]
  refine ⟨1 + (2 + (t + 20)), by omega, ?_, by rw [key]⟩
  rw [key]
  constructor
  · exact h5.h1
  · intro f i hf hf'
    simp only [st0]
    rw [h5.hx _ (by omega), ite_eq_right (by omega)]
    by_cases hc : f = 4
    · subst hc
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  · intro f i _
    simp only [st0]
    rw [h5.hr, ite_eq_right (by omega)]
  · intro i hi
    simp only
    rw [h5.hr, ite_eq_left hi]
  · exact h5.ho

/-! ### Timing of the rounds -/

/-- The address of the main loop. -/
private def mainAt (ini : Stmt) : ℕ := 34 + (comp 34 ini).length

/-- Relocation, initialisation, and an endless loop running `body` and appending a delimiter each
round. -/
private def prog (ini body : Stmt) : List RankingInstr :=
  pre ++ (comp 34 ini ++ (comp (mainAt ini) body ++
    [.endTree, .natural (.jump (mainAt ini))]))

/-- The weights extended by zero. -/
private noncomputable def wext {m : ℕ} (w : Fin m → ℝ) (i : ℕ) : ℝ :=
  if h : i < m then w ⟨i, h⟩ else 0

/-- The arc words of the input. -/
private def words {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) (i : ℕ) : ℕ :=
  (networkInput a r).getD (3 + i) 0

/-- The store after `k` rounds. -/
private noncomputable def rounds (m : ℕ) (w : ℕ → ℝ) (I : ℕ → ℕ) (ini body : Stmt) (k : ℕ) : St :=
  (fun σ => (exec m w body σ).so none)^[k] (exec m w ini (st0 I))

private theorem networkInput_length {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) :
    (networkInput a r).length = 3 + 2 * m := by
  simp [networkInput, List.length_flatMap, Function.comp_def]
  ring

private theorem getD_pairs : ∀ (l : List (ℕ × ℕ)) (i : ℕ) (h : i < l.length),
    (l.flatMap fun e => [e.1, e.2]).getD (2 * i) 0 = l[i].1 ∧
    (l.flatMap fun e => [e.1, e.2]).getD (2 * i + 1) 0 = l[i].2 := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons e l ih =>
    intro i h
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using h)
      simpa [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] using this

private theorem words_eq {n m : ℕ} (a : Fin m → Fin n × Fin n) (r : Fin n) (i : Fin m) :
    words a r (2 * i) = (a i).1 ∧ words a r (2 * i + 1) = (a i).2 := by
  have e : ∀ j, words a r j =
      ((List.ofFn fun i => ((a i).1.val, (a i).2.val)).flatMap fun e => [e.1, e.2]).getD j 0 := by
    intro j
    have h : (List.ofFn a).flatMap (fun e => [e.1.val, e.2.val]) =
        (List.ofFn fun i => ((a i).1.val, (a i).2.val)).flatMap fun e => [e.1, e.2] := by
      rw [show (List.ofFn fun i => ((a i).1.val, (a i).2.val)) =
        (List.ofFn a).map fun e => (e.1.val, e.2.val) by rw [List.map_ofFn]; rfl,
        List.flatMap_map]
    rw [words, networkInput, h, show 3 + j = j + 1 + 1 + 1 by ring]
    simp
  rw [e, e]
  have := getD_pairs (List.ofFn fun i => ((a i).1.val, (a i).2.val)) i (by simp)
  simpa using this

private theorem run_stuck {P : List RankingInstr} {s : RankingState} (h : P.length ≤ s.pc) (k : ℕ) :
    (rankingStep P)^[k] s = s := by
  have h1 : rankingStep P s = s := by
    unfold rankingStep
    simp [List.getElem?_eq_none h]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, h1, ih]

private theorem driver {ini body : Stmt} (h1 : wf ini = true) (h2 : wf body = true) {A B : ℕ}
    {n m : ℕ} (hA : cst m ini ≤ A * m) (hB : cst m body ≤ B * m) (hm : 1 ≤ m)
    (a : Fin m → Fin n × Fin n) (r : Fin n) (w : Fin m → ℝ) :
    ∃ T : ℕ → ℕ, T 0 = 0 ∧ StrictMono T ∧ (∀ k, T (k + 1) ≤ T k + (A + B + 53) * m) ∧
      ∀ k, (rankingRun (prog ini body) (networkInput a r) w (T (k + 1))).outputRev =
          (rounds m (wext w) (words a r) ini body (k + 1)).o ∧
        (rankingRun (prog ini body) (networkInput a r) w (T (k + 1) - 1)).outputRev.length + 1 =
          (rankingRun (prog ini body) (networkInput a r) w (T (k + 1))).outputRev.length ∧
        ∀ t ≤ T (k + 1), (rankingRun (prog ini body) (networkInput a r) w t).pc <
          (prog ini body).length := by
  set P := prog ini body with hP
  set run := rankingRun P (networkInput a r) w with hrun
  set τ := rounds m (wext w) (words a r) ini body with hτ
  have run_add : ∀ s t, run (s + t) = (rankingStep P)^[s] (run t) := by
    intro s t
    simp only [hrun, rankingRun, Function.iterate_add_apply]
  have hAt : At P 0 P := fun i _ => by rw [Nat.zero_add]
  have hpre : At P 0 pre := hAt.left
  have hini : At P 34 (comp 34 ini) := hAt.right.left
  have hbody : At P (mainAt ini) (comp (mainAt ini) body) := hAt.right.right.left
  set E := mainAt ini + (comp (mainAt ini) body).length with hE
  have htail : At P E [.endTree, .natural (.jump (mainAt ini))] := hAt.right.right.right
  have hlen : P.length = E + 2 := by
    simp only [hP, prog, hE, mainAt, List.length_append, List.length_cons, List.length_nil]
    have : pre.length = 34 := rfl
    omega
  have hend : P[E]? = some .endTree := by simpa using htail 0 (by simp)
  have hjmp : P[E + 1]? = some (.natural (.jump (mainAt ini))) := by simpa using htail 1 (by simp)
  let Q : ℕ → ℕ → Prop := fun k t => Rel m (wext w) (τ (k + 1)) (run t) ∧ (run t).pc = E + 1 ∧
    0 < t ∧ (run (t - 1)).outputRev.length + 1 = (run t).outputRev.length
  have round : ∀ (t : ℕ) (σ : St), Rel m (wext w) σ (run t) → (run t).pc = mainAt ini →
      ∃ t', t < t' ∧ t' ≤ t + (B * m + 1) ∧
        Rel m (wext w) ((exec m (wext w) body σ).so none) (run t') ∧ (run t').pc = E + 1 ∧
        0 < t' ∧ (run (t' - 1)).outputRev.length + 1 = (run t').outputRev.length := by
    intro t σ hr hpc
    obtain ⟨u, cu, ru, pu⟩ := sim hm P body h2 _ _ _ hbody hr hpc
    rw [← run_add] at ru pu
    have hs := step_eq (P := P) (s := run (u + t)) (i := .endTree) (by rw [pu]; exact hend) rfl
    have hs' : run (1 + (u + t)) = eff (run (u + t)) .endTree := by
      rw [run_add, Function.iterate_one, hs]
    refine ⟨1 + (u + t), by omega, by omega, ?_, ?_, by omega, ?_⟩
    · rw [hs']
      exact ⟨ru.hm, ru.ha, ru.hr, ru.hw, by simp [eff, ru.ho]⟩
    · rw [hs']; simp only [eff, pu, hE]
    · rw [hs', show 1 + (u + t) - 1 = u + t by omega]; simp [eff]
  have base : ∃ t, 0 < t ∧ t ≤ (A + B + 53) * m ∧ Q 0 t := by
    have hI : ∀ i, 2 * m ≤ i → words a r i = 0 := by
      intro i hi
      rw [words, List.getD_eq_default]
      rw [networkInput_length]; omega
    obtain ⟨t, ct, rt, pt⟩ := pre_sim (m := m) (w := wext w) (I := words a r) hpre (s := run 0)
      rfl (by
        intro x hx
        change (networkInput a r).getD x 0 = (networkInput a r).getD (3 + (x - 3)) 0
        congr 1; omega) hI (by
        intro i
        change (if h : i < m then w ⟨i, h⟩ else 0) = _
        by_cases h : i < m <;> simp [wext, h]) rfl rfl
    rw [← run_add] at rt pt
    obtain ⟨u, cu, ru, pu⟩ := sim hm P ini h1 _ _ _ hini rt pt
    rw [← run_add] at ru pu
    obtain ⟨t', lt', le', hq⟩ := round _ _ ru pu
    refine ⟨t', by omega, ?_, hq⟩
    have : (A + B + 53) * m = A * m + B * m + 53 * m := by ring
    omega
  have step : ∀ k t, Q k t → ∃ t', t < t' ∧ t' ≤ t + (A + B + 53) * m ∧ Q (k + 1) t' := by
    rintro k t ⟨rt, pt, -, -⟩
    have hj := step_jump (P := P) (s := run t) (by rw [pt]; exact hjmp)
    rw [← Function.iterate_one (rankingStep P), ← run_add] at hj
    obtain ⟨t', lt', le', hq⟩ := round (1 + t) (τ (k + 1)) (by rw [hj]; exact rt.pc _) (by rw [hj])
    refine ⟨t', by omega, ?_, ?_⟩
    · have : (A + B + 53) * m = A * m + B * m + 53 * m := by ring
      omega
    · refine ⟨?_, hq.2⟩
      have e : τ (k + 1 + 1) = (exec m (wext w) body (τ (k + 1))).so none := by
        simp only [hτ, rounds, Function.iterate_succ_apply']
      rw [e]; exact hq.1
  choose! g hg using step
  obtain ⟨t0, p0, c0, q0⟩ := base
  let U : ℕ → ℕ := fun k => Nat.rec t0 (fun k t => g k t) k
  have hU : ∀ k, Q k (U k) := by
    intro k
    induction k with
    | zero => exact q0
    | succ k ih => exact (hg k _ ih).2.2
  let T : ℕ → ℕ := fun k => Nat.casesOn k 0 U
  refine ⟨T, rfl, strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero => exact p0
    | succ k => exact (hg k _ (hU k)).1
  · intro k
    cases k with
    | zero => exact c0.trans (by simp)
    | succ k => exact (hg k _ (hU k)).2.1
  · intro k
    obtain ⟨q1, q2, q3, q4⟩ := hU k
    refine ⟨q1.ho, q4, ?_⟩
    intro t ht
    by_contra hc
    have h3 := run_stuck (by omega : P.length ≤ (run t).pc) (U k - t)
    rw [← run_add, show U k - t + t = U k from Nat.sub_add_cancel ht] at h3
    rw [← h3, q2] at hc
    omega

/-! ### The ranking program

Names of arrays start with `a` (natural numbers) or `r` (reals), names of scalars with `s` or `t`.
The arrays indexed by arcs or by sides of arcs are

* `aWD`, the tail and the head of arc `i` at the indices `2 * i` and `2 * i + 1`;
* `aLK`, for the side `b` and the vertex `v`, one more than the first arc met there, at `2 * v + b`;
* `aPR`, one more than the partner of arc `i` on side `b`, or zero, at `2 * i + b`;
* `aVIS`, the arcs visited by the traversal, `aCYC`, those on cycles, and `aMK`, those to print.

The arrays indexed by places in the concatenated trails are

* `aORD`, the arc, `aSTA`, whether a trail starts there, and `aPAR`, the parity within the trail;
* `rRW`, the weight of the arc, and `rSO`, `rSE` and `aEV`, the products of the weights at odd and
  at even places from there to the end of the trail, and the parity of the number of these places;
* `aVLD`, whether a local choice is recorded there, `rVAL`, its likelihood, and `aLIM`, its
  threshold: the odd places before it and the even places from it on are kept;
* `aPT`, the index of the table entry that is next combined with this local choice.

The table entry number `k` of the trail that starts at the place `p` has the index
`k * (m + 1) + p`. It consists of the likelihood `rTV`, the local choice `aTR` on the trail and the
index `aTP` of the remaining selection. -/

local notation "aWD" => 4
local notation "aLK" => 5
local notation "aPR" => 6
local notation "aVIS" => 7
local notation "aCYC" => 8
local notation "aORD" => 9
local notation "aSTA" => 10
local notation "aPAR" => 11
local notation "aVLD" => 12
local notation "aLIM" => 13
local notation "aPT" => 14
local notation "aTR" => 15
local notation "aTP" => 16
local notation "aMK" => 17
local notation "aEV" => 18
local notation "sI" => 19
local notation "sJ" => 20
local notation "sK" => 21
local notation "sQ" => 22
local notation "sU" => 23
local notation "sC" => 24
local notation "sD" => 25
local notation "sS" => 26
local notation "sO" => 27
local notation "sN" => 28
local notation "sG" => 29
local notation "sB" => 30
local notation "sX" => 31
local notation "sY" => 32
local notation "sZ" => 33
local notation "sP" => 34
local notation "sE" => 35
local notation "sMo" => 36
local notation "sBr" => 37
local notation "sNx" => 38
local notation "rRW" => 4
local notation "rSO" => 5
local notation "rSE" => 6
local notation "rVAL" => 7
local notation "rTV" => 8
local notation "tSo" => 9
local notation "tSe" => 10
local notation "tPo" => 11
local notation "tCand" => 12
local notation "tBv" => 13
local notation "tBz" => 14
local infixr:60 " ;; " => Stmt.seq

/-- Record arc `i` on side `b` (tail or head) and link it to an earlier arc there. -/
private def half (b : ℕ) : Stmt :=
  .add sJ (.v sI) (.v sI) ;;
  .add sJ (.v sJ) (.c b) ;;
  .get sK aWD (.v sJ) ;;
  .add sK (.v sK) (.v sK) ;;
  .add sK (.v sK) (.c b) ;;
  .get sQ aLK (.v sK) ;;
  .add sX (.v sI) (.c 1) ;;
  .ite sQ
    (.put aPR (.v sJ) (.v sQ) ;;
     .sub sQ (.v sQ) (.c 1) ;;
     .add sQ (.v sQ) (.v sQ) ;;
     .add sQ (.v sQ) (.c b) ;;
     .put aPR (.v sQ) (.v sX))
    (.put aLK (.v sK) (.v sX))

/-- Find for every arc its partner on each side. -/
private def partner : Stmt :=
  .loop sI ((half 0) ;;
   (half 1))

/-- Emit the pending arc of the current trail and advance along it. -/
private def emit : Stmt :=
  .sub sU (.v sC) (.c 1) ;;
  .put aORD (.v sO) (.v sU) ;;
  .put aVIS (.v sU) (.c 1) ;;
  .add sO (.v sO) (.c 1) ;;
  .add sJ (.v sU) (.v sU) ;;
  .add sJ (.v sJ) (.v sD) ;;
  .get sN aPR (.v sJ) ;;
  .sub sD (.c 1) (.v sD) ;;
  .add sC (.c 0) (.c 0) ;;
  .ite sN
    (.sub sU (.v sN) (.c 1) ;;
     .get sG aVIS (.v sU) ;;
     .ite sG
       .skip
       (.add sC (.v sN) (.c 0)))
    .skip

/-- Begin a trail at the scanned arc. -/
private def begn : Stmt :=
  .add sC (.v sS) (.c 1) ;;
  .put aSTA (.v sO) (.c 1)

/-- Look for the next start of a trail. -/
private def scan : Stmt :=
  .sub sX .m (.v sS) ;;
  .ite sX
    (.get sG aVIS (.v sS) ;;
     (.ite sG
        .skip
        (.add sJ (.v sS) (.v sS) ;;
         .get sX aPR (.v sJ) ;;
         .add sJ (.v sJ) (.c 1) ;;
         .get sY aPR (.v sJ) ;;
         .ite sY
           (.ite sX
              (.get sG aCYC (.v sS) ;;
               .ite sG
                 (begn ;;
                  .sub sN (.v sX) (.v sY) ;;
                  .ite sN
                    (.add sD (.c 1) (.c 0))
                    (.add sD (.c 0) (.c 0)))
                 .skip)
              (begn ;;
               .add sD (.c 1) (.c 0)))
           (begn ;;
            .add sD (.c 0) (.c 0)))) ;;
     .add sS (.v sS) (.c 1))
    .skip

/-- One step of the traversal. -/
private def tstep : Stmt :=
  .ite sC
    emit
    scan

/-- Traverse all trails whose starts are recognised, in order of their starts. -/
private def trav : Stmt :=
  .add sC (.c 0) (.c 0) ;;
  .add sS (.c 0) (.c 0) ;;
  .add sO (.c 0) (.c 0) ;;
  (.loop sI tstep) ;;
  .loop sI tstep

/-- Flag the arcs missed by the first traversal, which lie on cycles, and reset. -/
private def mid : Stmt :=
  .loop sI (.get sG aVIS (.v sI) ;;
   .sub sG (.c 1) (.v sG) ;;
   .put aCYC (.v sI) (.v sG) ;;
   .put aVIS (.v sI) (.c 0) ;;
   .put aSTA (.v sI) (.c 0))

/-- Alternating parity along each trail, and weights in trail order. -/
private def parity : Stmt :=
  .loop sI (.get sG aSTA (.v sI) ;;
   (.ite sG
      (.add sD (.c 1) (.c 0))
      (.sub sD (.c 1) (.v sD))) ;;
   .put aPAR (.v sI) (.v sD) ;;
   .get sU aORD (.v sI) ;;
   .rget rRW (.v sI) (.v sU))

/-- The place read by a backward pass. -/
private def setp : Stmt :=
  .sub sP .m (.c 1) ;;
  .sub sP (.v sP) (.v sI)

/-- Suffix products over the odd and the even places of each trail. -/
private def suffix : Stmt :=
  .rone tSo (.c 0) ;;
  .rone tSe (.c 0) ;;
  .add sE (.c 0) (.c 0) ;;
  .loop sI (setp ;;
   .get sD aPAR (.v sP) ;;
   (.ite sD
      (.rmul tSo (.c 0) tSo (.c 0) rRW (.v sP))
      (.rmul tSe (.c 0) tSe (.c 0) rRW (.v sP))) ;;
   .sub sE (.c 1) (.v sE) ;;
   .rcopy rSO (.v sP) tSo (.c 0) ;;
   .rcopy rSE (.v sP) tSe (.c 0) ;;
   .put aEV (.v sP) (.v sE) ;;
   .get sG aSTA (.v sP) ;;
   .ite sG
     (.rone tSo (.c 0) ;;
      .rone tSe (.c 0) ;;
      .add sE (.c 0) (.c 0))
     .skip)

/-- The local choice keeping the odd places of a trail. -/
private def single : Stmt :=
  .put aVLD (.v sI) (.c 1) ;;
  .rcopy rVAL (.v sI) rSO (.v sI) ;;
  .put aLIM (.v sI) .m

/-- The local choice keeping the even places of a cycle. -/
private def second : Stmt :=
  .add sX (.v sI) (.c 1) ;;
  .put aVLD (.v sX) (.c 1) ;;
  .rcopy rVAL (.v sX) rSE (.v sI) ;;
  .put aLIM (.v sX) (.c 0)

/-- The local choices of each trail, their likelihoods and thresholds. -/
private def rows : Stmt :=
  .add sMo (.c 0) (.c 0) ;;
  .loop sI (.get sG aSTA (.v sI) ;;
   (.ite sG
      (.add sMo (.c 0) (.c 0) ;;
       .get sU aORD (.v sI) ;;
       .get sC aCYC (.v sU) ;;
       .get sE aEV (.v sI) ;;
       .ite sE
         single
         (.ite sC
            (single ;;
             second)
            (.add sMo (.c 1) (.c 0) ;;
             .rone tPo (.c 0))))
      .skip) ;;
   .ite sMo
     (.get sD aPAR (.v sI) ;;
      .ite sD
        (.rmul tPo (.c 0) tPo (.c 0) rRW (.v sI) ;;
         .put aVLD (.v sI) (.c 1) ;;
         .rmul rVAL (.v sI) tPo (.c 0) rSE (.v sI) ;;
         .add sX (.v sI) (.c 1) ;;
         .put aLIM (.v sI) (.v sX))
        .skip)
     .skip)

/-- Initial pointers into the table of the next trail. -/
private def ptrs : Stmt :=
  .add sNx .m (.c 0) ;;
  .add sZ .m (.c 1) ;;
  .add sB (.c 0) (.c 0) ;;
  .rone rTV .m ;;
  .loop sI (setp ;;
   .put aPT (.v sP) (.v sNx) ;;
   .get sG aSTA (.v sP) ;;
   .ite sG
     (.add sNx (.v sP) (.c 0))
     .skip)

/-- Preprocessing. -/
private def prep : Stmt :=
  partner ;;
  trav ;;
  mid ;;
  trav ;;
  parity ;;
  suffix ;;
  rows ;;
  ptrs

/-- Make the current local choice the best one so far. -/
private def keep : Stmt :=
  .add sBr (.v sP) (.c 1) ;;
  .rcopy tBv (.c 0) tCand (.c 0) ;;
  .rcopy tBz (.c 0) rVAL (.v sP)

/-- Compare one local choice with the best one so far. -/
private def best : Stmt :=
  .get sX aPT (.v sP) ;;
  .rmul tCand (.c 0) rVAL (.v sP) rTV (.v sX) ;;
  .ite sBr
    (.rle sG tCand (.c 0) tBv (.c 0) ;;
     .ite sG
       (.rle sG tBv (.c 0) tCand (.c 0) ;;
        .ite sG
          (.rle sG rVAL (.v sP) tBz (.c 0) ;;
           .ite sG
             .skip
             keep)
          .skip)
       keep)
    keep

/-- Store the next table entry of a trail and advance the pointer used. -/
private def store : Stmt :=
  .add sX (.v sB) (.v sP) ;;
  .rcopy rTV (.v sX) tBv (.c 0) ;;
  .sub sU (.v sBr) (.c 1) ;;
  .put aTR (.v sX) (.v sU) ;;
  .get sY aPT (.v sU) ;;
  .put aTP (.v sX) (.v sY) ;;
  .add sY (.v sY) (.v sZ) ;;
  .put aPT (.v sU) (.v sY) ;;
  .add sBr (.c 0) (.c 0)

/-- Extend the table of every trail by one entry, from the last trail to the first. -/
private def merge : Stmt :=
  .add sBr (.c 0) (.c 0) ;;
  .loop sI (setp ;;
   .get sG aVLD (.v sP) ;;
   (.ite sG
      best
      .skip) ;;
   .get sG aSTA (.v sP) ;;
   .ite sG
     store
     .skip)

/-- Follow the pointers of the newest entry and mark the selected arcs. -/
private def mark : Stmt :=
  .add sQ (.v sB) (.c 0) ;;
  .loop sI (.get sG aSTA (.v sI) ;;
   (.ite sG
      (.get sC aTR (.v sQ) ;;
       .get sQ aTP (.v sQ) ;;
       .get sX aLIM (.v sC))
      .skip) ;;
   .get sD aPAR (.v sI) ;;
   .sub sY (.v sX) (.v sI) ;;
   .get sU aORD (.v sI) ;;
   .ite sD
     (.ite sY
        (.put aMK (.v sU) (.c 1))
        (.put aMK (.v sU) (.c 0)))
     (.ite sY
        (.put aMK (.v sU) (.c 0))
        (.put aMK (.v sU) (.c 1))))

/-- Print the marked arcs in increasing order. -/
private def prnt : Stmt :=
  .loop sI (.get sG aMK (.v sI) ;;
   .ite sG
     (.out (.v sI))
     .skip)

/-- One round: while a selection remains, compute and print the next support tree. -/
private def rnd : Stmt :=
  merge ;;
  mark ;;
  prnt ;;
  .add sB (.v sB) (.v sZ)

private theorem wf_prep : wf prep = true := by decide +kernel
private theorem wf_rnd : wf rnd = true := by decide +kernel

private theorem cst_prep {m : ℕ} (hm : 1 ≤ m) : cst m prep ≤ 30000 * m := by
  simp only [prep, partner, half, trav, tstep, emit, begn, scan, mid, parity, setp, suffix, single,
    second, rows, ptrs, cst, Nat.reduceAdd]
  omega

private theorem cst_rnd {m : ℕ} (hm : 1 ≤ m) : cst m rnd ≤ 30000 * m := by
  simp only [rnd, merge, setp, keep, best, store, mark, prnt, cst, Nat.reduceAdd]
  omega

/-! ### Partners at common tails and heads -/

/-- The invariant of partner finding on side `b` after `i` arcs. -/
private structure PartInv (I : ℕ → ℕ) (b i : ℕ) (τ : St) : Prop where
  ha : ∀ v, τ.a aLK (2 * v + b) = 0 → ∀ j < i, I (2 * j + b) ≠ v
  hb : ∀ v q, τ.a aLK (2 * v + b) = q + 1 → q < i ∧ I (2 * q + b) = v
  hc : ∀ j < i, τ.a aPR (2 * j + b) = 0 → ∀ j' < i, I (2 * j' + b) = I (2 * j + b) → j' = j
  hd : ∀ j q, τ.a aPR (2 * j + b) = q + 1 →
    j < i ∧ q < i ∧ q ≠ j ∧ I (2 * q + b) = I (2 * j + b)

private theorem exec_half (m : ℕ) (w : ℕ → ℝ) (b : ℕ) (τ : St) :
    (∀ t, (exec m w (half b) τ).a aPR t =
      if τ.a aLK (2 * τ.a aWD (2 * τ.a sI 0 + b) + b) = 0 then τ.a aPR t else
        if t = 2 * (τ.a aLK (2 * τ.a aWD (2 * τ.a sI 0 + b) + b) - 1) + b then τ.a sI 0 + 1 else
          if t = 2 * τ.a sI 0 + b then τ.a aLK (2 * τ.a aWD (2 * τ.a sI 0 + b) + b)
          else τ.a aPR t) ∧
    (∀ t, (exec m w (half b) τ).a aLK t =
      if τ.a aLK (2 * τ.a aWD (2 * τ.a sI 0 + b) + b) = 0 then
        if t = 2 * τ.a aWD (2 * τ.a sI 0 + b) + b then τ.a sI 0 + 1 else τ.a aLK t
      else τ.a aLK t) := by
  constructor <;> intro t <;>
    simp only [half, exec, Opd.ev, St.sa_a, Nat.reduceEqDiff, false_and, and_true,
      ite_true, ite_false, ← two_mul] <;>
    split_ifs <;> simp_all

/-- At most two arcs share an end on side `b`. -/
private def Two (m : ℕ) (I : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ i < m, ∀ j < m, ∀ k < m, I (2 * i + b) = I (2 * j + b) → I (2 * j + b) = I (2 * k + b) →
    i = j ∨ j = k ∨ i = k

private theorem PartInv.step {m : ℕ} {w : ℕ → ℝ} {I : ℕ → ℕ} {b i : ℕ} {τ : St}
    (h : PartInv I b i τ) (hi : τ.a sI 0 = i) (him : i < m) (hI : τ.a aWD = I)
    (h2 : Two m I b) : PartInv I b (i + 1) (exec m w (half b) τ) := by
  obtain ⟨e1, e2⟩ := exec_half m w b τ
  rw [hi, hI] at e1 e2
  obtain ⟨ha, hb, hc, hd⟩ := h
  rcases hq : τ.a aLK (2 * I (2 * i + b) + b) with _ | q
  · simp only [hq, ite_true] at e1 e2
    constructor
    · intro v hv j hj
      rw [e2] at hv
      split_ifs at hv with h1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h3 | h3
      · exact ha v hv j h3
      · subst h3; intro h4; apply h1; rw [h4]
    · intro v q hv
      rw [e2] at hv
      split_ifs at hv with h1
      · exact ⟨by omega, by rw [show q = i by omega]; omega⟩
      · have := hb v q hv; exact ⟨by omega, this.2⟩
    · intro j hj hj0 j' hj' he
      rw [e1] at hj0
      have h3 := ha _ hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h4 | h4 <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h5 | h5
      · exact hc j h4 hj0 j' h5 he
      · subst h5; exact absurd he.symm (h3 j h4)
      · subst h4; exact absurd he (h3 j' h5)
      · omega
    · intro j q hv
      rw [e1] at hv
      have := hd j q hv
      exact ⟨by omega, by omega, this.2.2⟩
  · simp only [hq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel] at e1 e2
    obtain ⟨hqi, hqk⟩ := hb _ _ hq
    constructor
    · intro v hv j hj
      rw [e2] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h3 | h3
      · exact ha v hv j h3
      · subst h3; intro h4; rw [h4] at hq; omega
    · intro v q' hv
      rw [e2] at hv
      have := hb v q' hv; exact ⟨by omega, this.2⟩
    · intro j hj hj0 j' hj' he
      rw [e1] at hj0
      split_ifs at hj0 with h1 h4
      have hji : j < i := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h5 | h5
      · exact hc j hji hj0 j' h5 he
      · subst h5
        rcases h2 j' him j (by omega) q (by omega) he (by omega) with h | h | h <;> omega
    · intro j q' hv
      rw [e1] at hv
      split_ifs at hv with h1 h4
      · have : j = q := by omega
        have : q' = i := by omega
        subst_vars
        exact ⟨by omega, by omega, by omega, by omega⟩
      · have : j = i := by omega
        have : q' = q := by omega
        subst_vars
        exact ⟨by omega, by omega, by omega, by omega⟩
      · have := hd j q' hv
        exact ⟨by omega, by omega, this.2.2⟩

private theorem PartInv.other {m : ℕ} {w : ℕ → ℝ} {I : ℕ → ℕ} {b b' i : ℕ} {τ : St}
    (h : PartInv I b i τ) (hb : b < 2) (hb' : b' < 2) (hbb : b ≠ b') :
    PartInv I b i (exec m w (half b') τ) := by
  obtain ⟨e1, e2⟩ := exec_half m w b' τ
  have h1 : ∀ v, (exec m w (half b') τ).a aLK (2 * v + b) = τ.a aLK (2 * v + b) := by
    intro v
    rw [e2]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  have h2 : ∀ v, (exec m w (half b') τ).a aPR (2 * v + b) = τ.a aPR (2 * v + b) := by
    intro v
    rw [e1]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · rfl
  obtain ⟨ha, hb, hc, hd⟩ := h
  constructor
  · intro v; rw [h1]; exact ha v
  · intro v q; rw [h1]; exact hb v q
  · intro j; rw [h2]; exact hc j
  · intro j q; rw [h2]; exact hd j q

/-- The partner table is correct. -/
private structure PartOK (m : ℕ) (I : ℕ → ℕ) (pr : ℕ → ℕ) : Prop where
  none : ∀ b < 2, ∀ i < m, pr (2 * i + b) = 0 → ∀ j < m, I (2 * j + b) = I (2 * i + b) → j = i
  some : ∀ b < 2, ∀ i q, pr (2 * i + b) = q + 1 →
    i < m ∧ q < m ∧ q ≠ i ∧ I (2 * q + b) = I (2 * i + b)

private theorem partner_spec {m : ℕ} {w : ℕ → ℝ} {I : ℕ → ℕ} {σ : St} (hI : σ.a aWD = I)
    (h1 : ∀ i, σ.a aLK i = 0) (h2 : ∀ i, σ.a aPR i = 0) (h3 : ∀ b < 2, Two m I b) :
    PartOK m I ((exec m w partner σ).a aPR) := by
  have key := exec_loop (m := m) (w := w) (x := sI) (s := half 0 ;; half 1) (by decide) σ
    (fun i τ => τ.a aWD = I ∧ PartInv I 0 i τ ∧ PartInv I 1 i τ)
    (by
      have : ∀ b, PartInv I b 0 (σ.sa sI 0 0) := by
        intro b
        constructor
        · intro _ _ j hj; omega
        · intro v q hq
          simp only [St.sa_a, Nat.reduceEqDiff, false_and, ite_false, h1] at hq
        · intro j hj; omega
        · intro v q hq
          simp only [St.sa_a, Nat.reduceEqDiff, false_and, ite_false, h2] at hq
      exact ⟨by funext j; simp [hI], this 0, this 1⟩)
    (by
      rintro i hi τ hτ ⟨a1, a2, a3⟩
      rw [exec]
      have b1 := a2.step (w := w) hτ hi a1 (h3 0 (by omega))
      have b2 := a3.other (m := m) (w := w) (b' := 0) (by omega) (by omega) (by omega)
      set τ' := exec m w (half 0) τ with hτ'
      have c1 : τ'.a aWD = I := by rw [hτ', exec_frame _ _ _ _ _ (by decide), a1]
      have c2 : τ'.a sI 0 = i := by rw [hτ', exec_frame _ _ _ _ _ (by decide), hτ]
      have d1 := b2.step (w := w) c2 hi c1 (h3 1 (by omega))
      have d2 := b1.other (m := m) (w := w) (b' := 1) (by omega) (by omega) (by omega)
      set τ2 := exec m w (half 1) τ' with hτ2
      have c3 : τ2.a aWD = I := by rw [hτ2, exec_frame _ _ _ _ _ (by decide), c1]
      have f : ∀ g, g ≠ sI → (τ2.sa sI 0 (i + 1)).a g = τ2.a g := by
        intro g hg; funext j; simp [hg]
      refine ⟨by rw [f _ (by decide), c3], ?_, ?_⟩
      · obtain ⟨ha, hb, hc, hd⟩ := d2
        constructor <;> simpa only [f _ (show aLK ≠ sI by decide), f _ (show aPR ≠ sI by decide)]
      · obtain ⟨ha, hb, hc, hd⟩ := d1
        constructor <;> simpa only [f _ (show aLK ≠ sI by decide), f _ (show aPR ≠ sI by decide)])
  obtain ⟨-, k0, k1⟩ := key
  constructor
  · intro b hb i hi h0 j hj he
    interval_cases b
    · exact k0.hc i hi h0 j hj he
    · exact k1.hc i hi h0 j hj he
  · intro b hb i q h0
    interval_cases b
    · exact k0.hd i q h0
    · exact k1.hd i q h0

/-! ### Traversal of the zig-zag trails -/

/-- Partner tables: symmetric, irreflexive, and different on the two sides. -/
private structure Links (m : ℕ) (pr : ℕ → ℕ) : Prop where
  lt : ∀ b < 2, ∀ i q, pr (2 * i + b) = q + 1 → i < m ∧ q < m ∧ q ≠ i
  symm : ∀ b < 2, ∀ i q, pr (2 * i + b) = q + 1 → pr (2 * q + b) = i + 1
  ne : ∀ i q, pr (2 * i) = q + 1 → pr (2 * i + 1) ≠ q + 1

/-- Arcs at which a traversal may start. -/
private def Startable (pr cy : ℕ → ℕ) (i : ℕ) : Prop := pr (2 * i) = 0 ∨ pr (2 * i + 1) = 0 ∨
    cy i ≠ 0

/-- Consecutive arcs are partners on alternating sides, starting with side `d`. -/
private def Walk (pr : ℕ → ℕ) (d : ℕ) (L : List ℕ) : Prop :=
  ∀ k x y, L[k]? = some x → L[k + 1]? = some y → pr (2 * x + (d + k) % 2) = y + 1

/-- The recorded part of a trail. -/
private structure Part (pr cy : ℕ → ℕ) (d : ℕ) (L : List ℕ) : Prop where
  hd : d < 2
  walk : Walk pr d L
  start : ∀ h, L[0]? = some h → Startable pr cy h ∧ (pr (2 * h + (d + 1) % 2) = 0 ∨
    (cy h ≠ 0 ∧ pr (2 * h + (d + 1) % 2) ≠ 0 ∧ pr (2 * h + d) ≤ pr (2 * h + (d + 1) % 2)))
  low : ∀ h, L[0]? = some h → ∀ x ∈ L, Startable pr cy x → h ≤ x

/-- A set of arcs closed under partners. -/
private def Shut (pr : ℕ → ℕ) (L : List ℕ) : Prop :=
  ∀ x ∈ L, ∀ b < 2, ∀ y, pr (2 * x + b) = y + 1 → y ∈ L

/-- Finished trails. -/
private def Good (pr cy : ℕ → ℕ) (L : List ℕ) : Prop := (∃ d, Part pr cy d L) ∧ Shut pr L

private theorem walk_next {m : ℕ} {pr : ℕ → ℕ} (hl : Links m pr) {d : ℕ} {L : List ℕ}
    (hw : Walk pr d L)
    (hn : L.Nodup) {k n u z : ℕ} (hu : L[n]? = some u) (hlen : L.length = n + 1)
    (hz : L[k]? = some z) (h : pr (2 * u + (d + n) % 2) = z + 1) : k = 0 ∧ (d + n) % 2 ≠ d % 2 := by
  have hs := hl.symm _ (Nat.mod_lt _ (by omega)) _ _ h
  have hne := (hl.lt _ (Nat.mod_lt _ (by omega)) _ _ h).2.2
  have inj : ∀ (i j x : ℕ), L[i]? = some x → L[j]? = some x → i = j := by
    intro i j x h1 h2
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 h2
    exact (hn.getElem_inj_iff).1 (h4.trans h6.symm)
  have hk : k < L.length := (List.getElem?_eq_some_iff.1 hz).1
  have hkn : k ≠ n := by
    rintro rfl; rw [hu] at hz; exact hne (Option.some.inj hz).symm
  have c1 : (d + n) % 2 ≠ (d + k) % 2 := by
    intro hc
    obtain ⟨y, hy⟩ : ∃ y, L[k + 1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have h1 := hw k z y hz hy
    rw [← hc, hs] at h1
    have h2 : u = y := by omega
    rw [← h2] at hy
    have := inj _ _ _ hy hu
    omega
  rcases k with _ | k
  · exact ⟨rfl, by simpa using c1⟩
  · exfalso
    obtain ⟨y, hy⟩ : ∃ y, L[k]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have h1 := hl.symm _ (Nat.mod_lt _ (by omega)) _ _ (hw k y z hy hz)
    rw [show (d + k) % 2 = (d + n) % 2 by omega, hs] at h1
    have h2 : u = y := by omega
    rw [← h2] at hy
    have := inj _ _ _ hy hu
    omega

private theorem shut_of_end {m : ℕ} {pr cy : ℕ → ℕ} (hl : Links m pr)
    (hK : ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0)
    {d : ℕ} {L : List ℕ} (hp : Part pr cy d L) (hn : L.Nodup) (hlt : ∀ x ∈ L, x < m)
    {n u : ℕ} (hu : L[n]? = some u) (hlen : L.length = n + 1)
    (hend : ∀ z, pr (2 * u + (d + n) % 2) = z + 1 → z ∈ L) : Shut pr L := by
  have hd := hp.hd
  intro x hx b hb y hy
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  have hk' : L[k]? = some x := by rw [List.getElem?_eq_getElem hk, hkx]
  by_cases hb1 : b = (d + k) % 2
  · subst hb1
    by_cases hkn : k = n
    · subst hkn
      rw [hu] at hk'
      obtain rfl := Option.some.inj hk'
      exact hend y hy
    · obtain ⟨z, hz⟩ : ∃ z, L[k + 1]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := hp.walk k x z hk' hz
      rw [hy] at this
      have : y = z := by omega
      subst this
      exact List.mem_of_getElem? hz
  rcases k with _ | k
  · have hb2 : b = (d + 1) % 2 := by omega
    subst hb2
    rcases (hp.start x hk').2 with h0 | ⟨h0, -, -⟩
    · omega
    · -- all arcs of the trail lie on the cycle
      have hall : ∀ (j v : ℕ), L[j]? = some v → cy v ≠ 0 := by
        intro j
        induction j with
        | zero => intro v hv; rw [hk'] at hv; obtain rfl := Option.some.inj hv; exact h0
        | succ j ih =>
          intro v hv
          have hj := (List.getElem?_eq_some_iff.1 hv).1
          obtain ⟨z, hz⟩ : ∃ z, L[j]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨t, ht, ht'⟩ := hK z (hlt z (List.mem_of_getElem? hz)) (ih z hz) ((d + j) % 2)
            (Nat.mod_lt _ (by omega))
          have := hp.walk j z v hz hv
          rw [ht] at this
          have : t = v := by omega
          subst this; exact ht'
      obtain ⟨z, hz, -⟩ := hK u (hlt u (List.mem_of_getElem? hu)) (hall n u hu) ((d + n) % 2)
        (Nat.mod_lt _ (by omega))
      obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem (hend z hz)
      have hj' : L[j]? = some z := by rw [List.getElem?_eq_getElem hj, hjz]
      obtain ⟨h1, h2⟩ := walk_next hl hp.walk hn hu hlen hj' hz
      subst h1
      rw [hk'] at hj'
      obtain rfl := Option.some.inj hj'
      have h3 := hl.symm _ (Nat.mod_lt _ (by omega)) _ _ hz
      rw [show (d + n) % 2 = (d + 1) % 2 by omega, hy] at h3
      have : y = u := by omega
      subst this
      exact List.mem_of_getElem? hu
  · obtain ⟨z, hz⟩ : ∃ z, L[k]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have := hl.symm _ (Nat.mod_lt _ (by omega)) _ _ (hp.walk k z x hz hk')
    rw [show (d + k) % 2 = b by omega, hy] at this
    have : y = z := by omega
    subst this
    exact List.mem_of_getElem? hz

/-- One at the start of every trail, zero elsewhere. -/
private def flags (T : List (List ℕ)) : List ℕ :=
  T.flatMap fun L => 1 :: List.replicate (L.length - 1) 0

private theorem flags_length {T : List (List ℕ)} (h : ∀ L ∈ T, L ≠ []) :
    (flags T).length = T.flatten.length := by
  induction T with
  | nil => rfl
  | cons L T ih =>
    have h1 := List.length_pos_of_ne_nil (h L (by simp))
    have h2 := ih fun M hM => h M (by simp [hM])
    simp only [flags, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.flatten_cons] at h2 ⊢
    omega

/-- What is true of the recorded trails at every time. -/
private structure TBase (m : ℕ) (pr cy : ℕ → ℕ) (T : List (List ℕ)) (ord sta : ℕ → ℕ) (s o : ℕ) :
    Prop where
  hs : s ≤ m
  nodup : T.flatten.Nodup
  lt : ∀ x ∈ T.flatten, x < m
  ne : ∀ L ∈ T, L ≠ []
  scn : ∀ i < s, Startable pr cy i → i ∈ T.flatten
  ord : ∀ p < o, T.flatten[p]? = some (ord p)
  sta : ∀ p, sta p = (flags T).getD p 0
  heads : (T.map fun L => L.headD 0).Pairwise (· < ·)
  hlt : ∀ L ∈ T, L.headD 0 < s

/-- The traversal between two trails. -/
private structure TIdle (m : ℕ) (pr cy : ℕ → ℕ) (T : List (List ℕ)) (ord sta vis : ℕ → ℕ)
    (s o : ℕ) :
    Prop extends TBase m pr cy T ord sta s o where
  ho : o = T.flatten.length
  vis : ∀ x, vis x = if x ∈ T.flatten then 1 else 0
  good : ∀ L ∈ T, Good pr cy L

/-- The traversal inside a trail, with the arc `u` pending. -/
private structure TBusy (m : ℕ) (pr cy : ℕ → ℕ) (T : List (List ℕ)) (ord sta vis : ℕ → ℕ)
    (s o u d : ℕ) :
    Prop extends TBase m pr cy T ord sta s o where
  ho : o + 1 = T.flatten.length
  vis : ∀ x, vis x = if x ∈ T.flatten ∧ x ≠ u then 1 else 0
  cur : ∃ D C e, T = D ++ [C ++ [u]] ∧ (∀ L ∈ D, Good pr cy L) ∧ Part pr cy e (C ++ [u]) ∧
    d = (e + C.length) % 2

private theorem TBase.start {m : ℕ} {pr cy : ℕ → ℕ} {T : List (List ℕ)} {ord sta : ℕ → ℕ} {s o : ℕ}
    (h : TBase m pr cy T ord sta s o) (ho : o = T.flatten.length) (hs : s < m)
    (hv : s ∉ T.flatten) (sta' : ℕ → ℕ)
    (hsta : ∀ p, sta' p = if p = o then 1 else sta p) :
    TBase m pr cy (T ++ [[s]]) ord sta' (s + 1) o where
  hs := hs
  nodup := by
    simp only [List.flatten_append, List.flatten_singleton]
    rw [List.nodup_append]
    exact ⟨h.nodup, by simp, by
      rintro y ha z hb rfl
      exact hv (List.mem_singleton.1 hb ▸ ha)⟩
  lt := by
    intro x hx
    simp only [List.flatten_append, List.flatten_singleton, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h.lt x hx
    · exact hs
  ne := by
    intro L hL
    simp only [List.mem_append, List.mem_singleton] at hL
    rcases hL with hL | rfl
    · exact h.ne L hL
    · simp
  scn := by
    intro i hi hst
    simp only [List.flatten_append, List.flatten_singleton, List.mem_append, List.mem_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact Or.inl (h.scn i h1 hst)
    · exact Or.inr h1
  ord := by
    intro p hp
    rw [List.flatten_append, List.getElem?_append_left (by omega)]
    exact h.ord p hp
  sta := by
    intro p
    have hl := flags_length h.ne
    rw [hsta, h.sta]
    have : flags (T ++ [[s]]) = flags T ++ [1] := by simp [flags]
    rw [this]
    split_ifs with h1
    · rw [h1, List.getD_append_right _ _ _ _ (by omega)]; simp [hl, ho]
    · rcases Nat.lt_or_ge p (flags T).length with h2 | h2
      · rw [List.getD_append _ _ _ _ h2]
      · rw [List.getD_eq_default _ _ h2, List.getD_eq_default _ _ (by simp; omega)]
  heads := by
    rw [List.map_append, List.pairwise_append]
    refine ⟨h.heads, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha
    obtain ⟨L, hL, rfl⟩ := ha
    simp only [List.map_cons, List.headD_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb]; exact h.hlt L hL
  hlt := by
    intro L hL
    simp only [List.mem_append, List.mem_singleton] at hL
    rcases hL with hL | rfl
    · have := h.hlt L hL; omega
    · simp

private theorem getElem?_snoc_some {α : Type*} {L : List α} {v x : α} {k : ℕ} :
    (L ++ [v])[k]? = some x ↔ L[k]? = some x ∨ (k = L.length ∧ x = v) := by
  rcases Nat.lt_trichotomy k L.length with h | h | h
  · rw [List.getElem?_append_left h]
    constructor
    · exact Or.inl
    · rintro (h1 | h1)
      · exact h1
      · omega
  · subst h
    simp [eq_comm]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp; omega

private theorem Part.snoc {pr cy : ℕ → ℕ} {e : ℕ} {C : List ℕ} {u v : ℕ}
    (h : Part pr cy e (C ++ [u])) (hv : pr (2 * u + (e + C.length) % 2) = v + 1)
    (hlow : ∀ g, (C ++ [u])[0]? = some g → Startable pr cy v → g ≤ v) :
    Part pr cy e (C ++ [u] ++ [v]) where
  hd := h.hd
  walk := by
    intro k x y hx hy
    rw [getElem?_snoc_some] at hx hy
    rcases hy with hy | ⟨hy, rfl⟩
    · rcases hx with hx | ⟨hx, rfl⟩
      · exact h.walk k x y hx hy
      · have := (List.getElem?_eq_some_iff.1 hy).1
        omega
    · have : k = C.length := by simpa using hy
      subst this
      rcases hx with hx | ⟨hx, rfl⟩
      · rw [getElem?_snoc_some] at hx
        rcases hx with hx | ⟨-, rfl⟩
        · have := (List.getElem?_eq_some_iff.1 hx).1; omega
        · exact hv
      · simp at hx
  start := by
    intro g hg
    rw [getElem?_snoc_some] at hg
    rcases hg with hg | ⟨hg, -⟩
    · exact h.start g hg
    · simp at hg
  low := by
    intro g hg x hx hst
    rw [getElem?_snoc_some] at hg
    rcases hg with hg | ⟨hg, -⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact h.low g hg x hx hst
      · obtain rfl := List.mem_singleton.1 hx
        exact hlow g hg hst
    · simp at hg

private theorem TBusy.next {m : ℕ} {pr cy : ℕ → ℕ} (hl : Links m pr) {T : List (List ℕ)}
    {ord sta vis : ℕ → ℕ} {s o u d v : ℕ} (h : TBusy m pr cy T ord sta vis s o u d)
    (hv : pr (2 * u + d) = v + 1) (hv' : v ∉ T.flatten) (ord' vis' : ℕ → ℕ)
    (hord : ∀ p, ord' p = if p = o then u else ord p)
    (hvis : ∀ p, vis' p = if p = u then 1 else vis p) :
    ∃ T', TBusy m pr cy T' ord' sta vis' s (o + 1) v (1 - d) := by
  obtain ⟨D, C, e, hT, hD, hp, hd⟩ := h.cur
  have hvm := (hl.lt d (by omega) u v hv).2.1
  have hpos : 0 < (C ++ [u]).length := by simp
  have hh : ∀ g, (C ++ [u])[0]? = some g → (C ++ [u]).headD 0 = g := by
    intro g hg
    cases C <;> simp_all
  have hfl : (D ++ [C ++ [u] ++ [v]]).flatten = T.flatten ++ [v] := by
    rw [hT]; simp
  have hflag : flags (D ++ [C ++ [u] ++ [v]]) = flags T ++ [0] := by
    rw [hT]
    simp only [flags, List.flatMap_append, List.flatMap_singleton, List.length_append,
      List.length_singleton, List.append_assoc]
    congr 1
    rw [Nat.add_sub_cancel, show C.length + (1 + 1) - 1 = C.length + 1 by omega]
    simp [List.replicate_succ']
  have hhead : (C ++ [u] ++ [v]).headD 0 = (C ++ [u]).headD 0 := by cases C <;> simp
  refine ⟨D ++ [C ++ [u] ++ [v]], ⟨⟨h.hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [hfl, List.nodup_append]
    exact ⟨h.nodup, by simp, by
      rintro y ha z hb rfl
      exact hv' (List.mem_singleton.1 hb ▸ ha)⟩
  · intro x hx
    rw [hfl] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.lt x hx
    · rw [List.mem_singleton.1 hx]; exact hvm
  · intro L hL
    rcases List.mem_append.1 hL with hL | hL
    · exact h.ne L (by rw [hT]; simp [hL])
    · rw [List.mem_singleton.1 hL]; simp
  · intro i hi hst
    rw [hfl]; exact List.mem_append_left _ (h.scn i hi hst)
  · intro p hp
    rw [hfl, hord, List.getElem?_append_left (by have := h.ho; omega)]
    split_ifs with h1
    · subst h1
      have := h.ho
      rw [hT] at this ⊢
      simp only [List.flatten_append, List.flatten_singleton, ← List.append_assoc] at this ⊢
      rw [getElem?_snoc_some]
      refine Or.inr ⟨?_, rfl⟩
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    · exact h.ord p (by omega)
  · intro p
    rw [hflag, h.sta]
    rcases Nat.lt_or_ge p (flags T).length with h2 | h2
    · rw [List.getD_append _ _ _ _ h2]
    · rw [List.getD_append_right _ _ _ _ h2, List.getD_eq_default _ _ h2]
      rcases Nat.eq_zero_or_pos (p - (flags T).length) with h3 | h3
      · rw [h3]; rfl
      · rw [List.getD_eq_default _ _ (by rw [List.length_singleton]; omega)]
  · have := h.heads
    rw [hT] at this
    simpa [hhead] using this
  · intro L hL
    rcases List.mem_append.1 hL with hL | hL
    · exact h.hlt L (by rw [hT]; simp [hL])
    · rw [List.mem_singleton.1 hL, hhead]; exact h.hlt _ (by rw [hT]; simp)
  · rw [hfl]; simp [h.ho]
  · intro x
    rw [hvis, h.vis, hfl]
    have hu : u ∈ T.flatten := by rw [hT]; simp
    have huv : u ≠ v := by rintro rfl; exact hv' hu
    by_cases h1 : x = u
    · subst h1; simp [hu, huv]
    · by_cases h2 : x = v
      · subst h2; simp [h1, hv']
      · simp [h1, h2]
  · refine ⟨D, C ++ [u], e, rfl, hD, ?_, by simp; omega⟩
    apply hp.snoc (by rw [← hd]; exact hv)
    intro g hg hst
    have h1 : s ≤ v := by
      by_contra hc
      exact hv' (h.scn v (by omega) hst)
    have h2 := h.hlt (C ++ [u]) (by rw [hT]; simp)
    rw [hh g hg] at h2
    omega

private theorem TBusy.stop {m : ℕ} {pr cy : ℕ → ℕ} (hl : Links m pr)
    (hK : ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0)
    {T : List (List ℕ)}
    {ord sta vis : ℕ → ℕ} {s o u d : ℕ} (h : TBusy m pr cy T ord sta vis s o u d)
    (hv : ∀ v, pr (2 * u + d) = v + 1 → v ∈ T.flatten) (ord' vis' : ℕ → ℕ)
    (hord : ∀ p, ord' p = if p = o then u else ord p)
    (hvis : ∀ p, vis' p = if p = u then 1 else vis p) :
    TIdle m pr cy T ord' sta vis' s (o + 1) := by
  obtain ⟨D, C, e, hT, hD, hp, hd⟩ := h.cur
  have hu : u ∈ T.flatten := by rw [hT]; simp
  have hn := h.nodup
  rw [hT, List.flatten_append, List.flatten_singleton, List.nodup_append] at hn
  refine ⟨⟨h.hs, h.nodup, h.lt, h.ne, h.scn, ?_, h.sta, h.heads, h.hlt⟩, h.ho, ?_, ?_⟩
  · intro p hp
    rw [hord]
    split_ifs with h1
    · subst h1
      have := h.ho
      rw [hT] at this ⊢
      simp only [List.flatten_append, List.flatten_singleton, ← List.append_assoc] at this ⊢
      rw [getElem?_snoc_some]
      refine Or.inr ⟨?_, rfl⟩
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    · exact h.ord p (by omega)
  · intro x
    rw [hvis, h.vis]
    by_cases h1 : x = u
    · subst h1; simp [hu]
    · simp [h1]
  · intro L hL
    rw [hT] at hL
    rcases List.mem_append.1 hL with hL | hL
    · exact hD L hL
    · rw [List.mem_singleton.1 hL]
      refine ⟨⟨e, hp⟩, shut_of_end hl hK hp hn.2.1 ?_ (n := C.length) (u := u) (by simp)
        (by simp) ?_⟩
      · intro x hx; exact h.lt x (by rw [hT]; simp only [List.flatten_append]; simp_all)
      · intro z hz
        rw [← hd] at hz
        have h1 := hv z hz
        rw [hT, List.flatten_append, List.flatten_singleton] at h1
        rcases List.mem_append.1 h1 with h1 | h1
        · exfalso
          obtain ⟨M, hM, hzM⟩ := List.mem_flatten.1 h1
          have h2 := hl.symm d (by omega) _ _ hz
          have h3 := (hD M hM).2 z hzM d (by omega) u h2
          exact hn.2.2 u (List.mem_flatten.2 ⟨M, hM, h3⟩) u (by simp) rfl
        · exact h1

private theorem TBase.skip {m : ℕ} {pr cy : ℕ → ℕ} {T : List (List ℕ)} {ord sta : ℕ → ℕ} {s o : ℕ}
    (h : TBase m pr cy T ord sta s o) (hs : s < m)
    (hv : Startable pr cy s → s ∈ T.flatten) : TBase m pr cy T ord sta (s + 1) o :=
  ⟨hs, h.nodup, h.lt, h.ne, fun i hi hst => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact h.scn i h1 hst
    · subst h1; exact hv hst, h.ord, h.sta, h.heads, fun L hL => by have := h.hlt L hL; omega⟩

private theorem exec_emit (m : ℕ) (w : ℕ → ℝ) (τ : St) :
    (∀ p, (exec m w emit τ).a aORD p = if p = τ.a sO 0 then τ.a sC 0 - 1 else τ.a aORD p) ∧
    (∀ p, (exec m w emit τ).a aVIS p = if p = τ.a sC 0 - 1 then 1 else τ.a aVIS p) ∧
    (exec m w emit τ).a sO 0 = τ.a sO 0 + 1 ∧
    (exec m w emit τ).a sD 0 = 1 - τ.a sD 0 ∧
    (exec m w emit τ).a sC 0 =
      if τ.a aPR (2 * (τ.a sC 0 - 1) + τ.a sD 0) = 0 then 0 else
        if (if τ.a aPR (2 * (τ.a sC 0 - 1) + τ.a sD 0) - 1 = τ.a sC 0 - 1 then 1 else
          τ.a aVIS (τ.a aPR (2 * (τ.a sC 0 - 1) + τ.a sD 0) - 1)) = 0
        then τ.a aPR (2 * (τ.a sC 0 - 1) + τ.a sD 0) else 0 := by
  refine ⟨fun p => ?_, fun p => ?_, ?_, ?_, ?_⟩ <;>
    simp only [emit, exec, Opd.ev, St.sa_a, Nat.reduceEqDiff, false_and, true_and, and_true,
      and_self, ite_true, ite_false, ← two_mul, add_zero] <;>
    split_ifs <;> simp_all

/-- The side on which a trail started at `s` leaves. -/
private def side (pr : ℕ → ℕ) (s : ℕ) : ℕ :=
  if pr (2 * s + 1) = 0 then 0 else if pr (2 * s) = 0 then 1 else
    if pr (2 * s) - pr (2 * s + 1) = 0 then 0 else 1

open scoped Classical in
private theorem exec_scan (m : ℕ) (w : ℕ → ℝ) (τ : St) :
    (exec m w scan τ).a aORD = τ.a aORD ∧ (exec m w scan τ).a aVIS = τ.a aVIS ∧
    (exec m w scan τ).a sO = τ.a sO ∧
    (exec m w scan τ).a sS 0 = (if m - τ.a sS 0 = 0 then τ.a sS 0 else τ.a sS 0 + 1) ∧
    if m - τ.a sS 0 ≠ 0 ∧ τ.a aVIS (τ.a sS 0) = 0 ∧
        Startable (τ.a aPR) (τ.a aCYC) (τ.a sS 0) then
      (exec m w scan τ).a sC 0 = τ.a sS 0 + 1 ∧
      (exec m w scan τ).a sD 0 = side (τ.a aPR) (τ.a sS 0) ∧
      ∀ p, (exec m w scan τ).a aSTA p = if p = τ.a sO 0 then 1 else τ.a aSTA p
    else (exec m w scan τ).a sC 0 = τ.a sC 0 ∧ (exec m w scan τ).a aSTA = τ.a aSTA := by
  refine ⟨exec_frame _ _ _ _ _ (by decide), exec_frame _ _ _ _ _ (by decide),
    exec_frame _ _ _ _ _ (by decide), ?_, ?_⟩
  · simp only [scan, begn, exec, Opd.ev, St.sa_a, Nat.reduceEqDiff, false_and, and_true,
      and_self, ite_true, ite_false, ← two_mul, add_zero]
    split_ifs <;> simp_all
  · by_cases h1 : m - τ.a sS 0 = 0
    · rw [ite_eq_right (by simp [h1])]
      constructor
      · simp [scan, begn, exec, Opd.ev, h1]
      · funext p; simp [scan, begn, exec, Opd.ev, h1]
    by_cases h2 : τ.a aVIS (τ.a sS 0) = 0
    swap
    · rw [ite_eq_right (by simp [h2])]
      constructor
      · simp [scan, begn, exec, Opd.ev, h1, h2]
      · funext p; simp [scan, begn, exec, Opd.ev, h1, h2]
    by_cases h3 : τ.a aPR (2 * τ.a sS 0 + 1) = 0
    · rw [ite_eq_left ⟨h1, h2, Or.inr (Or.inl h3)⟩]
      refine ⟨?_, ?_, fun p => ?_⟩ <;>
        simp [scan, begn, exec, Opd.ev, h1, h2, h3, side, ← two_mul]
    by_cases h4 : τ.a aPR (2 * τ.a sS 0) = 0
    · rw [ite_eq_left ⟨h1, h2, Or.inl h4⟩]
      refine ⟨?_, ?_, fun p => ?_⟩ <;>
        simp [scan, begn, exec, Opd.ev, h1, h2, h3, h4, side, ← two_mul]
    by_cases h5 : τ.a aCYC (τ.a sS 0) = 0
    · rw [ite_eq_right (by simp [Startable, h3, h4, h5])]
      constructor
      · simp [scan, begn, exec, Opd.ev, h1, h2, h3, h4, h5, ← two_mul]
      · funext p; simp [scan, begn, exec, Opd.ev, h1, h2, h3, h4, h5, ← two_mul]
    · rw [ite_eq_left ⟨h1, h2, Or.inr (Or.inr h5)⟩]
      by_cases h6 : τ.a aPR (2 * τ.a sS 0) - τ.a aPR (2 * τ.a sS 0 + 1) = 0
      · refine ⟨?_, ?_, fun p => ?_⟩ <;>
          simp [scan, begn, exec, Opd.ev, h1, h2, h3, h4, h5, h6, side, ← two_mul]
      · refine ⟨?_, ?_, fun p => ?_⟩ <;>
          simp [scan, begn, exec, Opd.ev, h1, h2, h3, h4, h5, h6, side, ← two_mul]

private theorem part_single {pr cy : ℕ → ℕ} {s : ℕ} (h : Startable pr cy s) :
    Part pr cy (side pr s) [s] where
  hd := by unfold side; split_ifs <;> omega
  walk := by intro k x y _ hy; simp at hy
  start := by
    intro g hg
    obtain rfl : s = g := by simpa using hg
    refine ⟨h, ?_⟩
    unfold side
    split_ifs with h1 h2 h3
    · exact Or.inl (by simpa using h1)
    · exact Or.inl (by simpa using h2)
    · rcases h with h | h | h
      · exact absurd h h2
      · exact absurd h h1
      · refine Or.inr ⟨h, by simpa using h1, ?_⟩
        simp only [add_zero, zero_add, Nat.one_mod]; omega
    · rcases h with h | h | h
      · exact absurd h h2
      · exact absurd h h1
      · refine Or.inr ⟨h, by simpa using h2, ?_⟩
        simp only [Nat.reduceAdd, Nat.mod_self, add_zero]; omega
  low := by
    intro g hg x hx _
    obtain rfl : s = g := by simpa using hg
    exact (List.mem_singleton.1 hx).ge

/-- The state of the traversal after `i` steps. -/
private def TInv (m : ℕ) (pr cy : ℕ → ℕ) (i : ℕ) (τ : St) : Prop :=
  τ.a aPR = pr ∧ τ.a aCYC = cy ∧
  ((τ.a sC 0 = 0 ∧ (i ≤ τ.a sO 0 + τ.a sS 0 ∨ τ.a sS 0 = m) ∧
      ∃ T, TIdle m pr cy T (τ.a aORD) (τ.a aSTA) (τ.a aVIS) (τ.a sS 0) (τ.a sO 0)) ∨
    (i ≤ τ.a sO 0 + τ.a sS 0 ∧ ∃ T u, τ.a sC 0 = u + 1 ∧
      TBusy m pr cy T (τ.a aORD) (τ.a aSTA) (τ.a aVIS) (τ.a sS 0) (τ.a sO 0) u (τ.a sD 0)))

private theorem tstep_inv {m : ℕ} {w : ℕ → ℝ} {pr cy : ℕ → ℕ} (hl : Links m pr)
    (hK : ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0) {i : ℕ} {τ : St}
    (h : TInv m pr cy i τ) : TInv m pr cy (i + 1) (exec m w tstep τ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [exec_frame _ _ _ _ _ (by decide), h1],
    by rw [exec_frame _ _ _ _ _ (by decide), h2], ?_⟩
  rcases h3 with ⟨hc, hi, T, hT⟩ | ⟨hi, T, u, hc, hT⟩
  · have e : exec m w tstep τ = exec m w scan τ := by simp [tstep, exec, hc]
    obtain ⟨e1, e2, e3, e4, e5⟩ := exec_scan m w τ
    rw [e, e1, e2, e3, e4]
    rw [h1, h2] at e5
    by_cases hs : m - τ.a sS 0 = 0
    · left
      rw [ite_eq_right (by simp [hs])] at e5
      rw [e5.1, e5.2, ite_eq_left hs]
      exact ⟨hc, Or.inr (by have := hT.hs; omega), T, hT⟩
    have hsm : τ.a sS 0 < m := by omega
    rw [ite_eq_right hs]
    by_cases hg : τ.a aVIS (τ.a sS 0) = 0 ∧ Startable pr cy (τ.a sS 0)
    · right
      rw [ite_eq_left ⟨hs, hg.1, hg.2⟩] at e5
      have hv : τ.a sS 0 ∉ T.flatten := by
        have := hT.vis (τ.a sS 0); rw [hg.1] at this; intro hh; simp [hh] at this
      refine ⟨by omega, T ++ [[τ.a sS 0]], τ.a sS 0, e5.1, ⟨?_, ?_, ?_, ?_⟩⟩
      · exact hT.toTBase.start hT.ho hsm hv _ e5.2.2
      · simp [hT.ho]
      · intro x
        rw [hT.vis x]
        by_cases hx : x = τ.a sS 0
        · subst hx; simp [hv]
        · simp [hx]
      · refine ⟨T, [], side pr (τ.a sS 0), rfl, hT.good, part_single hg.2, ?_⟩
        rw [e5.2.1]
        have := (part_single hg.2).hd
        simp only [List.length_nil, add_zero]; omega
    · left
      rw [ite_eq_right (by tauto)] at e5
      rw [e5.1, e5.2]
      refine ⟨hc, ?_, T, ⟨hT.toTBase.skip hsm ?_, hT.ho, hT.vis, hT.good⟩⟩
      · omega
      · intro hst
        have h4 : τ.a aVIS (τ.a sS 0) ≠ 0 := by tauto
        rw [hT.vis] at h4
        by_contra hh; simp [hh] at h4
  · have e : exec m w tstep τ = exec m w emit τ := by simp [tstep, exec, hc]
    obtain ⟨e1, e2, e3, e4, e5⟩ := exec_emit m w τ
    have e6 : (exec m w emit τ).a sS = τ.a sS := exec_frame _ _ _ _ _ (by decide)
    have e7 : (exec m w emit τ).a aSTA = τ.a aSTA := exec_frame _ _ _ _ _ (by decide)
    rw [e, e3, e4, e6, e7]
    rw [hc, h1, Nat.add_sub_cancel] at e5
    simp only [hc, Nat.add_sub_cancel] at e1 e2
    rcases hn : pr (2 * u + τ.a sD 0) with _ | v
    · left
      rw [hn, ite_eq_left rfl] at e5
      exact ⟨e5, by omega, T, hT.stop hl hK (by rw [hn]; intro v hv; omega) _ _ e1 e2⟩
    · rw [hn, ite_eq_right (by omega), Nat.add_sub_cancel] at e5
      by_cases hv : v ∈ T.flatten
      · left
        have : (if v = u then 1 else τ.a aVIS v) ≠ 0 := by
          split_ifs with h6
          · simp
          · rw [hT.vis]; simp [hv, h6]
        rw [ite_eq_right this] at e5
        refine ⟨e5, by omega, T, hT.stop hl hK ?_ _ _ e1 e2⟩
        rw [hn]; intro v' hv'
        rw [show v' = v by omega]; exact hv
      · right
        have : (if v = u then 1 else τ.a aVIS v) = 0 := by
          have h6 : v ≠ u := by
            rintro rfl
            obtain ⟨D, C, e, hT', -⟩ := hT.cur
            exact hv (by rw [hT']; simp)
          rw [ite_eq_right h6, hT.vis]; simp [hv]
        rw [ite_eq_left this] at e5
        obtain ⟨T', hT'⟩ := hT.next hl hn hv _ _ e1 e2
        exact ⟨by omega, T', v, e5, hT'⟩

private theorem TInv.sa {m : ℕ} {pr cy : ℕ → ℕ} {i : ℕ} {τ : St} (h : TInv m pr cy i τ) (v : ℕ) :
    TInv m pr cy i (τ.sa sI 0 v) := by
  simpa only [TInv, St.sa_ne τ 0 v (show aPR ≠ sI by decide),
    St.sa_ne τ 0 v (show aCYC ≠ sI by decide), St.sa_ne τ 0 v (show aORD ≠ sI by decide),
    St.sa_ne τ 0 v (show aSTA ≠ sI by decide), St.sa_ne τ 0 v (show aVIS ≠ sI by decide),
    St.sa_ne τ 0 v (show sC ≠ sI by decide), St.sa_ne τ 0 v (show sS ≠ sI by decide),
    St.sa_ne τ 0 v (show sO ≠ sI by decide), St.sa_ne τ 0 v (show sD ≠ sI by decide)] using h

/-- The result of a traversal. -/
private structure TDone (m : ℕ) (pr cy : ℕ → ℕ) (T : List (List ℕ)) : Prop where
  nodup : T.flatten.Nodup
  lt : ∀ x ∈ T.flatten, x < m
  ne : ∀ L ∈ T, L ≠ []
  scn : ∀ i < m, Startable pr cy i → i ∈ T.flatten
  heads : (T.map fun L => L.headD 0).Pairwise (· < ·)
  good : ∀ L ∈ T, Good pr cy L

private theorem trav_spec {m : ℕ} {w : ℕ → ℝ} {pr cy : ℕ → ℕ} (hl : Links m pr)
    (hK : ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0) {σ : St}
    (h1 : σ.a aPR = pr) (h2 : σ.a aCYC = cy) (h3 : ∀ i, σ.a aVIS i = 0)
    (h4 : ∀ i, σ.a aSTA i = 0) :
    ∃ T, TDone m pr cy T ∧
      (∀ p < T.flatten.length, T.flatten[p]? = some ((exec m w trav σ).a aORD p)) ∧
      (∀ p, (exec m w trav σ).a aSTA p = (flags T).getD p 0) ∧
      (∀ x, (exec m w trav σ).a aVIS x = if x ∈ T.flatten then 1 else 0) := by
  set σ1 := ((σ.sa sC 0 0).sa sS 0 0).sa sO 0 0 with hσ1
  have e : exec m w trav σ = exec m w (.loop sI tstep) (exec m w (.loop sI tstep) σ1) := by
    simp only [trav, exec, Opd.ev, add_zero, hσ1]
  have f : ∀ g, g ≠ sC → g ≠ sS → g ≠ sO → σ1.a g = σ.a g := by
    intro g a1 a2 a3; funext j; simp [hσ1, a1, a2, a3]
  have h0 : TInv m pr cy 0 σ1 := by
    refine ⟨by rw [f _ (by decide) (by decide) (by decide), h1],
      by rw [f _ (by decide) (by decide) (by decide), h2], Or.inl ⟨by simp [hσ1], by simp, [], ?_⟩⟩
    have a1 : σ1.a sS 0 = 0 := by simp [hσ1]
    have a2 : σ1.a sO 0 = 0 := by simp [hσ1]
    rw [f aVIS (by decide) (by decide) (by decide), f aSTA (by decide) (by decide) (by decide),
      a1, a2]
    exact ⟨⟨by omega, by simp, by simp, by simp, by simp, by simp, by simp [h4, flags], by simp,
      by simp⟩, by simp, by simp [h3], by simp⟩
  have k1 := exec_loop (m := m) (w := w) (x := sI) (s := tstep) (by decide) σ1
    (TInv m pr cy) (h0.sa 0) (fun i _ τ _ h => (tstep_inv hl hK h).sa _)
  have k2 := exec_loop (m := m) (w := w) (x := sI) (s := tstep) (by decide)
    (exec m w (.loop sI tstep) σ1)
    (fun i τ => TInv m pr cy (m + i) τ) (k1.sa 0) (fun i _ τ _ h => (tstep_inv hl hK h).sa _)
  rw [← e] at k2
  obtain ⟨-, -, k3⟩ := k2
  have hlen : ∀ T : List (List ℕ), T.flatten.Nodup → (∀ x ∈ T.flatten, x < m) →
      T.flatten.length ≤ m := by
    intro T hn hlt
    have := (List.subperm_of_subset hn (l₂ := List.range m)
      (fun x hx => List.mem_range.2 (hlt x hx))).length_le
    simpa using this
  rcases k3 with ⟨-, h5, T, hT⟩ | ⟨h5, T, u, -, hT⟩
  · have h6 := hlen T hT.nodup hT.lt
    have h7 := hT.hs
    have h8 := hT.ho
    have h9 : (exec m w trav σ).a sS 0 = m := by omega
    refine ⟨T, ⟨hT.nodup, hT.lt, hT.ne, ?_, hT.heads, hT.good⟩, ?_, hT.sta, hT.vis⟩
    · have := hT.scn; rwa [h9] at this
    · have := hT.ord; rwa [h8] at this
  · exfalso
    have h6 := hlen T hT.nodup hT.lt
    have h7 := hT.hs
    have h8 := hT.ho
    omega

/-! ### Parities, suffix products and local choices -/

private theorem mid_spec {m : ℕ} {w : ℕ → ℝ} {σ : St} (h1 : ∀ i, m ≤ i → σ.a aVIS i = 0)
    (h2 : ∀ i, m ≤ i → σ.a aSTA i = 0) :
    (∀ i < m, (exec m w mid σ).a aCYC i = 1 - σ.a aVIS i) ∧
    (∀ i, (exec m w mid σ).a aVIS i = 0) ∧ (∀ i, (exec m w mid σ).a aSTA i = 0) := by
  have key := exec_loop (m := m) (w := w) (x := sI)
    (s := .get sG aVIS (.v sI) ;; .sub sG (.c 1) (.v sG) ;; .put aCYC (.v sI) (.v sG) ;;
      .put aVIS (.v sI) (.c 0) ;; .put aSTA (.v sI) (.c 0)) (by decide) σ
    (fun i τ => (∀ j < i, τ.a aCYC j = 1 - σ.a aVIS j) ∧
      (∀ j, τ.a aVIS j = if j < i then 0 else σ.a aVIS j) ∧
      (∀ j, τ.a aSTA j = if j < i then 0 else σ.a aSTA j))
    ⟨by simp, by simp, by simp⟩
    (by
      rintro i hi τ hτ ⟨a1, a2, a3⟩
      simp only [exec, Opd.ev, St.sa_a, Nat.reduceEqDiff, false_and, true_and, and_true,
        and_self, ite_true, ite_false, hτ]
      refine ⟨fun j hj => ?_, fun j => ?_, fun j => ?_⟩
      · split_ifs with h
        · subst h; rw [a2, ite_eq_right (by omega)]
        · exact a1 j (by omega)
      · rw [a2]; split_ifs <;> first | rfl | omega
      · rw [a3]; split_ifs <;> first | rfl | omega)
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, fun i => ?_, fun i => ?_⟩
  · refine (k2 i).trans ?_
    split_ifs with h
    · rfl
    · exact h1 i (by omega)
  · refine (k3 i).trans ?_
    split_ifs with h
    · rfl
    · exact h2 i (by omega)

/-- Alternating parity, reset at the start flags. -/
private def parF (st : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => if st (p + 1) = 0 then 1 - parF st p else 1

private theorem parity_spec {m : ℕ} {w : ℕ → ℝ} {σ : St} (h0 : σ.a aSTA 0 ≠ 0)
    (h1 : ∀ p < m, σ.a aORD p < m) :
    (∀ p < m, (exec m w parity σ).a aPAR p = parF (σ.a aSTA) p) ∧
    (∀ p < m, (exec m w parity σ).r rRW p = w (σ.a aORD p)) := by
  have key := exec_loop (m := m) (w := w) (x := sI)
    (s := .get sG aSTA (.v sI) ;;
      (.ite sG (.add sD (.c 1) (.c 0)) (.sub sD (.c 1) (.v sD))) ;;
      .put aPAR (.v sI) (.v sD) ;; .get sU aORD (.v sI) ;; .rget rRW (.v sI) (.v sU))
    (by decide) σ
    (fun i τ => τ.a aSTA = σ.a aSTA ∧ τ.a aORD = σ.a aORD ∧
      (∀ j < i, τ.a aPAR j = parF (σ.a aSTA) j) ∧ (∀ j < i, τ.r rRW j = w (σ.a aORD j)) ∧
      ∀ j, i = j + 1 → τ.a sD 0 = parF (σ.a aSTA) j)
    ⟨by funext j; simp, by funext j; simp, by simp, by simp, by simp⟩
    (by
      rintro i hi τ hτ ⟨a1, a2, a3, a4, a5⟩
      have b := h1 i hi
      have hd : (if σ.a aSTA i = 0 then 1 - τ.a sD 0 else 1) = parF (σ.a aSTA) i := by
        rcases i with _ | i
        · rw [ite_eq_right h0]; rfl
        · rw [a5 i rfl]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [St.sa_ne _ _ _ (by decide), exec_frame _ _ _ _ _ (by decide), a1]
      · rw [St.sa_ne _ _ _ (by decide), exec_frame _ _ _ _ _ (by decide), a2]
      · intro j hj
        by_cases h2 : σ.a aSTA i = 0 <;> simp only [h2, ite_true, ite_false] at hd <;>
          simp only [exec, Opd.ev, St.sa_a, Nat.reduceEqDiff, false_and, true_and, and_true,
            and_self, ite_true, ite_false, hτ, a1, h2, St.sr_a, add_zero] <;>
          split_ifs with h3 <;> first | (subst h3; exact hd) | exact a3 j (by omega)
      · intro j hj
        by_cases h2 : σ.a aSTA i = 0 <;>
          simp only [exec, Opd.ev, St.sa_a, Nat.reduceEqDiff, false_and, true_and, and_true,
            and_self, ite_true, ite_false, hτ, a1, a2, h2, add_zero, St.sa_r, St.sr_r] <;>
          split_ifs with h3 <;>
          first | (subst h3; congr 1; omega) | exact a4 j (by omega)
      · intro j hj
        obtain rfl : i = j := by omega
        rw [← hd]
        by_cases h2 : σ.a aSTA i = 0 <;> simp [exec, Opd.ev, hτ, a1, h2])
  obtain ⟨-, -, k1, k2, -⟩ := key
  exact ⟨k1, k2⟩

private theorem exec_setp (m : ℕ) (w : ℕ → ℝ) (τ : St) :
    exec m w setp τ = (τ.sa sP 0 (m - 1)).sa sP 0 (m - 1 - τ.a sI 0) := by
  simp [setp, exec, Opd.ev]

/-- The place `p` ends its trail. -/
private def Last (m : ℕ) (st : ℕ → ℕ) (p : ℕ) : Prop := p + 1 = m ∨ st (p + 1) ≠ 0

open scoped Classical in
/-- The recurrences satisfied by the suffix products. -/
private structure SufOK (m : ℕ) (st par ev : ℕ → ℕ) (W so se : ℕ → ℝ) (p : ℕ) : Prop where
  so : so p = (if par p = 0 then 1 else W p) * if Last m st p then 1 else so (p + 1)
  se : se p = (if par p = 0 then W p else 1) * if Last m st p then 1 else se (p + 1)
  ev : ev p = 1 - if Last m st p then 0 else ev (p + 1)

open scoped Classical in
private theorem suffix_spec {m : ℕ} {w : ℕ → ℝ} {σ : St} :
    ∀ p < m, SufOK m (σ.a aSTA) (σ.a aPAR) ((exec m w suffix σ).a aEV) (σ.r rRW)
      ((exec m w suffix σ).r rSO) ((exec m w suffix σ).r rSE) p := by
  set σ1 := ((σ.sr tSo 0 1).sr tSe 0 1).sa sE 0 0 with hσ1
  set bd : Stmt := setp ;; .get sD aPAR (.v sP) ;;
      (.ite sD (.rmul tSo (.c 0) tSo (.c 0) rRW (.v sP))
        (.rmul tSe (.c 0) tSe (.c 0) rRW (.v sP))) ;;
      .sub sE (.c 1) (.v sE) ;; .rcopy rSO (.v sP) tSo (.c 0) ;;
      .rcopy rSE (.v sP) tSe (.c 0) ;; .put aEV (.v sP) (.v sE) ;; .get sG aSTA (.v sP) ;;
      .ite sG (.rone tSo (.c 0) ;; .rone tSe (.c 0) ;; .add sE (.c 0) (.c 0)) .skip with hbd
  have key := exec_loop (m := m) (w := w) (x := sI) (s := bd) (by decide) σ1
    (fun i τ => τ.a aSTA = σ.a aSTA ∧ τ.a aPAR = σ.a aPAR ∧ τ.r rRW = σ.r rRW ∧
      (∀ p, m - i ≤ p → p < m →
        SufOK m (σ.a aSTA) (σ.a aPAR) (τ.a aEV) (σ.r rRW) (τ.r rSO) (τ.r rSE) p) ∧
      τ.r tSo 0 = (if i = 0 ∨ σ.a aSTA (m - i) ≠ 0 then 1 else τ.r rSO (m - i)) ∧
      τ.r tSe 0 = (if i = 0 ∨ σ.a aSTA (m - i) ≠ 0 then 1 else τ.r rSE (m - i)) ∧
      τ.a sE 0 = (if i = 0 ∨ σ.a aSTA (m - i) ≠ 0 then 0 else τ.a aEV (m - i)))
    ⟨by funext j; simp [hσ1], by funext j; simp [hσ1], by funext j; simp [hσ1],
      by intro p h1 h2; omega, by simp [hσ1], by simp [hσ1], by simp [hσ1]⟩
    (by
      rintro i hi τ hτ ⟨a1, a2, a3, a4, a5, a6, a7⟩
      obtain ⟨p, hp⟩ : ∃ p, p = m - 1 - i := ⟨_, rfl⟩
      have hp1 : m - (i + 1) = p := by omega
      have hp2 : m - i = p + 1 := by omega
      have hL : (i = 0 ∨ σ.a aSTA (p + 1) ≠ 0) ↔ Last m (σ.a aSTA) p := by
        unfold Last
        constructor <;> rintro (h | h) <;> first | exact Or.inr h | (left; omega)
      rw [hp2] at a5 a6 a7
      simp only [hL] at a5 a6 a7
      rw [hp1]
      set τ' := exec m w bd τ with hτ'
      have g1 : ∀ q, τ'.a aEV q = if q = p then 1 - τ.a sE 0 else τ.a aEV q := by
        intro q
        by_cases h2 : σ.a aSTA p = 0 <;> by_cases h3 : σ.a aPAR p = 0 <;>
        simp [hτ', hbd, exec, exec_setp, Opd.ev, hτ, a1, a2, ← hp, h2, h3]
      have g2 : ∀ q, τ'.r rSO q =
          if q = p then (if σ.a aPAR p = 0 then 1 else σ.r rRW p) * τ.r tSo 0 else τ.r rSO q := by
        intro q
        by_cases h2 : σ.a aSTA p = 0 <;> by_cases h3 : σ.a aPAR p = 0 <;>
        simp [hτ', hbd, exec, exec_setp, Opd.ev, hτ, a1, a2, a3, ← hp, h2, h3, mul_comm]
      have g3 : ∀ q, τ'.r rSE q =
          if q = p then (if σ.a aPAR p = 0 then σ.r rRW p else 1) * τ.r tSe 0 else τ.r rSE q := by
        intro q
        by_cases h2 : σ.a aSTA p = 0 <;> by_cases h3 : σ.a aPAR p = 0 <;>
        simp [hτ', hbd, exec, exec_setp, Opd.ev, hτ, a1, a2, a3, ← hp, h2, h3, mul_comm]
      have g4 : τ'.r tSo 0 = if σ.a aSTA p ≠ 0 then 1 else τ'.r rSO p := by
        by_cases h2 : σ.a aSTA p = 0 <;> by_cases h3 : σ.a aPAR p = 0 <;>
        simp [hτ', hbd, exec, exec_setp, Opd.ev, hτ, a1, a2, a3, ← hp, h2, h3]
      have g5 : τ'.r tSe 0 = if σ.a aSTA p ≠ 0 then 1 else τ'.r rSE p := by
        by_cases h2 : σ.a aSTA p = 0 <;> by_cases h3 : σ.a aPAR p = 0 <;>
        simp [hτ', hbd, exec, exec_setp, Opd.ev, hτ, a1, a2, a3, ← hp, h2, h3]
      have g6 : τ'.a sE 0 = if σ.a aSTA p ≠ 0 then 0 else τ'.a aEV p := by
        by_cases h2 : σ.a aSTA p = 0 <;> by_cases h3 : σ.a aPAR p = 0 <;>
        simp [hτ', hbd, exec, exec_setp, Opd.ev, hτ, a1, a2, a3, ← hp, h2, h3]
      have g7 : τ'.a aSTA = σ.a aSTA := by rw [hτ', exec_frame _ _ _ _ _ (by decide), a1]
      have g8 : τ'.a aPAR = σ.a aPAR := by rw [hτ', exec_frame _ _ _ _ _ (by decide), a2]
      have g9 : τ'.r rRW = σ.r rRW := by rw [hτ', exec_frameR _ _ _ _ _ (by decide), a3]
      simp only [St.sa_r, St.sa_ne τ' 0 (i + 1) (show aEV ≠ sI by decide),
        St.sa_ne τ' 0 (i + 1) (show aSTA ≠ sI by decide),
        St.sa_ne τ' 0 (i + 1) (show aPAR ≠ sI by decide),
        St.sa_ne τ' 0 (i + 1) (show sE ≠ sI by decide)]
      refine ⟨g7, g8, g9, ?_, by simpa using g4, by simpa using g5, by simpa using g6⟩
      intro q hq hqm
      have n1 : ∀ q, p < q → τ'.a aEV q = τ.a aEV q := fun q hq => by
        rw [g1, ite_eq_right hq.ne']
      have n2 : ∀ q, p < q → τ'.r rSO q = τ.r rSO q := fun q hq => by
        rw [g2, ite_eq_right hq.ne']
      have n3 : ∀ q, p < q → τ'.r rSE q = τ.r rSE q := fun q hq => by
        rw [g3, ite_eq_right hq.ne']
      rcases Nat.eq_or_lt_of_le hq with h | h
      · subst h
        constructor
        · rw [n2 _ p.lt_succ_self, g2, ite_eq_left rfl, a5]
        · rw [n3 _ p.lt_succ_self, g3, ite_eq_left rfl, a6]
        · rw [n1 _ p.lt_succ_self, g1, ite_eq_left rfl, a7]
      · obtain ⟨c1, c2, c3⟩ := a4 q (by omega) hqm
        constructor
        · rw [n2 _ h, n2 _ (by omega), c1]
        · rw [n3 _ h, n3 _ (by omega), c2]
        · rw [n1 _ h, n1 _ (by omega), c3])
  have e : exec m w suffix σ = exec m w (.loop sI bd) σ1 := by
    simp only [suffix, exec, Opd.ev, add_zero, hσ1, hbd]
  rw [← e] at key
  obtain ⟨-, -, -, k, -⟩ := key
  intro p hp
  exact k p (by omega) hp

/-- Whether the trail through `p` keeps one place parity up to a threshold. -/
private def moF (st ev cy : ℕ → ℕ) : ℕ → ℕ
  | 0 => if ev 0 = 0 ∧ cy 0 = 0 then 1 else 0
  | p + 1 => if st (p + 1) = 0 then moF st ev cy p else
      if ev (p + 1) = 0 ∧ cy (p + 1) = 0 then 1 else 0

/-- Prefix products over the odd places of a trail. -/
private noncomputable def poF (st par : ℕ → ℕ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 * if par 0 = 0 then 1 else W 0
  | p + 1 => (if st (p + 1) = 0 then poF st par W p else 1) *
      if par (p + 1) = 0 then 1 else W (p + 1)

/-- The place `p` is the second one of a cycle. -/
private def Second (st ev cy : ℕ → ℕ) (p : ℕ) : Prop := ∃ q, p = q + 1 ∧ st q ≠ 0 ∧ ev q = 0 ∧
    cy q ≠ 0

/-- The place `p` starts a trail with an odd number of arcs or a cycle. -/
private def Single (st ev cy : ℕ → ℕ) (p : ℕ) : Prop := st p ≠ 0 ∧ (ev p ≠ 0 ∨ cy p ≠ 0)

/-- The local choice recorded at place `p`. -/
private structure RowOK (m : ℕ) (st ev cy par : ℕ → ℕ) (W so se : ℕ → ℝ) (vld lim : ℕ → ℕ)
    (val : ℕ → ℝ)
    (p : ℕ) : Prop where
  one : Single st ev cy p → vld p ≠ 0 ∧ val p = so p ∧ lim p = m
  two : Second st ev cy p → vld p ≠ 0 ∧ val p = se (p - 1) ∧ lim p = 0
  thr : moF st ev cy p ≠ 0 → par p ≠ 0 →
    vld p ≠ 0 ∧ val p = poF st par W p * se p ∧ lim p = p + 1
  non : ¬ Single st ev cy p → ¬ Second st ev cy p → (moF st ev cy p = 0 ∨ par p = 0) → vld p = 0

/-- The body of the loop of `rows`. -/
private def rowBody : Stmt :=
  .get sG aSTA (.v sI) ;;
   (.ite sG
      (.add sMo (.c 0) (.c 0) ;;
       .get sU aORD (.v sI) ;;
       .get sC aCYC (.v sU) ;;
       .get sE aEV (.v sI) ;;
       .ite sE
         single
         (.ite sC
            (single ;;
             second)
            (.add sMo (.c 1) (.c 0) ;;
             .rone tPo (.c 0))))
      .skip) ;;
   .ite sMo
     (.get sD aPAR (.v sI) ;;
      .ite sD
        (.rmul tPo (.c 0) tPo (.c 0) rRW (.v sI) ;;
         .put aVLD (.v sI) (.c 1) ;;
         .rmul rVAL (.v sI) tPo (.c 0) rSE (.v sI) ;;
         .add sX (.v sI) (.c 1) ;;
         .put aLIM (.v sI) (.v sX))
        .skip)
     .skip

private theorem rows_eq : rows = .add sMo (.c 0) (.c 0) ;; .loop sI rowBody := rfl

private theorem rows_spec {m : ℕ} {w : ℕ → ℝ} {σ : St} {st ev cy par : ℕ → ℕ} {W so se : ℕ → ℝ}
    (h1 : σ.a aSTA = st) (h2 : σ.a aEV = ev) (h3 : ∀ p < m, σ.a aCYC (σ.a aORD p) = cy p)
    (h4 : σ.a aPAR = par) (h5 : σ.r rRW = W) (h6 : σ.r rSO = so) (h7 : σ.r rSE = se)
    (h0 : ∀ p, σ.a aVLD p = 0) (hst : st 0 ≠ 0) (hpar : ∀ p < m, st p ≠ 0 → par p ≠ 0)
    (hev : ∀ p < m, st p ≠ 0 → ev p = 0 → p + 1 < m ∧ st (p + 1) = 0) :
    (∀ p < m, RowOK m st ev cy par W so se ((exec m w rows σ).a aVLD) ((exec m w rows σ).a aLIM)
      ((exec m w rows σ).r rVAL) p) ∧ ∀ p, m ≤ p → (exec m w rows σ).a aVLD p = 0 := by
  have hsec : ∀ p, p < m → Second st ev cy p → st p = 0 := by
    rintro p hp ⟨q, rfl, a1, a2, a3⟩
    exact (hev q (by omega) a1 a2).2
  have hsecm : ∀ p, p < m → Second st ev cy p → moF st ev cy p = 0 := by
    intro p hp hs
    have h8 := hsec p hp hs
    obtain ⟨q, rfl, a1, a2, a3⟩ := hs
    rw [moF, ite_eq_left h8]
    cases q with
    | zero => rw [moF, ite_eq_right (by tauto)]
    | succ q => rw [moF, ite_eq_right a1, ite_eq_right (by tauto)]
  have hmo : ∀ p, st p ≠ 0 → moF st ev cy p = if ev p = 0 ∧ cy p = 0 then 1 else 0 := by
    intro p hp
    cases p with
    | zero => rfl
    | succ p => rw [moF, ite_eq_right hp]
  have hpo : ∀ p, st p ≠ 0 → poF st par W p = 1 * if par p = 0 then 1 else W p := by
    intro p hp
    cases p with
    | zero => rfl
    | succ p => rw [poF, ite_eq_right hp]
  have key := exec_loop (m := m) (w := w) (x := sI) (s := rowBody) (by decide) (σ.sa sMo 0 0)
    (fun i τ => (τ.a aSTA = st ∧ τ.a aEV = ev ∧ (∀ p < m, τ.a aCYC (τ.a aORD p) = cy p) ∧
        τ.a aPAR = par ∧ τ.r rRW = W ∧ τ.r rSO = so ∧ τ.r rSE = se) ∧
      (∀ p < i, RowOK m st ev cy par W so se (τ.a aVLD) (τ.a aLIM) (τ.r rVAL) p) ∧
      (Second st ev cy i → τ.a aVLD i ≠ 0 ∧ τ.r rVAL i = se (i - 1) ∧ τ.a aLIM i = 0) ∧
      (¬ Second st ev cy i → τ.a aVLD i = 0) ∧ (∀ p, i < p → τ.a aVLD p = 0) ∧
      (∀ j, i = j + 1 → τ.a sMo 0 = moF st ev cy j ∧
        (moF st ev cy j ≠ 0 → τ.r tPo 0 = poF st par W j)))
    ⟨⟨by funext j; simp [h1], by funext j; simp [h2], by intro p hp; simpa using h3 p hp,
        by funext j; simp [h4], by funext j; simp [h5], by funext j; simp [h6],
        by funext j; simp [h7]⟩, by simp, by rintro ⟨q, hq, -⟩; omega, by simp [h0],
      by simp [h0], by simp⟩
    (by
      rintro i hi τ hτ ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5⟩
      have a3' := a3 i hi
      set τ' := exec m w rowBody τ with hτ'
      have f : ∀ g, g ≠ sI → (τ'.sa sI 0 (i + 1)).a g = τ'.a g := fun g hg => St.sa_ne _ _ _ hg
      simp only [f _ (show aSTA ≠ sI by decide), f _ (show aEV ≠ sI by decide),
        f _ (show aCYC ≠ sI by decide), f _ (show aORD ≠ sI by decide),
        f _ (show aPAR ≠ sI by decide), f _ (show aVLD ≠ sI by decide),
        f _ (show aLIM ≠ sI by decide), f _ (show sMo ≠ sI by decide), St.sa_r]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a1]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a2]
      · intro p hp
        rw [hτ', exec_frame _ _ _ _ _ (by decide), exec_frame _ _ _ _ _ (by decide), a3 p hp]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a4]
      · rw [hτ', exec_frameR _ _ _ _ _ (by decide), a5]
      · rw [hτ', exec_frameR _ _ _ _ _ (by decide), a6]
      · rw [hτ', exec_frameR _ _ _ _ _ (by decide), a7]
      -- the effect of the body on the table at places other than `i` and `i + 1`
      have far : ∀ p, p ≠ i → (p ≠ i + 1 ∨ ¬ Second st ev cy (i + 1)) →
          τ'.a aVLD p = τ.a aVLD p ∧ τ'.a aLIM p = τ.a aLIM p ∧ τ'.r rVAL p = τ.r rVAL p := by
        intro p hp hp'
        by_cases c1 : st i = 0
        · by_cases c2 : τ.a sMo 0 = 0 <;> by_cases c3 : par i = 0 <;>
          simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a4, c1, c2, c3, hp]
        · by_cases c2 : ev i = 0
          · by_cases c3 : cy i = 0
            · by_cases c4 : par i = 0 <;>
              simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a2, a3', a4, c1, c2, c3, c4, hp]
            · have hp2 : p ≠ i + 1 := by
                rcases hp' with h | h
                · exact h
                · exact absurd ⟨i, rfl, c1, c2, c3⟩ h
              simp [hτ', rowBody, single, second, exec, Opd.ev, hτ, a1, a2, a3', c1, c2, c3, hp,
                hp2]
          · simp [hτ', rowBody, single, exec, Opd.ev, hτ, a1, a2, c1, c2, hp]
      have carry : ∀ j, i = j + 1 → st i = 0 → τ.a sMo 0 = moF st ev cy i := by
        rintro j rfl hs
        rw [(b5 j rfl).1, moF, ite_eq_left hs]
      have hmode : τ'.a sMo 0 = moF st ev cy i := by
        by_cases c1 : st i = 0
        · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := by
            cases i with
            | zero => exact absurd c1 hst
            | succ j => exact ⟨j, rfl⟩
          rw [← carry j hj c1]
          by_cases c2 : τ.a sMo 0 = 0 <;> by_cases c3 : par i = 0 <;>
          simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a4, c1, c2, c3]
        · rw [hmo i c1]
          have c4 := hpar i hi c1
          by_cases c2 : ev i = 0 <;> by_cases c3 : cy i = 0 <;>
          simp [hτ', rowBody, single, second, exec, Opd.ev, hτ, a1, a2, a3', a4, c1, c2, c3, c4]
      have hprod : moF st ev cy i ≠ 0 → τ'.r tPo 0 = poF st par W i := by
        intro hm
        by_cases c1 : st i = 0
        · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := by
            cases i with
            | zero => exact absurd c1 hst
            | succ j => exact ⟨j, rfl⟩
          have c2 := carry j hj c1
          rw [← c2] at hm
          have c5 := (b5 j hj).2 (by rw [← (b5 j hj).1]; exact hm)
          have c6 : poF st par W i = poF st par W j * if par i = 0 then 1 else W i := by
            subst hj; rw [poF, ite_eq_left c1]
          rw [c6, ← c5]
          by_cases c3 : par i = 0 <;>
          simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a4, a5, c1, hm, c3]
        · rw [hpo i c1]
          rw [hmo i c1] at hm
          have c4 := hpar i hi c1
          obtain ⟨c2, c3⟩ : ev i = 0 ∧ cy i = 0 := by by_contra hc; simp [hc] at hm
          simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a2, a3', a4, a5, c1, c2, c3, c4]
      have here : RowOK m st ev cy par W so se (τ'.a aVLD) (τ'.a aLIM) (τ'.r rVAL) i := by
        constructor
        · rintro ⟨c1, c2⟩
          by_cases c3 : ev i = 0
          · have c4 : cy i ≠ 0 := by tauto
            simp [hτ', rowBody, single, second, exec, Opd.ev, hτ, a1, a2, a3', a6, c1, c3, c4]
          · simp [hτ', rowBody, single, exec, Opd.ev, hτ, a1, a2, a6, c1, c3]
        · intro hs
          have c1 := hsec i hi hs
          have c2 := hsecm i hi hs
          obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := by
            obtain ⟨q, hq, -⟩ := hs; exact ⟨q, hq⟩
          rw [← carry j hj c1] at c2
          have : τ'.a aVLD i = τ.a aVLD i ∧ τ'.a aLIM i = τ.a aLIM i ∧
              τ'.r rVAL i = τ.r rVAL i := by
            simp [hτ', rowBody, exec, Opd.ev, hτ, a1, c1, c2]
          rw [this.1, this.2.1, this.2.2]
          exact b2 hs
        · intro hm c4
          have hv : τ'.a aVLD i = 1 ∧ τ'.r rVAL i = τ'.r tPo 0 * se i ∧ τ'.a aLIM i = i + 1 := by
            by_cases c1 : st i = 0
            · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := by
                cases i with
                | zero => exact absurd c1 hst
                | succ j => exact ⟨j, rfl⟩
              rw [← carry j hj c1] at hm
              simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a4, a5, a7, c1, hm, c4]
            · rw [hmo i c1] at hm
              obtain ⟨c2, c3⟩ : ev i = 0 ∧ cy i = 0 := by by_contra hc; simp [hc] at hm
              simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a2, a3', a4, a5, a7, c1, c2, c3, c4]
          rw [hv.1, hv.2.1, hv.2.2, hprod hm]
          exact ⟨one_ne_zero, rfl, rfl⟩
        · intro c1 c2 c3
          rw [← b3 c2]
          by_cases c4 : st i = 0
          · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := by
              cases i with
              | zero => exact absurd c4 hst
              | succ j => exact ⟨j, rfl⟩
            rw [← carry j hj c4] at c3
            by_cases c5 : τ.a sMo 0 = 0
            · simp [hτ', rowBody, exec, Opd.ev, hτ, a1, c4, c5]
            · have c6 : par i = 0 := by tauto
              simp [hτ', rowBody, exec, Opd.ev, hτ, a1, a4, c4, c5, c6]
          · exfalso
            have c5 := hpar i hi c4
            have c6 : ev i = 0 ∧ cy i = 0 := by
              constructor
              · by_contra hc; exact c1 ⟨c4, Or.inl hc⟩
              · by_contra hc; exact c1 ⟨c4, Or.inr hc⟩
            rw [hmo i c4, ite_eq_left c6] at c3
            omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | h
        · obtain ⟨e1, e2, e3⟩ := far p (by omega) (Or.inl (by omega))
          obtain ⟨o1, o2, o3, o4⟩ := b1 p h
          exact ⟨by rwa [e1, e2, e3], by rwa [e1, e2, e3], by rwa [e1, e2, e3], by rwa [e1]⟩
        · rw [h]; exact here
      · rintro ⟨q, hq, c1, c2, c3⟩
        obtain rfl : i = q := by omega
        simp [hτ', rowBody, single, second, exec, Opd.ev, hτ, a1, a2, a3', a7, c1, c2, c3]
      · intro hs
        rw [(far (i + 1) (by omega) (Or.inr hs)).1]
        exact b4 _ (by omega)
      · intro p hp
        rw [(far p (by omega) (Or.inl (by omega))).1]
        exact b4 _ (by omega)
      · intro j hj
        obtain rfl : i = j := by omega
        exact ⟨hmode, hprod⟩)
  have e : exec m w rows σ = exec m w (.loop sI rowBody) (σ.sa sMo 0 0) := by
    simp [rows_eq, exec, Opd.ev]
  rw [← e] at key
  refine ⟨key.2.1, fun p hp => ?_⟩
  rcases Nat.eq_or_lt_of_le hp with rfl | h8
  · refine key.2.2.2.1 ?_
    rintro ⟨q, hq, c1, c2, -⟩
    have := (hev q (by omega) c1 c2).1
    omega
  · exact key.2.2.2.2.1 p h8

/-! ### The order of selections of local choices -/

/-- Likelihood of a selection of local choices. -/
private noncomputable def vprod (val : ℕ → ℝ) (x : List ℕ) : ℝ := (x.map val).prod

/-- The order of local choices: likelihood first, then the later place. -/
private def loc (val : ℕ → ℝ) (c c' : ℕ) : Prop := val c' < val c ∨ (val c = val c' ∧ c' < c)

/-- The order of selections: likelihood first, then lexicographic in the local orders. -/
private def prec (val : ℕ → ℝ) (x y : List ℕ) : Prop :=
  vprod val y < vprod val x ∨ (vprod val x = vprod val y ∧ List.Lex (loc val) x y)

private theorem loc_irrefl (val : ℕ → ℝ) (c : ℕ) : ¬ loc val c c := by simp [loc]

private instance (val : ℕ → ℝ) : Std.Irrefl (loc val) := ⟨loc_irrefl val⟩

private theorem loc_asymm {val : ℕ → ℝ} {c c' : ℕ} (h : loc val c c') : ¬ loc val c' c := by
  rcases h with h | ⟨h, h'⟩ <;> rintro (g | ⟨g, g'⟩) <;> linarith

private instance (val : ℕ → ℝ) : Std.Asymm (loc val) := ⟨fun _ _ => loc_asymm⟩

private theorem loc_trans {val : ℕ → ℝ} {a b c : ℕ} (h : loc val a b) (h' : loc val b c) :
    loc val a c := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with g | ⟨g, g1⟩
  · exact Or.inl (g.trans h)
  · exact Or.inl (g ▸ h)
  · exact Or.inl (h ▸ g)
  · exact Or.inr ⟨h.trans g, g1.trans h1⟩

private theorem loc_total {val : ℕ → ℝ} {a b : ℕ} (h : a ≠ b) : loc val a b ∨ loc val b a := by
  rcases lt_trichotomy (val a) (val b) with g | g | g
  · exact Or.inr (Or.inl g)
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact Or.inr (Or.inr ⟨g.symm, h⟩)
    · exact Or.inl (Or.inr ⟨g, h⟩)
  · exact Or.inl (Or.inl g)

private theorem prec_irrefl (val : ℕ → ℝ) (x : List ℕ) : ¬ prec val x x := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact (List.Lex.asymm (loc val)).asymm _ _ h h

private instance (val : ℕ → ℝ) : Std.Irrefl (prec val) := ⟨prec_irrefl val⟩

private theorem prec_asymm {val : ℕ → ℝ} {x y : List ℕ} (h : prec val x y) : ¬ prec val y x := by
  rcases h with h | ⟨h, h'⟩ <;> rintro (g | ⟨g, g'⟩)
  · exact lt_asymm h g
  · exact h.ne g
  · exact g.ne h
  · exact (List.Lex.asymm (loc val)).asymm _ _ h' g'

private instance (val : ℕ → ℝ) : Std.Antisymm (prec val) :=
  ⟨fun _ _ h h' => absurd h' (prec_asymm h)⟩

private theorem vprod_cons (val : ℕ → ℝ) (c : ℕ) (x : List ℕ) :
    vprod val (c :: x) = val c * vprod val x := by simp [vprod]

private theorem prec_cons {val : ℕ → ℝ} {c : ℕ} (hc : 0 < val c) (x y : List ℕ) :
    prec val (c :: x) (c :: y) ↔ prec val x y := by
  simp only [prec, vprod_cons, mul_lt_mul_iff_right₀ hc, List.lex_cons_iff,
    mul_right_inj' hc.ne']

private theorem lex_total {val : ℕ → ℝ} : ∀ {x y : List ℕ}, x ≠ y →
    List.Lex (loc val) x y ∨ List.Lex (loc val) y x := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => exact absurd rfl h
    | cons b y => exact Or.inl .nil
  | cons a x ih =>
    intro y h
    cases y with
    | nil => exact Or.inr .nil
    | cons b y =>
      by_cases hab : a = b
      · subst hab
        rcases ih (y := y) (by rintro rfl; exact h rfl) with g | g
        · exact Or.inl (.cons g)
        · exact Or.inr (.cons g)
      · rcases loc_total (val := val) hab with g | g
        · exact Or.inl (.rel g)
        · exact Or.inr (.rel g)

private theorem prec_total {val : ℕ → ℝ} {x y : List ℕ} (h : x ≠ y) : prec val x y ∨ prec val y x :=
  by
  rcases lt_trichotomy (vprod val x) (vprod val y) with g | g | g
  · exact Or.inr (Or.inl g)
  · rcases lex_total (val := val) h with h | h
    · exact Or.inl (Or.inr ⟨g, h⟩)
    · exact Or.inr (Or.inr ⟨g.symm, h⟩)
  · exact Or.inl (Or.inl g)

private theorem lex_trans {val : ℕ → ℝ} : ∀ {x y z : List ℕ}, List.Lex (loc val) x y →
    List.Lex (loc val) y z → List.Lex (loc val) x z := by
  intro x y z h
  induction h generalizing z with
  | nil => intro h; cases h <;> exact .nil
  | cons h ih =>
    intro h'
    cases h' with
    | cons h' => exact .cons (ih h')
    | rel h' => exact .rel h'
  | rel h =>
    intro h'
    cases h' with
    | cons h' => exact .rel h
    | rel h' => exact .rel (loc_trans h h')

private theorem prec_trans {val : ℕ → ℝ} {x y z : List ℕ} (h : prec val x y) (h' : prec val y z) :
    prec val x z := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with g | ⟨g, g1⟩
  · exact Or.inl (g.trans h)
  · exact Or.inl (g ▸ h)
  · exact Or.inl (h ▸ g)
  · exact Or.inr ⟨h.trans g, lex_trans h1 g1⟩

/-- The next start flag at or after `p`, or `m`. -/
private def nx (st : ℕ → ℕ) (m p : ℕ) : ℕ :=
  if p < m then if st p = 0 then nx st m (p + 1) else p else m
termination_by m - p

private theorem nx_ge {st : ℕ → ℕ} {m p : ℕ} (h : m ≤ p) : nx st m p = m := by
  rw [nx, ite_eq_right (by omega)]

private theorem nx_start {st : ℕ → ℕ} {m p : ℕ} (h : p < m) (h' : st p ≠ 0) : nx st m p = p := by
  rw [nx, ite_eq_left h, ite_eq_right h']

private theorem nx_step {st : ℕ → ℕ} {m p : ℕ} (h : p < m) (h' : st p = 0) :
    nx st m p = nx st m (p + 1) := by
  rw [nx, ite_eq_left h, ite_eq_left h']

private theorem nx_spec {st : ℕ → ℕ} {m : ℕ} : ∀ k p, m - p = k → p ≤ m → p ≤ nx st m p ∧
    nx st m p ≤ m ∧
    (nx st m p < m → st (nx st m p) ≠ 0) ∧ ∀ q, p ≤ q → q < nx st m p → st q = 0 := by
  intro k
  induction k with
  | zero =>
    intro p h h'
    rw [nx_ge (by omega)]
    exact ⟨h', le_rfl, by omega, by omega⟩
  | succ k ih =>
    intro p h h'
    by_cases h1 : st p = 0
    · rw [nx_step (by omega) h1]
      obtain ⟨a1, a2, a3, a4⟩ := ih (p + 1) (by omega) (by omega)
      refine ⟨by omega, a2, a3, ?_⟩
      intro q hq hq'
      rcases Nat.eq_or_lt_of_le hq with rfl | h2
      · exact h1
      · exact a4 q h2 hq'
    · rw [nx_start (by omega) h1]
      exact ⟨le_rfl, h', fun _ => h1, by omega⟩

/-- Sorted lists of all selections, one for each start and one for the end. -/
private structure Enum (m : ℕ) (st vld : ℕ → ℕ) (val : ℕ → ℝ) (Q : ℕ → List (List ℕ)) : Prop where
  base : Q m = [[]]
  sorted : ∀ p < m, st p ≠ 0 → (Q p).Pairwise (prec val)
  mem : ∀ p < m, st p ≠ 0 → ∀ x, x ∈ Q p ↔ ∃ c l, x = c :: l ∧ p ≤ c ∧ c < nx st m (p + 1) ∧
    vld c ≠ 0 ∧ l ∈ Q (nx st m (p + 1))

/-- How often a local choice heads the first `K` selections. -/
private def cnt (Q : ℕ → List (List ℕ)) (p c K : ℕ) : ℕ :=
  ((Q p).take K).countP fun x => decide (x.head? = some c)

private theorem filter_take_get {α : Type*} (q : α → Bool) : ∀ (l : List α) (K : ℕ) (x : α),
    l[K]? = some x → q x = true → (l.filter q)[(l.take K).countP q]? = some x := by
  intro l
  induction l with
  | nil => intro K x h; simp at h
  | cons a l ih =>
    intro K x h hq
    cases K with
    | zero =>
      obtain rfl : a = x := by simpa using h
      simp [hq]
    | succ K =>
      have := ih K x (by simpa using h) hq
      by_cases ha : q a = true <;> simp [ha, this]

private theorem get_filter_take {α : Type*} (q : α → Bool) : ∀ (l : List α) (K : ℕ) (x : α),
    (l.filter q)[(l.take K).countP q]? = some x → ∃ j ≥ K, l[j]? = some x := by
  intro l
  induction l with
  | nil => intro K x h; simp at h
  | cons a l ih =>
    intro K x h
    cases K with
    | zero =>
      simp only [List.take_zero, List.countP_nil] at h
      have h1 : x ∈ a :: l := (List.mem_filter.1 (List.mem_of_getElem? h)).1
      obtain ⟨j, hj, hx⟩ := List.getElem_of_mem h1
      exact ⟨j, by omega, by rw [List.getElem?_eq_getElem hj, hx]⟩
    | succ K =>
      obtain ⟨j, hj, hx⟩ := ih K x (by by_cases ha : q a = true <;> simpa [ha] using h)
      exact ⟨j + 1, by omega, by simpa using hx⟩

section
variable {m : ℕ} {st vld : ℕ → ℕ} {val : ℕ → ℝ} {Q : ℕ → List (List ℕ)}

private theorem Enum.sorted' (h : Enum m st vld val Q) {p : ℕ} (hp : p ≤ m) :
    (Q (nx st m p)).Pairwise (prec val) := by
  obtain ⟨-, a2, a3, -⟩ := nx_spec (st := st) _ p rfl hp
  rcases Nat.eq_or_lt_of_le a2 with h1 | h1
  · rw [h1, h.base]; simp
  · exact h.sorted _ h1 (a3 h1)

private theorem Enum.filter (h : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c) {p c : ℕ}
    (hp : p < m) (hs : st p ≠ 0) (h1 : p ≤ c) (h2 : c < nx st m (p + 1)) (h3 : vld c ≠ 0) :
    (Q p).filter (fun x => decide (x.head? = some c)) =
      (Q (nx st m (p + 1))).map (c :: ·) := by
  refine List.Pairwise.eq_of_mem_iff (r := prec val) ((h.sorted p hp hs).filter _) ?_ ?_
  · rw [List.pairwise_map]
    exact (h.sorted' (by omega)).imp fun g => (prec_cons (hv c h3) _ _).2 g
  · intro x
    rw [List.mem_filter, h.mem p hp hs, List.mem_map]
    constructor
    · rintro ⟨⟨c', l, rfl, -, -, -, hl⟩, hc⟩
      obtain rfl : c' = c := by simpa using hc
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨c, l, rfl, h1, h2, h3, hl⟩, by simp⟩

private theorem Enum.cnt_full (h : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c)
    {p c K : ℕ}
    (hp : p < m) (hs : st p ≠ 0) (h1 : p ≤ c) (h2 : c < nx st m (p + 1)) (h3 : vld c ≠ 0)
    (hK : (Q p).length ≤ K) : cnt Q p c K = (Q (nx st m (p + 1))).length := by
  rw [cnt, List.take_of_length_le hK, List.countP_eq_length_filter, h.filter hv hp hs h1 h2 h3,
    List.length_map]

private theorem Enum.kth (h : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c) {p K : ℕ}
    (hp : p < m) (hs : st p ≠ 0) (hK : K < (Q p).length) :
    ∃ c l, (Q p)[K]? = some (c :: l) ∧ p ≤ c ∧ c < nx st m (p + 1) ∧ vld c ≠ 0 ∧
      (Q (nx st m (p + 1)))[cnt Q p c K]? = some l ∧
      (∀ c', cnt Q p c' (K + 1) = cnt Q p c' K + if c' = c then 1 else 0) ∧
      ∀ c', p ≤ c' → c' < nx st m (p + 1) → vld c' ≠ 0 → c' ≠ c → ∀ l',
        (Q (nx st m (p + 1)))[cnt Q p c' K]? = some l' → prec val (c :: l) (c' :: l') := by
  obtain ⟨x, hx⟩ : ∃ x, (Q p)[K]? = some x := ⟨_, List.getElem?_eq_getElem hK⟩
  obtain ⟨c, l, rfl, h1, h2, h3, hl⟩ := (h.mem p hp hs x).1 (List.mem_of_getElem? hx)
  refine ⟨c, l, hx, h1, h2, h3, ?_, ?_, ?_⟩
  · have := filter_take_get (fun x => decide (x.head? = some c)) (Q p) K _ hx (by simp)
    rw [h.filter hv hp hs h1 h2 h3, List.getElem?_map] at this
    simpa [cnt] using this
  · intro c'
    rw [cnt, List.take_add_one, List.countP_append, hx, cnt]
    simp [eq_comm]
  · intro c' g1 g2 g3 hne l' hl'
    have : ((Q p).filter (fun x => decide (x.head? = some c')))[cnt Q p c' K]? =
        some (c' :: l') := by
      rw [h.filter hv hp hs g1 g2 g3, List.getElem?_map, hl']; rfl
    obtain ⟨j, hj, hjx⟩ := get_filter_take _ _ _ _ this
    have hjl := (List.getElem?_eq_some_iff.1 hjx)
    have hKl := (List.getElem?_eq_some_iff.1 hx)
    rcases Nat.eq_or_lt_of_le hj with h4 | h4
    · subst h4
      rw [hx] at hjx
      simp only [Option.some.injEq, List.cons.injEq] at hjx
      exact absurd hjx.1.symm hne
    · have := (List.pairwise_iff_getElem.1 (h.sorted p hp hs)) K j hK hjl.1 h4
      rwa [hKl.2, hjl.2] at this

/-- The likelihood of the selection of rank `k`, or zero. -/
private noncomputable def V (val : ℕ → ℝ) (Q : ℕ → List (List ℕ)) (p k : ℕ) : ℝ :=
  ((Q p)[k]?.map (vprod val)).getD 0

private theorem Enum.pos (h : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c) :
    ∀ k p, m - p = k → p ≤ m → ∀ x ∈ Q (nx st m p), 0 < vprod val x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hk hp x hx
    obtain ⟨a1, a2, a3, -⟩ := nx_spec (st := st) _ p rfl hp
    rcases Nat.eq_or_lt_of_le a2 with h1 | h1
    · rw [h1, h.base] at hx
      rw [List.mem_singleton.1 hx]; simp [vprod]
    · obtain ⟨c, l, rfl, -, -, h3, hl⟩ := (h.mem _ h1 (a3 h1) x).1 hx
      rw [vprod_cons]
      exact mul_pos (hv c h3) (ih _ (by omega) (nx st m p + 1) rfl (by omega) l hl)

end

/-! ### Extension of the tables -/

private theorem ptrs_spec {m : ℕ} {w : ℕ → ℝ} {σ : St} :
    (∀ p < m, (exec m w ptrs σ).a aPT p = nx (σ.a aSTA) m (p + 1)) ∧
    (∀ x, (exec m w ptrs σ).r rTV x = if x = m then 1 else σ.r rTV x) ∧
    (exec m w ptrs σ).a sB 0 = 0 ∧ (exec m w ptrs σ).a sZ 0 = m + 1 := by
  set σ1 := (((σ.sa sNx 0 m).sa sZ 0 (m + 1)).sa sB 0 0).sr rTV m 1 with hσ1
  set bd : Stmt := setp ;; .put aPT (.v sP) (.v sNx) ;; .get sG aSTA (.v sP) ;;
    .ite sG (.add sNx (.v sP) (.c 0)) .skip with hbd
  have e : exec m w ptrs σ = exec m w (.loop sI bd) σ1 := by
    simp [ptrs, exec, Opd.ev, hσ1, hbd]
  have key := exec_loop (m := m) (w := w) (x := sI) (s := bd) (by decide) σ1
    (fun i τ => τ.a aSTA = σ.a aSTA ∧
      (∀ p, m - i ≤ p → p < m → τ.a aPT p = nx (σ.a aSTA) m (p + 1)) ∧
      τ.a sNx 0 = nx (σ.a aSTA) m (m - i))
    ⟨by funext j; simp [hσ1], by intro p h1 h2; omega, by simp [hσ1, nx_ge]⟩
    (by
      rintro i hi τ hτ ⟨a1, a2, a3⟩
      obtain ⟨p, hp⟩ : ∃ p, p = m - 1 - i := ⟨_, rfl⟩
      have hp1 : m - (i + 1) = p := by omega
      have hp2 : m - i = p + 1 := by omega
      rw [hp2] at a2 a3
      rw [hp1]
      have g1 : ∀ q, (exec m w bd τ).a aPT q = if q = p then τ.a sNx 0 else τ.a aPT q := by
        intro q
        by_cases h2 : σ.a aSTA p = 0 <;>
        simp [hbd, exec, exec_setp, Opd.ev, hτ, a1, ← hp, h2]
      have g2 : (exec m w bd τ).a sNx 0 = if σ.a aSTA p = 0 then τ.a sNx 0 else p := by
        by_cases h2 : σ.a aSTA p = 0 <;>
        simp [hbd, exec, exec_setp, Opd.ev, hτ, a1, ← hp, h2]
      rw [St.sa_ne _ _ _ (show aSTA ≠ sI by decide), St.sa_ne _ _ _ (show aPT ≠ sI by decide),
        St.sa_ne _ _ _ (show sNx ≠ sI by decide), exec_frame _ _ _ _ _ (by decide), g2]
      refine ⟨a1, ?_, ?_⟩
      · intro q hq hqm
        rw [g1]
        split_ifs with h
        · rw [h, a3]
        · exact a2 q (by omega) hqm
      · split_ifs with h
        · rw [a3, nx_step (by omega) h]
        · rw [nx_start (by omega) h])
  rw [← e] at key
  refine ⟨fun p hp => key.2.1 p (by omega) hp, ?_, ?_, ?_⟩
  · intro x
    rw [e, exec_frameR _ _ _ _ _ (by decide)]
    simp [hσ1]
  · rw [e, exec_frame _ _ _ _ _ (by decide)]
    simp [hσ1]
  · rw [e, exec_frame _ _ _ _ _ (by decide)]
    simp [hσ1]

/-- The local choice `b` wins against `c` for the candidate likelihoods `cd`. -/
private def Beat (val cd : ℕ → ℝ) (b c : ℕ) : Prop :=
  cd c < cd b ∨ (cd c = cd b ∧ (val c < val b ∨ (val c = val b ∧ c < b)))

private theorem Beat.asymm {val cd : ℕ → ℝ} {b c : ℕ} (h : Beat val cd b c) : ¬ Beat val cd c b :=
  by
  rcases h with h | ⟨h, h1 | ⟨h1, h2⟩⟩ <;> rintro (g | ⟨g, g1 | ⟨g1, g2⟩⟩) <;> linarith

private theorem Beat.trans {val cd : ℕ → ℝ} {a b c : ℕ} (h : Beat val cd a b)
    (h' : Beat val cd b c) :
    Beat val cd a c := by
  rcases h with h | ⟨h, h1 | ⟨h1, h2⟩⟩ <;> rcases h' with g | ⟨g, g1 | ⟨g1, g2⟩⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨g.trans h, Or.inl (by linarith)⟩
  · exact Or.inr ⟨g.trans h, Or.inl (by linarith)⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨g.trans h, Or.inl (by linarith)⟩
  · exact Or.inr ⟨g.trans h, Or.inr ⟨g1.trans h1, by omega⟩⟩

/-- The registers hold the best valid local choice among the places from `lo` to `hi`. -/
private def BestOn (vld : ℕ → ℕ) (val cd : ℕ → ℝ) (lo hi br : ℕ) (bv bz : ℝ) : Prop :=
  (br = 0 ∧ ∀ c, lo ≤ c → c < hi → vld c = 0) ∨
  ∃ b, br = b + 1 ∧ lo ≤ b ∧ b < hi ∧ vld b ≠ 0 ∧ bv = cd b ∧ bz = val b ∧
    ∀ c, lo ≤ c → c < hi → vld c ≠ 0 → c ≠ b → Beat val cd b c

open scoped Classical in
private theorem exec_best (m : ℕ) (w : ℕ → ℝ) (τ : St) (p : ℕ) (hp : τ.a sP 0 = p) :
    let cand := τ.r rVAL p * τ.r rTV (τ.a aPT p)
    let c := τ.a sBr 0 = 0 ∨ τ.r tBv 0 < cand ∨ (τ.r tBv 0 = cand ∧ τ.r tBz 0 < τ.r rVAL p)
    (exec m w best τ).a sBr 0 = (if c then p + 1 else τ.a sBr 0) ∧
    (exec m w best τ).r tBv 0 = (if c then cand else τ.r tBv 0) ∧
    (exec m w best τ).r tBz 0 = (if c then τ.r rVAL p else τ.r tBz 0) := by
  intro cand c
  by_cases h1 : τ.a sBr 0 = 0
  · have hc : c := Or.inl h1
    simp only [ite_eq_left hc]
    simp [best, keep, exec, Opd.ev, hp, h1, cand]
  rcases lt_trichotomy (τ.r tBv 0) cand with h2 | h2 | h2
  · have hc : c := Or.inr (Or.inl h2)
    have h3 : ¬ τ.r rVAL p * τ.r rTV (τ.a aPT p) ≤ τ.r tBv 0 := not_le.2 h2
    simp only [ite_eq_left hc]
    simp [best, keep, exec, Opd.ev, hp, h1, cand, h3]
  · by_cases h4 : τ.r tBz 0 < τ.r rVAL p
    · have hc : c := Or.inr (Or.inr ⟨h2, h4⟩)
      have h3 : τ.r rVAL p * τ.r rTV (τ.a aPT p) ≤ τ.r tBv 0 := h2.ge
      have h5 : τ.r tBv 0 ≤ τ.r rVAL p * τ.r rTV (τ.a aPT p) := h2.le
      have h6 : ¬ τ.r rVAL p ≤ τ.r tBz 0 := not_le.2 h4
      simp only [ite_eq_left hc]
      simp [best, keep, exec, Opd.ev, hp, h1, cand, h3, h5, h6]
    · have hc : ¬ c := by
        rintro (h | h | ⟨-, h⟩)
        · exact h1 h
        · exact h.ne h2
        · exact h4 h
      have h3 : τ.r rVAL p * τ.r rTV (τ.a aPT p) ≤ τ.r tBv 0 := h2.ge
      have h5 : τ.r tBv 0 ≤ τ.r rVAL p * τ.r rTV (τ.a aPT p) := h2.le
      have h6 : τ.r rVAL p ≤ τ.r tBz 0 := not_lt.1 h4
      simp only [ite_eq_right hc]
      simp [best, keep, exec, Opd.ev, hp, h1, h3, h5, h6]
  · have hc : ¬ c := by
      rintro (h | h | ⟨h, -⟩)
      · exact h1 h
      · exact lt_asymm h h2
      · exact h2.ne' h
    have h3 : τ.r rVAL p * τ.r rTV (τ.a aPT p) ≤ τ.r tBv 0 := h2.le
    have h5 : ¬ τ.r tBv 0 ≤ τ.r rVAL p * τ.r rTV (τ.a aPT p) := not_le.2 h2
    simp only [ite_eq_right hc]
    simp [best, keep, exec, Opd.ev, hp, h1, h3, h5]

private theorem BestOn.best {m : ℕ} {w : ℕ → ℝ} {τ : St} {p hi : ℕ} {vld : ℕ → ℕ}
    (hp : τ.a sP 0 = p)
    (hv : vld p ≠ 0) (hph : p < hi)
    (h : BestOn vld (τ.r rVAL) (fun c => τ.r rVAL c * τ.r rTV (τ.a aPT c)) (p + 1) hi
      (τ.a sBr 0) (τ.r tBv 0) (τ.r tBz 0)) :
    BestOn vld (τ.r rVAL) (fun c => τ.r rVAL c * τ.r rTV (τ.a aPT c)) p hi
      ((exec m w best τ).a sBr 0) ((exec m w best τ).r tBv 0) ((exec m w best τ).r tBz 0) := by
  classical
  obtain ⟨e1, e2, e3⟩ := exec_best m w τ p hp
  rw [e1, e2, e3]
  right
  rcases h with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5, h6, h7⟩
  · simp only [h1, true_or, ite_true]
    refine ⟨p, rfl, le_rfl, hph, hv, rfl, rfl, ?_⟩
    intro c hc hc' hvc hne
    exact absurd (h2 c (by omega) hc') hvc
  · split_ifs with hc
    · have hb : Beat (τ.r rVAL) (fun c => τ.r rVAL c * τ.r rTV (τ.a aPT c)) p b := by
        rcases hc with hc | hc | ⟨hc, hc'⟩
        · omega
        · exact Or.inl (by simpa only [h5] using hc)
        · exact Or.inr ⟨by simpa only [h5] using hc, Or.inl (by simpa only [h6] using hc')⟩
      refine ⟨p, rfl, le_rfl, hph, hv, rfl, rfl, ?_⟩
      intro c hc1 hc2 hvc hne
      by_cases hcb : c = b
      · subst hcb; exact hb
      · exact hb.trans (h7 c (by omega) hc2 hvc hcb)
    · refine ⟨b, h1, by omega, h3, h4, h5, h6, ?_⟩
      intro c hc1 hc2 hvc hne
      rcases Nat.eq_or_lt_of_le hc1 with h8 | h8
      · subst h8
        push Not at hc
        obtain ⟨-, g1, g2⟩ := hc
        rw [h5, h6] at g2
        rw [h5] at g1
        rcases lt_or_eq_of_le g1 with g3 | g3
        · exact Or.inl g3
        · refine Or.inr ⟨g3, ?_⟩
          rcases lt_or_eq_of_le (g2 g3.symm) with g4 | g4
          · exact Or.inl g4
          · exact Or.inr ⟨g4, by omega⟩
      · exact h7 c (by omega) hc2 hvc hne

private theorem addr_inj {m k k' p p' : ℕ} (h : k * (m + 1) + p = k' * (m + 1) + p') (hp : p ≤ m)
    (hp' : p' ≤ m) : k = k' ∧ p = p' := by
  have h1 : (k * (m + 1) + p) / (m + 1) = k := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have h2 : (k' * (m + 1) + p') / (m + 1) = k' := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have h3 : k = k' := by rw [← h1, h, h2]
  subst h3
  exact ⟨rfl, by omega⟩

private theorem nx_unique {st : ℕ → ℕ} {m p r : ℕ} (h1 : p ≤ r) (h2 : r ≤ m) (h3 : r < m → st r ≠ 0)
    (h4 : ∀ q, p ≤ q → q < r → st q = 0) : nx st m p = r := by
  obtain ⟨a1, a2, a3, a4⟩ := nx_spec (st := st) _ p rfl (h1.trans h2)
  rcases Nat.lt_trichotomy (nx st m p) r with h | h | h
  · exact absurd (h4 _ a1 h) (a3 (by omega))
  · exact h
  · exact absurd (a4 _ h1 h) (h3 (by omega))

private theorem nx_block {st : ℕ → ℕ} {m p c : ℕ} (hp : p < m) (h1 : p ≤ c)
    (h2 : c < nx st m (p + 1)) :
    nx st m (c + 1) = nx st m (p + 1) := by
  obtain ⟨a1, a2, a3, a4⟩ := nx_spec (st := st) _ (p + 1) rfl hp
  exact nx_unique (by omega) a2 a3 fun q hq hq' => a4 q (by omega) hq'

private theorem block_unique {st : ℕ → ℕ} {m p p' c : ℕ} (hp : p < m) (hp' : p' < m) (hs : st p ≠ 0)
    (hs' : st p' ≠ 0) (h1 : p ≤ c) (h2 : c < nx st m (p + 1)) (h1' : p' ≤ c)
    (h2' : c < nx st m (p' + 1)) : p = p' := by
  obtain ⟨-, -, -, a4⟩ := nx_spec (st := st) _ (p + 1) rfl hp
  obtain ⟨-, -, -, b4⟩ := nx_spec (st := st) _ (p' + 1) rfl hp'
  rcases Nat.lt_trichotomy p p' with h | h | h
  · exact absurd (a4 p' (by omega) (by omega)) hs'
  · exact h
  · exact absurd (b4 p (by omega) (by omega)) hs

/-- The pointer `v` of the local choice `c` after `K` entries of the table at `p`. -/
private def PtOK (m : ℕ) (st : ℕ → ℕ) (Q : ℕ → List (List ℕ)) (p c K v : ℕ) : Prop :=
  ∃ n ≤ K, v = n * (m + 1) + nx st m (p + 1) ∧ (K ≤ (Q p).length → n = cnt Q p c K) ∧
    ((Q p).length ≤ K → (Q (nx st m (p + 1))).length ≤ n)

/-- The tables contain the first `R p` selections from every start `p`. -/
private structure Tab (m : ℕ) (st vld : ℕ → ℕ) (val : ℕ → ℝ) (Q : ℕ → List (List ℕ)) (R : ℕ → ℕ)
    (tv : ℕ → ℝ) (tr tp pt : ℕ → ℕ) : Prop where
  tv1 : ∀ p < m, st p ≠ 0 → ∀ k < R p, tv (k * (m + 1) + p) = V val Q p k
  tvm : ∀ k, tv (k * (m + 1) + m) = V val Q m k
  trp : ∀ p < m, st p ≠ 0 → ∀ k < R p, ∀ c l, (Q p)[k]? = some (c :: l) →
    tr (k * (m + 1) + p) = c ∧ ∃ n ≤ k, tp (k * (m + 1) + p) = n * (m + 1) + nx st m (p + 1) ∧
      (Q (nx st m (p + 1)))[n]? = some l
  pts : ∀ p < m, st p ≠ 0 → ∀ c, p ≤ c → c < nx st m (p + 1) → vld c ≠ 0 →
    PtOK m st Q p c (R p) (pt c)

private theorem Tab.congr {m : ℕ} {st vld : ℕ → ℕ} {val : ℕ → ℝ} {Q : ℕ → List (List ℕ)}
    {R R' : ℕ → ℕ}
    {tv : ℕ → ℝ} {tr tp pt : ℕ → ℕ} (h : Tab m st vld val Q R tv tr tp pt)
    (hR : ∀ p < m, st p ≠ 0 → R p = R' p) : Tab m st vld val Q R' tv tr tp pt where
  tv1 p hp hs := by rw [← hR p hp hs]; exact h.tv1 p hp hs
  tvm := h.tvm
  trp p hp hs := by rw [← hR p hp hs]; exact h.trp p hp hs
  pts p hp hs := by rw [← hR p hp hs]; exact h.pts p hp hs

section
variable {m : ℕ} {st vld : ℕ → ℕ} {val : ℕ → ℝ} {Q : ℕ → List (List ℕ)}

/-- Storing the best candidate extends the table at a start by its next selection. -/
private theorem Tab.store (hQ : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c)
    {R : ℕ → ℕ} {tv : ℕ → ℝ} {tr tp pt : ℕ → ℕ} (h : Tab m st vld val Q R tv tr tp pt)
    {p K b : ℕ} (hp : p < m) (hs : st p ≠ 0) (hRp : R p = K)
    (hRn : ∀ q, p < q → q < m → st q ≠ 0 → R q = K + 1)
    (hb1 : p ≤ b) (hb2 : b < nx st m (p + 1)) (hb3 : vld b ≠ 0)
    (hb4 : ∀ c, p ≤ c → c < nx st m (p + 1) → vld c ≠ 0 → c ≠ b →
      Beat val (fun c => val c * tv (pt c)) b c)
    {tv' : ℕ → ℝ} {tr' tp' pt' : ℕ → ℕ}
    (e1 : ∀ x, tv' x = if x = K * (m + 1) + p then val b * tv (pt b) else tv x)
    (e2 : ∀ x, tr' x = if x = K * (m + 1) + p then b else tr x)
    (e3 : ∀ x, tp' x = if x = K * (m + 1) + p then pt b else tp x)
    (e4 : ∀ x, pt' x = if x = b then pt b + (m + 1) else pt x) :
    Tab m st vld val Q (fun q => if q = p then K + 1 else R q) tv' tr' tp' pt' := by
  obtain ⟨n1, n2, n3, n4⟩ := nx_spec (st := st) _ (p + 1) rfl hp
  -- candidate values
  have hcd : ∀ c, p ≤ c → c < nx st m (p + 1) → vld c ≠ 0 → ∃ n ≤ K,
      pt c = n * (m + 1) + nx st m (p + 1) ∧ (K ≤ (Q p).length → n = cnt Q p c K) ∧
      ((Q p).length ≤ K → (Q (nx st m (p + 1))).length ≤ n) ∧
      tv (pt c) = V val Q (nx st m (p + 1)) n := by
    intro c h1 h2 h3
    have := h.pts p hp hs c h1 h2 h3
    rw [hRp] at this
    obtain ⟨n, a1, a2, a3, a4⟩ := this
    refine ⟨n, a1, a2, a3, a4, ?_⟩
    rw [a2]
    rcases Nat.eq_or_lt_of_le n2 with h5 | h5
    · rw [h5, h.tvm]
    · exact h.tv1 _ h5 (n3 h5) n (by rw [hRn _ (by omega) h5 (n3 h5)]; omega)
  -- the best candidate is the next selection
  have main : val b * tv (pt b) = V val Q p K ∧ ∀ c l, (Q p)[K]? = some (c :: l) → c = b := by
    rcases Nat.lt_or_ge K (Q p).length with hK | hK
    · obtain ⟨c, l, k1, k2, k3, k4, k5, -, k7⟩ := hQ.kth hv hp hs hK
      have hcv : val c * tv (pt c) = vprod val (c :: l) := by
        obtain ⟨n, -, -, a3, -, a5⟩ := hcd c k2 k3 k4
        rw [a5, a3 hK.le, V, k5, vprod_cons]; rfl
      have hpos : 0 < vprod val (c :: l) := by
        have := hQ.pos hv _ p rfl hp.le (c :: l)
          (by rw [nx_start hp hs]; exact List.mem_of_getElem? k1)
        exact this
      have hcb : c = b := by
        by_contra hne
        refine (hb4 c k2 k3 k4 hne).asymm ?_
        obtain ⟨n, -, -, a3, -, a5⟩ := hcd b hb1 hb2 hb3
        simp only [Beat, hcv, a5, a3 hK.le]
        rcases hl' : (Q (nx st m (p + 1)))[cnt Q p b K]? with _ | l'
        · left; rw [V, hl']; simpa using hpos
        · have hl2 : V val Q (nx st m (p + 1)) (cnt Q p b K) = vprod val l' := by
            rw [V, hl']; rfl
          rw [hl2, ← vprod_cons]
          rcases k7 b hb1 hb2 hb3 (Ne.symm hne) l' hl' with g | ⟨g, g'⟩
          · exact Or.inl g
          · refine Or.inr ⟨g.symm, ?_⟩
            rcases List.cons_lex_cons_iff.1 g' with g' | ⟨g', -⟩
            · exact g'.imp id fun g => ⟨g.1.symm, g.2⟩
            · exact absurd g' hne
      subst hcb
      refine ⟨by rw [hcv, V, k1]; rfl, ?_⟩
      intro c' l' h'
      rw [k1] at h'
      simp only [Option.some.injEq, List.cons.injEq] at h'
      exact h'.1.symm
    · constructor
      · obtain ⟨n, -, -, -, a4, a5⟩ := hcd b hb1 hb2 hb3
        rw [a5, V, V, List.getElem?_eq_none hK, List.getElem?_eq_none (a4 hK)]; simp
      · intro c l h'
        rw [List.getElem?_eq_none hK] at h'; cases h'
  have hne : ∀ q ≤ m, ∀ k, k * (m + 1) + q = K * (m + 1) + p → k = K ∧ q = p :=
    fun q hq k hk => addr_inj hk hq hp.le
  constructor
  · intro q hq hsq k hk
    rw [e1]
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := hne q hq.le k h1
      exact main.1
    · by_cases h2 : q = p
      · subst h2
        rw [ite_eq_left rfl] at hk
        have : k ≠ K := by rintro rfl; exact h1 rfl
        exact h.tv1 q hq hsq k (by omega)
      · rw [ite_eq_right h2] at hk
        exact h.tv1 q hq hsq k hk
  · intro k
    rw [e1, ite_eq_right (fun h1 => by have := (hne m le_rfl k h1).2; omega)]
    exact h.tvm k
  · intro q hq hsq k hk c l hcl
    rw [e2, e3]
    by_cases h1 : k * (m + 1) + q = K * (m + 1) + p
    · rw [ite_eq_left h1, ite_eq_left h1]
      obtain ⟨rfl, rfl⟩ := hne q hq.le k h1
      have hcb := main.2 c l hcl
      refine ⟨hcb.symm, ?_⟩
      obtain ⟨n, a1, a2, a3, -, -⟩ := hcd b hb1 hb2 hb3
      refine ⟨n, a1, a2, ?_⟩
      have hK := (List.getElem?_eq_some_iff.1 hcl).1
      obtain ⟨c', l', k1, -, -, -, k5, -⟩ := hQ.kth hv hp hs hK
      rw [hcl] at k1
      simp only [Option.some.injEq, List.cons.injEq] at k1
      rw [a3 hK.le, ← hcb, k1.1, k5, k1.2]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : q = p
      · subst h2
        rw [ite_eq_left rfl] at hk
        have : k ≠ K := by rintro rfl; exact h1 rfl
        exact h.trp q hq hsq k (by omega) c l hcl
      · rw [ite_eq_right h2] at hk
        exact h.trp q hq hsq k hk c l hcl
  · intro q hq hsq c h1 h2 h3
    rw [e4]
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left rfl]
      obtain ⟨n, a1, a2, a3, a4, -⟩ := hcd c h1 h2 h3
      -- the count after one more entry
      have hcnt : K + 1 ≤ (Q q).length →
          cnt Q q c (K + 1) = cnt Q q c K + if c = b then 1 else 0 := by
        intro hK
        obtain ⟨c', l, k1, -, -, -, -, k6, -⟩ := hQ.kth hv hp hs (K := K) (by omega)
        rw [k6, main.2 c' l k1]
      have hfull : (Q q).length = K + 1 →
          (Q (nx st m (q + 1))).length = cnt Q q c K + if c = b then 1 else 0 := by
        intro hK
        rw [← hcnt (by omega), hQ.cnt_full hv hp hs h1 h2 h3 (by omega)]
      split_ifs with hcb
      · subst hcb
        simp only [ite_true] at hcnt hfull
        refine ⟨n + 1, by omega, by rw [a2]; ring, ?_, ?_⟩
        · intro hK; rw [hcnt hK, a3 (by omega)]
        · intro hK
          rcases Nat.eq_or_lt_of_le hK with h4 | h4
          · rw [hfull h4, a3 (by omega)]
          · have := a4 (by omega); omega
      · simp only [hcb, ite_false, add_zero] at hcnt hfull
        refine ⟨n, by omega, a2, ?_, ?_⟩
        · intro hK; rw [hcnt hK, a3 (by omega)]
        · intro hK
          rcases Nat.eq_or_lt_of_le hK with h4 | h4
          · rw [hfull h4, a3 (by omega)]
          · exact a4 (by omega)
    · rw [ite_eq_right hqp, ite_eq_right]
      · exact h.pts q hq hsq c h1 h2 h3
      · rintro rfl
        exact hqp (block_unique hq hp hsq hs h1 h2 hb1 hb2)

private theorem Tab.init (hQ : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c) {tv : ℕ → ℝ}
    {tr tp pt : ℕ → ℕ} (h1 : ∀ p < m, pt p = nx st m (p + 1))
    (h2 : ∀ x, tv x = if x = m then 1 else 0) :
    Tab m st vld val Q (fun _ => 0) tv tr tp pt where
  tv1 := by intro p _ _ k hk; omega
  tvm := by
    intro k
    rw [h2, V, hQ.base]
    rcases k with _ | k
    · simp [vprod]
    · rw [ite_eq_right (by rw [Nat.succ_mul]; omega)]; simp
  trp := by intro p _ _ k hk; omega
  pts := by
    intro p hp hs c hc1 hc2 hc3
    obtain ⟨-, n2, -, -⟩ := nx_spec (st := st) _ (p + 1) rfl hp
    refine ⟨0, le_rfl, by rw [h1 c (by omega), nx_block hp hc1 hc2]; omega, ?_, ?_⟩
    · intro _; simp [cnt]
    · intro h0
      have := hQ.cnt_full hv hp hs hc1 hc2 hc3 h0
      rw [← this]; simp [cnt]

end

private theorem exec_store (m : ℕ) (w : ℕ → ℝ) (τ : St) {x b : ℕ} (hx : τ.a sB 0 + τ.a sP 0 = x)
    (hb : τ.a sBr 0 = b + 1) :
    (∀ y, (exec m w store τ).r rTV y = if y = x then τ.r tBv 0 else τ.r rTV y) ∧
    (∀ y, (exec m w store τ).a aTR y = if y = x then b else τ.a aTR y) ∧
    (∀ y, (exec m w store τ).a aTP y = if y = x then τ.a aPT b else τ.a aTP y) ∧
    (∀ y, (exec m w store τ).a aPT y = if y = b then τ.a aPT b + τ.a sZ 0 else τ.a aPT y) ∧
    (exec m w store τ).a sBr 0 = 0 := by
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, ?_⟩ <;>
    simp [store, exec, Opd.ev, hx, hb]

/-- The body of the loop of `merge`. -/
private def mergeBody : Stmt :=
  setp ;; .get sG aVLD (.v sP) ;; (.ite sG best .skip) ;; .get sG aSTA (.v sP) ;;
    .ite sG store .skip

private theorem merge_eq : merge = .add sBr (.c 0) (.c 0) ;; .loop sI mergeBody := rfl

private theorem merge_spec {m : ℕ} {w : ℕ → ℝ} {σ : St} {st vld : ℕ → ℕ} {val : ℕ → ℝ}
    {Q : ℕ → List (List ℕ)} {K : ℕ}
    (h1 : σ.a aSTA = st) (h2 : σ.a aVLD = vld) (h3 : σ.r rVAL = val)
    (h4 : σ.a sB 0 = K * (m + 1)) (h5 : σ.a sZ 0 = m + 1)
    (hQ : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c)
    (hne : ∀ p < m, st p ≠ 0 → ∃ c, p ≤ c ∧ c < nx st m (p + 1) ∧ vld c ≠ 0)
    (h : Tab m st vld val Q (fun _ => K) (σ.r rTV) (σ.a aTR) (σ.a aTP) (σ.a aPT)) :
    Tab m st vld val Q (fun _ => K + 1) ((exec m w merge σ).r rTV) ((exec m w merge σ).a aTR)
      ((exec m w merge σ).a aTP) ((exec m w merge σ).a aPT) := by
  have e : exec m w merge σ = exec m w (.loop sI mergeBody) (σ.sa sBr 0 0) := by
    simp [merge_eq, exec, Opd.ev]
  have key := exec_loop (m := m) (w := w) (x := sI) (s := mergeBody) (by decide) (σ.sa sBr 0 0)
    (fun i τ => (τ.a aSTA = st ∧ τ.a aVLD = vld ∧ τ.r rVAL = val ∧ τ.a sB 0 = K * (m + 1) ∧
        τ.a sZ 0 = m + 1) ∧
      Tab m st vld val Q (fun q => if m - i ≤ q then K + 1 else K) (τ.r rTV) (τ.a aTR) (τ.a aTP)
        (τ.a aPT) ∧
      BestOn vld val (fun c => val c * τ.r rTV (τ.a aPT c)) (m - i) (nx st m (m - i))
        (τ.a sBr 0) (τ.r tBv 0) (τ.r tBz 0))
    (by
      refine ⟨⟨by funext j; simp [h1], by funext j; simp [h2], by funext j; simp [h3],
        by simp [h4], by simp [h5]⟩, ?_, ?_⟩
      · rw [St.sa_ne _ _ _ (by decide), St.sa_ne _ _ _ (by decide), St.sa_ne _ _ _ (by decide),
          St.sa_ne _ _ _ (by decide), St.sa_ne _ _ _ (by decide), St.sa_ne _ _ _ (by decide)]
        exact h.congr fun p hp _ => by rw [ite_eq_right (by omega)]
      · left
        refine ⟨by simp, ?_⟩
        rw [nx_ge (by omega)]
        intro c hc hc'; omega)
    (by
      rintro i hi τ hτ ⟨⟨a1, a2, a3, a4, a5⟩, b1, b2⟩
      obtain ⟨p, hp⟩ : ∃ p, p = m - 1 - i := ⟨_, rfl⟩
      have hpm : p < m := by omega
      have hp1 : m - (i + 1) = p := by omega
      have hp2 : m - i = p + 1 := by omega
      obtain ⟨n1, n2, n3, n4⟩ := nx_spec (st := st) _ (p + 1) rfl hpm
      rw [hp2] at b1 b2
      rw [hp1]
      -- first half: look at the local choice at `p`
      set τ1 := (exec m w setp τ).sa sG 0 (vld p) with hτ1
      have t1 : exec m w (setp ;; .get sG aVLD (.v sP)) τ = τ1 := by
        simp [hτ1, exec, exec_setp, Opd.ev, a2, hτ, ← hp]
      have t2 : τ1.a sP 0 = p := by simp [hτ1, exec_setp, hτ, ← hp]
      have t3 : ∀ g, g ≠ sP → g ≠ sG → τ1.a g = τ.a g := by
        intro g q1 q2; funext j; simp [hτ1, exec_setp, q1, q2]
      have t4 : τ1.r = τ.r := by simp [hτ1, exec_setp]
      set τ2 := exec m w (.ite sG best .skip) τ1 with hτ2
      have u1 : ∀ g, g ∉ wr (.ite sG best .skip) → g ≠ sP → g ≠ sG → τ2.a g = τ.a g := by
        intro g q0 q1 q2; rw [hτ2, exec_frame _ _ _ _ _ q0, t3 g q1 q2]
      have u2 : ∀ g, g ∉ wrR (.ite sG best .skip) → τ2.r g = τ.r g := by
        intro g q0; rw [hτ2, exec_frameR _ _ _ _ _ q0, t4]
      have u3 : τ2.a sP 0 = p := by rw [hτ2, exec_frame _ _ _ _ _ (by decide), t2]
      have u4 : BestOn vld val (fun c => val c * τ2.r rTV (τ2.a aPT c)) p (nx st m (p + 1))
          (τ2.a sBr 0) (τ2.r tBv 0) (τ2.r tBz 0) := by
        rw [u2 rTV (by decide), u1 aPT (by decide) (by decide) (by decide)]
        by_cases hvp : vld p = 0
        · have hs : τ2 = τ1 := by simp [hτ2, exec, hτ1, hvp]
          rw [hs, t3 _ (by decide) (by decide), t4]
          rcases b2 with ⟨c1, c2⟩ | ⟨b, c1, c2, c3, c4, c5, c6, c7⟩
          · left
            refine ⟨c1, fun c hc hc' => ?_⟩
            rcases Nat.eq_or_lt_of_le hc with rfl | h6
            · exact hvp
            · exact c2 c h6 hc'
          · right
            refine ⟨b, c1, by omega, c3, c4, c5, c6, fun c hc hc' hvc hcb => ?_⟩
            rcases Nat.eq_or_lt_of_le hc with rfl | h6
            · exact absurd hvp hvc
            · exact c7 c h6 hc' hvc hcb
        · have hs : τ2 = exec m w best τ1 := by simp [hτ2, exec, hτ1, hvp]
          have := BestOn.best (m := m) (w := w) (τ := τ1) (hi := nx st m (p + 1)) t2 hvp n1
            (by
              rw [t4, t3 _ (show aPT ≠ sP by decide) (by decide),
                t3 _ (show sBr ≠ sP by decide) (by decide), a3]
              exact b2)
          rw [hs]
          rw [t4, t3 _ (show aPT ≠ sP by decide) (by decide), a3] at this
          exact this
      have u5 : Tab m st vld val Q (fun q => if p + 1 ≤ q then K + 1 else K) (τ2.r rTV)
          (τ2.a aTR) (τ2.a aTP) (τ2.a aPT) := by
        rw [u2 rTV (by decide), u1 aPT (by decide) (by decide) (by decide),
          u1 aTR (by decide) (by decide) (by decide), u1 aTP (by decide) (by decide) (by decide)]
        exact b1
      have v0 : exec m w mergeBody τ = exec m w (.ite sG store .skip)
          (τ2.sa sG 0 (st p)) := by
        have : exec m w mergeBody τ = exec m w (.get sG aSTA (.v sP) ;; .ite sG store .skip)
            (exec m w (.ite sG best .skip) (exec m w (setp ;; .get sG aVLD (.v sP)) τ)) := rfl
        rw [this, t1, ← hτ2]
        have t5 : exec m w (.get sG aSTA (.v sP)) τ2 = τ2.sa sG 0 (st p) := by
          simp only [exec, Opd.ev, u3, u1 aSTA (by decide) (by decide) (by decide), a1]
        rw [← t5]; rfl
      set τ3 := τ2.sa sG 0 (st p) with hτ3
      have w1 : ∀ g, g ≠ sG → τ3.a g = τ2.a g := fun g hg => St.sa_ne _ _ _ hg
      set τ' := exec m w mergeBody τ with hτ'
      have f : ∀ g, g ≠ sI → (τ'.sa sI 0 (i + 1)).a g = τ'.a g := fun g hg => St.sa_ne _ _ _ hg
      rw [f _ (show aSTA ≠ sI by decide), f _ (show aVLD ≠ sI by decide),
        f _ (show sB ≠ sI by decide), f _ (show sZ ≠ sI by decide),
        f _ (show aTR ≠ sI by decide), f _ (show aTP ≠ sI by decide),
        f _ (show aPT ≠ sI by decide), f _ (show sBr ≠ sI by decide), St.sa_r]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a1]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a2]
      · rw [hτ', exec_frameR _ _ _ _ _ (by decide), a3]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a4]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a5]
      by_cases hs : st p = 0
      · have hs' : τ' = τ3 := by rw [v0]; simp [exec, hτ3, hs]
        rw [hs', w1 _ (by decide), w1 _ (by decide), w1 _ (by decide), w1 _ (by decide),
          show τ3.r = τ2.r from rfl, nx_step hpm hs]
        refine ⟨u5.congr fun q hq hsq => ?_, u4⟩
        have : q ≠ p := by rintro rfl; exact hsq hs
        simp only [show (p + 1 ≤ q) = (p ≤ q) by simp only [eq_iff_iff]; omega]
      · have hs' : τ' = exec m w store τ3 := by rw [v0]; simp [exec, hτ3, hs]
        rcases u4 with ⟨-, u4⟩ | ⟨b, c1, c2, c3, c4, c5, c6, c7⟩
        · obtain ⟨c, hc1, hc2, hc3⟩ := hne p hpm hs
          exact absurd (u4 c hc1 hc2) hc3
        obtain ⟨x1, x2, x3, x4, x5⟩ := exec_store m w τ3 (x := K * (m + 1) + p) (b := b)
          (by rw [w1 _ (by decide), w1 _ (by decide), u3,
            u1 sB (by decide) (by decide) (by decide), a4])
          (by rw [w1 _ (by decide), c1])
        rw [← hs'] at x1 x2 x3 x4 x5
        rw [w1 _ (by decide)] at x2 x3
        rw [w1 _ (by decide), w1 _ (by decide), u1 sZ (by decide) (by decide) (by decide), a5]
          at x4
        rw [show τ3.r = τ2.r from rfl, c5] at x1
        refine ⟨?_, ?_⟩
        · refine (Tab.store hQ hv u5 hpm hs (K := K) (b := b) (by simp) ?_ c2 c3 c4 c7 x1 x2 ?_
            x4).congr ?_
          · intro q hq _ _; simp only [ite_eq_left_iff]; omega
          · rw [w1 _ (by decide)] at x3; exact x3
          · intro q hq hsq
            by_cases hqp : q = p
            · simp [hqp]
            · simp only [hqp, ite_false,
                show (p + 1 ≤ q) = (p ≤ q) by simp only [eq_iff_iff]; omega]
        · left
          refine ⟨x5, ?_⟩
          rw [nx_start hpm hs]
          intro c hc hc'; omega)
  rw [← e] at key
  exact key.2.1.congr fun p hp _ => by simp

/-! ### Marking and printing a selection -/

section
variable {m : ℕ} {st vld : ℕ → ℕ} {val : ℕ → ℝ} {Q : ℕ → List (List ℕ)}

/-- Selections take one local choice from each trail, in order. -/
private theorem Enum.strict (h : Enum m st vld val Q) :
    ∀ k p, m - p = k → p ≤ m → ∀ x ∈ Q (nx st m p),
      x.Pairwise (fun c c' => nx st m (c + 1) < nx st m (c' + 1)) ∧ ∀ c ∈ x, p ≤ c ∧ c < m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hk hp x hx
    obtain ⟨a1, a2, a3, -⟩ := nx_spec (st := st) _ p rfl hp
    rcases Nat.eq_or_lt_of_le a2 with h1 | h1
    · rw [h1, h.base] at hx
      rw [List.mem_singleton.1 hx]; simp
    · obtain ⟨c, l, rfl, h3, h4, -, hl⟩ := (h.mem _ h1 (a3 h1) x).1 hx
      obtain ⟨b1, b2, b3, -⟩ := nx_spec (st := st) _ (nx st m p + 1) rfl h1
      obtain ⟨c1, c2⟩ := ih _ (by omega) (nx st m (nx st m p + 1)) rfl b2 l (by
        rcases Nat.eq_or_lt_of_le b2 with h5 | h5
        · rw [h5] at hl ⊢; rwa [nx_ge le_rfl]
        · rwa [nx_start h5 (b3 h5)])
      refine ⟨List.pairwise_cons.2 ⟨fun d hd => ?_, c1⟩, fun d hd => ?_⟩
      · rw [nx_block h1 h3 h4]
        obtain ⟨d1, d2⟩ := c2 d hd
        obtain ⟨e1, -, -, -⟩ := nx_spec (st := st) _ (d + 1) rfl d2
        omega
      · rcases List.mem_cons.1 hd with rfl | hd
        · omega
        · have := c2 d hd; omega

private theorem Enum.same (h : Enum m st vld val Q) {p : ℕ} (hp : p ≤ m) {x : List ℕ}
    (hx : x ∈ Q (nx st m p)) {c c' : ℕ} (hc : c ∈ x) (hc' : c' ∈ x)
    (he : nx st m (c + 1) = nx st m (c' + 1)) : c = c' := by
  obtain ⟨h1, -⟩ := h.strict _ p rfl hp x hx
  by_contra hne
  rw [List.pairwise_iff_getElem] at h1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
  rcases Nat.lt_trichotomy i j with h2 | h2 | h2
  · exact (h1 i j hi hj h2).ne he
  · subst h2; exact hne rfl
  · exact (h1 j i hj hi h2).ne' he

/-- The body of the loop of `mark`. -/
private def markBody : Stmt :=
  .get sG aSTA (.v sI) ;;
   (.ite sG
      (.get sC aTR (.v sQ) ;;
       .get sQ aTP (.v sQ) ;;
       .get sX aLIM (.v sC))
      .skip) ;;
   .get sD aPAR (.v sI) ;;
   .sub sY (.v sX) (.v sI) ;;
   .get sU aORD (.v sI) ;;
   .ite sD
     (.ite sY
        (.put aMK (.v sU) (.c 1))
        (.put aMK (.v sU) (.c 0)))
     (.ite sY
        (.put aMK (.v sU) (.c 0))
        (.put aMK (.v sU) (.c 1)))

private theorem mark_eq : mark = .add sQ (.v sB) (.c 0) ;; .loop sI markBody := rfl

/-- Whether the local choice with threshold `t` keeps the place `j`. -/
private def Keeps (par : ℕ → ℕ) (t j : ℕ) : Prop := par j ≠ 0 ↔ j < t

open scoped Classical in
private theorem mark_spec {w : ℕ → ℝ} {σ : St} {lim par ord : ℕ → ℕ} {K : ℕ}
    (h1 : σ.a aSTA = st) (h2 : σ.a aLIM = lim) (h3 : σ.a aPAR = par) (h4 : σ.a aORD = ord)
    (h5 : σ.a sB 0 = K * (m + 1)) (hs0 : st 0 ≠ 0) (hm : 0 < m)
    (hord : ∀ i < m, ∀ j < m, ord i = ord j → i = j) (hQ : Enum m st vld val Q)
    (h : Tab m st vld val Q (fun _ => K + 1) (σ.r rTV) (σ.a aTR) (σ.a aTP) (σ.a aPT))
    {x : List ℕ} (hx : (Q 0)[K]? = some x) :
    ∀ j < m, ∀ c ∈ x, nx st m (c + 1) = nx st m (j + 1) →
      (exec m w mark σ).a aMK (ord j) = if Keeps par (lim c) j then 1 else 0 := by
  have hx0 : x ∈ Q (nx st m 0) := by rw [nx_start hm hs0]; exact List.mem_of_getElem? hx
  have e : exec m w mark σ = exec m w (.loop sI markBody) (σ.sa sQ 0 (K * (m + 1))) := by
    simp [mark_eq, exec, Opd.ev, h5]
  have key := exec_loop (m := m) (w := w) (x := sI) (s := markBody) (by decide)
    (σ.sa sQ 0 (K * (m + 1)))
    (fun i τ => (τ.a aSTA = st ∧ τ.a aLIM = lim ∧ τ.a aPAR = par ∧ τ.a aORD = ord ∧
        τ.a aTR = σ.a aTR ∧ τ.a aTP = σ.a aTP) ∧
      (∃ n ≤ K, ∃ suf, τ.a sQ 0 = n * (m + 1) + nx st m i ∧ (Q (nx st m i))[n]? = some suf ∧
        suf ⊆ x) ∧
      (i = 0 ∨ ∃ c ∈ x, nx st m (c + 1) = nx st m i ∧ τ.a sX 0 = lim c) ∧
      (∀ j < i, ∀ c ∈ x, nx st m (c + 1) = nx st m (j + 1) →
        τ.a aMK (ord j) = if Keeps par (lim c) j then 1 else 0))
    (by
      refine ⟨⟨by funext j; simp [h1], by funext j; simp [h2], by funext j; simp [h3],
        by funext j; simp [h4], by funext j; simp, by funext j; simp⟩,
        ⟨K, le_rfl, x, ?_, ?_, List.Subset.refl _⟩, Or.inl rfl, by simp⟩
      · rw [nx_start hm hs0]; simp
      · rw [nx_start hm hs0]; exact hx)
    (by
      rintro i hi τ hτ ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨n, hn, suf, b1, b2, b3⟩, b4, b5⟩
      -- the local choice in force at the place `i`
      obtain ⟨c, hc, hc1, hc2, n', hn', suf', d1, d2, d3⟩ : ∃ c ∈ x,
          nx st m (c + 1) = nx st m (i + 1) ∧
          (exec m w markBody τ).a sX 0 = lim c ∧ ∃ n' ≤ K, ∃ suf',
          (exec m w markBody τ).a sQ 0 = n' * (m + 1) + nx st m (i + 1) ∧
          (Q (nx st m (i + 1)))[n']? = some suf' ∧ suf' ⊆ x := by
        by_cases hs : st i = 0
        · have g1 : (exec m w markBody τ).a sX 0 = τ.a sX 0 := by
            by_cases c1 : par i = 0 <;> by_cases c2 : τ.a sX 0 - i = 0 <;>
            simp [markBody, exec, Opd.ev, hτ, a1, a3, hs, c1, c2]
          have g2 : (exec m w markBody τ).a sQ 0 = τ.a sQ 0 := by
            by_cases c1 : par i = 0 <;> by_cases c2 : τ.a sX 0 - i = 0 <;>
            simp [markBody, exec, Opd.ev, hτ, a1, a3, hs, c1, c2]
          have hi0 : i ≠ 0 := by rintro rfl; exact hs0 hs
          obtain ⟨c, hc, hc1, hc2⟩ := b4.resolve_left hi0
          rw [nx_step hi hs] at b1 b2 hc1
          exact ⟨c, hc, hc1, by rw [g1, hc2], n, hn, suf, by rw [g2, b1], b2, b3⟩
        · rw [nx_start hi hs] at b1 b2
          obtain ⟨c, l, rfl, q1, q2, -, -⟩ := (hQ.mem i hi hs suf).1 (List.mem_of_getElem? b2)
          obtain ⟨r1, n', hn', r2, r3⟩ := h.trp i hi hs n (by omega) c l b2
          have g1 : (exec m w markBody τ).a sX 0 = lim c := by
            by_cases c1 : par i = 0 <;> by_cases c2 : lim c - i = 0 <;>
            simp [markBody, exec, Opd.ev, hτ, a1, a2, a3, a5, a6, hs, c1, c2, b1, r1]
          have g2 : (exec m w markBody τ).a sQ 0 = σ.a aTP (n * (m + 1) + i) := by
            by_cases c1 : par i = 0 <;> by_cases c2 : lim c - i = 0 <;>
            simp [markBody, exec, Opd.ev, hτ, a1, a2, a3, a5, a6, hs, c1, c2, b1, r1]
          exact ⟨c, b3 (by simp), nx_block hi q1 q2, g1, n', by omega, l, by rw [g2, r2], r3,
            fun y hy => b3 (by simp [hy])⟩
      have g3 : ∀ y, (exec m w markBody τ).a aMK y =
          if y = ord i then (if Keeps par ((exec m w markBody τ).a sX 0) i then 1 else 0)
          else τ.a aMK y := by
        intro y
        by_cases hs : st i = 0
        · have g1 : (exec m w markBody τ).a sX 0 = τ.a sX 0 := by
            by_cases c1 : par i = 0 <;> by_cases c2 : τ.a sX 0 - i = 0 <;>
            simp [markBody, exec, Opd.ev, hτ, a1, a3, hs, c1, c2]
          rw [g1]
          have c3 : i < τ.a sX 0 ↔ ¬ (τ.a sX 0 - i = 0) := by omega
          by_cases c1 : par i = 0 <;> by_cases c2 : τ.a sX 0 - i = 0 <;>
          simp [markBody, exec, Opd.ev, hτ, a1, a3, a4, hs, c1, c2, Keeps, c3]
        · have g1 : (exec m w markBody τ).a sX 0 = lim (σ.a aTR (τ.a sQ 0)) := by
            by_cases c1 : par i = 0 <;> by_cases c2 : lim (σ.a aTR (τ.a sQ 0)) - i = 0 <;>
            simp [markBody, exec, Opd.ev, hτ, a1, a2, a3, a5, a6, hs, c1, c2]
          rw [g1]
          have c3 : i < lim (σ.a aTR (τ.a sQ 0)) ↔ ¬ (lim (σ.a aTR (τ.a sQ 0)) - i = 0) := by omega
          by_cases c1 : par i = 0 <;> by_cases c2 : lim (σ.a aTR (τ.a sQ 0)) - i = 0 <;>
          simp [markBody, exec, Opd.ev, hτ, a1, a2, a3, a4, a5, a6, hs, c1, c2, Keeps, c3]
      set τ' := exec m w markBody τ with hτ'
      have f : ∀ g, g ≠ sI → (τ'.sa sI 0 (i + 1)).a g = τ'.a g := fun g hg => St.sa_ne _ _ _ hg
      rw [f _ (show aSTA ≠ sI by decide), f _ (show aLIM ≠ sI by decide),
        f _ (show aPAR ≠ sI by decide), f _ (show aORD ≠ sI by decide),
        f _ (show aTR ≠ sI by decide), f _ (show aTP ≠ sI by decide),
        f _ (show sQ ≠ sI by decide), f _ (show sX ≠ sI by decide), f _ (show aMK ≠ sI by decide)]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨n', hn', suf', d1, d2, d3⟩, Or.inr ⟨c, hc, hc1, hc2⟩, ?_⟩
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a1]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a2]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a3]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a4]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a5]
      · rw [hτ', exec_frame _ _ _ _ _ (by decide), a6]
      intro j hj d hd hdj
      rw [g3]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h6 | h6
      · rw [ite_eq_right (fun h7 => by have := hord j (by omega) i hi h7; omega)]
        exact b5 j h6 d hd hdj
      · subst h6
        rw [ite_eq_left rfl, hc2, hQ.same (Nat.zero_le m) hx0 hd hc (hdj.trans hc1.symm)])
  rw [← e] at key
  exact key.2.2.2

end

private theorem prnt_spec {m : ℕ} {w : ℕ → ℝ} {σ : St} :
    (exec m w prnt σ).o =
      (((List.range m).filter fun i => decide (σ.a aMK i ≠ 0)).map some).reverse ++ σ.o := by
  have key := exec_loop (m := m) (w := w) (x := sI)
    (s := .get sG aMK (.v sI) ;; .ite sG (.out (.v sI)) .skip) (by decide) σ
    (fun i τ => τ.a aMK = σ.a aMK ∧ τ.o =
      (((List.range i).filter fun i => decide (σ.a aMK i ≠ 0)).map some).reverse ++ σ.o)
    ⟨by funext j; simp, by simp⟩
    (by
      rintro i hi τ hτ ⟨a1, a2⟩
      refine ⟨by rw [St.sa_ne _ _ _ (by decide), exec_frame _ _ _ _ _ (by decide), a1], ?_⟩
      rw [List.range_succ, List.filter_append]
      by_cases h : σ.a aMK i = 0 <;> simp [exec, Opd.ev, hτ, a1, a2, h])
  exact key.2

/-- The arrays fixed by the preprocessing, and the tables after `K` rounds. -/
private structure Ready (m : ℕ) (st vld lim par ord : ℕ → ℕ) (val : ℕ → ℝ) (Q : ℕ → List (List ℕ))
    (K : ℕ) (σ : St) : Prop where
  h1 : σ.a aSTA = st
  h2 : σ.a aVLD = vld
  h3 : σ.a aLIM = lim
  h4 : σ.a aPAR = par
  h5 : σ.a aORD = ord
  h6 : σ.r rVAL = val
  h7 : σ.a sB 0 = K * (m + 1)
  h8 : σ.a sZ 0 = m + 1
  tab : Tab m st vld val Q (fun _ => K) (σ.r rTV) (σ.a aTR) (σ.a aTP) (σ.a aPT)

/-- The arcs printed for the selection `x`, given their marks. -/
private def IsPrinted (m : ℕ) (st lim par ord : ℕ → ℕ) (x : List ℕ) (l : List ℕ) : Prop :=
  ∃ mk : ℕ → ℕ, l = (List.range m).filter (fun i => decide (mk i ≠ 0)) ∧
    ∀ j < m, ∀ c ∈ x, nx st m (c + 1) = nx st m (j + 1) →
      (mk (ord j) ≠ 0 ↔ Keeps par (lim c) j)

private theorem round_spec {m : ℕ} {w : ℕ → ℝ} {st vld lim par ord : ℕ → ℕ} {val : ℕ → ℝ}
    {Q : ℕ → List (List ℕ)} {K : ℕ} {σ : St} (h : Ready m st vld lim par ord val Q K σ)
    (hs0 : st 0 ≠ 0) (hm : 0 < m)
    (hord : ∀ i < m, ∀ j < m, ord i = ord j → i = j)
    (hQ : Enum m st vld val Q) (hv : ∀ c, vld c ≠ 0 → 0 < val c)
    (hne : ∀ p < m, st p ≠ 0 → ∃ c, p ≤ c ∧ c < nx st m (p + 1) ∧ vld c ≠ 0) :
    Ready m st vld lim par ord val Q (K + 1) ((exec m w rnd σ).so none) ∧
    ∀ x, (Q 0)[K]? = some x → ∃ l, IsPrinted m st lim par ord x l ∧
      ((exec m w rnd σ).so none).o = none :: ((l.map some).reverse ++ σ.o) := by
  classical
  set σ1 := exec m w merge σ with hσ1
  set σ2 := exec m w mark σ1 with hσ2
  set σ3 := exec m w prnt σ2 with hσ3
  have e : exec m w rnd σ = σ3.sa sB 0 (σ3.a sB 0 + σ3.a sZ 0) := rfl
  have t1 := merge_spec (w := w) h.h1 h.h2 h.h6 h.h7 h.h8 hQ hv hne h.tab
  rw [← hσ1] at t1
  have f1 : ∀ g, g ∉ wr merge → σ1.a g = σ.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have f2 : ∀ g, g ∉ wr mark → σ2.a g = σ1.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have f3 : ∀ g, g ∉ wr prnt → σ3.a g = σ2.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have r1 : σ1.r rVAL = σ.r rVAL := exec_frameR _ _ _ _ _ (by decide)
  have r2 : σ2.r = σ1.r := by funext g; exact exec_frameR _ _ _ _ _ (by simp [mark, wrR])
  have r3 : σ3.r = σ2.r := by funext g; exact exec_frameR _ _ _ _ _ (by simp [prnt, wrR])
  have o1 : σ1.o = σ.o := exec_quiet _ _ _ _ (by decide)
  have o2 : σ2.o = σ1.o := exec_quiet _ _ _ _ (by decide)
  constructor
  · rw [e]
    constructor
    · rw [St.so_a, St.sa_ne _ _ _ (by decide), f3 _ (by decide), f2 _ (by decide),
        f1 _ (by decide), h.h1]
    · rw [St.so_a, St.sa_ne _ _ _ (by decide), f3 _ (by decide), f2 _ (by decide),
        f1 _ (by decide), h.h2]
    · rw [St.so_a, St.sa_ne _ _ _ (by decide), f3 _ (by decide), f2 _ (by decide),
        f1 _ (by decide), h.h3]
    · rw [St.so_a, St.sa_ne _ _ _ (by decide), f3 _ (by decide), f2 _ (by decide),
        f1 _ (by decide), h.h4]
    · rw [St.so_a, St.sa_ne _ _ _ (by decide), f3 _ (by decide), f2 _ (by decide),
        f1 _ (by decide), h.h5]
    · rw [St.so_r, St.sa_r, r3, r2, r1, h.h6]
    · rw [St.so_a, f3 _ (by decide), f2 _ (by decide), f1 _ (by decide), h.h7,
        f3 _ (by decide), f2 _ (by decide), f1 _ (by decide), h.h8]
      simp; ring
    · rw [St.so_a, St.sa_ne _ _ _ (by decide), f3 _ (by decide), f2 _ (by decide),
        f1 _ (by decide), h.h8]
    · rw [St.so_a, St.so_r, St.sa_r, r3, r2, St.sa_ne _ _ _ (by decide),
        St.sa_ne _ _ _ (by decide), St.sa_ne _ _ _ (by decide), f3 _ (by decide),
        f2 _ (by decide), f3 _ (by decide), f2 _ (by decide), f3 _ (by decide), f2 _ (by decide)]
      exact t1
  · intro x hx
    refine ⟨_, ⟨σ2.a aMK, rfl, ?_⟩, ?_⟩
    · intro j hj c hc hcj
      have := mark_spec (w := w) (σ := σ1) (lim := lim) (par := par) (ord := ord) (K := K)
        (by rw [f1 _ (by decide), h.h1]) (by rw [f1 _ (by decide), h.h3])
        (by rw [f1 _ (by decide), h.h4]) (by rw [f1 _ (by decide), h.h5])
        (by rw [f1 _ (by decide), h.h7]) hs0 hm hord hQ t1 hx j hj c hc hcj
      rw [← hσ2] at this
      rw [this]
      split_ifs with hk <;> simp [hk]
    · rw [St.so_o, e, St.sa_o, hσ3, prnt_spec, o2, o1]

/-! ### Support trees and admissible arc sets -/

section
variable {n m x : ℕ} {a : Fin m → Fin n × Fin n} {r : Fin n} {label : Fin x → Fin n}

private theorem net_adj {u v : Fin n} : (networkGraph a).Adj u v ↔ ∃ i, a i = (u, v) := by
  simp [networkGraph, arcGraph]

private theorem net_out (h : IsBinaryNetwork a r label) (v : Fin n) : outdegree a v ≤ 2 := by
  obtain ⟨-, -, -, hr, -, -, -, hi⟩ := h
  by_cases h1 : v = r
  · subst h1; omega
  by_cases h2 : v ∈ (networkGraph a).leaves
  · rw [Digraph.mem_leaves] at h2
    have : outdegree a v = 0 := by
      rw [outdegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      exact h2 (a i).2 (net_adj.2 ⟨i, by rw [← hi]⟩)
    omega
  · rcases hi v h1 h2 with h3 | h3 <;> omega

private theorem net_root (h : IsBinaryNetwork a r label) (i : Fin m) : (a i).2 ≠ r := by
  intro hc
  have h1 : r ∈ (networkGraph a).roots := by rw [h.2.2.1]; simp
  rw [Digraph.mem_roots] at h1
  exact h1 (a i).1 (net_adj.2 ⟨i, by rw [← hc]⟩)

private theorem net_in (h : IsBinaryNetwork a r label) (v : Fin n) :
    (Finset.univ.filter fun i => (a i).2 = v).card ≤ 2 := by
  have h0 : ((networkGraph a).parentsOf v).card ≤ 2 := by
    by_cases h1 : v = r
    · have : (networkGraph a).parentsOf v = ∅ := by
        ext u
        simp only [Digraph.mem_parentsOf, Finset.notMem_empty, iff_false, net_adj]
        rintro ⟨i, hi⟩
        exact net_root h i (by rw [hi, h1])
      rw [this]; simp
    by_cases h2 : v ∈ (networkGraph a).leaves
    · have := h.2.2.2.2.2.2.1 v h2; omega
    · rcases h.2.2.2.2.2.2.2 v h1 h2 with h3 | h3 <;> omega
  refine le_trans (Finset.card_le_card_of_injOn (fun i => (a i).1) ?_ ?_) h0
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    simp only [Finset.mem_coe, Digraph.mem_parentsOf, net_adj]
    exact ⟨i, by rw [← hi]⟩
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact h.1 (Prod.ext hij (hi.trans hj.symm))

private theorem two_of_card {f : Fin m → Fin n}
    (h : ∀ v, (Finset.univ.filter fun i => f i = v).card ≤ 2)
    {i j k : Fin m} (hij : f i = f j) (hjk : f j = f k) : i = j ∨ j = k ∨ i = k := by
  by_contra hc
  push Not at hc
  have h1 : ({i, j, k} : Finset (Fin m)).card = 3 := Finset.card_eq_three.2
    ⟨i, j, k, hc.1, hc.2.2, hc.2.1, rfl⟩
  have h2 : ({i, j, k} : Finset (Fin m)) ⊆ Finset.univ.filter fun l => f l = f k := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [hij, hjk]
  have := (Finset.card_le_card h2).trans (h (f k))
  omega

private theorem net_two (h : IsBinaryNetwork a r label) : ∀ b < 2, Two m (words a r) b := by
  intro b hb i hi j hj k hk hij hjk
  have e1 := words_eq a r ⟨i, hi⟩
  have e2 := words_eq a r ⟨j, hj⟩
  have e3 := words_eq a r ⟨k, hk⟩
  interval_cases b
  · simp only [add_zero] at hij hjk
    rw [e1.1, e2.1] at hij
    rw [e2.1, e3.1] at hjk
    have := two_of_card (f := fun i => (a i).1) (net_out h) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      (k := ⟨k, hk⟩) (Fin.ext hij) (Fin.ext hjk)
    simpa using this
  · rw [e1.2, e2.2] at hij
    rw [e2.2, e3.2] at hjk
    have := two_of_card (f := fun i => (a i).2) (net_in h) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      (k := ⟨k, hk⟩) (Fin.ext hij) (Fin.ext hjk)
    simpa using this

private theorem net_links (h : IsBinaryNetwork a r label) {pr : ℕ → ℕ}
    (hp : PartOK m (words a r) pr) :
    Links m pr where
  lt b hb i q hq := by
    obtain ⟨h1, h2, h3, -⟩ := hp.some b hb i q hq
    exact ⟨h1, h2, h3⟩
  symm b hb i q hq := by
    obtain ⟨h1, h2, h3, h4⟩ := hp.some b hb i q hq
    rcases hq' : pr (2 * q + b) with _ | j
    · exact absurd (hp.none b hb q h2 hq' i h1 h4.symm).symm h3
    · obtain ⟨-, h6, h7, h8⟩ := hp.some b hb q j hq'
      rcases net_two h b hb i h1 q h2 j h6 h4.symm h8.symm with h9 | h9 | h9 <;> omega
  ne i q h1 h2 := by
    obtain ⟨h3, h4, h5, h6⟩ := hp.some 0 (by omega) i q h1
    obtain ⟨-, -, -, h7⟩ := hp.some 1 (by omega) i q h2
    have e1 := words_eq a r ⟨i, h3⟩
    have e2 := words_eq a r ⟨q, h4⟩
    simp only [add_zero] at h6
    rw [e1.1, e2.1] at h6
    rw [e1.2, e2.2] at h7
    have := h.1 (Prod.ext (Fin.ext h6) (Fin.ext h7))
    exact h5 (by simpa using this)

/-- Admissible arc sets, in terms of the partner table. -/
private structure AdmP (m : ℕ) (pr : ℕ → ℕ) (S : ℕ → Prop) : Prop where
  t0 : ∀ i < m, pr (2 * i) = 0 → S i
  t1 : ∀ i < m, ∀ j, pr (2 * i) = j + 1 → S i ∨ S j
  h0 : ∀ i < m, pr (2 * i + 1) = 0 → S i
  h1 : ∀ i < m, ∀ j, pr (2 * i + 1) = j + 1 → (S i ↔ ¬ S j)

/-- Membership of a natural number in a set of arcs. -/
private def InS (S : Finset (Fin m)) (i : ℕ) : Prop := ∃ h : i < m, ⟨i, h⟩ ∈ S

private theorem inS_val {S : Finset (Fin m)} {i : Fin m} : InS S i ↔ i ∈ S :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

private theorem same_tail (h : IsBinaryNetwork a r label) {pr : ℕ → ℕ}
    (hp : PartOK m (words a r) pr)
    {i j : Fin m} (hij : (a j).1 = (a i).1) : j = i ∨ pr (2 * i) = j + 1 := by
  have e1 := (words_eq a r i).1
  have e2 := (words_eq a r j).1
  rcases hq : pr (2 * (i : ℕ)) with _ | q
  · left
    exact Fin.ext (hp.none 0 (by omega) i i.2 hq j j.2 (by simp only [add_zero, e1, e2, hij]))
  · obtain ⟨-, h2, h3, h4⟩ := hp.some 0 (by omega) i q hq
    simp only [add_zero] at h4
    rcases net_two h 0 (by omega) i i.2 q h2 j j.2 h4.symm
      (by simp only [add_zero, h4, e1, e2, hij]) with h5 | h5 | h5
    · omega
    · right; omega
    · left; exact Fin.ext h5.symm

private theorem same_head (h : IsBinaryNetwork a r label) {pr : ℕ → ℕ}
    (hp : PartOK m (words a r) pr)
    {i j : Fin m} (hij : (a j).2 = (a i).2) : j = i ∨ pr (2 * i + 1) = j + 1 := by
  have e1 := (words_eq a r i).2
  have e2 := (words_eq a r j).2
  rcases hq : pr (2 * (i : ℕ) + 1) with _ | q
  · left
    exact Fin.ext (hp.none 1 (by omega) i i.2 hq j j.2 (by simp only [e1, e2, hij]))
  · obtain ⟨-, h2, h3, h4⟩ := hp.some 1 (by omega) i q hq
    rcases net_two h 1 (by omega) i i.2 q h2 j j.2 h4.symm
      (by simp only [h4, e1, e2, hij]) with h5 | h5 | h5
    · omega
    · right; omega
    · left; exact Fin.ext h5.symm

private theorem partner_tail {pr : ℕ → ℕ} (hp : PartOK m (words a r) pr) {i : Fin m} {q : ℕ}
    (hq : pr (2 * i) = q + 1) : ∃ h : q < m, (a ⟨q, h⟩).1 = (a i).1 := by
  obtain ⟨-, h2, -, h4⟩ := hp.some 0 (by omega) i q hq
  refine ⟨h2, Fin.ext ?_⟩
  simp only [add_zero] at h4
  rw [← (words_eq a r i).1, ← h4, ← (words_eq a r ⟨q, h2⟩).1]

private theorem partner_head {pr : ℕ → ℕ} (hp : PartOK m (words a r) pr) {i : Fin m} {q : ℕ}
    (hq : pr (2 * i + 1) = q + 1) : ∃ h : q < m, q ≠ i ∧ (a ⟨q, h⟩).2 = (a i).2 := by
  obtain ⟨-, h2, h3, h4⟩ := hp.some 1 (by omega) i q hq
  refine ⟨h2, h3, Fin.ext ?_⟩
  rw [← (words_eq a r i).2, ← h4, ← (words_eq a r ⟨q, h2⟩).2]

/-- Support trees are the admissible arc sets. -/
private theorem support_iff (h : IsBinaryNetwork a r label) {pr : ℕ → ℕ}
    (hp : PartOK m (words a r) pr) (S : Finset (Fin m)) :
    IsSupportTree a r S ↔ AdmP m pr (InS S) := by
  have hadj : ∀ u v, (arcGraph a S).Adj u v ↔ ∃ i ∈ S, a i = (u, v) := fun _ _ => Iff.rfl
  constructor
  · rintro ⟨⟨-, -, htree, -⟩, hleaf⟩
    have tail : ∀ i : Fin m, ∃ j ∈ S, (a j).1 = (a i).1 := by
      intro i
      by_contra hc
      push Not at hc
      have h1 : (a i).1 ∈ (arcGraph a S).leaves := by
        rw [Digraph.mem_leaves]
        rintro w ⟨j, hj, hjw⟩
        exact hc j hj (by rw [hjw])
      rw [hleaf, Digraph.mem_leaves] at h1
      exact h1 (a i).2 (net_adj.2 ⟨i, rfl⟩)
    have head : ∀ i : Fin m, ∃ j ∈ S, (a j).2 = (a i).2 ∧ ∀ k ∈ S, (a k).2 = (a i).2 → k = j := by
      intro i
      obtain ⟨u, ⟨j, hj, hju⟩, huniq⟩ := htree (a i).2 (net_root h i)
      refine ⟨j, hj, by rw [hju], fun k hk hki => ?_⟩
      have := huniq (a k).1 ⟨k, hk, by rw [← hki]⟩
      exact h.1 (by rw [hju, ← this, ← hki])
    constructor
    · intro i hi hq
      obtain ⟨j, hj, hji⟩ := tail ⟨i, hi⟩
      rcases same_tail h hp hji with h1 | h1
      · exact ⟨hi, h1 ▸ hj⟩
      · simp only [hq] at h1; omega
    · intro i hi q hq
      obtain ⟨j, hj, hji⟩ := tail ⟨i, hi⟩
      rcases same_tail h hp hji with h1 | h1
      · exact Or.inl ⟨hi, h1 ▸ hj⟩
      · simp only [hq] at h1
        right
        rw [show q = j by omega]; exact inS_val.2 hj
    · intro i hi hq
      obtain ⟨j, hj, hji, -⟩ := head ⟨i, hi⟩
      rcases same_head h hp hji with h1 | h1
      · exact ⟨hi, h1 ▸ hj⟩
      · simp only [hq] at h1; omega
    · intro i hi q hq
      obtain ⟨hqm, hqi, hqh⟩ := partner_head hp (i := ⟨i, hi⟩) hq
      obtain ⟨j, hj, hji, huniq⟩ := head ⟨i, hi⟩
      constructor
      · rintro ⟨_, h1⟩ ⟨_, h2⟩
        have := (huniq _ h1 rfl).trans (huniq _ h2 hqh).symm
        exact hqi (by simpa using congrArg Fin.val this.symm)
      · intro h1
        rcases same_head h hp hji with h2 | h2
        · exact ⟨hi, h2 ▸ hj⟩
        · simp only [hq] at h2
          exact absurd (by rw [show q = j by omega]; exact inS_val.2 hj) h1
  · intro hS
    have tail : ∀ i : Fin m, ∃ j ∈ S, (a j).1 = (a i).1 := by
      intro i
      rcases hq : pr (2 * (i : ℕ)) with _ | q
      · exact ⟨i, inS_val.1 (hS.t0 i i.2 hq), rfl⟩
      · obtain ⟨hqm, hqt⟩ := partner_tail hp hq
        rcases hS.t1 i i.2 q hq with h1 | h1
        · exact ⟨i, inS_val.1 h1, rfl⟩
        · exact ⟨⟨q, hqm⟩, h1.2, hqt⟩
    have head : ∀ i : Fin m, ∃ j ∈ S, (a j).2 = (a i).2 ∧ ∀ k ∈ S, (a k).2 = (a i).2 → k = j := by
      intro i
      rcases hq : pr (2 * (i : ℕ) + 1) with _ | q
      · refine ⟨i, inS_val.1 (hS.h0 i i.2 hq), rfl, fun k _ hk => ?_⟩
        rcases same_head h hp hk with h1 | h1
        · exact h1
        · rw [hq] at h1; omega
      · obtain ⟨hqm, hqi, hqh⟩ := partner_head hp hq
        have h2 := hS.h1 i i.2 q hq
        by_cases h1 : i ∈ S
        · refine ⟨i, h1, rfl, fun k hk hki => ?_⟩
          rcases same_head h hp hki with h3 | h3
          · exact h3
          · rw [hq] at h3
            exact absurd (by rw [show q = k by omega]; exact inS_val.2 hk) (h2.1 (inS_val.2 h1))
        · have h3 : InS S q := by
            by_contra hc; exact h1 (inS_val.1 (h2.2 hc))
          refine ⟨⟨q, hqm⟩, h3.2, hqh, fun k hk hki => ?_⟩
          rcases same_head h hp hki with h4 | h4
          · exact absurd (h4 ▸ hk) h1
          · rw [hq] at h4; exact Fin.ext (by simp only; omega)
    constructor
    · rw [Digraph.isRootedTree_iff]
      have hpar : ∀ v, v ≠ r → ∃ i, (a i).2 = v := by
        intro v hv
        by_contra hc
        push Not at hc
        have : v ∈ (networkGraph a).roots := by
          rw [Digraph.mem_roots]
          intro u hu
          obtain ⟨i, hi⟩ := net_adj.1 hu
          exact hc i (by rw [hi])
        rw [h.2.2.1] at this
        exact hv (by simpa using this)
      have hex : ∀ v, v ≠ r → ∃ j ∈ S, (a j).2 = v ∧ ∀ k ∈ S, (a k).2 = v → k = j := by
        intro v hv
        obtain ⟨i, rfl⟩ := hpar v hv
        exact head i
      refine ⟨?_, ?_, ?_⟩
      · rintro u ⟨i, -, hi⟩
        exact net_root h i (by rw [hi])
      · intro v hv
        obtain ⟨j, hj, hjv, huniq⟩ := hex v hv
        refine ⟨(a j).1, ⟨j, hj, by rw [← hjv]⟩, ?_⟩
        rintro u ⟨k, hk, hku⟩
        rw [← huniq k hk (by rw [hku]), hku]
      · intro v
        have hwf := Digraph.isAcyclic_iff_wellFounded.1 h.2.1
        induction v using hwf.induction with
        | _ v ih =>
          by_cases hv : v = r
          · rw [hv]
          · obtain ⟨j, hj, hjv, -⟩ := hex v hv
            have h1 : (arcGraph a S).Adj (a j).1 v := ⟨j, hj, by rw [← hjv]⟩
            exact (ih _ (net_adj.2 ⟨j, by rw [← hjv]⟩)).tail h1
    · ext v
      rw [Digraph.mem_leaves, Digraph.mem_leaves]
      constructor
      · intro h1 w hw
        obtain ⟨i, hi⟩ := net_adj.1 hw
        obtain ⟨j, hj, hji⟩ := tail i
        have h2 : (a j).1 = v := by rw [hji, hi]
        exact h1 (a j).2 ⟨j, hj, by rw [← h2]⟩
      · rintro h1 w ⟨i, -, hi⟩
        exact h1 w (net_adj.2 ⟨i, hi⟩)

/-- Every support tree contains at least half of the arcs. -/
private theorem support_card (h : IsBinaryNetwork a r label) {S : Finset (Fin m)}
    (hS : IsSupportTree a r S) : m ≤ 2 * S.card := by
  have h1 : (Finset.univ \ S).card ≤ S.card := by
    have hex : ∀ i : Fin m, ∃ j ∈ S, (a j).2 = (a i).2 := by
      intro i
      obtain ⟨u, ⟨j, hj, hju⟩, -⟩ := hS.1.2.2.1 (a i).2 (net_root h i)
      exact ⟨j, hj, by rw [hju]⟩
    choose f hf hf' using hex
    refine Finset.card_le_card_of_injOn f (fun i _ => hf i) ?_
    intro i hi j hj hij
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Finset.mem_coe,
      true_and] at hi hj
    have hi2 : i ≠ f i := by rintro hc; exact hi (hc ▸ hf i)
    have hj2 : j ≠ f i := by rintro hc; exact hj (by rw [hc]; exact hf i)
    rcases two_of_card (f := fun i => (a i).2) (net_in h) (i := i) (j := f i) (k := j)
      (hf' i).symm (by rw [hij]; exact hf' j) with h2 | h2 | h2
    · exact absurd h2 hi2
    · exact absurd h2.symm hj2
    · exact h2
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

private theorem net_pos (h : IsBinaryNetwork a r label) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have : outdegree a r = 0 := by simp [outdegree]
    have := h.2.2.2.1
    omega
  · exact h0

end

/-! ### Places of a trail -/

/-- The trail `L` occupies the places from `s` on. -/
private structure Block (m : ℕ) (st ord : ℕ → ℕ) (s : ℕ) (L : List ℕ) : Prop where
  pos : 0 < L.length
  le : s + L.length ≤ m
  first : st s ≠ 0
  mid : ∀ i, 0 < i → i < L.length → st (s + i) = 0
  stop : s + L.length < m → st (s + L.length) ≠ 0
  ord : ∀ i (h : i < L.length), ord (s + i) = L[i]

private theorem flags_append (T U : List (List ℕ)) : flags (T ++ U) = flags T ++ flags U := by
  simp [flags]

private theorem block_of {T : List (List ℕ)} (hne : ∀ L ∈ T, L ≠ []) {m : ℕ} {st ord : ℕ → ℕ}
    (hm : T.flatten.length = m) (hst : ∀ p, st p = (flags T).getD p 0)
    (hord : ∀ p < m, T.flatten[p]? = some (ord p)) {D E : List (List ℕ)} {L : List ℕ}
    (hT : T = D ++ L :: E) : Block m st ord D.flatten.length L := by
  have hL : 0 < L.length := List.length_pos_of_ne_nil (hne L (by simp [hT]))
  have hD : (flags D).length = D.flatten.length :=
    flags_length fun M hM => hne M (by simp [hT, hM])
  have hfl : T.flatten = D.flatten ++ (L ++ E.flatten) := by simp [hT]
  have hlen : D.flatten.length + (L.length + E.flatten.length) = m := by
    rw [← hm, hfl, List.length_append, List.length_append]
  have hfg : flags T = flags D ++ (1 :: (List.replicate (L.length - 1) 0 ++ flags E)) := by
    rw [hT, flags_append]
    simp [flags]
  have hget : ∀ i, st (D.flatten.length + i) =
      (1 :: (List.replicate (L.length - 1) 0 ++ flags E)).getD i 0 := by
    intro i
    rw [hst, hfg, List.getD_append_right _ _ _ _ (by omega), hD]
    congr 1; omega
  constructor
  · exact hL
  · omega
  · have := hget 0
    rw [add_zero] at this
    rw [this]; simp
  · intro i h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [hget, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  · intro h1
    obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
    rw [hget, hk, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp)]
    cases E with
    | nil => rw [List.flatten_nil, List.length_nil] at hlen; omega
    | cons M E => simp [flags]
  · intro i h1
    have := hord (D.flatten.length + i) (by omega)
    rw [hfl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left h1, List.getElem?_eq_getElem h1] at this
    exact (Option.some.inj this).symm

private theorem split_at : ∀ {T : List (List ℕ)} {j : ℕ}, j < T.flatten.length →
    ∃ D L E, T = D ++ L :: E ∧ D.flatten.length ≤ j ∧ j < D.flatten.length + L.length := by
  intro T
  induction T with
  | nil => intro j h; simp at h
  | cons M T ih =>
    intro j h
    rw [List.flatten_cons, List.length_append] at h
    rcases Nat.lt_or_ge j M.length with h1 | h1
    · exact ⟨[], M, T, rfl, by simp, by simpa using h1⟩
    · obtain ⟨D, L, E, h2, h3, h4⟩ := ih (j := j - M.length) (by omega)
      refine ⟨M :: D, L, E, by rw [h2]; rfl, ?_, ?_⟩ <;>
        rw [List.flatten_cons, List.length_append] <;> omega

section
variable {m : ℕ} {st ord : ℕ → ℕ} {s : ℕ} {L : List ℕ}

private theorem Block.lt (h : Block m st ord s L) : s < m := by have := h.pos; have := h.le; omega

private theorem Block.nx (h : Block m st ord s L) : nx st m (s + 1) = s + L.length := by
  refine nx_unique (by have := h.pos; omega) h.le h.stop fun q h1 h2 => ?_
  have := h.mid (q - s) (by omega) (by omega)
  rwa [show s + (q - s) = q by omega] at this

private theorem Block.par (h : Block m st ord s L) : ∀ i < L.length,
    parF st (s + i) = if i % 2 = 0 then 1 else 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    cases s with
    | zero => rfl
    | succ s =>
      change parF st (s + 1) = _
      rw [parF, ite_eq_right h.first]; rfl
  | succ i ih =>
    intro hi
    change parF st (s + i + 1) = _
    rw [parF, ite_eq_left (show st (s + i + 1) = 0 from h.mid (i + 1) (by omega) hi), ih (by omega)]
    split_ifs <;> omega

private theorem Block.last (h : Block m st ord s L) {i : ℕ} (hi : i < L.length) :
    Last m st (s + i) ↔ i + 1 = L.length := by
  have := h.le
  constructor
  · rintro (h1 | h1)
    · omega
    · by_contra hc
      exact h1 (h.mid (i + 1) (by omega) (by omega))
  · intro h1
    by_cases h2 : s + L.length < m
    · right
      have := h.stop h2
      rwa [show s + i + 1 = s + L.length by omega]
    · left; omega

/-- The factor of an arc in a product over a set of places. -/
private noncomputable def fac (W : ℕ → ℝ) (s : ℕ) (P : ℕ → Prop) (k : ℕ) : ℝ := by
  classical exact if P k then W (s + k) else 1

private theorem fac_congr {W : ℕ → ℝ} {s k : ℕ} {P R : ℕ → Prop} (h : P k ↔ R k) :
    fac W s P k = fac W s R k := by
  by_cases hR : R k
  · simp [fac, hR, h.2 hR]
  · simp [fac, hR, mt h.1 hR]

private theorem prod_down {W f : ℕ → ℝ} {s N : ℕ} {P : ℕ → Prop}
    (h : ∀ i < N, f (s + i) = fac W s P i * if i + 1 = N then 1 else f (s + i + 1)) :
    ∀ k i, N - i = k → i < N → f (s + i) = ∏ j ∈ Finset.Ico i N, fac W s P j := by
  intro k
  induction k with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    intro i h1 h2
    rw [h i h2, Finset.prod_eq_prod_Ico_succ_bot h2]
    congr 1
    split_ifs with h3
    · rw [h3]; simp
    · exact ih (i + 1) (by omega) (by omega)

variable {ev : ℕ → ℕ} {W so se : ℕ → ℝ}

private theorem Block.suf (h : Block m st ord s L)
    (hs : ∀ p < m, SufOK m st (parF st) ev W so se p) :
    (∀ i < L.length, so (s + i) = ∏ j ∈ Finset.Ico i L.length, fac W s (fun k => k % 2 = 0) j) ∧
    (∀ i < L.length, se (s + i) = ∏ j ∈ Finset.Ico i L.length, fac W s (fun k => k % 2 ≠ 0) j) ∧
    ∀ i < L.length, ev (s + i) = (L.length - i) % 2 := by
  classical
  have hle := h.le
  have hl : ∀ i < L.length, (if Last m st (s + i) then 1 else so (s + i + 1)) =
      if i + 1 = L.length then 1 else so (s + i + 1) := fun i hi => by simp only [h.last hi]
  have hl' : ∀ i < L.length, (if Last m st (s + i) then 1 else se (s + i + 1)) =
      if i + 1 = L.length then 1 else se (s + i + 1) := fun i hi => by simp only [h.last hi]
  refine ⟨fun i hi => prod_down (fun i hi => ?_) _ i rfl hi,
    fun i hi => prod_down (fun i hi => ?_) _ i rfl hi, ?_⟩
  · rw [(hs (s + i) (by omega)).so, h.par i hi, fac]
    split_ifs <;> simp_all [h.last hi]
  · rw [(hs (s + i) (by omega)).se, h.par i hi, fac]
    split_ifs <;> simp_all [h.last hi]
  · have : ∀ k i, L.length - i = k → i < L.length → ev (s + i) = (L.length - i) % 2 := by
      intro k
      induction k with
      | zero => intro i h1 h2; omega
      | succ k ih =>
        intro i h1 h2
        rw [(hs (s + i) (by omega)).ev]
        simp only [h.last h2]
        split_ifs with h3
        · omega
        · rw [show s + i + 1 = s + (i + 1) by omega, ih (i + 1) (by omega) (by omega)]; omega
    exact fun i hi => this _ i rfl hi

private theorem Block.po (h : Block m st ord s L) : ∀ i < L.length,
    poF st (parF st) W (s + i) = ∏ j ∈ Finset.range (i + 1), fac W s (fun k => k % 2 = 0) j := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h1 := h.par 0 hi
    have h2 : poF st (parF st) W s = 1 * if parF st s = 0 then 1 else W s := by
      cases s with
      | zero => rfl
      | succ s => rw [poF, ite_eq_right h.first]
    rw [add_zero] at h1 ⊢
    rw [h2, h1]; simp [fac]
  | succ i ih =>
    intro hi
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have h1 := h.par (i + 1) hi
    change poF st (parF st) W (s + i + 1) = _
    rw [show s + (i + 1) = s + i + 1 by omega] at h1
    rw [poF, ite_eq_left (show st (s + i + 1) = 0 from h.mid (i + 1) (by omega) hi), h1, fac]
    split_ifs <;> simp_all [add_assoc]

private theorem Block.mo (h : Block m st ord s L) {cy : ℕ → ℕ} : ∀ i < L.length,
    moF st ev cy (s + i) = if ev s = 0 ∧ cy s = 0 then 1 else 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    cases s with
    | zero => rfl
    | succ s =>
      change moF st ev cy (s + 1) = _
      rw [moF, ite_eq_right h.first]
  | succ i ih =>
    intro hi
    change moF st ev cy (s + i + 1) = _
    rw [moF, ite_eq_left (show st (s + i + 1) = 0 from h.mid (i + 1) (by omega) hi), ih (by omega)]

/-- The index, within its trail, of a recorded local choice, and the arcs that it keeps. -/
private structure RowAt (s N : ℕ) (cyc : Prop) (lim : ℕ → ℕ) (c : ℕ) : Prop where
  lo : s ≤ c
  hi : c < s + N
  kind : (c = s ∧ (N % 2 = 1 ∨ cyc) ∧ s + N ≤ lim c) ∨ (c = s + 1 ∧ N % 2 = 0 ∧ cyc ∧ lim c = 0) ∨
    ((c - s) % 2 = 0 ∧ N % 2 = 0 ∧ ¬ cyc ∧ lim c = c + 1)

/-- The places kept by the local choice `c`. -/
private def Kept (s : ℕ) (lim : ℕ → ℕ) (c k : ℕ) : Prop := k % 2 = 0 ↔ s + k < lim c

private theorem Block.row (h : Block m st ord s L) {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ}
    (hs : ∀ p < m, SufOK m st (parF st) ev W so se p)
    (hr : ∀ p < m, RowOK m st ev cy (parF st) W so se vld lim val p) {c : ℕ} (h1 : s ≤ c)
    (h2 : c < s + L.length) :
    (vld c ≠ 0 → RowAt s L.length (cy s ≠ 0) lim c ∧
      val c = ∏ k ∈ Finset.range L.length, fac W s (Kept s lim c) k) ∧
    ((c = s ∧ (L.length % 2 = 1 ∨ cy s ≠ 0)) ∨ (c = s + 1 ∧ L.length % 2 = 0 ∧ cy s ≠ 0) ∨
      ((c - s) % 2 = 0 ∧ L.length % 2 = 0 ∧ cy s = 0) → vld c ≠ 0) := by
  classical
  have hle := h.le
  have hpos := h.pos
  obtain ⟨g1, g2, g3⟩ := h.suf hs
  have hr' := hr c (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, c = s + i := ⟨c - s, by omega⟩
  have hi : i < L.length := by omega
  have hsingle : Single st ev cy (s + i) ↔ i = 0 ∧ (L.length % 2 = 1 ∨ cy s ≠ 0) := by
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : i = 0 := by
        by_contra hc; exact h3 (h.mid i (by omega) hi)
      subst h5
      rw [g3 0 hpos] at h4
      simp only [add_zero, Nat.sub_zero] at h4
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h4⟩
      refine ⟨h.first, ?_⟩
      rw [g3 0 hpos]
      simp only [add_zero, Nat.sub_zero]; omega
  have hsecond : Second st ev cy (s + i) ↔ i = 1 ∧ L.length % 2 = 0 ∧ cy s ≠ 0 := by
    constructor
    · rintro ⟨q, hq, h3, h4, h5⟩
      rcases i with _ | i
      · -- the previous trail would have an even number of arcs, ending at `q`
        exfalso
        have h6 : Last m st q := Or.inr (by rw [← hq]; exact h.first)
        have h7 := (hs q (by omega)).ev
        rw [ite_eq_left h6, h4] at h7; omega
      · have h6 : i = 0 := by
          by_contra hc
          exact h3 (by rw [show q = s + i by omega]; exact h.mid i (by omega) (by omega))
        subst h6
        obtain rfl : q = s := by omega
        have h7 := g3 0 hpos
        simp only [add_zero, Nat.sub_zero] at h7
        exact ⟨rfl, by omega, h5⟩
    · rintro ⟨rfl, h4, h5⟩
      have h7 := g3 0 hpos
      simp only [add_zero, Nat.sub_zero] at h7
      exact ⟨s, rfl, h.first, by omega, h5⟩
  have hmode : moF st ev cy (s + i) ≠ 0 ↔ L.length % 2 = 0 ∧ cy s = 0 := by
    have h7 := g3 0 hpos
    simp only [add_zero, Nat.sub_zero] at h7
    rw [h.mo i hi, h7]
    simp
  have hpar : parF st (s + i) ≠ 0 ↔ i % 2 = 0 := by rw [h.par i hi]; simp
  constructor
  · intro hv
    by_cases c1 : Single st ev cy (s + i)
    · obtain ⟨-, e1, e2⟩ := hr'.one c1
      obtain ⟨rfl, c2⟩ := hsingle.1 c1
      refine ⟨⟨h1, h2, Or.inl ⟨rfl, c2, by omega⟩⟩, ?_⟩
      rw [e1, g1 0 hpos, Finset.range_eq_Ico]
      refine Finset.prod_congr rfl fun k hk => ?_
      have := (Finset.mem_Ico.1 hk).2
      have hkk : Kept s lim (s + 0) k ↔ k % 2 = 0 := by unfold Kept; rw [e2]; omega
      exact fac_congr hkk.symm
    by_cases c2 : Second st ev cy (s + i)
    · obtain ⟨-, e1, e2⟩ := hr'.two c2
      obtain ⟨rfl, c3, c4⟩ := hsecond.1 c2
      refine ⟨⟨h1, h2, Or.inr (Or.inl ⟨rfl, c3, c4, e2⟩)⟩, ?_⟩
      have := g2 0 hpos
      rw [add_zero] at this
      rw [e1, Nat.add_sub_cancel, this, Finset.range_eq_Ico]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkk : Kept s lim (s + 1) k ↔ k % 2 ≠ 0 := by unfold Kept; rw [e2]; omega
      exact fac_congr hkk.symm
    by_cases c3 : moF st ev cy (s + i) = 0 ∨ parF st (s + i) = 0
    · exact absurd (hr'.non c1 c2 c3) hv
    push Not at c3
    obtain ⟨-, e1, e2⟩ := hr'.thr c3.1 c3.2
    have c4 := hmode.1 c3.1
    have c5 := hpar.1 c3.2
    refine ⟨⟨h1, h2, Or.inr (Or.inr ⟨by omega, c4.1, by simpa using c4.2, e2⟩)⟩, ?_⟩
    rw [e1, h.po i hi, g2 i hi, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.prod_eq_prod_Ico_succ_bot hi,
      ← Finset.prod_Ico_consecutive (fac W s (Kept s lim (s + i))) (Nat.zero_le (i + 1)) hi]
    have h3 : fac W s (fun k => k % 2 ≠ 0) i = 1 := by simp [fac, c5]
    rw [h3, one_mul]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have := (Finset.mem_Ico.1 hk).2
      have hkk : Kept s lim (s + i) k ↔ k % 2 = 0 := by unfold Kept; rw [e2]; omega
      exact fac_congr hkk.symm
    · refine Finset.prod_congr rfl fun k hk => ?_
      have := (Finset.mem_Ico.1 hk).1
      have hkk : Kept s lim (s + i) k ↔ k % 2 ≠ 0 := by unfold Kept; rw [e2]; omega
      exact fac_congr hkk.symm
  · rintro (⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
    · exact (hr'.one (hsingle.2 ⟨by omega, c2⟩)).1
    · exact (hr'.two (hsecond.2 ⟨by omega, c2, c3⟩)).1
    · exact (hr'.thr (hmode.2 ⟨c2, c3⟩) (hpar.2 (by omega))).1

end

/-! ### Admissible patterns of a trail -/

/-- The constraint on two partners on side `b`: one of them for tails, exactly one for heads. -/
private def Pair (b : ℕ) (p q : Prop) : Prop := (b = 0 → p ∨ q) ∧ (b = 1 → (p ↔ ¬ q))

/-- Admissibility along a trail of `N` arcs that starts with side `d`. -/
private structure LAdm (d N : ℕ) (cyc : Prop) (y : ℕ → Prop) : Prop where
  link : ∀ i, i + 1 < N → Pair ((d + i) % 2) (y i) (y (i + 1))
  path : ¬ cyc → y 0 ∧ y (N - 1)
  close : cyc → Pair ((d + 1) % 2) (y 0) (y (N - 1))

private theorem lad_fwd {d N : ℕ} {y : ℕ → Prop}
    (h : ∀ i, i + 1 < N → Pair ((d + i) % 2) (y i) (y (i + 1)))
    {e : ℕ} (h0 : y 0 ↔ e % 2 = 0) (hd : (d + e) % 2 = 1) :
    ∀ i < N, (y i ↔ (i + e) % 2 = 0) := by
  intro i
  induction i with
  | zero => intro _; rw [h0, zero_add]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    obtain ⟨h2, h3⟩ := h i hi
    by_cases h4 : (d + i) % 2 = 1
    · have h5 := h3 h4
      rw [h1] at h5
      by_cases h6 : y (i + 1) <;> simp only [h6, not_true, not_false_iff, iff_false, iff_true,
        true_iff, false_iff] at h5 ⊢ <;> omega
    · have h5 := h2 (by omega)
      rw [h1] at h5
      have h6 : y (i + 1) := h5.resolve_left (by omega)
      simp only [h6, true_iff]; omega

private theorem lad_bwd {d N : ℕ} {y : ℕ → Prop}
    (h : ∀ i, i + 1 < N → Pair ((d + i) % 2) (y i) (y (i + 1)))
    (hN : 0 < N) {e : ℕ} (h0 : y (N - 1) ↔ (N - 1 + e) % 2 = 0) (hd : (d + e) % 2 = 0) :
    ∀ k i, i + k + 1 = N → (y i ↔ (i + e) % 2 = 0) := by
  intro k
  induction k with
  | zero => intro i hi; rw [show i = N - 1 by omega]; exact h0
  | succ k ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    obtain ⟨h2, h3⟩ := h i (by omega)
    by_cases h4 : (d + i) % 2 = 1
    · have h5 := h3 h4
      rw [h1] at h5
      rw [h5]; omega
    · have h5 := h2 (by omega)
      rw [h1] at h5
      have h6 : y i := h5.resolve_right (by omega)
      simp only [h6, true_iff]; omega

/-- The parity patterns of a trail (combinatorial shape before checking head constraints). -/
private def Pat (N : ℕ) (cyc : Prop) (y : ℕ → Prop) : Prop :=
  ((N % 2 = 1 ∨ cyc) ∧ ∀ i < N, (y i ↔ i % 2 = 0)) ∨
  (N % 2 = 0 ∧ cyc ∧ ∀ i < N, (y i ↔ i % 2 = 1)) ∨
  (N % 2 = 0 ∧ ¬ cyc ∧ ∃ t < N, t % 2 = 0 ∧ ∀ i < N, (y i ↔ (i % 2 = 0 ↔ i ≤ t)))

private theorem LAdm.pat {d N : ℕ} {cyc : Prop} {y : ℕ → Prop} (h : LAdm d N cyc y) (hd : d < 2)
    (hN : 0 < N) (hcyc : cyc → N % 2 = 0) : Pat N cyc y ∧ (N % 2 = 0 → ¬ cyc → d = 0) := by
  classical
  by_cases hc : cyc
  · have hN2 := hcyc hc
    obtain ⟨h1, h2⟩ := h.close hc
    refine ⟨?_, fun _ h => absurd hc h⟩
    by_cases h0 : y 0
    · left
      refine ⟨Or.inr hc, fun i hi => ?_⟩
      rcases Nat.lt_or_ge d 1 with h3 | h3
      · obtain rfl : d = 0 := by omega
        have h4 : ¬ y (N - 1) := (h2 rfl).1 h0
        have := lad_bwd h.link hN (e := 0) (by simp only [h4, false_iff]; omega) rfl
          (N - 1 - i) i (by omega)
        simpa using this
      · have := lad_fwd h.link (e := 0) (by simp [h0]) (by omega) i hi
        simpa using this
    · right; left
      refine ⟨hN2, hc, fun i hi => ?_⟩
      rcases Nat.lt_or_ge d 1 with h3 | h3
      · have := lad_fwd h.link (e := 1) (by simp [h0]) (by omega) i hi
        rw [this]; omega
      · obtain rfl : d = 1 := by omega
        have h4 : y (N - 1) := (h1 rfl).resolve_left h0
        have := lad_bwd h.link hN (e := 1) (by simp only [h4, true_iff]; omega) rfl
          (N - 1 - i) i (by omega)
        rw [this]; omega
  · obtain ⟨h0, h1⟩ := h.path hc
    rcases Nat.lt_or_ge d 1 with h3 | h3
    · obtain rfl : d = 0 := by omega
      refine ⟨?_, fun _ _ => rfl⟩
      rcases Nat.mod_two_eq_zero_or_one N with h4 | h4
      · right; right
        refine ⟨h4, hc, ?_⟩
        set t := Nat.findGreatest (fun i => i % 2 = 0 ∧ y i) (N - 1) with ht
        have t1 : t ≤ N - 1 := Nat.findGreatest_le _
        have t2 : t % 2 = 0 ∧ y t :=
          Nat.findGreatest_spec (P := fun i => i % 2 = 0 ∧ y i) (Nat.zero_le _) ⟨rfl, h0⟩
        have t3 : ∀ i, t < i → i ≤ N - 1 → i % 2 = 0 → ¬ y i := fun i h5 h6 h7 h8 =>
          Nat.findGreatest_is_greatest h5 h6 ⟨h7, h8⟩
        have t4 : ∀ k i, i + 2 * k = t → y i := by
          intro k
          induction k with
          | zero => intro i hi; rw [show i = t by omega]; exact t2.2
          | succ k ih =>
            intro i hi
            have h5 := ih (i + 2) (by omega)
            have h6 : ¬ y (i + 1) := by
              have := (h.link (i + 1) (by omega)).2 (by omega)
              rw [this]; exact not_not.2 h5
            exact ((h.link i (by omega)).1 (by omega)).resolve_right h6
        have even : ∀ i < N, i % 2 = 0 → (y i ↔ i ≤ t) := by
          intro i hi h5
          constructor
          · intro h6; by_contra h7; exact t3 i (by omega) (by omega) h5 h6
          · intro h6; exact t4 ((t - i) / 2) i (by omega)
        refine ⟨t, by omega, t2.1, fun i hi => ?_⟩
        rcases Nat.mod_two_eq_zero_or_one i with h5 | h5
        · rw [even i hi h5]; simp [h5]
        · by_cases h6 : i + 1 < N
          · have := (h.link i h6).2 (by omega)
            rw [this, even (i + 1) h6 (by omega)]; omega
          · have h7 : i = N - 1 := by omega
            rw [h7]
            simp only [h1, true_iff]; omega
      · left
        refine ⟨Or.inl h4, fun i hi => ?_⟩
        have := lad_bwd h.link hN (e := 0) (by simp only [h1, true_iff]; omega) rfl
          (N - 1 - i) i (by omega)
        simpa using this
    · have h5 := lad_fwd h.link (e := 0) (by simp [h0]) (by omega)
      have h6 := (h5 (N - 1) (by omega)).1 h1
      refine ⟨Or.inl ⟨Or.inl (by omega), fun i hi => by simpa using h5 i hi⟩, ?_⟩
      intro h7; omega

private theorem Pat.adm {d N : ℕ} {cyc : Prop} {y : ℕ → Prop} (h : Pat N cyc y)
    (hN : 0 < N) (hd : N % 2 = 0 → ¬ cyc → d = 0) (hcyc : cyc → N % 2 = 0) : LAdm d N cyc y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, t, h3, h4, h5⟩
  · constructor
    · intro i hi
      have e1 := h2 i (by omega)
      have e2 := h2 (i + 1) hi
      constructor <;> intro _ <;> rw [e1, e2] <;> omega
    · intro hc
      have h3 := h1.resolve_right hc
      exact ⟨(h2 0 hN).2 rfl, (h2 (N - 1) (by omega)).2 (by omega)⟩
    · intro hc
      have := hcyc hc
      constructor <;> intro _ <;> rw [h2 0 hN, h2 (N - 1) (by omega)] <;> omega
  · constructor
    · intro i hi
      have e1 := h3 i (by omega)
      have e2 := h3 (i + 1) hi
      constructor <;> intro _ <;> rw [e1, e2] <;> omega
    · intro hc; exact absurd h2 hc
    · intro _
      constructor <;> intro _ <;> rw [h3 0 hN, h3 (N - 1) (by omega)] <;> omega
  · obtain rfl := hd h1 h2
    constructor
    · intro i hi
      have e1 := h5 i (by omega)
      have e2 := h5 (i + 1) hi
      constructor <;> intro _ <;> rw [e1, e2] <;> omega
    · intro _
      exact ⟨(h5 0 hN).2 (by omega), (h5 (N - 1) (by omega)).2 (by omega)⟩
    · intro hc; exact absurd hc h2

section
variable {m : ℕ} {pr cy : ℕ → ℕ}

/-- The links of a finished trail. -/
private structure Trail (pr cy : ℕ → ℕ) (d : ℕ) (L : List ℕ) : Prop where
  hd : d < 2
  pos : 0 < L.length
  next : ∀ i (h : i + 1 < L.length), pr (2 * L[i] + (d + i) % 2) = L[i + 1] + 1
  prev : ∀ i (h : i + 1 < L.length), pr (2 * L[i + 1] + (d + i) % 2) = L[i] + 1
  path : cy L[0] = 0 → pr (2 * L[0] + (d + 1) % 2) = 0 ∧
    pr (2 * L[L.length - 1] + (d + (L.length - 1)) % 2) = 0
  close : cy L[0] ≠ 0 → pr (2 * L[0] + (d + 1) % 2) = L[L.length - 1] + 1 ∧
    pr (2 * L[L.length - 1] + (d + 1) % 2) = L[0] + 1 ∧ L.length % 2 = 0
  low : ∀ x ∈ L, Startable pr cy x → L[0] ≤ x
  start : Startable pr cy L[0]
  turn : cy L[0] ≠ 0 → pr (2 * L[0] + d) ≤ pr (2 * L[0] + (d + 1) % 2)

private theorem Good.trail (hl : Links m pr)
    (hK : ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0) {L : List ℕ}
    (h : Good pr cy L) (hne : L ≠ []) (hn : L.Nodup) (hlt : ∀ x ∈ L, x < m) :
    ∃ d, Trail pr cy d L := by
  obtain ⟨⟨d, hd, hw, hs, hlow⟩, hshut⟩ := h
  have hpos := List.length_pos_of_ne_nil hne
  obtain ⟨N, hN⟩ : ∃ N, L.length = N + 1 := ⟨L.length - 1, by omega⟩
  have g : ∀ i (h : i < L.length), L[i]? = some L[i] := fun i h => List.getElem?_eq_getElem h
  have hnext : ∀ i (h : i + 1 < L.length), pr (2 * L[i] + (d + i) % 2) = L[i + 1] + 1 :=
    fun i h => hw i _ _ (g i (by omega)) (g (i + 1) h)
  obtain ⟨s1, s2⟩ := hs _ (g 0 hpos)
  have hend : ∀ z, pr (2 * L[N] + (d + N) % 2) = z + 1 →
      z = L[0] ∧ (d + N) % 2 = (d + 1) % 2 := by
    intro z hz
    have h1 := hshut L[N] (List.getElem_mem _) _ (Nat.mod_lt _ (by omega)) z hz
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem h1
    obtain ⟨h2, h3⟩ := walk_next hl hw hn (g N (by omega)) hN (by rw [g k hk, hkz]) hz
    subst h2
    exact ⟨hkz.symm, by omega⟩
  refine ⟨d, hd, hpos, hnext, fun i h => hl.symm _ (Nat.mod_lt _ (by omega)) _ _ (hnext i h),
    ?_, ?_, fun x hx => hlow _ (g 0 hpos) x hx, s1, ?_⟩
  · intro h0
    have h1 : pr (2 * L[0] + (d + 1) % 2) = 0 := s2.resolve_right (fun h => h.1 h0)
    refine ⟨h1, ?_⟩
    simp only [hN, Nat.add_sub_cancel]
    rcases h2 : pr (2 * L[N] + (d + N) % 2) with _ | z
    · rfl
    · obtain ⟨h3, h4⟩ := hend z h2
      have h5 := hl.symm _ (Nat.mod_lt _ (by omega)) _ _ h2
      rw [h3, h4, h1] at h5; omega
  · intro h0
    -- all arcs of the trail lie on the cycle
    have hall : ∀ j (h : j < L.length), cy L[j] ≠ 0 := by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih =>
        intro hj
        obtain ⟨t, ht, ht'⟩ := hK L[j] (hlt _ (List.getElem_mem _)) (ih (by omega)) ((d + j) % 2)
          (Nat.mod_lt _ (by omega))
        rw [hnext j hj] at ht
        rwa [show L[j + 1] = t by omega]
    obtain ⟨z, hz, -⟩ := hK L[N] (hlt _ (List.getElem_mem _)) (hall N (by omega)) ((d + N) % 2)
      (Nat.mod_lt _ (by omega))
    obtain ⟨h3, h4⟩ := hend z hz
    rw [h3, h4] at hz
    simp only [hN, Nat.add_sub_cancel]
    exact ⟨hl.symm _ (Nat.mod_lt _ (by omega)) _ _ hz, hz, by omega⟩
  · intro h0
    exact (s2.resolve_left (fun h => by
      obtain ⟨j, hj, -⟩ := hK L[0] (hlt _ (List.getElem_mem _)) h0 ((d + 1) % 2)
        (Nat.mod_lt _ (by omega))
      omega)).2.2

private theorem AdmP.pair {S : ℕ → Prop} (h : AdmP m pr S) {b i j : ℕ} (hi : i < m)
    (hp : pr (2 * i + b) = j + 1) : Pair b (S i) (S j) :=
  ⟨by rintro rfl; exact h.t1 i hi j hp, by rintro rfl; exact h.h1 i hi j hp⟩

private theorem AdmP.none {S : ℕ → Prop} (h : AdmP m pr S) {b i : ℕ} (hi : i < m) (hb : b < 2)
    (hp : pr (2 * i + b) = 0) : S i := by
  interval_cases b
  · exact h.t0 i hi hp
  · exact h.h0 i hi hp

private theorem Pair.symm {b : ℕ} {p q : Prop} (h : Pair b p q) : Pair b q p :=
  ⟨fun hb => (h.1 hb).symm, fun hb => by have := h.2 hb; tauto⟩

/-- Membership of the arcs of a trail, by index. -/
private def At' (L : List ℕ) (S : ℕ → Prop) (i : ℕ) : Prop := ∃ h : i < L.length, S L[i]

private theorem at'_iff {L : List ℕ} {S : ℕ → Prop} {i : ℕ} (h : i < L.length) :
    At' L S i ↔ S L[i] := ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩

private theorem AdmP.lad {S : ℕ → Prop} (h : AdmP m pr S) {d : ℕ} {L : List ℕ}
    (ht : Trail pr cy d L)
    (hlt : ∀ x ∈ L, x < m) : LAdm d L.length (cy (L[0]'ht.pos) ≠ 0) (At' L S) := by
  have hpos := ht.pos
  constructor
  · intro i hi
    rw [at'_iff (by omega), at'_iff hi]
    exact h.pair (hlt _ (List.getElem_mem _)) (ht.next i hi)
  · intro hc
    obtain ⟨h1, h2⟩ := ht.path (by simpa using hc)
    rw [at'_iff hpos, at'_iff (by omega)]
    exact ⟨h.none (hlt _ (List.getElem_mem _)) (Nat.mod_lt _ (by omega)) h1,
      h.none (hlt _ (List.getElem_mem _)) (Nat.mod_lt _ (by omega)) h2⟩
  · intro hc
    rw [at'_iff hpos, at'_iff (by omega)]
    exact h.pair (hlt _ (List.getElem_mem _)) (ht.close hc).1

private theorem AdmP.of_lad {S : ℕ → Prop} {T : List (List ℕ)} (hcov : ∀ i < m, i ∈ T.flatten)
    (ht : ∀ L ∈ T, ∃ d, ∃ h : Trail pr cy d L, LAdm d L.length (cy (L[0]'h.pos) ≠ 0) (At' L S)) :
    AdmP m pr S := by
  have main : ∀ i < m, ∀ b < 2, (pr (2 * i + b) = 0 → S i) ∧
      ∀ j, pr (2 * i + b) = j + 1 → Pair b (S i) (S j) := by
    intro i hi b hb
    obtain ⟨L, hL, hiL⟩ := List.mem_flatten.1 (hcov i hi)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hiL
    obtain ⟨d, h1, h2⟩ := ht L hL
    have hd := h1.hd
    by_cases hb1 : b = (d + k) % 2
    · by_cases hk1 : k + 1 < L.length
      · have h3 := h1.next k hk1
        have h4 := h2.link k hk1
        rw [at'_iff hk, at'_iff hk1, ← hb1] at h4
        rw [← hb1] at h3
        refine ⟨fun h => by omega, fun j hj => ?_⟩
        rw [show j = L[k + 1] by omega]; exact h4
      · have hk2 : k = L.length - 1 := by omega
        by_cases hc : cy (L[0]'h1.pos) = 0
        · have h3 := (h1.path hc).2
          have h4 := (h2.path (by simpa using hc)).2
          rw [at'_iff (by omega)] at h4
          subst hk2
          rw [← hb1] at h3
          exact ⟨fun _ => h4, fun j hj => by omega⟩
        · obtain ⟨-, h3, h5⟩ := h1.close hc
          have h4 := h2.close hc
          rw [at'_iff h1.pos, at'_iff (by omega)] at h4
          subst hk2
          rw [show (d + 1) % 2 = b by omega] at h3 h4
          refine ⟨fun h => by omega, fun j hj => ?_⟩
          rw [show j = L[0]'h1.pos by omega]; exact h4.symm
    · rcases k with _ | k
      · have hb2 : b = (d + 1) % 2 := by omega
        subst hb2
        by_cases hc : cy (L[0]'h1.pos) = 0
        · have h3 := (h1.path hc).1
          have h4 := (h2.path (by simpa using hc)).1
          rw [at'_iff h1.pos] at h4
          exact ⟨fun _ => h4, fun j hj => by omega⟩
        · have h3 := (h1.close hc).1
          have h4 := h2.close hc
          rw [at'_iff h1.pos, at'_iff (by omega)] at h4
          refine ⟨fun h => by omega, fun j hj => ?_⟩
          rw [show j = L[L.length - 1] by omega]; exact h4
      · have hb2 : b = (d + k) % 2 := by omega
        have h3 := h1.prev k hk
        have h4 := h2.link k hk
        rw [at'_iff (by omega), at'_iff hk, ← hb2] at h4
        rw [← hb2] at h3
        refine ⟨fun h => by omega, fun j hj => ?_⟩
        rw [show j = L[k] by omega]; exact h4.symm
  exact ⟨fun i hi => (main i hi 0 (by omega)).1, fun i hi j hj =>
    ((main i hi 0 (by omega)).2 j hj).1 rfl, fun i hi => (main i hi 1 (by omega)).1,
    fun i hi j hj => ((main i hi 1 (by omega)).2 j hj).2 rfl⟩

end

/-! ### The canonical trail decomposition -/

section
variable {m : ℕ} {pr cy : ℕ → ℕ}

/-- A duplicate-free sequence of partners alternates between the two sides. -/
private theorem walk_of_chain (hl : Links m pr) {M : List ℕ} (hn : M.Nodup)
    (h : ∀ i (_ : i + 1 < M.length), ∃ b < 2, pr (2 * M[i] + b) = M[i + 1] + 1) :
    ∃ d < 2, ∀ i (_ : i + 1 < M.length), pr (2 * M[i] + (d + i) % 2) = M[i + 1] + 1 := by
  by_cases h1 : 1 < M.length
  · obtain ⟨d, hd, h2⟩ := h 0 h1
    refine ⟨d, hd, fun i => ?_⟩
    induction i with
    | zero => intro _; rwa [add_zero, Nat.mod_eq_of_lt hd]
    | succ i ih =>
      intro hi
      have h3 := hl.symm _ (Nat.mod_lt _ (by omega)) _ _ (ih (by omega))
      obtain ⟨b, hb, h4⟩ := h (i + 1) hi
      by_cases h5 : b = (d + i) % 2
      · rw [h5, h3] at h4
        have h6 : M[i] = M[i + 1 + 1] := by omega
        have := (hn.getElem_inj_iff).1 h6
        omega
      · rwa [show (d + (i + 1)) % 2 = b by omega]
  · exact ⟨0, by omega, fun i hi => by omega⟩

private theorem trail_min (hl : Links m pr)
    (hK : ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0) {d : ℕ}
    {L M : List ℕ}
    (ht : Trail pr cy d L) (hlt : ∀ x ∈ L, x < m) (hn : L.Nodup) (hp : M.Perm L)
    (h : ∀ i (_ : i + 1 < M.length), ∃ b < 2, pr (2 * M[i] + b) = M[i + 1] + 1) :
    L = M ∨ ∃ k, ∃ h1 : k < L.length, ∃ h2 : k < M.length,
      (∀ j (hj : j < k), L[j] = M[j]) ∧ L[k] < M[k] := by
  have hMn : M.Nodup := hp.nodup_iff.2 hn
  have hlen : M.length = L.length := hp.length_eq
  have hpos := ht.pos
  obtain ⟨e, he, hw⟩ := walk_of_chain hl hMn h
  have hd := ht.hd
  by_cases h0 : L[0] = M[0]
  · by_cases h1 : 1 < L.length
    · by_cases hde : e = d
      · left
        subst hde
        have : ∀ i (h2 : i < L.length), L[i] = M[i] := by
          intro i
          induction i with
          | zero => intro _; exact h0
          | succ i ih =>
            intro h2
            have h3 := ht.next i h2
            have h4 := hw i (by omega)
            rw [← ih (by omega), h3] at h4
            omega
        exact List.ext_getElem hlen.symm fun i h2 _ => this i h2
      · right
        have h2 := hw 0 (by omega)
        rw [← h0, show (e + 0) % 2 = (d + 1) % 2 by omega] at h2
        by_cases hc : cy L[0] = 0
        · have := (ht.path hc).1; omega
        · have h3 := ht.turn hc
          have h4 := ht.next 0 h1
          rw [add_zero, Nat.mod_eq_of_lt hd] at h4
          have h5 : L[1] ≠ M[1] := by
            intro h6
            simp only [zero_add] at h2 h4
            rw [← h6] at h2
            rcases Nat.lt_or_ge d 1 with h7 | h7
            · obtain rfl : d = 0 := by omega
              exact hl.ne _ _ h4 h2
            · obtain rfl : d = 1 := by omega
              exact hl.ne _ _ h2 h4
          refine ⟨1, h1, by omega, fun j hj => ?_, ?_⟩
          · obtain rfl : j = 0 := by omega
            exact h0
          · simp only [zero_add] at h2 h4
            omega
    · left
      refine List.ext_getElem hlen.symm fun i h2 _ => ?_
      obtain rfl : i = 0 := by omega
      exact h0
  · right
    refine ⟨0, hpos, by omega, fun j hj => by omega, ?_⟩
    have hM0 : M[0] ∈ L := hp.mem_iff.1 (List.getElem_mem _)
    refine lt_of_le_of_ne (ht.low _ hM0 ?_) h0
    by_cases hc : cy L[0] = 0
    · obtain ⟨h1, h2⟩ := ht.path hc
      have inner : ∀ j (h3 : j < M.length), 0 < j → j + 1 < M.length → ∀ b < 2,
          pr (2 * M[j] + b) ≠ 0 := by
        intro j h3 h4 h5 b hb hz
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have h6 := hw (k + 1) h5
        have h7 := hl.symm _ (Nat.mod_lt _ (by omega)) _ _ (hw k h3)
        by_cases h8 : b = (e + k) % 2
        · rw [h8] at hz; omega
        · rw [show b = (e + (k + 1)) % 2 by omega] at hz; omega
      obtain ⟨j0, hj0, hj0'⟩ := List.getElem_of_mem (hp.mem_iff.2 (List.getElem_mem hpos))
      obtain ⟨j1, hj1, hj1'⟩ := List.getElem_of_mem
        (hp.mem_iff.2 (List.getElem_mem (show L.length - 1 < L.length by omega)))
      have a1 : j0 ≠ 0 := by rintro rfl; exact h0 hj0'.symm
      have a2 : j0 = M.length - 1 := by
        by_contra hcon
        refine inner j0 hj0 (by omega) (by omega) ((d + 1) % 2) (Nat.mod_lt _ (by omega)) ?_
        rw [hj0']; exact h1
      have a3 : j1 ≠ j0 := by
        rintro rfl
        have := (hn.getElem_inj_iff).1 (hj0'.symm.trans hj1')
        omega
      have a4 : j1 = 0 := by
        by_contra hcon
        refine inner j1 hj1 (by omega) (by omega) ((d + (L.length - 1)) % 2)
          (Nat.mod_lt _ (by omega)) ?_
        rw [hj1']; exact h2
      subst a4
      rw [hj1']
      rcases Nat.lt_or_ge ((d + (L.length - 1)) % 2) 1 with h3 | h3
      · left; rwa [show (d + (L.length - 1)) % 2 = 0 by omega, add_zero] at h2
      · right; left
        rwa [show (d + (L.length - 1)) % 2 = 1 by omega] at h2
    · -- all arcs of the trail lie on the cycle
      right; right
      have hall : ∀ j (h : j < L.length), cy L[j] ≠ 0 := by
        intro j
        induction j with
        | zero => intro _; exact hc
        | succ j ih =>
          intro hj
          obtain ⟨t, h3, h4⟩ := hK L[j] (hlt _ (List.getElem_mem _)) (ih (by omega)) ((d + j) % 2)
            (Nat.mod_lt _ (by omega))
          rw [ht.next j hj] at h3
          rwa [show L[j + 1] = t by omega]
      obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hM0
      rw [← hj']; exact hall j hj

end

section
variable {n m x : ℕ} {a : Fin m → Fin n × Fin n} {r : Fin n} {label : Fin x → Fin n}
  {pr cy : ℕ → ℕ}

private theorem zig_iff (h : IsBinaryNetwork a r label) (hp : PartOK m (words a r) pr)
    (i j : Fin m) :
    ZigZagAdjacent a i j ↔ ∃ b < 2, pr (2 * i + b) = j + 1 := by
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · rcases same_tail h hp h2.symm with h3 | h3
      · exact absurd h3.symm h1
      · exact ⟨0, by omega, h3⟩
    · rcases same_head h hp h2.symm with h3 | h3
      · exact absurd h3.symm h1
      · exact ⟨1, by omega, h3⟩
  · rintro ⟨b, hb, h1⟩
    have h2 := ((net_links h hp).lt b hb _ _ h1).2.2
    refine ⟨fun hc => h2 (by rw [hc]), ?_⟩
    interval_cases b
    · left; obtain ⟨_, h3⟩ := partner_tail hp h1; exact h3.symm
    · right; obtain ⟨_, _, h3⟩ := partner_head hp h1; exact h3.symm

/-- The trails found by the program, as lists of arcs. -/
private structure Found (a : Fin m → Fin n × Fin n) (pr cy : ℕ → ℕ) (T : List (List (Fin m))) :
    Prop where
  links : Links m pr
  adj : ∀ i j : Fin m, ZigZagAdjacent a i j ↔ ∃ b < 2, pr (2 * i + b) = j + 1
  cyc : ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0
  nodup : T.flatten.Nodup
  cov : ∀ i, i ∈ T.flatten
  shut : ∀ L ∈ T, Shut pr (L.map Fin.val)
  trail : ∀ L ∈ T, ∃ d, Trail pr cy d (L.map Fin.val)
  heads : T.Pairwise fun L M => ∀ (h1 : 0 < L.length) (h2 : 0 < M.length), L[0] < M[0]

private theorem Found.nodup_of {T : List (List (Fin m))} (h : Found a pr cy T) {L : List (Fin m)}
    (hL : L ∈ T) : L.Nodup :=
  (List.nodup_flatten.1 h.nodup).1 L hL

private theorem Found.order {T : List (List (Fin m))} (h : Found a pr cy T) {L : List (Fin m)}
    (hL : L ∈ T) : trailOrder a L.toFinset = L := by
  classical
  have hn := h.nodup_of hL
  obtain ⟨d, ht⟩ := h.trail L hL
  set P := (L.toFinset.sort (· ≤ ·)).permutations.filter
    (fun L : List (Fin m) => decide (L.IsChain (ZigZagAdjacent a))) with hP
  have hmem : ∀ M, M ∈ P ↔ M.Perm L ∧ M.IsChain (ZigZagAdjacent a) := by
    intro M
    rw [hP, List.mem_filter, List.mem_permutations, decide_eq_true_eq]
    have : (L.toFinset.sort (· ≤ ·)).Perm L := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hn]
      intro x; simp
    exact and_congr_left fun _ => ⟨fun h => h.trans this, fun h => h.trans this.symm⟩
  have hLP : L ∈ P := by
    rw [hmem]
    refine ⟨List.Perm.refl _, List.isChain_iff_getElem.2 fun i hi => ?_⟩
    rw [h.adj]
    have := ht.next i (by simpa using hi)
    exact ⟨_, Nat.mod_lt _ (by omega), by simpa using this⟩
  have hmin : ∀ M ∈ P, L ≤ M := by
    intro M hM
    obtain ⟨h1, h2⟩ := (hmem M).1 hM
    rcases trail_min h.links h.cyc ht
      (by intro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2)
      (hn.map Fin.val_injective) (M := M.map Fin.val) (h1.map _) (by
        intro i hi
        have := (h.adj _ _).1 (List.isChain_iff_getElem.1 h2 i (by simpa using hi))
        simpa using this) with h3 | ⟨k, h3, h4, h5, h6⟩
    · exact (List.map_injective_iff.2 Fin.val_injective h3).le
    · refine le_of_lt (List.lt_iff_exists.2
        (Or.inr ⟨k, by simpa using h3, by simpa using h4, ?_, ?_⟩))
      · intro j hj
        have := h5 j hj
        simp only [List.getElem_map] at this
        exact Fin.ext this
      · simpa using h6
  have e : trailOrder a L.toFinset = (P.mergeSort (fun L M => decide (L ≤ M))).headD [] := rfl
  rw [e]
  have hs := List.pairwise_mergeSort' (· ≤ ·) P
  have hperm := List.mergeSort_perm P (fun L M => decide (L ≤ M))
  have h1 : L ∈ P.mergeSort (fun L M => decide (L ≤ M)) := hperm.mem_iff.2 hLP
  rcases hq : P.mergeSort (fun L M => decide (L ≤ M)) with _ | ⟨H, R⟩
  · rw [hq] at h1; simp at h1
  · rw [hq] at h1 hs hperm
    rw [List.headD_cons]
    have h2 : H ≤ L := by
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact le_rfl
      · exact List.rel_of_pairwise_cons hs h1
    exact le_antisymm h2 (hmin H (hperm.mem_iff.1 (by simp)))

private theorem Found.component {T : List (List (Fin m))} (h : Found a pr cy T) {L : List (Fin m)}
    (hL : L ∈ T) {i : Fin m} (hi : i ∈ L) (j : Fin m) :
    Relation.ReflTransGen (ZigZagAdjacent a) i j ↔ j ∈ L := by
  constructor
  · intro hr
    induction hr with
    | refl => exact hi
    | tail _ h1 ih =>
      obtain ⟨b, hb, h2⟩ := (h.adj _ _).1 h1
      have := h.shut L hL _ (List.mem_map_of_mem ih) b hb _ h2
      simpa [Fin.val_inj] using this
  · intro hj
    obtain ⟨d, ht⟩ := h.trail L hL
    have h1 : ∀ k (hk : k < L.length),
        Relation.ReflTransGen (ZigZagAdjacent a) (L[0]'(by omega)) L[k] ∧
        Relation.ReflTransGen (ZigZagAdjacent a) L[k] (L[0]'(by omega)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨.refl, .refl⟩
      | succ k ih =>
        intro hk
        have h2 := ih (by omega)
        have h3 := ht.next k (by simpa using hk)
        have h4 := ht.prev k (by simpa using hk)
        simp only [List.getElem_map] at h3 h4
        exact ⟨h2.1.tail ((h.adj _ _).2 ⟨_, Nat.mod_lt _ (by omega), h3⟩),
          h2.2.head ((h.adj _ _).2 ⟨_, Nat.mod_lt _ (by omega), h4⟩)⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hj
    exact (h1 k hk).2.trans (h1 l hl).1

/-- The program finds the ordered trail decomposition. -/
private theorem Found.eq {T : List (List (Fin m))} (h : Found a pr cy T) : zigZagTrails a = T := by
  classical
  have hne : ∀ L ∈ T, 0 < L.length := fun L hL => by
    obtain ⟨d, ht⟩ := h.trail L hL; simpa using ht.pos
  have hcomp : ∀ Z, Z ∈ zigZagComponents a ↔ ∃ L ∈ T, L.toFinset = Z := by
    intro Z
    have : zigZagComponents a = Finset.univ.image fun i =>
      Finset.univ.filter fun j => Relation.ReflTransGen (ZigZagAdjacent a) i j := by
        simp only [zigZagComponents]
    rw [this, Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      obtain ⟨L, hL, hi⟩ := List.mem_flatten.1 (h.cov i)
      refine ⟨L, hL, ?_⟩
      ext j; simp [h.component hL hi]
    · rintro ⟨L, hL, rfl⟩
      refine ⟨L[0]'(hne L hL), Finset.mem_univ _, ?_⟩
      ext j; simp [h.component hL (List.getElem_mem (hne L hL))]
  have hnd : (T.map List.toFinset).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (List.nodup_flatten.1 h.nodup).2.imp_of_mem ?_
    intro L M hL _ hdis heq
    have h1 := List.getElem_mem (hne L hL)
    exact hdis h1 (by rw [← List.mem_toFinset, ← heq, List.mem_toFinset]; exact h1)
  have hperm : ((zigZagComponents a).toList.map (trailOrder a)).Perm T := by
    have h1 : (zigZagComponents a).toList.Perm (T.map List.toFinset) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd]
      intro Z
      rw [Finset.mem_toList, hcomp, List.mem_map]
    refine (h1.map _).trans ?_
    rw [List.map_map]
    have : T.map (trailOrder a ∘ List.toFinset) = T.map id :=
      List.map_congr_left fun L hL => h.order hL
    rw [this, List.map_id]
  have hsorted : T.Pairwise (· ≤ ·) := by
    refine h.heads.imp_of_mem ?_
    intro L M hL hM h1
    exact le_of_lt (List.lt_iff_exists.2 (Or.inr ⟨0, hne L hL, hne M hM,
      fun j hj => by omega, h1 (hne L hL) (hne M hM)⟩))
  rw [zigZagTrails]
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) ?_ hsorted
    ((List.mergeSort_perm _ _).trans hperm)
  exact List.pairwise_mergeSort' (· ≤ ·) _

end

/-! ### Selections and support trees -/

section
variable {n m : ℕ} {a : Fin m → Fin n × Fin n} {r : Fin n} {w : Fin m → ℝ}

/-- The local choice `c` describes the part of `S` on the trail `L` at offset `s`. -/
private structure Fits (vld lim : ℕ → ℕ) (s : ℕ) (L : List (Fin m)) (c : ℕ) (S : Finset (Fin m)) :
    Prop where
  lo : s ≤ c
  hi : c < s + L.length
  vld : vld c ≠ 0
  mem : ∀ k (h : k < L.length), L[k] ∈ S ↔ Kept s lim c k

/-- The selection `y` describes `S` on the trails `T` from offset `s` on. -/
private def Rep (vld lim : ℕ → ℕ) (S : Finset (Fin m)) : List (List (Fin m)) → ℕ → List ℕ → Prop
  | [], _, y => y = []
  | L :: T, s, y => ∃ c l, y = c :: l ∧ Fits vld lim s L c S ∧ Rep vld lim S T (s + L.length) l

/-- What is known about the local choices of the trail `L` at offset `s`. -/
private structure Local (cy vld lim : ℕ → ℕ) (val : ℕ → ℝ) (w : Fin m → ℝ) (s : ℕ)
    (L : List (Fin m)) :
    Prop where
  pos : 0 < L.length
  nodup : L.Nodup
  even : cy (L[0]) ≠ 0 → L.length % 2 = 0
  row : ∀ c, s ≤ c → c < s + L.length → vld c ≠ 0 →
    RowAt s L.length (cy L[0] ≠ 0) lim c
  val : ∀ c, s ≤ c → c < s + L.length → vld c ≠ 0 → ∀ S : Finset (Fin m),
    (∀ k (h : k < L.length), L[k] ∈ S ↔ Kept s lim c k) →
    val c = (L.map fun i => if i ∈ S then w i else 1).prod
  all : ∀ c, s ≤ c → c < s + L.length →
    ((c = s ∧ (L.length % 2 = 1 ∨ cy L[0] ≠ 0)) ∨
      (c = s + 1 ∧ L.length % 2 = 0 ∧ cy L[0] ≠ 0) ∨
      ((c - s) % 2 = 0 ∧ L.length % 2 = 0 ∧ cy L[0] = 0)) → vld c ≠ 0

private theorem RowAt.kept {s N c : ℕ} {cyc : Prop} {lim : ℕ → ℕ} (h : RowAt s N cyc lim c) :
    (c = s ∧ (N % 2 = 1 ∨ cyc) ∧ ∀ k < N, (Kept s lim c k ↔ k % 2 = 0)) ∨
    (c = s + 1 ∧ N % 2 = 0 ∧ cyc ∧ ∀ k < N, (Kept s lim c k ↔ k % 2 = 1)) ∨
    (N % 2 = 0 ∧ ¬ cyc ∧ (c - s) % 2 = 0 ∧
      ∀ k < N, (Kept s lim c k ↔ (k % 2 = 0 ↔ k ≤ c - s))) := by
  have h0 := h.lo
  rcases h.kind with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, fun k hk => by unfold Kept; omega⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, fun k hk => by unfold Kept; omega⟩)
  · exact Or.inr (Or.inr ⟨h2, h3, h1, fun k hk => by unfold Kept; omega⟩)

private theorem RowAt.differ {s N c c' : ℕ} {cyc : Prop} {lim : ℕ → ℕ} (h : RowAt s N cyc lim c)
    (h' : RowAt s N cyc lim c') (hc : c' < c) : ∃ k < N,
      (∀ j < k, (Kept s lim c j ↔ Kept s lim c' j)) ∧ ¬ Kept s lim c k ∧ Kept s lim c' k := by
  have a1 := h.hi
  have a2 := h'.lo
  have a3 := h.lo
  rcases h.kept with ⟨h1, -, -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · omega
  · rcases h'.kept with ⟨g1, -, g2⟩ | ⟨g1, -⟩ | ⟨-, g2, -⟩
    · exact ⟨0, by omega, fun j hj => by omega, by rw [h4 0 (by omega)]; omega,
        (g2 0 (by omega)).2 rfl⟩
    · omega
    · exact absurd h3 g2
  · rcases h'.kept with ⟨-, g1, -⟩ | ⟨-, -, g1, -⟩ | ⟨-, -, g3, g4⟩
    · rcases g1 with g1 | g1
      · omega
      · exact absurd g1 h2
    · exact absurd g1 h2
    · refine ⟨c' - s + 1, by omega, fun j hj => ?_, ?_, ?_⟩
      · rw [h4 j (by omega), g4 j (by omega)]; omega
      · rw [h4 _ (by omega)]; omega
      · rw [g4 _ (by omega)]; omega

private theorem Fits.unique {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ} {s : ℕ} {L : List (Fin m)}
    (hl : Local cy vld lim val w s L) {c c' : ℕ} {S : Finset (Fin m)} (h : Fits vld lim s L c S)
    (h' : Fits vld lim s L c' S) : c = c' := by
  have r1 := hl.row c h.lo h.hi h.vld
  have r2 := hl.row c' h'.lo h'.hi h'.vld
  rcases Nat.lt_trichotomy c c' with h1 | h1 | h1
  · obtain ⟨k, hk, -, h2, h3⟩ := r2.differ r1 h1
    exact absurd ((h'.mem k hk).1 ((h.mem k hk).2 h3)) h2
  · exact h1
  · obtain ⟨k, hk, -, h2, h3⟩ := r1.differ r2 h1
    exact absurd ((h.mem k hk).1 ((h'.mem k hk).2 h3)) h2

private theorem like_inter (S : Finset (Fin m)) {L : List (Fin m)} (hn : L.Nodup) :
    likelihood w (S ∩ L.toFinset) = (L.map fun i => if i ∈ S then w i else 1).prod := by
  rw [← List.prod_toFinset _ hn, likelihood, Finset.inter_comm, Finset.prod_ite_mem]

private theorem inc_eq (L : List (Fin m)) (S : Finset (Fin m)) :
    incidenceVector L (S ∩ L.toFinset) = L.map fun i => if i ∈ S then 1 else 0 := by
  unfold incidenceVector
  refine List.map_congr_left fun i hi => ?_
  simp [hi]

private theorem lt_lex {u v : List ℕ} : u < v ↔ List.Lex (· < ·) u v := List.lt_iff_lex_lt u v

private theorem lex_of_first {u v : List ℕ} {k : ℕ} (h1 : k < u.length) (h2 : k < v.length)
    (h3 : ∀ j (hj : j < k), u[j] = v[j]) (h4 : u[k] < v[k]) : List.Lex (· < ·) u v :=
  lt_lex.1 (List.lt_iff_exists.2 (Or.inr ⟨k, h1, h2, h3, h4⟩))

private theorem Fits.before {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ} {s : ℕ} {L : List (Fin m)}
    (hl : Local cy vld lim val w s L) {c c' : ℕ} {S S' : Finset (Fin m)}
    (h : Fits vld lim s L c S) (h' : Fits vld lim s L c' S') (hc : loc val c c') :
    LocalRanksBefore w L (S ∩ L.toFinset) (S' ∩ L.toFinset) := by
  have v1 := hl.val c h.lo h.hi h.vld S h.mem
  have v2 := hl.val c' h'.lo h'.hi h'.vld S' h'.mem
  rw [LocalRanksBefore, like_inter S hl.nodup, like_inter S' hl.nodup, ← v1, ← v2]
  rcases hc with hc | ⟨hc, hc'⟩
  · exact Or.inl hc
  · refine Or.inr ⟨hc, ?_⟩
    rw [inc_eq, inc_eq]
    obtain ⟨k, hk, h1, h2, h3⟩ :=
      (hl.row c h.lo h.hi h.vld).differ (hl.row c' h'.lo h'.hi h'.vld) hc'
    refine lex_of_first (k := k) (by simpa using hk) (by simpa using hk) ?_ ?_
    · intro j hj
      have : L[j] ∈ S ↔ L[j] ∈ S' := by rw [h.mem j (by omega), h'.mem j (by omega), h1 j hj]
      simp only [List.getElem_map, this]
    · simp only [List.getElem_map]
      rw [ite_eq_right (by rw [h.mem k hk]; exact h2), ite_eq_left (by rw [h'.mem k hk]; exact h3)]
      exact Nat.zero_lt_one

private theorem lrb_irrefl (L : List (Fin m)) (A : Finset (Fin m)) : ¬ LocalRanksBefore w L A A :=
  by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ (lt_lex.2 h)

private theorem lrb_trans {L : List (Fin m)} {A B C : Finset (Fin m)} (h : LocalRanksBefore w L A B)
    (h' : LocalRanksBefore w L B C) : LocalRanksBefore w L A C := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with g | ⟨g, g1⟩
  · exact Or.inl (g.trans h)
  · exact Or.inl (g ▸ h)
  · exact Or.inl (h ▸ g)
  · exact Or.inr ⟨h.trans g, lt_lex.1 ((lt_lex.2 h1).trans (lt_lex.2 g1))⟩

private theorem rank_lt {L : List (Fin m)} {S S' : Finset (Fin m)} (hS : S ∈ supportTrees a r)
    (h : LocalRanksBefore w L (S ∩ L.toFinset) (S' ∩ L.toFinset)) :
    localRank a r w L S < localRank a r w L S' := by
  classical
  unfold localRank
  refine Nat.add_lt_add_left (Finset.card_lt_card ?_) 1
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨S ∩ L.toFinset, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem (fun S => S ∩ L.toFinset) hS, h⟩
    · simp only [Finset.mem_filter, not_and]
      exact fun _ => lrb_irrefl L _
  · intro A hA
    simp only [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, lrb_trans hA.2 h⟩

private theorem Fits.rank {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ} {s : ℕ} {L : List (Fin m)}
    (hl : Local cy vld lim val w s L) {c c' : ℕ} {S S' : Finset (Fin m)}
    (hS : S ∈ supportTrees a r) (hS' : S' ∈ supportTrees a r)
    (h : Fits vld lim s L c S) (h' : Fits vld lim s L c' S') :
    (localRank a r w L S < localRank a r w L S' ↔ loc val c c') ∧
    (localRank a r w L S = localRank a r w L S' ↔ c = c') := by
  by_cases hc : c = c'
  · subst hc
    have : S ∩ L.toFinset = S' ∩ L.toFinset := by
      ext i
      simp only [Finset.mem_inter, List.mem_toFinset, and_congr_left_iff]
      intro hi
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      rw [h.mem k hk, h'.mem k hk]
    have e : localRank a r w L S = localRank a r w L S' := by unfold localRank; rw [this]
    simp [e, loc_irrefl]
  · rcases loc_total (val := val) hc with h1 | h1
    · have := rank_lt (w := w) hS (h.before hl h' h1)
      exact ⟨iff_of_true this h1, iff_of_false this.ne hc⟩
    · have := rank_lt (w := w) hS' (h'.before hl h h1)
      exact ⟨iff_of_false this.le.not_gt (loc_asymm h1), iff_of_false this.ne' hc⟩

/-- Local information along the trails from offset `s` on. -/
private def Locals (cy vld lim : ℕ → ℕ) (val : ℕ → ℝ) (w : Fin m → ℝ) : List (List (Fin m)) → ℕ →
    Prop
  | [], _ => True
  | L :: T, s => Local cy vld lim val w s L ∧ Locals cy vld lim val w T (s + L.length)

private theorem Rep.lex {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ} {S S' : Finset (Fin m)}
    (hS : S ∈ supportTrees a r) (hS' : S' ∈ supportTrees a r) :
    ∀ (T : List (List (Fin m))) (s : ℕ) (y y' : List ℕ), Locals cy vld lim val w T s →
      Rep vld lim S T s y → Rep vld lim S' T s y' →
      (List.Lex (· < ·) (T.map fun Z => localRank a r w Z S) (T.map fun Z => localRank a r w Z S') ↔
        List.Lex (loc val) y y') := by
  intro T
  induction T with
  | nil =>
    rintro s y y' - h h'
    rw [Rep] at h h'
    subst h; subst h'
    simp
  | cons L T ih =>
    rintro s y y' ⟨h1, h2⟩ ⟨c, l, rfl, h3, h4⟩ ⟨c', l', rfl, h5, h6⟩
    rw [List.map_cons, List.map_cons, List.cons_lex_cons_iff, List.cons_lex_cons_iff,
      ih _ l l' h2 h4 h6, (h3.rank h1 hS hS' h5).1, (h3.rank h1 hS hS' h5).2]

private theorem Rep.like {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ} {S : Finset (Fin m)} :
    ∀ (T : List (List (Fin m))) (s : ℕ) (y : List ℕ), Locals cy vld lim val w T s →
      Rep vld lim S T s y →
      (T.flatten.map fun i => if i ∈ S then w i else 1).prod = vprod val y := by
  intro T
  induction T with
  | nil => rintro s y - h; rw [Rep] at h; subst h; simp [vprod]
  | cons L T ih =>
    rintro s y ⟨h1, h2⟩ ⟨c, l, rfl, h3, h4⟩
    rw [List.flatten_cons, List.map_append, List.prod_append, ih _ l h2 h4, vprod_cons,
      h1.val c h3.lo h3.hi h3.vld S h3.mem]

private theorem Rep.unique {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ} {S : Finset (Fin m)} :
    ∀ (T : List (List (Fin m))) (s : ℕ) (y y' : List ℕ), Locals cy vld lim val w T s →
      Rep vld lim S T s y → Rep vld lim S T s y' → y = y' := by
  intro T
  induction T with
  | nil => rintro s y y' - h h'; rw [Rep] at h h'; rw [h, h']
  | cons L T ih =>
    rintro s y y' ⟨h1, h2⟩ ⟨c, l, rfl, h3, h4⟩ ⟨c', l', rfl, h5, h6⟩
    rw [h3.unique h1 h5, ih _ l l' h2 h4 h6]

private theorem Rep.inj {vld lim : ℕ → ℕ} {S S' : Finset (Fin m)} :
    ∀ (T : List (List (Fin m))) (s : ℕ) (y : List ℕ), Rep vld lim S T s y → Rep vld lim S' T s y →
      ∀ i ∈ T.flatten, (i ∈ S ↔ i ∈ S') := by
  intro T
  induction T with
  | nil => intro s y _ _ i hi; simp at hi
  | cons L T ih =>
    rintro s y ⟨c, l, rfl, h3, h4⟩ ⟨c', l', h7, h5, h6⟩ i hi
    simp only [List.cons.injEq] at h7
    obtain ⟨rfl, rfl⟩ := h7
    rcases List.mem_append.1 (List.flatten_cons ▸ hi) with hi | hi
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      rw [h3.mem k hk, h5.mem k hk]
    · exact ih _ l h4 h6 i hi

/-- The order of support trees is the order of their selections. -/
private theorem Rep.before {cy vld lim : ℕ → ℕ} {val : ℕ → ℝ} {T : List (List (Fin m))}
    (hT : zigZagTrails a = T) (hn : T.flatten.Nodup) (hcov : ∀ i, i ∈ T.flatten)
    {S S' : Finset (Fin m)} (hS : S ∈ supportTrees a r) (hS' : S' ∈ supportTrees a r)
    {y y' : List ℕ} (hl : Locals cy vld lim val w T 0) (h : Rep vld lim S T 0 y)
    (h' : Rep vld lim S' T 0 y') : RanksBefore a r w S S' ↔ prec val y y' := by
  have e : ∀ S : Finset (Fin m), likelihood w S =
      (T.flatten.map fun i => if i ∈ S then w i else 1).prod := by
    intro S
    rw [← like_inter S hn]
    congr 1
    ext i; simp only [Finset.mem_inter, List.mem_toFinset, hcov, and_true]
  rw [RanksBefore, prec, e S, e S', Rep.like T 0 y hl h, Rep.like T 0 y' hl h', localRankVector,
    localRankVector, hT, Rep.lex hS hS' T 0 y y' hl h h']

end

/-- A sorted duplicate-free arrangement of a list of selections. -/
private theorem exists_sorted (val : ℕ → ℝ) (l : List (List ℕ)) :
    ∃ q : List (List ℕ), q.Pairwise (prec val) ∧ ∀ y, y ∈ q ↔ y ∈ l := by
  classical
  let R : List ℕ → List ℕ → Prop := fun x y => x = y ∨ prec val x y
  have : Std.Total R := ⟨fun x y => by
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    · rcases prec_total (val := val) h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)⟩
  have : IsTrans (List ℕ) R := ⟨by
    rintro x y z (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr (prec_trans h h')⟩
  have hp := List.mergeSort_perm l.dedup fun x y => decide (R x y)
  refine ⟨l.dedup.mergeSort fun x y => decide (R x y), ?_, fun y => ?_⟩
  · have h1 := List.pairwise_mergeSort' R l.dedup
    have h2 : (l.dedup.mergeSort fun x y => decide (R x y)).Nodup :=
      hp.nodup_iff.2 (List.nodup_dedup l)
    exact (h1.and h2).imp fun h => h.1.resolve_left h.2
  · rw [hp.mem_iff, List.mem_dedup]

private theorem exists_enum (m : ℕ) (st vld : ℕ → ℕ) (val : ℕ → ℝ) : ∃ Q, Enum m st vld val Q := by
  choose srt h1 h2 using exists_sorted val
  let F : (k : ℕ) → (ℕ → List (List ℕ)) := fun k => Nat.rec (fun _ => [[]])
    (fun _ f p => if p < m then srt (((List.range' p (nx st m (p + 1) - p)).filter
      fun c => decide (vld c ≠ 0)).flatMap fun c => (f (nx st m (p + 1))).map (c :: ·)) else [[]]) k
  have hF : ∀ k p, F (k + 1) p = if p < m then srt (((List.range' p (nx st m (p + 1) - p)).filter
      fun c => decide (vld c ≠ 0)).flatMap fun c => (F k (nx st m (p + 1))).map (c :: ·)) else
        [[]] := fun _ _ => rfl
  have hst : ∀ k p, m - p ≤ k → F k p = F (m - p) p := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p hk
      rcases Nat.lt_or_ge p m with h3 | h3
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨i, hi⟩ : ∃ i, m - p = i + 1 := ⟨m - p - 1, by omega⟩
        obtain ⟨h4, h5, -, -⟩ := nx_spec (st := st) _ (p + 1) rfl h3
        rw [hi, hF, hF, ih j (by omega) _ (by omega), ← ih i (by omega) _ (by omega)]
      · rw [show m - p = 0 by omega]
        cases k with
        | zero => rfl
        | succ k => rw [hF, ite_eq_right (by omega)]; rfl
  refine ⟨fun p => F (m - p) p, ?_, ?_, ?_⟩
  · simp only [Nat.sub_self]; rfl
  · intro p hp _
    obtain ⟨i, hi⟩ : ∃ i, m - p = i + 1 := ⟨m - p - 1, by omega⟩
    simp only [hi, hF, ite_eq_left hp]
    exact h1 _
  · intro p hp _ y
    obtain ⟨i, hi⟩ : ∃ i, m - p = i + 1 := ⟨m - p - 1, by omega⟩
    obtain ⟨h4, h5, -, -⟩ := nx_spec (st := st) _ (p + 1) rfl hp
    simp only [hi, hF, ite_eq_left hp]
    rw [h2, List.mem_flatMap, hst i _ (by omega)]
    simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨c, ⟨⟨h6, h7⟩, h8⟩, l, hl, rfl⟩
      exact ⟨c, l, rfl, h6, by omega, h8, hl⟩
    · rintro ⟨c, l, rfl, h6, h7, h8, hl⟩
      exact ⟨c, ⟨⟨h6, by omega⟩, h8⟩, l, hl, rfl⟩

private theorem prod_list_range {α : Type*} (f : α → ℝ) : ∀ (L : List α) (g : ℕ → ℝ),
    (∀ k (h : k < L.length), f L[k] = g k) → (L.map f).prod = ∏ k ∈ Finset.range L.length, g k := by
  intro L
  induction L with
  | nil => intro g _; simp
  | cons x L ih =>
    intro g h
    rw [List.map_cons, List.prod_cons, List.length_cons, Finset.prod_range_succ', mul_comm,
      ih (fun k => g (k + 1)) fun k hk => h (k + 1) (Nat.succ_lt_succ hk)]
    congr 1
    exact h 0 (by simp)

section
variable {n m x : ℕ} {a : Fin m → Fin n × Fin n} {r : Fin n} {label : Fin x → Fin n}

/-- Everything known after the preprocessing. -/
private structure Setup (a : Fin m → Fin n × Fin n) (r : Fin n) (w : Fin m → ℝ) (pr cy : ℕ → ℕ)
    (T : List (List (Fin m))) (st vld lim ord : ℕ → ℕ) (val : ℕ → ℝ) : Prop where
  part : PartOK m (words a r) pr
  found : Found a pr cy T
  len : T.flatten.length = m
  block : ∀ D L E, T = D ++ L :: E → Block m st ord D.flatten.length (L.map Fin.val)
  loc : ∀ D L E, T = D ++ L :: E → Local cy vld lim val w D.flatten.length L
  vld0 : ∀ c, m ≤ c → vld c = 0

variable {w : Fin m → ℝ} {pr cy : ℕ → ℕ} {T : List (List (Fin m))} {st vld lim ord : ℕ → ℕ}
  {val : ℕ → ℝ}

private theorem Setup.locals (h : Setup a r w pr cy T st vld lim ord val) :
    Locals cy vld lim val w T 0 := by
  have : ∀ T' D, T = D ++ T' → Locals cy vld lim val w T' D.flatten.length := by
    intro T'
    induction T' with
    | nil => intro D _; trivial
    | cons L E ih =>
      intro D hD
      refine ⟨h.loc D L E hD, ?_⟩
      have := ih (D ++ [L]) (by rw [hD]; simp)
      simpa using this
  simpa using this T [] rfl

private theorem Setup.zero (h : Setup a r w pr cy T st vld lim ord val) (hm : 0 < m) : st 0 ≠ 0 :=
  by
  rcases hT : T with _ | ⟨L, E⟩
  · have := h.len; rw [hT] at this; simp at this; omega
  · have := (h.block [] L E (by rw [hT]; rfl)).first
    simpa using this

/-- Every support tree fits one local choice on every trail. -/
private theorem Setup.fit (h : Setup a r w pr cy T st vld lim ord val)
    (hN : IsBinaryNetwork a r label)
    {S : Finset (Fin m)} (hS : IsSupportTree a r S) {D E : List (List (Fin m))} {L : List (Fin m)}
    (hT : T = D ++ L :: E) : ∃ c, Fits vld lim D.flatten.length L c S := by
  have hL : L ∈ T := by simp [hT]
  obtain ⟨d, ht⟩ := h.found.trail L hL
  have hl := h.loc D L E hT
  have hpos := hl.pos
  have hlt : ∀ x ∈ L.map Fin.val, x < m := by
    intro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2
  have h1 := ((support_iff hN h.part S).1 hS).lad ht hlt
  have h2 := (h1.pat ht.hd (by simpa using hpos) (by simpa using hl.even)).1
  have hmem : ∀ k (hk : k < L.length), L[k] ∈ S ↔ At' (L.map Fin.val) (InS S) k := by
    intro k hk
    rw [at'_iff (by simpa using hk), List.getElem_map, inS_val]
  set s := D.flatten.length with hs
  simp only [List.length_map, List.getElem_map] at h2
  have mk : ∀ c, s ≤ c → c < s + L.length → vld c ≠ 0 →
      (∀ k < L.length, (At' (L.map Fin.val) (InS S) k ↔ Kept s lim c k)) →
      ∃ c, Fits vld lim s L c S := fun c c1 c2 c3 c4 =>
    ⟨c, c1, c2, c3, fun k hk => (hmem k hk).trans (c4 k hk)⟩
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, t, h5, h6, h7⟩
  · have hv := hl.all s le_rfl (by omega) (Or.inl ⟨rfl, h3⟩)
    refine mk s le_rfl (by omega) hv fun k hk => ?_
    rw [h4 k hk]
    rcases (hl.row s le_rfl (by omega) hv).kept with ⟨-, -, g⟩ | ⟨g, -⟩ | ⟨g1, g2, -⟩
    · exact (g k hk).symm
    · omega
    · rcases h3 with h3 | h3
      · omega
      · exact absurd h3 g2
  · have hv := hl.all (s + 1) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, h3, h4⟩))
    refine mk (s + 1) (by omega) (by omega) hv fun k hk => ?_
    rw [h5 k hk]
    rcases (hl.row (s + 1) (by omega) (by omega) hv).kept with ⟨g, -⟩ | ⟨-, -, -, g⟩ | ⟨-, g2, -⟩
    · omega
    · exact (g k hk).symm
    · exact absurd h4 g2
  · have hv := hl.all (s + t) (by omega) (by omega)
      (Or.inr (Or.inr ⟨by omega, h3, by simpa using h4⟩))
    refine mk (s + t) (by omega) (by omega) hv fun k hk => ?_
    rw [h7 k hk]
    rcases (hl.row (s + t) (by omega) (by omega) hv).kept with ⟨-, g, -⟩ | ⟨-, -, g, -⟩ |
      ⟨-, -, -, g⟩
    · rcases g with g | g
      · omega
      · exact absurd g h4
    · exact absurd g h4
    · rw [g k hk, Nat.add_sub_cancel_left]

/-- Arc sets that fit local choices on every trail are support trees. -/
private theorem Setup.support (h : Setup a r w pr cy T st vld lim ord val)
    (hN : IsBinaryNetwork a r label) (hB : IsTreeBased a r) {S : Finset (Fin m)}
    (hS : ∀ D L E, T = D ++ L :: E → ∃ c, Fits vld lim D.flatten.length L c S) :
    IsSupportTree a r S := by
  obtain ⟨S0, hS0⟩ := hB
  rw [support_iff hN h.part]
  refine AdmP.of_lad (cy := cy) (T := T.map (List.map Fin.val)) ?_ ?_
  · intro i hi
    rw [← List.map_flatten]
    exact List.mem_map.2 ⟨⟨i, hi⟩, h.found.cov _, rfl⟩
  · intro L' hL'
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hL'
    obtain ⟨d, ht⟩ := h.found.trail L hL
    refine ⟨d, ht, ?_⟩
    obtain ⟨D, E, hT⟩ := List.append_of_mem hL
    have hl := h.loc D L E hT
    have hpos := hl.pos
    have hlt : ∀ x ∈ L.map Fin.val, x < m := by
      intro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2
    have h1 := ((support_iff hN h.part S0).1 hS0).lad ht hlt
    have h2 := (h1.pat ht.hd (by simpa using hpos) (by simpa using hl.even)).2
    obtain ⟨c, hc⟩ := hS D L E hT
    have hmem : ∀ k < L.length,
        (At' (L.map Fin.val) (InS S) k ↔ Kept D.flatten.length lim c k) := by
      intro k hk
      rw [at'_iff (by simpa using hk), List.getElem_map, inS_val, hc.mem k hk]
    refine Pat.adm ?_ (by simpa using hpos) h2 (by simpa using hl.even)
    simp only [List.length_map, List.getElem_map]
    have h0 := hc.lo
    rcases (hl.row c hc.lo hc.hi hc.vld).kept with ⟨-, g1, g2⟩ | ⟨-, g1, g2, g3⟩ | ⟨g1, g2, g3, g4⟩
    · exact Or.inl ⟨g1, fun i hi => (hmem i hi).trans (g2 i hi)⟩
    · exact Or.inr (Or.inl ⟨g1, g2, fun i hi => (hmem i hi).trans (g3 i hi)⟩)
    · exact Or.inr (Or.inr ⟨g1, g2, c - D.flatten.length, by have := hc.hi; omega, g3,
        fun i hi => (hmem i hi).trans (g4 i hi)⟩)

variable {Q : ℕ → List (List ℕ)}

private theorem Setup.offset (h : Setup a r w pr cy T st vld lim ord val) {D L E}
    (hT : T = D ++ L :: E) : D.flatten.length < m ∧ st D.flatten.length ≠ 0 ∧
      nx st m (D.flatten.length + 1) = D.flatten.length + L.length := by
  have hb := h.block D L E hT
  have := hb.nx
  rw [List.length_map] at this
  exact ⟨hb.lt, hb.first, this⟩

/-- A support tree is described by a listed selection. -/
private theorem Setup.rep (h : Setup a r w pr cy T st vld lim ord val)
    (hN : IsBinaryNetwork a r label)
    (hQ : Enum m st vld val Q) {S : Finset (Fin m)} (hS : IsSupportTree a r S) :
    ∃ y ∈ Q 0, Rep vld lim S T 0 y := by
  have : ∀ T' D, T = D ++ T' → ∃ y ∈ Q D.flatten.length, Rep vld lim S T' D.flatten.length y := by
    intro T'
    induction T' with
    | nil =>
      intro D hD
      rw [List.append_nil] at hD
      subst hD
      exact ⟨[], by rw [h.len, hQ.base]; simp, rfl⟩
    | cons L E ih =>
      intro D hD
      obtain ⟨o1, o2, o3⟩ := h.offset hD
      obtain ⟨c, hc⟩ := h.fit hN hS hD
      obtain ⟨l, hl, hl'⟩ := ih (D ++ [L]) (by rw [hD]; simp)
      simp only [List.flatten_append, List.flatten_singleton, List.length_append] at hl hl'
      refine ⟨c :: l, ?_, c, l, rfl, hc, hl'⟩
      rw [hQ.mem _ o1 o2]
      exact ⟨c, l, rfl, hc.lo, by rw [o3]; exact hc.hi, hc.vld, by rw [o3]; exact hl⟩
  simpa using this T [] rfl

/-- Marking the arcs kept by a listed selection yields a set described by it. -/
private theorem Setup.marks (h : Setup a r w pr cy T st vld lim ord val) (hQ : Enum m st vld val Q)
    {S : Finset (Fin m)} {y : List ℕ} (hy : y ∈ Q 0)
    (hS : ∀ j < m, ∀ c ∈ y, nx st m (c + 1) = nx st m (j + 1) →
      (InS S (ord j) ↔ Keeps (parF st) (lim c) j)) : Rep vld lim S T 0 y := by
  have : ∀ T' D, T = D ++ T' → ∀ y ∈ Q D.flatten.length,
      (∀ j < m, ∀ c ∈ y, nx st m (c + 1) = nx st m (j + 1) →
        (InS S (ord j) ↔ Keeps (parF st) (lim c) j)) → Rep vld lim S T' D.flatten.length y := by
    intro T'
    induction T' with
    | nil =>
      intro D hD y hy _
      rw [List.append_nil] at hD
      subst hD
      rw [h.len, hQ.base] at hy
      exact List.mem_singleton.1 hy
    | cons L E ih =>
      intro D hD y hy hyS
      obtain ⟨o1, o2, o3⟩ := h.offset hD
      obtain ⟨c, l, rfl, h1, h2, h3, h4⟩ := (hQ.mem _ o1 o2 y).1 hy
      have hb := h.block D L E hD
      have hle := hb.le
      rw [List.length_map] at hle
      refine ⟨c, l, rfl, ⟨h1, by rw [← o3]; exact h2, h3, fun k hk => ?_⟩, ?_⟩
      · have hk' : k < (L.map Fin.val).length := by simpa using hk
        have h5 := hyS (D.flatten.length + k) (by omega) c (by simp) (by
          rw [nx_block o1 h1 h2]; exact (nx_block o1 (by omega) (by omega)).symm)
        rw [hb.ord k hk', List.getElem_map, inS_val] at h5
        rw [h5, Keeps, hb.par k hk', Kept]
        by_cases h6 : k % 2 = 0 <;> simp [h6]
      · have := ih (D ++ [L]) (by rw [hD]; simp) l
          (by
            rw [List.flatten_append, List.flatten_singleton, List.length_append, ← o3]
            exact h4) (fun j hj d hd => hyS j hj d (by simp [hd]))
        simpa using this
  simpa using this T [] rfl y (by simpa using hy) hS

private theorem Rep.fits {S : Finset (Fin m)} : ∀ (T' D : List (List (Fin m))) (y : List ℕ),
    Rep vld lim S T' D.flatten.length y → ∀ D' L E, T' = D' ++ L :: E →
      ∃ c, Fits vld lim (D ++ D').flatten.length L c S := by
  intro T'
  induction T' with
  | nil => intro D y _ D' L E h; simp at h
  | cons M T' ih =>
    rintro D y ⟨c, l, rfl, h1, h2⟩ D' L E h
    cases D' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨c, by simpa using h1⟩
    | cons N D' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih (D ++ [M]) l (by simpa using h2) D' L E h
      simpa using this

/-- The place `j` holds the arc number `j` of the concatenated trails. -/
private theorem Setup.get (h : Setup a r w pr cy T st vld lim ord val) :
    ∀ j < m, ∃ hj : j < T.flatten.length, ord j = (T.flatten[j]).val := by
  intro j hj
  have hj' : j < (T.map (List.map Fin.val)).flatten.length := by
    rw [← List.map_flatten, List.length_map, h.len]; exact hj
  obtain ⟨D', L', E', h1, h2, h3⟩ := split_at hj'
  obtain ⟨D, E1, h4, rfl, h5⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨L, E, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h5
  rw [← List.map_flatten, List.length_map] at h2 h3
  rw [List.length_map] at h3
  have hb := (h.block D L E h4).ord (j - D.flatten.length) (by rw [List.length_map]; omega)
  rw [show D.flatten.length + (j - D.flatten.length) = j by omega, List.getElem_map] at hb
  refine ⟨by rw [h.len]; exact hj, ?_⟩
  rw [hb]
  congr 1
  simp only [h4, List.flatten_append, List.flatten_cons]
  rw [List.getElem_append_right h2, List.getElem_append_left (by omega)]

private theorem Setup.ord_lt (h : Setup a r w pr cy T st vld lim ord val) : ∀ j < m, ord j < m := by
  intro j hj
  obtain ⟨_, h2⟩ := h.get j hj
  rw [h2]; exact Fin.isLt _

private theorem Setup.ord_inj (h : Setup a r w pr cy T st vld lim ord val) :
    ∀ i < m, ∀ j < m, ord i = ord j → i = j := by
  intro i hi j hj hij
  obtain ⟨h1, h2⟩ := h.get i hi
  obtain ⟨h3, h4⟩ := h.get j hj
  exact (h.found.nodup.getElem_inj_iff).1 (Fin.ext (by rw [← h2, ← h4, hij]))

/-- Listed selections describe exactly the support trees. -/
private theorem Setup.exists_tree (h : Setup a r w pr cy T st vld lim ord val)
    (hN : IsBinaryNetwork a r label) (hB : IsTreeBased a r) (hQ : Enum m st vld val Q) {y : List ℕ}
    (hy : y ∈ Q 0) : ∃ S, IsSupportTree a r S ∧ Rep vld lim S T 0 y := by
  classical
  have hm := net_pos hN
  let S : Finset (Fin m) := Finset.univ.filter fun i => ∃ j < m, ord j = i ∧
    ∃ c ∈ y, nx st m (c + 1) = nx st m (j + 1) ∧ Keeps (parF st) (lim c) j
  have hy0 : y ∈ Q (nx st m 0) := by rwa [nx_start hm (h.zero hm)]
  have hinj := h.ord_inj
  have hrep : Rep vld lim S T 0 y := by
    refine h.marks hQ hy fun j hj c hc hcj => ?_
    constructor
    · rintro ⟨h1, h2⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      obtain ⟨j', hj', h3, c', hc', h4, h5⟩ := h2
      obtain rfl := hinj j' hj' j hj h3
      rwa [hQ.same (Nat.zero_le m) hy0 hc hc' (hcj.trans h4.symm)]
    · intro h1
      have h2 := h.ord_lt j hj
      refine ⟨h2, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hj, rfl, c, hc, hcj, h1⟩
  refine ⟨S, h.support hN hB fun D L E hT => ?_, hrep⟩
  simpa using Rep.fits T [] y (by simpa using hrep) D L E hT

private theorem Setup.pos (h : Setup a r w pr cy T st vld lim ord val) (hw : ∀ i, 0 < w i) :
    ∀ c, vld c ≠ 0 → 0 < val c := by
  classical
  intro c hc
  have hcm : c < m := by by_contra hcon; exact hc (h.vld0 c (by omega))
  have hj' : c < (T.map (List.map Fin.val)).flatten.length := by
    rw [← List.map_flatten, List.length_map, h.len]; exact hcm
  obtain ⟨D', L', E', h1, h2, h3⟩ := split_at hj'
  obtain ⟨D, E1, h4, rfl, h5⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨L, E, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h5
  rw [← List.map_flatten, List.length_map] at h2 h3
  rw [List.length_map] at h3
  have hl := h.loc D L E h4
  -- the arcs of the trail kept by `c`
  let S : Finset (Fin m) := Finset.univ.filter fun i =>
    ∃ k, ∃ hk : k < L.length, L[k] = i ∧ Kept D.flatten.length lim c k
  rw [hl.val c h2 h3 hc S (by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k', hk', h6, h7⟩
      rwa [← (hl.nodup.getElem_inj_iff).1 h6]
    · intro h6; exact ⟨k, hk, rfl, h6⟩)]
  refine List.prod_pos fun z hz => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
  split_ifs
  · exact hw i
  · exact one_pos

private theorem Setup.nonempty (h : Setup a r w pr cy T st vld lim ord val)
    (hN : IsBinaryNetwork a r label)
    (hB : IsTreeBased a r) :
    ∀ p < m, st p ≠ 0 → ∃ c, p ≤ c ∧ c < nx st m (p + 1) ∧ vld c ≠ 0 := by
  intro p hp hs
  obtain ⟨S0, hS0⟩ := hB
  have hj' : p < (T.map (List.map Fin.val)).flatten.length := by
    rw [← List.map_flatten, List.length_map, h.len]; exact hp
  obtain ⟨D', L', E', h1, h2, h3⟩ := split_at hj'
  obtain ⟨D, E1, h4, rfl, h5⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨L, E, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h5
  rw [← List.map_flatten, List.length_map] at h2 h3
  have h6 : p = D.flatten.length := by
    by_contra hcon
    have := (h.block D L E h4).mid (p - D.flatten.length) (by omega) (by omega)
    rw [show D.flatten.length + (p - D.flatten.length) = p by omega] at this
    exact hs this
  subst h6
  obtain ⟨c, hc⟩ := h.fit hN hS0 h4
  exact ⟨c, hc.lo, by rw [(h.offset h4).2.2]; exact hc.hi, hc.vld⟩

end

/-! ### Correctness of the preprocessing -/

private theorem exists_lift {m : ℕ} : ∀ l : List ℕ, (∀ y ∈ l, y < m) →
    ∃ l' : List (Fin m), l'.map Fin.val = l := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons y l ih =>
    intro h
    obtain ⟨l', hl'⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨⟨y, h y (by simp)⟩ :: l', by simp [hl']⟩

private theorem exists_lift2 {m : ℕ} : ∀ T : List (List ℕ), (∀ L ∈ T, ∀ y ∈ L, y < m) →
    ∃ T' : List (List (Fin m)), T'.map (List.map Fin.val) = T := by
  intro T
  induction T with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons L T ih =>
    intro h
    obtain ⟨T', hT'⟩ := ih fun M hM => h M (by simp [hM])
    obtain ⟨L', hL'⟩ := exists_lift L (h L (by simp))
    exact ⟨L' :: T', by simp [hT', hL']⟩

private theorem poF_congr {m : ℕ} {st par par' : ℕ → ℕ} {W : ℕ → ℝ} (h : ∀ p < m, par p = par' p) :
    ∀ p < m, poF st par W p = poF st par' W p := by
  intro p
  induction p with
  | zero => intro hp; rw [poF, poF, h 0 hp]
  | succ p ih => intro hp; rw [poF, poF, h _ hp, ih (by omega)]

/-- Every arc missed by the first traversal has both of its neighbours missed as well. -/
private theorem miss_cyc {m : ℕ} {pr cy : ℕ → ℕ} (hl : Links m pr) {T : List (List ℕ)}
    (hT : TDone m pr (fun _ => 0) T) (hcy : ∀ i < m, cy i = 1 - if i ∈ T.flatten then 1 else 0) :
    ∀ i < m, cy i ≠ 0 → ∀ b < 2, ∃ j, pr (2 * i + b) = j + 1 ∧ cy j ≠ 0 := by
  intro i hi hc b hb
  have h1 : i ∉ T.flatten := by
    intro h; rw [hcy i hi, ite_eq_left h] at hc; exact hc rfl
  rcases hq : pr (2 * i + b) with _ | j
  · exfalso
    refine h1 (hT.scn i hi ?_)
    interval_cases b
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
  · refine ⟨j, rfl, ?_⟩
    have h2 := (hl.lt b hb i j hq).2.1
    rw [hcy j h2, ite_eq_right]
    · simp
    · intro h3
      obtain ⟨L, hL, hj⟩ := List.mem_flatten.1 h3
      exact h1 (List.mem_flatten.2 ⟨L, hL, (hT.good L hL).2 j hj b hb i (hl.symm b hb i j hq)⟩)

/-- The second traversal reaches every arc. -/
private theorem second_cov {m : ℕ} {pr cy : ℕ → ℕ} {T T' : List (List ℕ)}
    (hT : TDone m pr (fun _ => 0) T) (hcy : ∀ i < m, cy i = 1 - if i ∈ T.flatten then 1 else 0)
    (hT' : TDone m pr cy T') : ∀ i < m, i ∈ T'.flatten := by
  intro i hi
  by_cases hc : cy i = 0
  · have h1 : i ∈ T.flatten := by
      by_contra h; rw [hcy i hi, ite_eq_right h] at hc; omega
    obtain ⟨L, hL, hiL⟩ := List.mem_flatten.1 h1
    obtain ⟨⟨d, hp⟩, -⟩ := hT.good L hL
    have hpos := List.length_pos_of_ne_nil (hT.ne L hL)
    have h2 := (hp.start L[0] (List.getElem?_eq_getElem hpos)).1
    have h3 : Startable pr cy L[0] := by
      rcases h2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact absurd rfl h2
    have h4 : L[0] < m := hT.lt _ (List.mem_flatten.2 ⟨L, hL, List.getElem_mem hpos⟩)
    obtain ⟨M, hM, h5⟩ := List.mem_flatten.1 (hT'.scn _ h4 h3)
    have h6 : ∀ k (hk : k < L.length), L[k] ∈ M := by
      intro k
      induction k with
      | zero => intro _; exact h5
      | succ k ih =>
        intro hk
        exact (hT'.good M hM).2 _ (ih (by omega)) _ (Nat.mod_lt _ (by omega)) _
          (hp.walk k _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hk))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hiL
    exact List.mem_flatten.2 ⟨M, hM, h6 k hk⟩
  · exact hT'.scn i hi (Or.inr (Or.inr hc))

private theorem prep_spec {n m x : ℕ} {a : Fin m → Fin n × Fin n} {r : Fin n}
    {label : Fin x → Fin n}
    (hN : IsBinaryNetwork a r label) (w : Fin m → ℝ) :
    ∃ pr cy T st vld lim par ord val, Setup a r w pr cy T st vld lim ord val ∧
      (∀ p < m, par p = parF st p) ∧ ((∀ i, 0 < w i) → ∀ Q, Enum m st vld val Q →
        Ready m st vld lim par ord val Q 0 (exec m (wext w) prep (st0 (words a r)))) ∧
      (exec m (wext w) prep (st0 (words a r))).o = [] := by
  classical
  have hm := net_pos hN
  set W0 := wext w with hW0
  set σ0 := st0 (words a r) with hσ0
  set σ1 := exec m W0 partner σ0 with hσ1
  set σ2 := exec m W0 trav σ1 with hσ2
  set σ3 := exec m W0 mid σ2 with hσ3
  set σ4 := exec m W0 trav σ3 with hσ4
  set σ5 := exec m W0 parity σ4 with hσ5
  set σ6 := exec m W0 suffix σ5 with hσ6
  set σ7 := exec m W0 rows σ6 with hσ7
  set σ8 := exec m W0 ptrs σ7 with hσ8
  have hprep : exec m W0 prep σ0 = σ8 := rfl
  have z0 : ∀ f, f ≠ 4 → ∀ i, σ0.a f i = 0 := by intro f hf i; simp [hσ0, st0, hf]
  -- partners
  have hpart : PartOK m (words a r) (σ1.a aPR) := partner_spec (by funext i; simp [hσ0, st0])
    (z0 _ (by decide)) (z0 _ (by decide)) (net_two hN)
  set pr := σ1.a aPR with hpr
  have hl := net_links hN hpart
  -- first traversal
  obtain ⟨T1, hT1, -, hsta1, hvis1⟩ := trav_spec (w := W0) hl (cy := fun _ => 0)
    (fun _ _ h => absurd rfl h) (σ := σ1) rfl
    (by rw [hσ1, exec_frame _ _ _ _ _ (by decide)]; funext i; exact z0 _ (by decide) i)
    (by rw [hσ1, exec_frame _ _ _ _ _ (by decide)]; exact z0 _ (by decide))
    (by rw [hσ1, exec_frame _ _ _ _ _ (by decide)]; exact z0 _ (by decide))
  rw [← hσ2] at hsta1 hvis1
  have hlen1 : T1.flatten.length ≤ m := by
    have := (List.subperm_of_subset hT1.nodup (l₂ := List.range m)
      (fun x hx => List.mem_range.2 (hT1.lt x hx))).length_le
    simpa using this
  obtain ⟨hcy, hvis3, hsta3⟩ := mid_spec (w := W0) (m := m) (σ := σ2)
    (fun i hi => by
      rw [hvis1, ite_eq_right]; intro h; have := hT1.lt i h; omega)
    (fun i hi => by
      rw [hsta1, List.getD_eq_default]; rw [flags_length hT1.ne]; omega)
  rw [← hσ3] at hcy hvis3 hsta3
  set cy := σ3.a aCYC with hcydef
  have hcy' : ∀ i < m, cy i = 1 - if i ∈ T1.flatten then 1 else 0 := fun i hi => by
    rw [hcy i hi, hvis1]
  have hK := miss_cyc hl hT1 hcy'
  -- second traversal
  obtain ⟨T2, hT2, hord2, hsta2, -⟩ := trav_spec (w := W0) hl hK (σ := σ3)
    (by rw [hσ3, exec_frame _ _ _ _ _ (by decide), hσ2, exec_frame _ _ _ _ _ (by decide)])
    rfl hvis3 hsta3
  rw [← hσ4] at hord2 hsta2
  have hcov := second_cov hT1 hcy' hT2
  have hlen2 : T2.flatten.length = m := by
    have h1 := (List.subperm_of_subset hT2.nodup (l₂ := List.range m)
      (fun x hx => List.mem_range.2 (hT2.lt x hx))).length_le
    have h2 := (List.subperm_of_subset (List.nodup_range (n := m)) (l₂ := T2.flatten)
      (fun x hx => hcov x (List.mem_range.1 hx))).length_le
    simp only [List.length_range] at h1 h2
    omega
  rw [hlen2] at hord2
  set st := σ4.a aSTA with hst
  set ord := σ4.a aORD with hord
  have hordm : ∀ p < m, ord p < m := fun p hp => hT2.lt _ (List.mem_of_getElem? (hord2 p hp))
  have hst0 : st 0 ≠ 0 := by
    rw [hsta2]
    cases hT : T2 with
    | nil => rw [hT] at hlen2; simp at hlen2; omega
    | cons L T => simp [flags]
  -- parity and suffix products
  obtain ⟨hpar, hRW⟩ := parity_spec (w := W0) (σ := σ4) hst0 hordm
  rw [← hσ5] at hpar hRW
  have hsuf := suffix_spec (m := m) (w := W0) (σ := σ5)
  rw [← hσ6] at hsuf
  have e5 : σ5.a aSTA = st := by rw [hσ5, exec_frame _ _ _ _ _ (by decide)]
  rw [e5] at hsuf
  set par := σ5.a aPAR with hpardef
  set W := σ5.r rRW with hW
  set ev := σ6.a aEV with hev
  set so := σ6.r rSO with hso
  set se := σ6.r rSE with hse
  have f6 : ∀ g, g ∉ wr suffix → σ6.a g = σ5.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have f5 : ∀ g, g ∉ wr parity → σ5.a g = σ4.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have f4 : ∀ g, g ∉ wr trav → σ4.a g = σ3.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have f3 : ∀ g, g ∉ wr mid → σ3.a g = σ2.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have f2 : ∀ g, g ∉ wr trav → σ2.a g = σ1.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have f1 : ∀ g, g ∉ wr partner → σ1.a g = σ0.a g := fun g hg => exec_frame _ _ _ _ _ hg
  have c6 : σ6.a aCYC = cy := by
    rw [f6 _ (by decide), f5 _ (by decide), f4 _ (by decide)]
  have o6 : σ6.a aORD = ord := by rw [f6 _ (by decide), f5 _ (by decide)]
  have s6 : σ6.a aSTA = st := by rw [f6 _ (by decide), e5]
  have v6 : ∀ p, σ6.a aVLD p = 0 := by
    intro p
    rw [f6 _ (by decide), f5 _ (by decide), f4 _ (by decide), f3 _ (by decide), f2 _ (by decide),
      f1 _ (by decide)]
    exact z0 _ (by decide) p
  -- local choices
  have hparst : ∀ p < m, st p ≠ 0 → par p ≠ 0 := by
    intro p hp hs
    rw [hpar p hp]
    cases p with
    | zero => exact one_ne_zero
    | succ p => rw [parF, ite_eq_right hs]; exact one_ne_zero
  obtain ⟨hrow, hvld0⟩ := rows_spec (w := W0) (σ := σ6) (st := st) (ev := ev)
    (cy := fun p => cy (ord p)) (par := par) (W := W) (so := so) (se := se) s6 rfl
    (fun p _ => by rw [c6, o6]) (by rw [f6 _ (by decide)])
    (by rw [hσ6, exec_frameR _ _ _ _ _ (by decide)]) rfl rfl v6 hst0 hparst
    (fun p hp hs h0 => by
      have h1 := (hsuf p hp).ev
      by_cases h2 : Last m st p
      · rw [ite_eq_left h2, h0] at h1; omega
      · unfold Last at h2; push Not at h2; exact ⟨by omega, h2.2⟩)
  rw [← hσ7] at hrow hvld0
  set vld := σ7.a aVLD with hvld
  set lim := σ7.a aLIM with hlim
  set val := σ7.r rVAL with hval
  have hsuf' : ∀ p < m, SufOK m st (parF st) ev W so se p := fun p hp => by
    obtain ⟨g1, g2, g3⟩ := hsuf p hp
    rw [hpar p hp] at g1 g2
    exact ⟨g1, g2, g3⟩
  have hrow' : ∀ p < m, RowOK m st ev (fun p => cy (ord p)) (parF st) W so se vld lim val p :=
    fun p hp => by
      obtain ⟨g1, g2, g3, g4⟩ := hrow p hp
      rw [hpar p hp, poF_congr hpar p hp] at g3
      rw [hpar p hp] at g4
      exact ⟨g1, g2, g3, g4⟩
  -- the trails as lists of arcs
  obtain ⟨T, hTT⟩ := exists_lift2 (m := m) T2 fun L hL y hy =>
    hT2.lt y (List.mem_flatten.2 ⟨L, hL, hy⟩)
  have hfl : T2.flatten = T.flatten.map Fin.val := by rw [← hTT, List.map_flatten]
  have hmemT : ∀ L ∈ T, L.map Fin.val ∈ T2 := fun L hL => by
    rw [← hTT]; exact List.mem_map_of_mem hL
  have hndT : T.flatten.Nodup := by
    have := hT2.nodup; rw [hfl] at this; exact List.Nodup.of_map _ this
  have htr : ∀ L ∈ T, ∃ d, Trail pr cy d (L.map Fin.val) := fun L hL =>
    (hT2.good _ (hmemT L hL)).trail hl hK (hT2.ne _ (hmemT L hL))
      ((List.nodup_flatten.1 hT2.nodup).1 _ (hmemT L hL))
      (fun y hy => hT2.lt y (List.mem_flatten.2 ⟨_, hmemT L hL, hy⟩))
  have hfound : Found a pr cy T := by
    refine ⟨hl, zig_iff hN hpart, hK, hndT, ?_, fun L hL => (hT2.good _ (hmemT L hL)).2, htr, ?_⟩
    · intro i
      have := hcov i i.2
      rw [hfl, List.mem_map] at this
      obtain ⟨j, hj, hij⟩ := this
      rwa [← Fin.ext hij]
    · have := hT2.heads
      rw [← hTT, List.map_map, List.pairwise_map] at this
      refine this.imp ?_
      intro L M h h1 h2
      rcases L with _ | ⟨y, L⟩
      · simp at h1
      rcases M with _ | ⟨z, M⟩
      · simp at h2
      simpa using h
  have hblk : ∀ D L E, T = D ++ L :: E → Block m st ord D.flatten.length (L.map Fin.val) := by
    intro D L E hT
    have := block_of hT2.ne hlen2 hsta2 hord2 (D := D.map (List.map Fin.val))
      (E := E.map (List.map Fin.val)) (L := L.map Fin.val) (by rw [← hTT, hT]; simp)
    rwa [← List.map_flatten, List.length_map] at this
  have hloc : ∀ D L E, T = D ++ L :: E → Local cy vld lim val w D.flatten.length L := by
    intro D L E hT
    have hL : L ∈ T := by simp [hT]
    have hb := hblk D L E hT
    obtain ⟨d, ht⟩ := htr L hL
    have hpos : 0 < L.length := by simpa using hb.pos
    have hle := hb.le
    rw [List.length_map] at hle
    have h0 : ord D.flatten.length = L[0] := by
      have := hb.ord 0 hb.pos; rwa [add_zero, List.getElem_map] at this
    refine ⟨hpos, hfound.nodup_of hL, fun h => ?_, ?_, ?_, ?_⟩
    · have := (ht.close (by simpa using h)).2.2; simpa using this
    · intro c h1 h2 h3
      have := ((hb.row hsuf' hrow' h1 (by simpa using h2)).1 h3).1
      simpa only [List.length_map, h0] using this
    · intro c h1 h2 h3 S hS
      have := ((hb.row hsuf' hrow' h1 (by simpa using h2)).1 h3).2
      rw [List.length_map] at this
      rw [this]
      refine (prod_list_range _ L _ fun k hk => ?_).symm
      have h4 : W (D.flatten.length + k) = w L[k] := by
        rw [hRW _ (by omega), ← hord, hb.ord k (by simpa using hk), hW0, wext,
          List.getElem_map, dite_eq_left (Fin.isLt _)]
      rw [fac, h4]
      simp only [hS k hk]
    · intro c h1 h2 h3
      refine (hb.row hsuf' hrow' h1 (by simpa using h2)).2 ?_
      simpa only [List.length_map, h0] using h3
  have hset : Setup a r w pr cy T st vld lim ord val :=
    ⟨hpart, hfound, by have := hlen2; rwa [hfl, List.length_map] at this, hblk, hloc, hvld0⟩
  refine ⟨pr, cy, T, st, vld, lim, par, ord, val, hset, hpar, ?_, ?_⟩
  · intro hw Q hQ
    rw [hprep]
    obtain ⟨q1, q2, q3, q4⟩ := ptrs_spec (m := m) (w := W0) (σ := σ7)
    have f8 : ∀ g, g ∉ wr ptrs → σ8.a g = σ7.a g := fun g hg => exec_frame _ _ _ _ _ hg
    have f7 : ∀ g, g ∉ wr rows → σ7.a g = σ6.a g := fun g hg => exec_frame _ _ _ _ _ hg
    have s7 : σ7.a aSTA = st := by rw [f7 _ (by decide), s6]
    rw [← hσ8] at q1 q2 q3 q4
    rw [s7] at q1
    refine ⟨by rw [f8 _ (by decide), s7], f8 _ (by decide), f8 _ (by decide), ?_, ?_,
      exec_frameR _ _ _ _ _ (by decide), by rw [q3, zero_mul], q4, ?_⟩
    · rw [f8 _ (by decide), f7 _ (by decide), f6 _ (by decide)]
    · rw [f8 _ (by decide), f7 _ (by decide), o6]
    · refine Tab.init hQ (hset.pos hw) q1 fun x => ?_
      rw [q2]
      split_ifs with h
      · rfl
      · rw [hσ7, exec_frameR _ _ _ _ _ (by decide), hσ6, exec_frameR _ _ _ _ _ (by decide), hσ5,
          exec_frameR _ _ _ _ _ (by decide), hσ4, exec_frameR _ _ _ _ _ (by decide), hσ3,
          exec_frameR _ _ _ _ _ (by decide), hσ2, exec_frameR _ _ _ _ _ (by decide), hσ1,
          exec_frameR _ _ _ _ _ (by decide)]
        rfl
  · exact exec_quiet _ _ _ _ (by decide)

/-! ### The ranking theorem -/

private theorem out_len {m : ℕ} (P : List RankingInstr) (inp : List ℕ) (w : Fin m → ℝ) (t : ℕ) :
    (rankingRun P inp w t).outputRev.length ≤ t := by
  have step : ∀ s : RankingState, (rankingStep P s).outputRev.length ≤ s.outputRev.length + 1 := by
    intro s
    unfold rankingStep
    rcases h : P[s.pc]? with _ | i
    · simp
    · cases i <;> simp
  induction t with
  | zero => simp [rankingRun, rankingInit]
  | succ t ih =>
    have := step (rankingRun P inp w t)
    rw [rankingRun, Function.iterate_succ_apply']
    exact this.trans (Nat.add_le_add_right ih 1)

private theorem tokens_append {m : ℕ} (L M : List (Finset (Fin m))) :
    outputTokens (L ++ M) = outputTokens L ++ outputTokens M := by
  simp [outputTokens]

private theorem tokens_len {m : ℕ} : ∀ L : List (Finset (Fin m)), (∀ S ∈ L, m ≤ 2 * S.card) →
    L.length * m ≤ 2 * (outputTokens L).length := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons S L ih =>
    intro h
    have h1 := ih fun S hS => h S (by simp [hS])
    have h2 := h S (by simp)
    have h3 : (outputTokens (S :: L)).length = S.card + 1 + (outputTokens L).length := by
      simp [outputTokens]; omega
    rw [h3, List.length_cons, Nat.succ_mul]
    omega

section
variable {n m x : ℕ} {a : Fin m → Fin n × Fin n} {r : Fin n} {label : Fin x → Fin n}
  {w : Fin m → ℝ} {pr cy : ℕ → ℕ} {T : List (List (Fin m))} {st vld lim par ord : ℕ → ℕ}
  {val : ℕ → ℝ} {Q : ℕ → List (List ℕ)}

/-- The printed arcs are the sorted indices of the arc set `S` represented by the selection `y`. -/
private theorem Setup.printed (h : Setup a r w pr cy T st vld lim ord val)
    (hpar : ∀ p < m, par p = parF st p) (hQ : Enum m st vld val Q) {y l : List ℕ} (hy : y ∈ Q 0)
    (hl : IsPrinted m st lim par ord y l) {S : Finset (Fin m)} (hS : Rep vld lim S T 0 y) :
    l = (S.sort (· ≤ ·)).map Fin.val := by
  classical
  obtain ⟨mk, rfl, h1⟩ := hl
  let S' : Finset (Fin m) := Finset.univ.filter fun i => mk i ≠ 0
  have hS' : Rep vld lim S' T 0 y := by
    refine h.marks hQ hy fun j hj c hc hcj => ?_
    have h2 := h1 j hj c hc hcj
    rw [Keeps, hpar j hj] at h2
    rw [Keeps, ← h2]
    constructor
    · rintro ⟨_, h3⟩; simpa [S'] using h3
    · intro h3; exact ⟨h.ord_lt j hj, by simpa [S'] using h3⟩
  have e : S = S' := by
    ext i; exact Rep.inj T 0 y hS hS' i (h.found.cov i)
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _) ?_ ?_
  · rw [List.pairwise_map]
    exact (Finset.sortedLT_sort S).pairwise
  · intro i
    rw [e]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, Finset.mem_sort]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨⟨i, h2⟩, by simpa [S'] using h3, rfl⟩
    · rintro ⟨j, h2, rfl⟩; exact ⟨j.2, by simpa [S'] using h2⟩

/-- The rounds of the program print the listed support trees in order. -/
private theorem rounds_spec (h : Setup a r w pr cy T st vld lim ord val)
    (hN : IsBinaryNetwork a r label)
    (hB : IsTreeBased a r) (hw : ∀ i, 0 < w i) (hpar : ∀ p < m, par p = parF st p)
    (hQ : Enum m st vld val Q)
    (hr : Ready m st vld lim par ord val Q 0 (exec m (wext w) prep (st0 (words a r))))
    (ho : (exec m (wext w) prep (st0 (words a r))).o = []) {g : List ℕ → Finset (Fin m)}
    (hg : ∀ y ∈ Q 0, Rep vld lim (g y) T 0 y) (k : ℕ) :
    Ready m st vld lim par ord val Q k (rounds m (wext w) (words a r) prep rnd k) ∧
      (k ≤ (Q 0).length → (rounds m (wext w) (words a r) prep rnd k).o.reverse =
        outputTokens (((Q 0).take k).map g)) := by
  have hm := net_pos hN
  induction k with
  | zero => exact ⟨hr, fun _ => by simp [rounds, ho, outputTokens]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := round_spec (w := wext w) ih.1 (h.zero hm) hm h.ord_inj hQ (h.pos hw)
      (h.nonempty hN hB)
    have e : rounds m (wext w) (words a r) prep rnd (k + 1) =
        (exec m (wext w) rnd (rounds m (wext w) (words a r) prep rnd k)).so none := by
      simp only [rounds, Function.iterate_succ_apply']
    rw [e]
    refine ⟨h1, fun hk => ?_⟩
    have hy : (Q 0)[k]? = some (Q 0)[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨l, hl, hl'⟩ := h2 _ hy
    have hy' : (Q 0)[k] ∈ Q 0 := List.getElem_mem _
    rw [hl', h.printed hpar hQ hy' hl (hg _ hy'), List.take_add_one, hy, List.map_append,
      tokens_append, ← ih.2 (by omega)]
    simp [outputTokens]

end

section
variable {n m x : ℕ} {a : Fin m → Fin n × Fin n} {r : Fin n} {label : Fin x → Fin n}

/-- The program lists the top `k` support trees with linear delay. -/
private theorem ranking_main (hN : IsBinaryNetwork a r label) (hB : IsTreeBased a r) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {k : ℕ} (hk : k ≤ (supportTrees a r).card) :
    ∃ L, IsTopK a r w k L ∧ HasLinearDelay 60053 (prog prep rnd) a r w L := by
  classical
  have hm := net_pos hN
  obtain ⟨pr, cy, T, st, vld, lim, par, ord, val, hset, hpar, hready, ho⟩ := prep_spec hN w
  obtain ⟨Q, hQ⟩ := exists_enum m st vld val
  choose! g hg1 hg2 using fun y (hy : y ∈ Q 0) => hset.exists_tree hN hB hQ hy
  have hst := hset.zero hm
  have hmem : ∀ S, IsSupportTree a r S ↔ S ∈ supportTrees a r := fun S => by
    simp [supportTrees]
  have hloc := hset.locals
  have hinj : ∀ y ∈ Q 0, ∀ y' ∈ Q 0, g y = g y' → y = y' := fun y hy y' hy' he =>
    Rep.unique T 0 y y' hloc (hg2 y hy) (by rw [he]; exact hg2 y' hy')
  have hall : ∀ S, IsSupportTree a r S → ∃ y ∈ Q 0, g y = S := by
    intro S hS
    obtain ⟨y, hy, hy'⟩ := hset.rep hN hQ hS
    refine ⟨y, hy, ?_⟩
    ext i; exact Rep.inj T 0 y (hg2 y hy) hy' i (hset.found.cov i)
  have hnd : ((Q 0).map g).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (hQ.sorted 0 hm hst).imp_of_mem fun {y y'} hy hy' h he => ?_
    rw [hinj y hy y' hy' he] at h
    exact prec_irrefl val _ h
  have hcard : (supportTrees a r).card = (Q 0).length := by
    have : supportTrees a r = ((Q 0).map g).toFinset := by
      ext S
      rw [← hmem, List.mem_toFinset, List.mem_map]
      exact ⟨hall S, by rintro ⟨y, hy, rfl⟩; exact hg1 y hy⟩
    rw [this, List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hcard] at hk
  have hord : ∀ y ∈ Q 0, ∀ y' ∈ Q 0, prec val y y' → RanksBefore a r w (g y) (g y') :=
    fun y hy y' hy' h => (Rep.before hset.found.eq hset.found.nodup hset.found.cov
      ((hmem _).1 (hg1 y hy)) ((hmem _).1 (hg1 y' hy')) hloc (hg2 y hy) (hg2 y' hy')).2 h
  have hlen : (((Q 0).take k).map g).length = k := by simp [hk]
  refine ⟨((Q 0).take k).map g, ⟨hlen, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hnd.sublist ((List.take_sublist k _).map g)
  · intro S hS
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hS
    exact hg1 y (List.mem_of_mem_take hy)
  · rw [List.pairwise_map]
    refine ((hQ.sorted 0 hm hst).sublist (List.take_sublist k _)).imp_of_mem
      fun {y y'} hy hy' h => ?_
    exact hord y (List.mem_of_mem_take hy) y' (List.mem_of_mem_take hy') h
  · intro S hS S' hS' hnot
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hS
    obtain ⟨y', hy', rfl⟩ := hall S' hS'
    refine hord y (List.mem_of_mem_take hy) y' hy' ?_
    have h1 := hQ.sorted 0 hm hst
    rw [← List.take_append_drop k (Q 0)] at h1 hy'
    rcases List.mem_append.1 hy' with h2 | h2
    · exact absurd (List.mem_map_of_mem h2) hnot
    · exact (List.pairwise_append.1 h1).2.2 y hy y' h2
  · obtain ⟨τ, t0, tm, td, th⟩ := driver wf_prep wf_rnd (cst_prep hm) (cst_rnd hm) hm a r w
    have hsum : ∀ j, τ j ≤ 60053 * j * m := by
      intro j
      induction j with
      | zero => rw [t0]; exact Nat.zero_le _
      | succ j ih =>
        have := td j
        have e : 60053 * (j + 1) * m = 60053 * j * m + (30000 + 30000 + 53) * m := by ring
        omega
    have hround := rounds_spec hset hN hB hw hpar hQ (hready hw Q hQ) ho hg2
    refine ⟨fun i => τ i.val, ⟨t0, fun i j hij => tm hij, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      rw [hlen] at hi
      cases i with
      | zero =>
        simp only [t0]
        simp [rankingRun, rankingInit, outputTokens]
      | succ i =>
        simp only
        rw [(th i).1, (hround (i + 1)).2 (by omega), ← List.map_take, List.take_take,
          Nat.min_eq_left (by omega)]
    · rintro ⟨i, hi⟩ h0
      cases i with
      | zero => exact absurd h0 (lt_irrefl _)
      | succ i => exact (th i).2.1
    · intro t ht
      simp only [Fin.val_last, hlen] at ht
      cases k with
      | zero => rw [t0] at ht; omega
      | succ k => exact (th k).2.2 t ht.le
    · simp only [Fin.val_last]
      exact hsum _
    · intro i
      exact td i.val

end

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
public theorem exists_linearDelay_supportTreeRanking :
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
              k * m ≤ C * t := by
  refine ⟨prog prep rnd, prog prep rnd, 60053, by norm_num, ?_⟩
  intro n m x a r label hN hB w hw
  refine ⟨fun S hS => ?_, fun k hk => ?_⟩
  · have := support_card hN hS
    omega
  · obtain ⟨L, hL, hd⟩ := ranking_main hN hB (fun i => (hw i).1) hk
    refine ⟨⟨L, hL, hd⟩, ⟨L, hL.1, hL.2.1, ?_⟩, ?_⟩
    · obtain ⟨time, h1, h2, -⟩ := hd
      exact ⟨time, h1, h2.trans (by rw [hL.1])⟩
    · intro P t M hM hMk hout
      have h1 := tokens_len M fun S hS => support_card hN (hM.2 S hS)
      have h2 := out_len P (networkInput a r) w t
      rw [← List.length_reverse, hout] at h2
      rw [hMk] at h1
      omega

end WantedExt.Biology.SupportTreeRankingWanted
