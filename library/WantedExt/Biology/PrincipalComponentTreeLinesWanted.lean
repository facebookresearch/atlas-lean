/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Filter.Extr
public import MathlibExt.InformationTheory.BlockShuffleHammingSpectrum

@[expose] public section

namespace WantedExt.Biology.PrincipalComponentTreeLinesWanted

/-- A finite part of the common labeled binary tree; empty child slots are allowed. -/
inductive SupportTree (α : Type) where
  | empty
  | node (label : α) (left right : SupportTree α)

def SupportTree.root {α : Type} : SupportTree α → Option α
  | .empty => none
  | .node v _ _ => some v

def SupportTree.postorder {α : Type} : SupportTree α → List α
  | .empty => []
  | .node v l r => l.postorder ++ r.postorder ++ [v]

def SupportTree.nodes {α : Type} [DecidableEq α] (S : SupportTree α) : Finset α :=
  S.postorder.toFinset

def SupportTree.Child {α : Type} (S : SupportTree α) (v w : α) : Prop :=
  match S with
  | .empty => False
  | .node a l r =>
      (v = a ∧ (l.root = some w ∨ r.root = some w)) ∨ l.Child v w ∨ r.Child v w

def IsTree {α : Type} [DecidableEq α] (S : SupportTree α) (t : Finset α) : Prop :=
  t ⊆ S.nodes ∧ (∃ r, S.root = some r ∧ r ∈ t) ∧
    ∀ v w, S.Child v w → w ∈ t → v ∈ t

def support {α : Type} [DecidableEq α] {n : ℕ} (T : Fin n → Finset α) : Finset α :=
  Finset.univ.biUnion T

/-- A path `p` is admissible for the support tree `S` and starting tree `base` when its entries
are distinct nodes of `S` outside `base`, each entry after the first is a child in `S` of the entry
before it, and for every `j ≤ |p|` the set `base` together with the first `j` entries is a tree of
`S` (it contains the root of `S` and the parent of each of its nodes). The path lists the fresh
additions in order, omitting the starting tree. -/
def Admissible {α : Type} [DecidableEq α] (S : SupportTree α)
    (base : Finset α) (p : List α) : Prop :=
  p.Nodup ∧ p.IsChain S.Child ∧ p.toFinset ⊆ S.nodes \ base ∧
    ∀ j ≤ p.length, IsTree S (base ∪ (p.take j).toFinset)

def stages {α : Type} [DecidableEq α] (base : Finset α) (p : List α) :
    Finset (Finset α) :=
  (Finset.range (p.length + 1)).image (fun j => base ∪ (p.take j).toFinset)

/-- The joint stages of the lines `p₁, …, p_q` from the starting tree `base`: all unions
`s₁ ∪ ⋯ ∪ s_q`, where each `s_j` is a stage of `p_j`, that is `base` together with the first `i`
entries of `p_j` for some `0 ≤ i ≤ |p_j|`; each line independently contributes one stage. With no
lines the only joint stage is `base`. -/
def jointStages {α : Type} [DecidableEq α] (base : Finset α) :
    List (List α) → Finset (Finset α)
  | [] => {base}
  | p :: ps => (stages base p).biUnion fun a => (jointStages base ps).image (a ∪ ·)

def distance {α : Type} [DecidableEq α] (s t : Finset α) : ℕ :=
  MathlibExt.InformationTheory.BlockShuffleHammingSpectrum.mismatch s t

/-- The minimum, over all joint stages `s` of `lines` from `base`, of `|t \ s| + |s \ t|` (the
number of nodes in exactly one of `t` and `s`): the distance from the tree `t` to its projection
onto the union of the lines. The base itself is always a joint stage. -/
def projectionDistance {α : Type} [DecidableEq α] (base t : Finset α)
    (lines : List (List α)) : ℕ :=
  (jointStages base lines).fold min (distance t base) (distance t)

def objective {α : Type} [DecidableEq α] {n : ℕ} (T : Fin n → Finset α)
    (base : Finset α) (previous : List (List α)) (p : List α) : ℕ :=
  ∑ i, projectionDistance base (T i) (previous ++ [p])

def IsPrincipal {α : Type} [DecidableEq α] {n : ℕ} (S : SupportTree α)
    (T : Fin n → Finset α) (base : Finset α) (previous : List (List α))
    (p : List α) : Prop :=
  Admissible S base p ∧
    IsMinOn (objective T base previous) {q | Admissible S base q} p

def Sequential {α : Type} [DecidableEq α] {n : ℕ} (S : SupportTree α)
    (T : Fin n → Finset α) (base : Finset α) (previous : List (List α)) : Prop :=
  ∀ j : Fin previous.length,
    IsPrincipal S T base (previous.take j.val) (previous.get j)

def componentWeight {α : Type} [DecidableEq α] {n : ℕ}
    (T : Fin n → Finset α) (previous : List (List α)) (v : α) : ℕ :=
  if v ∈ previous.flatten then 0 else (Finset.univ.filter (fun i => v ∈ T i)).card

def pathWeight {α : Type} [DecidableEq α] (w : α → ℕ) (p : List α) : ℕ :=
  ∑ v ∈ p.toFinset, w v

/-- The operations counted by the bottom-up scan, each of unit cost: `inspect` (look at a tree
slot), `readChild`, `readStart` (start-membership table), `readWeight` (weight table), `compare`,
`add`, `cons` (link a node onto a shared path tail), `pack` (build a record), `select` (choose
between two records), and `visit v` (record that node `v` is processed). A computation's trace
lists the operations it performs; it is specification instrumentation, erased when implementing
the algorithm. -/
inductive Operation (α : Type) where
  | inspect | readChild | readStart | readWeight | compare | add | cons | pack | select
  | visit (node : α)

structure Work (α : Type) (β : Type) where
  value : β
  trace : List (Operation α)

instance {α : Type} : Monad (Work α) where
  pure x := ⟨x, []⟩
  bind x f := let y := f x.value; ⟨y.value, x.trace ++ y.trace⟩

def operation {α : Type} {β : Type} (op : Operation α) (x : β) : Work α β :=
  ⟨x, [op]⟩

structure ScoredPath (α : Type) where
  score : ℕ
  path : List α

structure ScanResult (α : Type) where
  down : ScoredPath α
  best : ScoredPath α

/-- One bottom-up scan of a support tree, with `inside v` read as membership of `v` in the starting
tree and `w v` as its weight. Each subtree returns two scored paths, `down` and `best`. An empty
slot returns score 0 and the empty path for both. At a node `v` with `inside v` false, `down` is
`v` followed by the `down` path of the child whose `down` score is larger (the left one on ties),
with score `w v` plus that child's score, and `best` is `down`. At a node `v` with `inside v` true,
`down` is the empty path with score 0, and `best` is the `best` of the child whose `best` score is
larger (the left one on ties). Children are processed once before their parent; paths use shared
immutable tails; `inside` and `w` are precomputed tables with constant-time access. -/
def bottomUp {α : Type} (inside : α → Bool) (w : α → ℕ) :
    SupportTree α → Work α (ScanResult α)
  | .empty => do
      let _ ← operation .inspect ()
      pure ⟨⟨0, []⟩, ⟨0, []⟩⟩
  | .node v l r => do
      let _ ← operation .inspect ()
      let _ ← operation .readChild l
      let a ← bottomUp inside w l
      let _ ← operation .readChild r
      let b ← bottomUp inside w r
      let isStart ← operation .readStart (inside v)
      let result : ScanResult α ← if isStart then do
          let leftWins ← operation .compare (decide (b.best.score ≤ a.best.score))
          let best ← operation .select (if leftWins then a.best else b.best)
          operation .pack ⟨⟨0, []⟩, best⟩
        else do
          let weight ← operation .readWeight (w v)
          let leftWins ← operation .compare (decide (b.down.score ≤ a.down.score))
          let tail ← operation .select (if leftWins then a.down else b.down)
          let score ← operation .add (weight + tail.score)
          let path ← operation .cons (v :: tail.path)
          let down ← operation .pack (ScoredPath.mk score path)
          operation .pack ⟨down, down⟩
      operation (.visit v) result

def visited {α : Type} : Operation α → Option α
  | .visit v => some v
  | _ => none

/-- For a nonempty finite indexed dataset of aligned, parent-closed rooted binary trees whose union
is the support tree, a binary tree with distinct node labels,
any common starting subtree may be used. At component `k ≥ 1`, after the previous `k - 1`
sequential distance-minimizing components, principal-component paths are exactly the admissible
support paths maximizing frequency weight, with previously selected nodes given weight zero.
Projection is onto unions of independently selected stages. Ties are permitted, as is an empty
path when no improvement remains.

The displayed bottom-up algorithm returns such a component, visits each support node once in
postorder, and uses at most fourteen unit-cost operations per support node. This is the usual
word/pointer RAM model: weights and start-membership tables are precomputed, word arithmetic
and comparison, table access, record allocation, and linking a shared path tail cost one.
Building the support and initial observation-frequency table is preprocessing; arbitrary-precision
bit costs and the erased trace instrumentation are not part of this bound.

Source for the first part: B. Aydın, G. Pataki, H. Wang, E. Bullitt and J. S. Marron, "A principal
component analysis for trees", arXiv:0810.0944 (2008), Theorem 2.1 (Section 2.2) and Claims
3.1–3.3 (Section 3), https://doi.org/10.48550/arXiv.0810.0944. The source does not prove the
second part: it states that the principal components are computed in linear time, but displays no
algorithm or operation bound. -/
public theorem_wanted principalComponent_iff_maximumWeight_and_linearPass
    {α : Type} [DecidableEq α] (n : ℕ) (hn : 0 < n)
    (S : SupportTree α) (hlabels : S.postorder.Nodup)
    (T : Fin n → Finset α) (hsupport : S.nodes = support T)
    (hT : ∀ i, IsTree S (T i)) (base : Finset α) (hbase : IsTree S base)
    (hcommon : ∀ i, base ⊆ T i) (k : ℕ) (hk : 1 ≤ k)
    (previous : List (List α)) (hcount : previous.length = k - 1)
    (hprevious : Sequential S T base previous) :
    (∀ p : List α,
      IsPrincipal S T base previous p ↔
        Admissible S base p ∧
          IsMaxOn (pathWeight (componentWeight T previous)) {q | Admissible S base q} p) ∧
    (∀ (inside : α → Bool) (w : α → ℕ),
      (∀ v ∈ S.nodes, inside v = decide (v ∈ base)) →
      (∀ v ∈ S.nodes, w v = componentWeight T previous v) →
      let run := bottomUp inside w S
      IsPrincipal S T base previous run.value.best.path ∧
        run.value.best.score = pathWeight (componentWeight T previous) run.value.best.path ∧
        run.trace.filterMap visited = S.postorder ∧
        run.trace.length ≤ 14 * (support T).card)

end WantedExt.Biology.PrincipalComponentTreeLinesWanted
