/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Filter.Extr
public import MathlibExt.InformationTheory.BlockShuffleHammingSpectrum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card

/-!
# Principal component tree-lines

Aligned rooted binary trees are sets of nodes of a common labeled binary tree, the support tree,
closed under taking parents. A tree-line adds the nodes of a downward path, one at a time, to a
starting tree contained in every data tree; the principal component tree-lines minimize, one after
another, the total distance (size of the symmetric difference) from the data trees to their
projections onto the union of the lines found so far.

This file proves that the `k`-th principal component tree-lines are exactly the admissible paths
of largest weight, where a node counts the data trees containing it unless an earlier component
already uses it, and that a bottom-up scan of the support tree returns one of them in a single
postorder pass with at most fourteen unit-cost operations per support node.

## Main definitions

* `SupportTree`, `IsTree`, `Admissible`: the support tree, its trees and the admissible paths.
* `jointStages`, `projectionDistance`, `objective`, `IsPrincipal`, `Sequential`: projections onto
  unions of tree-lines and the principal components.
* `componentWeight`, `pathWeight`: the weights of nodes and paths.
* `bottomUp`: the bottom-up scan, with a trace of the operations it performs.

## Main results

* `principalComponent_iff_maximumWeight_and_linearPass`.

## Implementation notes

The distance from a data tree to its projection onto lines that start at the starting tree is the
number of its nodes outside the starting tree and the lines, because the entries of a line that lie
in a data tree form an initial segment of the line. So the objective of a path plus its weight does
not depend on the path. The scan's `best` path is empty or a downward path that starts at the first
node outside the starting tree, and the admissible paths are exactly these.

## References

* B. Aydın, G. Pataki, H. Wang, E. Bullitt and J. S. Marron, "A principal component analysis for
  trees", arXiv:0810.0944 (2008), Theorem 2.1 (Section 2.2) and Claims 3.1–3.3 (Section 3),
  https://doi.org/10.48550/arXiv.0810.0944.
-/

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


/-! ### Proofs -/

section Proofs

variable {α : Type} [DecidableEq α]

/-! #### Nodes, roots and children -/

private theorem mem_nodes_node {v x : α} {l r : SupportTree α} :
    x ∈ (SupportTree.node v l r).nodes ↔ x ∈ l.nodes ∨ x ∈ r.nodes ∨ x = v := by
  simp only [SupportTree.nodes, SupportTree.postorder, List.toFinset_append, Finset.mem_union,
    List.mem_toFinset, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_singleton, or_assoc]

private theorem not_mem_nodes_empty (x : α) : x ∉ (SupportTree.empty : SupportTree α).nodes := by
  simp [SupportTree.nodes, SupportTree.postorder]

private theorem nodup_node {v : α} {l r : SupportTree α}
    (h : (SupportTree.node v l r).postorder.Nodup) :
    l.postorder.Nodup ∧ r.postorder.Nodup ∧ (∀ x ∈ l.nodes, x ∉ r.nodes) ∧ v ∉ l.nodes ∧
      v ∉ r.nodes := by
  simp only [SupportTree.postorder, List.nodup_append, List.nodup_cons, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_self, List.mem_append, List.mem_singleton] at h
  obtain ⟨⟨hl, hr, hlr⟩, -, hv⟩ := h
  refine ⟨hl, hr, ?_, ?_, ?_⟩
  · intro x hx hx'
    simp only [SupportTree.nodes, List.mem_toFinset] at hx hx'
    exact hlr x hx x hx' rfl
  · intro hv'
    simp only [SupportTree.nodes, List.mem_toFinset] at hv'
    exact hv v (Or.inl hv') v rfl rfl
  · intro hv'
    simp only [SupportTree.nodes, List.mem_toFinset] at hv'
    exact hv v (Or.inr hv') v rfl rfl

private theorem mem_nodes_of_root {U : SupportTree α} {w : α} (h : U.root = some w) :
    w ∈ U.nodes := by
  cases U with
  | empty => simp [SupportTree.root] at h
  | node v l r =>
    simp only [SupportTree.root, Option.some.injEq] at h
    subst h
    exact mem_nodes_node.2 (Or.inr (Or.inr rfl))

omit [DecidableEq α] in
private theorem child_node {a v w : α} {l r : SupportTree α} :
    (SupportTree.node a l r).Child v w ↔
      (v = a ∧ (l.root = some w ∨ r.root = some w)) ∨ l.Child v w ∨ r.Child v w := by
  rfl

private theorem child_mem {U : SupportTree α} {v w : α} (h : U.Child v w) :
    v ∈ U.nodes ∧ w ∈ U.nodes := by
  induction U with
  | empty => exact h.elim
  | node a l r ihl ihr =>
    rcases child_node.1 h with ⟨rfl, hw | hw⟩ | h | h
    · exact ⟨mem_nodes_node.2 (Or.inr (Or.inr rfl)),
        mem_nodes_node.2 (Or.inl (mem_nodes_of_root hw))⟩
    · exact ⟨mem_nodes_node.2 (Or.inr (Or.inr rfl)),
        mem_nodes_node.2 (Or.inr (Or.inl (mem_nodes_of_root hw)))⟩
    · obtain ⟨h1, h2⟩ := ihl h
      exact ⟨mem_nodes_node.2 (Or.inl h1), mem_nodes_node.2 (Or.inl h2)⟩
    · obtain ⟨h1, h2⟩ := ihr h
      exact ⟨mem_nodes_node.2 (Or.inr (Or.inl h1)), mem_nodes_node.2 (Or.inr (Or.inl h2))⟩

omit [DecidableEq α] in
/- A root has no parent. -/
private theorem root_ne_of_child {U : SupportTree α} (hU : U.postorder.Nodup) {v w : α}
    (h : U.Child v w) : U.root ≠ some w := by
  classical
  cases U with
  | empty => exact h.elim
  | node a l r =>
    obtain ⟨-, -, -, hal, har⟩ := nodup_node hU
    simp only [SupportTree.root, ne_eq, Option.some.injEq]
    rintro rfl
    rcases child_node.1 h with ⟨-, hw | hw⟩ | h | h
    · exact hal (mem_nodes_of_root hw)
    · exact har (mem_nodes_of_root hw)
    · exact hal (child_mem h).2
    · exact har (child_mem h).2

omit [DecidableEq α] in
private theorem child_irrefl {U : SupportTree α} (hU : U.postorder.Nodup) {v : α} :
    ¬ U.Child v v := by
  classical
  induction U with
  | empty => exact id
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, -, hal, har⟩ := nodup_node hU
    intro h
    rcases child_node.1 h with ⟨rfl, hw | hw⟩ | h | h
    · exact hal (mem_nodes_of_root hw)
    · exact har (mem_nodes_of_root hw)
    · exact ihl hl h
    · exact ihr hr h

omit [DecidableEq α] in
/- Parents are unique. -/
private theorem child_unique {U : SupportTree α} (hU : U.postorder.Nodup) {v v' w : α}
    (h : U.Child v w) (h' : U.Child v' w) : v = v' := by
  classical
  induction U with
  | empty => exact h.elim
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hlr, -, -⟩ := nodup_node hU
    rcases child_node.1 h with ⟨rfl, hw | hw⟩ | h1 | h1 <;>
      rcases child_node.1 h' with ⟨rfl, hw' | hw'⟩ | h2 | h2
    · rfl
    · exact absurd (mem_nodes_of_root hw') (hlr _ (mem_nodes_of_root hw))
    · exact absurd hw (root_ne_of_child hl h2)
    · exact absurd (child_mem h2).2 (hlr _ (mem_nodes_of_root hw))
    · exact absurd (mem_nodes_of_root hw) (hlr _ (mem_nodes_of_root hw'))
    · rfl
    · exact absurd (mem_nodes_of_root hw) (hlr _ (child_mem h2).2)
    · exact absurd hw (root_ne_of_child hr h2)
    · exact absurd hw' (root_ne_of_child hl h1)
    · exact absurd (mem_nodes_of_root hw') (hlr _ (child_mem h1).2)
    · exact ihl hl h1 h2
    · exact absurd (child_mem h2).2 (hlr _ (child_mem h1).2)
    · exact absurd (child_mem h1).2 (hlr _ (mem_nodes_of_root hw'))
    · exact absurd hw' (root_ne_of_child hr h1)
    · exact absurd (child_mem h1).2 (hlr _ (child_mem h2).2)
    · exact ihr hr h1 h2

/- Every node other than the root has a parent. -/
private theorem exists_child_of_ne_root {U : SupportTree α} {x : α} (hx : x ∈ U.nodes)
    (hroot : U.root ≠ some x) : ∃ v, U.Child v x := by
  induction U with
  | empty => exact absurd hx (not_mem_nodes_empty x)
  | node a l r ihl ihr =>
    simp only [SupportTree.root, ne_eq, Option.some.injEq] at hroot
    rcases mem_nodes_node.1 hx with hx | hx | hx
    · by_cases hl : l.root = some x
      · exact ⟨a, child_node.2 (Or.inl ⟨rfl, Or.inl hl⟩)⟩
      · obtain ⟨v, hv⟩ := ihl hx hl
        exact ⟨v, child_node.2 (Or.inr (Or.inl hv))⟩
    · by_cases hr : r.root = some x
      · exact ⟨a, child_node.2 (Or.inl ⟨rfl, Or.inr hr⟩)⟩
      · obtain ⟨v, hv⟩ := ihr hx hr
        exact ⟨v, child_node.2 (Or.inr (Or.inr hv))⟩
    · exact absurd hx.symm hroot

/- A child relation in a subtree whose parent lies in the left subtree is a child relation of
the left subtree. -/
private theorem child_left {a x y : α} {l r : SupportTree α}
    (hU : (SupportTree.node a l r).postorder.Nodup) (hx : x ∈ l.nodes)
    (h : (SupportTree.node a l r).Child x y) : l.Child x y := by
  obtain ⟨-, -, hlr, hal, -⟩ := nodup_node hU
  rcases child_node.1 h with ⟨rfl, -⟩ | h | h
  · exact absurd hx hal
  · exact h
  · exact absurd (child_mem h).1 (hlr _ hx)

private theorem child_right {a x y : α} {l r : SupportTree α}
    (hU : (SupportTree.node a l r).postorder.Nodup) (hx : x ∈ r.nodes)
    (h : (SupportTree.node a l r).Child x y) : r.Child x y := by
  obtain ⟨-, -, hlr, -, har⟩ := nodup_node hU
  rcases child_node.1 h with ⟨rfl, -⟩ | h | h
  · exact absurd hx har
  · exact absurd hx (hlr _ (child_mem h).1)
  · exact h

/- A chain of the ambient child relation that starts in the left subtree stays in it. -/
private theorem chain_left {a : α} {l r : SupportTree α}
    (hU : (SupportTree.node a l r).postorder.Nodup) :
    ∀ (q : List α) (f : α), f ∈ l.nodes → (f :: q).IsChain (SupportTree.node a l r).Child →
      (f :: q).IsChain l.Child ∧ ∀ x ∈ f :: q, x ∈ l.nodes := by
  intro q
  induction q with
  | nil => intro f hf _; exact ⟨List.isChain_singleton f, by simpa using hf⟩
  | cons g q ih =>
    intro f hf h
    rw [List.isChain_cons_cons] at h
    have hfg := child_left hU hf h.1
    obtain ⟨h1, h2⟩ := ih g (child_mem hfg).2 h.2
    refine ⟨List.isChain_cons_cons.2 ⟨hfg, h1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hf
    · exact h2 x hx

private theorem chain_right {a : α} {l r : SupportTree α}
    (hU : (SupportTree.node a l r).postorder.Nodup) :
    ∀ (q : List α) (f : α), f ∈ r.nodes → (f :: q).IsChain (SupportTree.node a l r).Child →
      (f :: q).IsChain r.Child ∧ ∀ x ∈ f :: q, x ∈ r.nodes := by
  intro q
  induction q with
  | nil => intro f hf _; exact ⟨List.isChain_singleton f, by simpa using hf⟩
  | cons g q ih =>
    intro f hf h
    rw [List.isChain_cons_cons] at h
    have hfg := child_right hU hf h.1
    obtain ⟨h1, h2⟩ := ih g (child_mem hfg).2 h.2
    refine ⟨List.isChain_cons_cons.2 ⟨hfg, h1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hf
    · exact h2 x hx

/- Below a node outside a parent-closed set, every node is outside it. -/
private theorem not_mem_of_root_not_mem {U : SupportTree α} {B : Finset α}
    (hB : ∀ v w, U.Child v w → w ∈ B → v ∈ B) {a : α} (ha : U.root = some a) (haB : a ∉ B) :
    ∀ x ∈ U.nodes, x ∉ B := by
  induction U generalizing a with
  | empty => intro x hx; exact absurd hx (not_mem_nodes_empty x)
  | node c l r ihl ihr =>
    simp only [SupportTree.root, Option.some.injEq] at ha
    subst ha
    intro x hx
    rcases mem_nodes_node.1 hx with hx | hx | rfl
    · cases hl : l.root with
      | none => cases l with
        | empty => exact absurd hx (not_mem_nodes_empty x)
        | node _ _ _ => simp [SupportTree.root] at hl
      | some b =>
        have hb : b ∉ B := fun hb => haB (hB _ _ (child_node.2 (Or.inl ⟨rfl, Or.inl hl⟩)) hb)
        exact ihl (fun v w h => hB v w (child_node.2 (Or.inr (Or.inl h)))) hl hb x hx
    · cases hr : r.root with
      | none => cases r with
        | empty => exact absurd hx (not_mem_nodes_empty x)
        | node _ _ _ => simp [SupportTree.root] at hr
      | some b =>
        have hb : b ∉ B := fun hb => haB (hB _ _ (child_node.2 (Or.inl ⟨rfl, Or.inr hr⟩)) hb)
        exact ihr (fun v w h => hB v w (child_node.2 (Or.inr (Or.inr h)))) hr hb x hx
    · exact haB

end Proofs

/-! #### The bottom-up scan -/

section Scan

variable {α : Type} [DecidableEq α]

/- `StartsAt U p`: `p` is empty, or a downward path of `U` starting at its root. -/
private def StartsAt : SupportTree α → List α → Prop
  | .empty, p => p = []
  | .node v l r, p => p = [] ∨ ∃ q, p = v :: q ∧ (StartsAt l q ∨ StartsAt r q)

/- `Candidate inside U p`: below the nodes marked `inside`, `p` starts at the first node that is
not marked (or `p` is empty). -/
private def Candidate (inside : α → Bool) : SupportTree α → List α → Prop
  | .empty, p => p = []
  | .node v l r, p =>
      if inside v then Candidate inside l p ∨ Candidate inside r p
      else StartsAt (.node v l r) p

omit [DecidableEq α] in
private theorem startsAt_nil : ∀ U : SupportTree α, StartsAt U []
  | .empty => rfl
  | .node _ _ _ => Or.inl rfl

omit [DecidableEq α] in
private theorem bind_value {β γ : Type} (x : Work α β) (f : β → Work α γ) :
    (x >>= f).value = (f x.value).value := rfl

omit [DecidableEq α] in
private theorem bind_trace {β γ : Type} (x : Work α β) (f : β → Work α γ) :
    (x >>= f).trace = x.trace ++ (f x.value).trace := rfl

omit [DecidableEq α] in
private theorem bottomUp_node_value (inside : α → Bool) (w : α → ℕ) (v : α)
    (l r : SupportTree α) :
    (bottomUp inside w (.node v l r)).value =
      if inside v then
        ⟨⟨0, []⟩, if (bottomUp inside w r).value.best.score ≤
            (bottomUp inside w l).value.best.score
          then (bottomUp inside w l).value.best else (bottomUp inside w r).value.best⟩
      else
        ⟨⟨w v + (if (bottomUp inside w r).value.down.score ≤
              (bottomUp inside w l).value.down.score
            then (bottomUp inside w l).value.down else (bottomUp inside w r).value.down).score,
          v :: (if (bottomUp inside w r).value.down.score ≤
              (bottomUp inside w l).value.down.score
            then (bottomUp inside w l).value.down else (bottomUp inside w r).value.down).path⟩,
         ⟨w v + (if (bottomUp inside w r).value.down.score ≤
              (bottomUp inside w l).value.down.score
            then (bottomUp inside w l).value.down else (bottomUp inside w r).value.down).score,
          v :: (if (bottomUp inside w r).value.down.score ≤
              (bottomUp inside w l).value.down.score
            then (bottomUp inside w l).value.down else
              (bottomUp inside w r).value.down).path⟩⟩ := by
  cases h : inside v <;>
    simp [bottomUp, bind_value, operation, h]

omit [DecidableEq α] in
private theorem bottomUp_node_trace (inside : α → Bool) (w : α → ℕ) (v : α)
    (l r : SupportTree α) :
    (bottomUp inside w (.node v l r)).trace =
      [.inspect, .readChild] ++ (bottomUp inside w l).trace ++ [.readChild] ++
        (bottomUp inside w r).trace ++ [.readStart] ++
        (if inside v then [.compare, .select, .pack]
          else [.readWeight, .compare, .select, .add, .cons, .pack, .pack]) ++ [.visit v] := by
  cases h : inside v <;> simp [bottomUp, bind_trace, operation, h]

end Scan

/-! #### Correctness of the scan -/

section ScanCorrect

variable {α : Type} [DecidableEq α] (inside : α → Bool) (w : α → ℕ)

private theorem startsAt_sub_nodup {U : SupportTree α} {p : List α} (h : StartsAt U p) :
    (∀ x ∈ p, x ∈ U.nodes) ∧ (U.postorder.Nodup → p.Nodup) := by
  induction U generalizing p with
  | empty =>
    have h' : p = [] := h
    subst h'
    simp
  | node v l r ihl ihr =>
    rcases h with rfl | ⟨q, rfl, hq | hq⟩
    · simp
    · obtain ⟨h1, h2⟩ := ihl hq
      refine ⟨?_, fun hU => ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact mem_nodes_node.2 (Or.inr (Or.inr rfl))
        · exact mem_nodes_node.2 (Or.inl (h1 x hx))
      · obtain ⟨hl, -, -, hal, -⟩ := nodup_node hU
        exact List.nodup_cons.2 ⟨fun hv => hal (h1 v hv), h2 hl⟩
    · obtain ⟨h1, h2⟩ := ihr hq
      refine ⟨?_, fun hU => ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact mem_nodes_node.2 (Or.inr (Or.inr rfl))
        · exact mem_nodes_node.2 (Or.inr (Or.inl (h1 x hx)))
      · obtain ⟨-, hr, -, -, har⟩ := nodup_node hU
        exact List.nodup_cons.2 ⟨fun hv => har (h1 v hv), h2 hr⟩

private theorem candidate_sub_nodup {U : SupportTree α} {p : List α}
    (h : Candidate inside U p) :
    (∀ x ∈ p, x ∈ U.nodes) ∧ (U.postorder.Nodup → p.Nodup) := by
  induction U generalizing p with
  | empty =>
    have h' : p = [] := h
    subst h'
    simp
  | node v l r ihl ihr =>
    by_cases hv : inside v
    · have h' : Candidate inside l p ∨ Candidate inside r p := by
        simpa [Candidate, hv] using h
      rcases h' with h' | h'
      · obtain ⟨h1, h2⟩ := ihl h'
        exact ⟨fun x hx => mem_nodes_node.2 (Or.inl (h1 x hx)),
          fun hU => h2 (nodup_node hU).1⟩
      · obtain ⟨h1, h2⟩ := ihr h'
        exact ⟨fun x hx => mem_nodes_node.2 (Or.inr (Or.inl (h1 x hx))),
          fun hU => h2 (nodup_node hU).2.1⟩
    · have h' : StartsAt (.node v l r) p := by simpa [Candidate, hv] using h
      exact startsAt_sub_nodup h'

omit [DecidableEq α] in
/- Scores are the weights of the paths. -/
private theorem score_eq (U : SupportTree α) :
    (bottomUp inside w U).value.down.score =
        ((bottomUp inside w U).value.down.path.map w).sum ∧
      (bottomUp inside w U).value.best.score =
        ((bottomUp inside w U).value.best.path.map w).sum := by
  induction U with
  | empty => exact ⟨rfl, rfl⟩
  | node v l r ihl ihr =>
    rw [bottomUp_node_value]
    split_ifs with h1 h2 h2 <;> simp [ihl.1, ihl.2, ihr.1, ihr.2]

omit [DecidableEq α] in
/- The `down` path starts at the root. -/
private theorem startsAt_down (U : SupportTree α) :
    StartsAt U (bottomUp inside w U).value.down.path := by
  induction U with
  | empty => rfl
  | node v l r ihl ihr =>
    rw [bottomUp_node_value]
    split_ifs with h1 h2 h2
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl, Or.inl ihl⟩
    · exact Or.inr ⟨_, rfl, Or.inr ihr⟩

omit [DecidableEq α] in
/- The `best` path is a candidate. -/
private theorem candidate_best (U : SupportTree α) :
    Candidate inside U (bottomUp inside w U).value.best.path := by
  induction U with
  | empty => rfl
  | node v l r ihl ihr =>
    have hd := startsAt_down inside w (.node v l r)
    rw [bottomUp_node_value] at hd ⊢
    by_cases hv : inside v
    · simp only [hv, ite_true] at hd ⊢
      simp only [Candidate, hv, ite_true]
      split_ifs
      · exact Or.inl ihl
      · exact Or.inr ihr
    · simp only [hv, Bool.false_eq_true, ite_false] at hd ⊢
      simpa [Candidate, hv] using hd

/- Below unmarked nodes, the `down` path has the largest weight among downward paths from the
root. -/
private theorem le_down {U : SupportTree α} (hall : ∀ x ∈ U.nodes, inside x = false)
    {q : List α} (hq : StartsAt U q) :
    (q.map w).sum ≤ (bottomUp inside w U).value.down.score := by
  induction U generalizing q with
  | empty =>
    have h' : q = [] := hq
    subst h'
    simp
  | node v l r ihl ihr =>
    have hv : inside v = false := hall v (mem_nodes_node.2 (Or.inr (Or.inr rfl)))
    have hl : ∀ x ∈ l.nodes, inside x = false :=
      fun x hx => hall x (mem_nodes_node.2 (Or.inl hx))
    have hr : ∀ x ∈ r.nodes, inside x = false :=
      fun x hx => hall x (mem_nodes_node.2 (Or.inr (Or.inl hx)))
    rw [bottomUp_node_value]
    simp only [hv, Bool.false_eq_true, ite_false]
    rcases hq with rfl | ⟨q, rfl, hq | hq⟩
    · simp
    · have := ihl hl hq
      split_ifs <;> simp <;> omega
    · have := ihr hr hq
      split_ifs <;> simp <;> omega

/- With the marked nodes forming a parent-closed set, the `best` path has the largest weight
among the candidates. -/
private theorem le_best {U : SupportTree α} {B : Finset α} (hU : U.postorder.Nodup)
    (hB : ∀ v x, U.Child v x → x ∈ B → v ∈ B)
    (hin : ∀ x ∈ U.nodes, inside x = decide (x ∈ B)) {q : List α}
    (hq : Candidate inside U q) :
    (q.map w).sum ≤ (bottomUp inside w U).value.best.score := by
  induction U generalizing q with
  | empty =>
    have h' : q = [] := hq
    subst h'
    simp
  | node v l r ihl ihr =>
    obtain ⟨hl, hr, -, -, -⟩ := nodup_node hU
    have hBl : ∀ u x, l.Child u x → x ∈ B → u ∈ B :=
      fun u x h => hB u x (child_node.2 (Or.inr (Or.inl h)))
    have hBr : ∀ u x, r.Child u x → x ∈ B → u ∈ B :=
      fun u x h => hB u x (child_node.2 (Or.inr (Or.inr h)))
    have hinl : ∀ x ∈ l.nodes, inside x = decide (x ∈ B) :=
      fun x hx => hin x (mem_nodes_node.2 (Or.inl hx))
    have hinr : ∀ x ∈ r.nodes, inside x = decide (x ∈ B) :=
      fun x hx => hin x (mem_nodes_node.2 (Or.inr (Or.inl hx)))
    rw [bottomUp_node_value]
    by_cases hv : inside v
    · have hq' : Candidate inside l q ∨ Candidate inside r q := by
        simpa [Candidate, hv] using hq
      simp only [hv, ite_true]
      rcases hq' with hq' | hq'
      · have := ihl hl hBl hinl hq'
        split_ifs <;> omega
      · have := ihr hr hBr hinr hq'
        split_ifs <;> omega
    · have hq' : StartsAt (.node v l r) q := by simpa [Candidate, hv] using hq
      have hvB : v ∉ B := by
        have := hin v (mem_nodes_node.2 (Or.inr (Or.inr rfl)))
        simpa [hv] using this
      have hall : ∀ x ∈ (SupportTree.node v l r).nodes, inside x = false := by
        intro x hx
        have hxB := not_mem_of_root_not_mem hB rfl hvB x hx
        simpa [hxB] using hin x hx
      have := le_down inside w hall hq'
      rw [bottomUp_node_value] at this
      simp only [hv, Bool.false_eq_true, ite_false] at this ⊢
      exact this

end ScanCorrect

/-! #### Candidates are the admissible paths -/

section Characterization

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/- A nonempty list starts at the root exactly when it is a chain of the child relation from the
root. -/
private theorem startsAt_cons_iff {U : SupportTree α} (hU : U.postorder.Nodup) (f : α)
    (q : List α) :
    StartsAt U (f :: q) ↔ U.root = some f ∧ (f :: q).IsChain U.Child := by
  classical
  induction U generalizing f q with
  | empty => simp [StartsAt, SupportTree.root]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, -, hal, har⟩ := nodup_node hU
    constructor
    · rintro (h | ⟨q', h, hq'⟩)
      · exact absurd h (List.cons_ne_nil f q)
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        refine ⟨rfl, ?_⟩
        cases q with
        | nil => exact List.isChain_singleton _
        | cons g q =>
          rcases hq' with hq' | hq'
          · obtain ⟨hg, hc⟩ := (ihl hl g q).1 hq'
            exact List.isChain_cons_cons.2 ⟨child_node.2 (Or.inl ⟨rfl, Or.inl hg⟩),
              hc.imp fun _ _ h => child_node.2 (Or.inr (Or.inl h))⟩
          · obtain ⟨hg, hc⟩ := (ihr hr g q).1 hq'
            exact List.isChain_cons_cons.2 ⟨child_node.2 (Or.inl ⟨rfl, Or.inr hg⟩),
              hc.imp fun _ _ h => child_node.2 (Or.inr (Or.inr h))⟩
    · rintro ⟨hroot, hc⟩
      simp only [SupportTree.root, Option.some.injEq] at hroot
      subst hroot
      refine Or.inr ⟨q, rfl, ?_⟩
      cases q with
      | nil => exact Or.inl (startsAt_nil l)
      | cons g q =>
        rw [List.isChain_cons_cons] at hc
        obtain ⟨hfg, hc⟩ := hc
        rcases child_node.1 hfg with ⟨-, hg | hg⟩ | h | h
        · have := chain_left hU q g (mem_nodes_of_root hg) hc
          exact Or.inl ((ihl hl g q).2 ⟨hg, this.1⟩)
        · have := chain_right hU q g (mem_nodes_of_root hg) hc
          exact Or.inr ((ihr hr g q).2 ⟨hg, this.1⟩)
        · exact absurd (child_mem h).1 hal
        · exact absurd (child_mem h).1 har

/- The admissibility condition on a nonempty path, inside a subtree: a chain of the child
relation, outside `B`, whose first entry has all its parents in `B`. -/
private def Good (U : SupportTree α) (B : Finset α) (f : α) (q : List α) : Prop :=
  (f :: q).IsChain U.Child ∧ (∀ x ∈ f :: q, x ∈ U.nodes ∧ x ∉ B) ∧ ∀ v, U.Child v f → v ∈ B

private theorem good_of_candidate (inside : α → Bool) {U : SupportTree α} {B : Finset α}
    (hU : U.postorder.Nodup) (hB : ∀ v x, U.Child v x → x ∈ B → v ∈ B)
    (hin : ∀ x ∈ U.nodes, inside x = decide (x ∈ B)) {f : α} {q : List α}
    (h : Candidate inside U (f :: q)) : Good U B f q := by
  induction U with
  | empty => exact absurd h (List.cons_ne_nil f q)
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hlr, -, -⟩ := nodup_node hU
    have hBl : ∀ u x, l.Child u x → x ∈ B → u ∈ B :=
      fun u x h => hB u x (child_node.2 (Or.inr (Or.inl h)))
    have hBr : ∀ u x, r.Child u x → x ∈ B → u ∈ B :=
      fun u x h => hB u x (child_node.2 (Or.inr (Or.inr h)))
    have hinl : ∀ x ∈ l.nodes, inside x = decide (x ∈ B) :=
      fun x hx => hin x (mem_nodes_node.2 (Or.inl hx))
    have hinr : ∀ x ∈ r.nodes, inside x = decide (x ∈ B) :=
      fun x hx => hin x (mem_nodes_node.2 (Or.inr (Or.inl hx)))
    have haB : inside a = decide (a ∈ B) := hin a (mem_nodes_node.2 (Or.inr (Or.inr rfl)))
    by_cases ha : inside a
    · have haB' : a ∈ B := by simpa [ha] using haB
      have h' : Candidate inside l (f :: q) ∨ Candidate inside r (f :: q) := by
        simpa [Candidate, ha] using h
      rcases h' with h' | h'
      · obtain ⟨hc, hmem, hhead⟩ := ihl hl hBl hinl h'
        refine ⟨hc.imp fun _ _ h => child_node.2 (Or.inr (Or.inl h)),
          fun x hx => ⟨mem_nodes_node.2 (Or.inl (hmem x hx).1), (hmem x hx).2⟩, ?_⟩
        intro v hv
        rcases child_node.1 hv with ⟨rfl, -⟩ | hv | hv
        · exact haB'
        · exact hhead v hv
        · exact absurd (child_mem hv).2 (hlr _ (hmem f (List.mem_cons_self ..)).1)
      · obtain ⟨hc, hmem, hhead⟩ := ihr hr hBr hinr h'
        refine ⟨hc.imp fun _ _ h => child_node.2 (Or.inr (Or.inr h)),
          fun x hx => ⟨mem_nodes_node.2 (Or.inr (Or.inl (hmem x hx).1)), (hmem x hx).2⟩, ?_⟩
        intro v hv
        rcases child_node.1 hv with ⟨rfl, -⟩ | hv | hv
        · exact haB'
        · exact absurd (hmem f (List.mem_cons_self ..)).1 (hlr _ (child_mem hv).2)
        · exact hhead v hv
    · have haB' : a ∉ B := by simpa [ha] using haB
      have h' : StartsAt (.node a l r) (f :: q) := by simpa [Candidate, ha] using h
      obtain ⟨hroot, hc⟩ := (startsAt_cons_iff hU f q).1 h'
      have hsub := (startsAt_sub_nodup h').1
      refine ⟨hc, fun x hx => ⟨hsub x hx, not_mem_of_root_not_mem hB rfl haB' x (hsub x hx)⟩,
        fun v hv => absurd hroot (root_ne_of_child hU hv)⟩

private theorem candidate_of_good (inside : α → Bool) {U : SupportTree α} {B : Finset α}
    (hU : U.postorder.Nodup) (hB : ∀ v x, U.Child v x → x ∈ B → v ∈ B)
    (hin : ∀ x ∈ U.nodes, inside x = decide (x ∈ B)) {f : α} {q : List α}
    (h : Good U B f q) : Candidate inside U (f :: q) := by
  induction U with
  | empty => exact absurd (h.2.1 f (List.mem_cons_self ..)).1 (not_mem_nodes_empty f)
  | node a l r ihl ihr =>
    obtain ⟨hc, hmem, hhead⟩ := h
    obtain ⟨hl, hr, -, -, -⟩ := nodup_node hU
    have hBl : ∀ u x, l.Child u x → x ∈ B → u ∈ B :=
      fun u x h => hB u x (child_node.2 (Or.inr (Or.inl h)))
    have hBr : ∀ u x, r.Child u x → x ∈ B → u ∈ B :=
      fun u x h => hB u x (child_node.2 (Or.inr (Or.inr h)))
    have hinl : ∀ x ∈ l.nodes, inside x = decide (x ∈ B) :=
      fun x hx => hin x (mem_nodes_node.2 (Or.inl hx))
    have hinr : ∀ x ∈ r.nodes, inside x = decide (x ∈ B) :=
      fun x hx => hin x (mem_nodes_node.2 (Or.inr (Or.inl hx)))
    have haB : inside a = decide (a ∈ B) := hin a (mem_nodes_node.2 (Or.inr (Or.inr rfl)))
    obtain ⟨hf, hfB⟩ := hmem f (List.mem_cons_self ..)
    by_cases ha : inside a
    · have haB' : a ∈ B := by simpa [ha] using haB
      simp only [Candidate, ha, ite_true]
      rcases mem_nodes_node.1 hf with hf | hf | rfl
      · obtain ⟨hc', hin'⟩ := chain_left hU q f hf hc
        exact Or.inl (ihl hl hBl hinl ⟨hc', fun x hx => ⟨hin' x hx, (hmem x hx).2⟩,
          fun v hv => hhead v (child_node.2 (Or.inr (Or.inl hv)))⟩)
      · obtain ⟨hc', hin'⟩ := chain_right hU q f hf hc
        exact Or.inr (ihr hr hBr hinr ⟨hc', fun x hx => ⟨hin' x hx, (hmem x hx).2⟩,
          fun v hv => hhead v (child_node.2 (Or.inr (Or.inr hv)))⟩)
      · exact absurd haB' hfB
    · have haB' : a ∉ B := by simpa [ha] using haB
      simp only [Candidate, ha, Bool.false_eq_true, ite_false]
      refine (startsAt_cons_iff hU f q).2 ⟨?_, hc⟩
      by_contra hne
      obtain ⟨v, hv⟩ := exists_child_of_ne_root hf hne
      exact not_mem_of_root_not_mem hB rfl haB' v (child_mem hv).1 (hhead v hv)

omit [DecidableEq α] in
/- In a chain with unique parents, the parent of an entry is the entry before it. -/
private theorem parent_mem_take {R : α → α → Prop}
    (huniq : ∀ v v' x, R v x → R v' x → v = v') :
    ∀ (q : List α) (f : α), (f :: q).IsChain R →
      ∀ k, ∀ x ∈ q.take k, ∀ v, R v x → v ∈ (f :: q).take k := by
  intro q
  induction q with
  | nil => intro f _ k x hx; simp at hx
  | cons g q ih =>
    intro f hc k x hx v hv
    rw [List.isChain_cons_cons] at hc
    cases k with
    | zero => simp at hx
    | succ k =>
      rw [List.take_succ_cons] at hx
      rw [List.take_succ_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [huniq v f x hv hc.1]
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih g hc.2 k x hx v hv)

/- On the support tree, admissible nonempty paths are the good ones. -/
private theorem admissible_iff_good {S : SupportTree α} (hS : S.postorder.Nodup)
    {base : Finset α} (hbase : IsTree S base) (f : α) (q : List α) :
    Admissible S base (f :: q) ↔ (f :: q).Nodup ∧ Good S base f q := by
  constructor
  · rintro ⟨hnd, hc, hsub, htree⟩
    refine ⟨hnd, hc, fun x hx => ?_, fun v hv => ?_⟩
    · have := hsub (List.mem_toFinset.2 hx)
      exact ⟨(Finset.mem_sdiff.1 this).1, (Finset.mem_sdiff.1 this).2⟩
    · have h1 := (htree 1 (by simp)).2.2 v f hv (by simp)
      simp only [List.take_succ_cons, List.take_zero, Finset.mem_union, List.mem_toFinset,
        List.mem_singleton] at h1
      rcases h1 with h1 | rfl
      · exact h1
      · exact absurd hv (child_irrefl hS)
  · rintro ⟨hnd, hc, hmem, hhead⟩
    refine ⟨hnd, hc, fun x hx => ?_, fun j _ => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := hmem x (List.mem_toFinset.1 hx)
      exact Finset.mem_sdiff.2 ⟨h1, h2⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hbase.1 hx
      · exact (hmem x (List.mem_of_mem_take (List.mem_toFinset.1 hx))).1
    · obtain ⟨r, hr, hrb⟩ := hbase.2.1
      exact ⟨r, hr, Finset.mem_union_left _ hrb⟩
    · intro v x hv hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (hbase.2.2 v x hv hx)
      · rw [List.mem_toFinset] at hx
        cases j with
        | zero => simp at hx
        | succ k =>
          rw [List.take_succ_cons] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Finset.mem_union_left _ (hhead v hv)
          · apply Finset.mem_union_right
            rw [List.mem_toFinset, List.take_add_one]
            exact List.mem_append_left _
              (parent_mem_take (R := S.Child) (fun _ _ _ h h' => child_unique hS h h') q f hc k x hx
                v hv)

end Characterization

/-! #### The objective -/

section Objective

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/- In a chain whose child relation sends members of `t` to members of `t` upwards, an entry in
`t` forces the first entry into `t`. -/
private theorem head_mem_of_chain {R : α → α → Prop} {P : α → Prop}
    (hP : ∀ u x, R u x → P x → P u) :
    ∀ (q : List α) (f : α), (f :: q).IsChain R → ∀ x ∈ f :: q, P x → P f := by
  intro q
  induction q with
  | nil => intro f _ x hx h; rw [List.mem_singleton.1 hx] at h; exact h
  | cons g q ih =>
    intro f hc x hx h
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h
    · exact hP _ _ hc.1 (ih g hc.2 x hx h)

/- For a chain closed upwards in `t`, the longest prefix in `t` consists of the entries in
`t`. -/
private theorem takeWhile_toFinset {R : α → α → Prop} {t : Finset α}
    (hP : ∀ u x, R u x → x ∈ t → u ∈ t) :
    ∀ (p : List α), p.IsChain R →
      (p.takeWhile (fun x => decide (x ∈ t))).toFinset = p.toFinset ∩ t := by
  intro p
  induction p with
  | nil => intro _; simp
  | cons a p ih =>
    intro hc
    by_cases ha : a ∈ t
    · rw [List.takeWhile_cons_of_pos (by simpa using ha), List.toFinset_cons, List.toFinset_cons,
        ih hc.tail, Finset.insert_inter_of_mem ha]
    · rw [List.takeWhile_cons_of_neg (by simpa using ha), List.toFinset_nil]
      symm
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
      exact ha (head_mem_of_chain (P := (· ∈ t)) hP p a hc x (List.mem_toFinset.1 hx1) hx2)

private theorem jointStages_sub (base : Finset α) :
    ∀ (lines : List (List α)) (s : Finset α), s ∈ jointStages base lines →
      s ⊆ base ∪ lines.flatten.toFinset := by
  intro lines
  induction lines with
  | nil => intro s hs; simp only [jointStages, Finset.mem_singleton] at hs; simp [hs]
  | cons p ps ih =>
    intro s hs
    simp only [jointStages, Finset.mem_biUnion, Finset.mem_image] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    simp only [stages, Finset.mem_image, Finset.mem_range] at ha
    obtain ⟨j, -, rfl⟩ := ha
    intro x hx
    simp only [Finset.mem_union, List.mem_toFinset, List.flatten_cons, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (List.mem_of_mem_take hx))
    · have := ih b hb hx
      simp only [Finset.mem_union, List.mem_toFinset] at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem mem_jointStages (base t : Finset α) :
    ∀ lines : List (List α),
      base ∪ (lines.map fun p => (p.takeWhile fun x => decide (x ∈ t)).toFinset).foldr (· ∪ ·) ∅
        ∈ jointStages base lines := by
  intro lines
  induction lines with
  | nil => simp [jointStages]
  | cons p ps ih =>
    simp only [jointStages, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨base ∪ (p.takeWhile fun x => decide (x ∈ t)).toFinset, ?_, _, ih, ?_⟩
    · simp only [stages, Finset.mem_image, Finset.mem_range]
      refine ⟨(p.takeWhile fun x => decide (x ∈ t)).length,
        Nat.lt_succ_of_le (List.IsPrefix.length_le (List.takeWhile_prefix _)), ?_⟩
      rw [← List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)]
    · ext x
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
      tauto

private theorem foldr_union_eq (t : Finset α) {R : α → α → Prop}
    (hP : ∀ u x, R u x → x ∈ t → u ∈ t) :
    ∀ lines : List (List α), (∀ p ∈ lines, p.IsChain R) →
      (lines.map fun p => (p.takeWhile fun x => decide (x ∈ t)).toFinset).foldr (· ∪ ·) ∅ =
        lines.flatten.toFinset ∩ t := by
  intro lines
  induction lines with
  | nil => intro _; simp
  | cons p ps ih =>
    intro hc
    rw [List.map_cons, List.foldr_cons, ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)),
      takeWhile_toFinset hP p (hc p (List.mem_cons_self ..)), List.flatten_cons,
      List.toFinset_append, Finset.union_inter_distrib_right]

/- The distance of a tree to its projection onto lines that are chains closed upwards in it. -/
private theorem projectionDistance_eq {R : α → α → Prop} (base t : Finset α) (hbt : base ⊆ t)
    (hP : ∀ u x, R u x → x ∈ t → u ∈ t) (lines : List (List α))
    (hc : ∀ p ∈ lines, p.IsChain R) :
    projectionDistance base t lines = (t \ (base ∪ lines.flatten.toFinset)).card := by
  set W := lines.flatten.toFinset
  apply le_antisymm
  · have hmem := mem_jointStages base t lines
    rw [foldr_union_eq t hP lines hc] at hmem
    refine (Finset.fold_min_le _).2 (Or.inr ⟨_, hmem, le_of_eq ?_⟩)
    have h1 : base ∪ W ∩ t ⊆ t := Finset.union_subset hbt Finset.inter_subset_right
    rw [distance, MathlibExt.InformationTheory.BlockShuffleHammingSpectrum.mismatch,
      Finset.sdiff_eq_empty_iff_subset.2 h1, Finset.card_empty, add_zero]
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  · refine (Finset.le_fold_min _).2 ⟨?_, fun s hs => ?_⟩
    · rw [distance]
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl
        Finset.subset_union_left)).trans (Nat.le_add_right _ _)
    · rw [distance]
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl
        (jointStages_sub base lines s hs))).trans (Nat.le_add_right _ _)

/- Counting the members of the data trees that lie in a set. -/
private theorem sum_card_inter {n : ℕ} (T : Fin n → Finset α) (X : Finset α) :
    ∑ i, (T i ∩ X).card = ∑ v ∈ X, (Finset.univ.filter fun i => v ∈ T i).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp [and_comm]

end Objective

/-! #### Assembly -/

section Assembly

variable {α : Type} [DecidableEq α]

/- The objective plus the path weight does not depend on the path. -/
private theorem objective_add_pathWeight {S : SupportTree α} {n : ℕ} (T : Fin n → Finset α)
    (hT : ∀ i, IsTree S (T i)) (base : Finset α) (hcommon : ∀ i, base ⊆ T i)
    (previous : List (List α)) (hprev : ∀ q ∈ previous, q.IsChain S.Child) {p : List α}
    (hp : Admissible S base p) :
    objective T base previous p + pathWeight (componentWeight T previous) p =
      ∑ i, (T i \ (base ∪ previous.flatten.toFinset)).card := by
  have hlines : ∀ q ∈ previous ++ [p], q.IsChain S.Child := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hprev q hq
    · rw [List.mem_singleton.1 hq]
      exact hp.2.1
  have hproj : ∀ i, projectionDistance base (T i) (previous ++ [p]) =
      (T i \ (base ∪ (previous ++ [p]).flatten.toFinset)).card := fun i =>
    projectionDistance_eq (R := S.Child) base (T i) (hcommon i) (hT i).2.2 _ hlines
  set U := previous.flatten.toFinset with hU
  set P := p.toFinset with hPdef
  have hPB : ∀ x ∈ P, x ∉ base := fun x hx => (Finset.mem_sdiff.1 (hp.2.2.1 hx)).2
  have hflat : (previous ++ [p]).flatten.toFinset = U ∪ P := by
    simp [hU, hPdef, List.flatten_append, List.toFinset_append]
  have key : ∀ i, (T i \ (base ∪ (U ∪ P))).card + (T i ∩ (P \ U)).card =
      (T i \ (base ∪ U)).card := by
    intro i
    rw [← Finset.card_sdiff_add_card_inter (T i \ (base ∪ U)) P]
    congr 1
    · congr 1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    · congr 1
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx, hxP, hxU⟩
        exact ⟨⟨hx, fun h => h.elim (hPB x hxP) hxU⟩, hxP⟩
      · rintro ⟨⟨hx, hxBU⟩, hxP⟩
        exact ⟨hx, hxP, fun h => hxBU (Or.inr h)⟩
  have hw : pathWeight (componentWeight T previous) p = ∑ i, (T i ∩ (P \ U)).card := by
    rw [sum_card_inter]
    have hfilter : P \ U = P.filter (fun v => v ∉ U) := by
      ext x
      simp
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [componentWeight, hU, List.mem_toFinset]
    split_ifs <;> simp_all
  unfold objective
  simp only [hproj, hflat]
  rw [hw, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => key i

private theorem isPrincipal_iff {S : SupportTree α} {n : ℕ} (T : Fin n → Finset α)
    (hT : ∀ i, IsTree S (T i)) (base : Finset α) (hcommon : ∀ i, base ⊆ T i)
    (previous : List (List α)) (hprev : ∀ q ∈ previous, q.IsChain S.Child) (p : List α) :
    IsPrincipal S T base previous p ↔
      Admissible S base p ∧
        IsMaxOn (pathWeight (componentWeight T previous)) {q | Admissible S base q} p := by
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, isMaxOn_iff.2 fun q hq => ?_⟩
    have h1 := objective_add_pathWeight T hT base hcommon previous hprev hp
    have h2 := objective_add_pathWeight T hT base hcommon previous hprev hq
    have h3 := isMinOn_iff.1 hmin q hq
    omega
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, isMinOn_iff.2 fun q hq => ?_⟩
    have h1 := objective_add_pathWeight T hT base hcommon previous hprev hp
    have h2 := objective_add_pathWeight T hT base hcommon previous hprev hq
    have h3 := isMaxOn_iff.1 hmax q hq
    omega

private theorem admissible_nil {S : SupportTree α} {base : Finset α} (hbase : IsTree S base) :
    Admissible S base [] := by
  refine ⟨List.nodup_nil, List.isChain_nil, by simp, fun j _ => ?_⟩
  simpa using hbase

omit [DecidableEq α] in
private theorem candidate_nil (inside : α → Bool) : ∀ U : SupportTree α, Candidate inside U []
  | .empty => rfl
  | .node v l r => by
    by_cases hv : inside v
    · simp only [Candidate, hv, ite_true]
      exact Or.inl (candidate_nil inside l)
    · simp only [Candidate, hv, Bool.false_eq_true, ite_false]
      exact Or.inl rfl

omit [DecidableEq α] in
private theorem trace_visited (inside : α → Bool) (w : α → ℕ) (U : SupportTree α) :
    (bottomUp inside w U).trace.filterMap visited = U.postorder := by
  induction U with
  | empty => rfl
  | node v l r ihl ihr =>
    rw [bottomUp_node_trace]
    cases inside v <;>
      simp only [List.filterMap_cons, List.filterMap_append, List.filterMap_nil, visited, ihl, ihr,
        SupportTree.postorder, List.append_assoc, List.cons_append, List.nil_append,
        Bool.false_eq_true, ite_false, ite_true]

omit [DecidableEq α] in
private theorem trace_length_le (inside : α → Bool) (w : α → ℕ) (U : SupportTree α) :
    (bottomUp inside w U).trace.length ≤ 13 * U.postorder.length + 1 := by
  induction U with
  | empty => exact Nat.le_of_eq rfl
  | node v l r ihl ihr =>
    rw [bottomUp_node_trace]
    cases inside v <;> simp [SupportTree.postorder] <;> omega

end Assembly

set_option linter.unusedVariables false in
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
public theorem principalComponent_iff_maximumWeight_and_linearPass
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
        run.trace.length ≤ 14 * (support T).card) := by
  -- `0 < n`, `1 ≤ k` and `previous.length = k - 1` restate the source's setting and are not used.
  have hB : ∀ v x, S.Child v x → x ∈ base → v ∈ base := hbase.2.2
  have hprev : ∀ q ∈ previous, q.IsChain S.Child := by
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hq
    exact (hprevious j).1.2.1
  have part1 := isPrincipal_iff (S := S) T hT base hcommon previous hprev
  refine ⟨part1, ?_⟩
  intro inside w hin hw
  dsimp only
  set best := (bottomUp inside w S).value.best with hbest
  have hcand : Candidate inside S best.path := candidate_best inside w S
  obtain ⟨hsub, hnd⟩ := candidate_sub_nodup inside hcand
  have hnd := hnd hlabels
  -- the weight of an admissible path, read with the scan's weights
  have hweight : ∀ q : List α, q.Nodup → (∀ x ∈ q, x ∈ S.nodes) →
      pathWeight (componentWeight T previous) q = (q.map w).sum := by
    intro q hq hqS
    rw [pathWeight, List.sum_toFinset _ hq]
    congr 1
    exact List.map_congr_left fun x hx => (hw x (hqS x hx)).symm
  have hscore : best.score = (best.path.map w).sum := (score_eq inside w S).2
  have hadm : Admissible S base best.path := by
    cases hp : best.path with
    | nil => exact admissible_nil hbase
    | cons f q =>
      rw [hp] at hcand hnd
      exact (admissible_iff_good hlabels hbase f q).2
        ⟨hnd, good_of_candidate inside hlabels hB hin hcand⟩
  have hmax : ∀ q, Admissible S base q →
      pathWeight (componentWeight T previous) q ≤
        pathWeight (componentWeight T previous) best.path := by
    intro q hq
    have hqc : Candidate inside S q := by
      cases q with
      | nil => exact candidate_nil inside S
      | cons f q =>
        exact candidate_of_good inside hlabels hB hin
          ((admissible_iff_good hlabels hbase f q).1 hq).2
    have hqS : ∀ x ∈ q, x ∈ S.nodes :=
      fun x hx => (Finset.mem_sdiff.1 (hq.2.2.1 (List.mem_toFinset.2 hx))).1
    rw [hweight q hq.1 hqS, hweight best.path hnd hsub, ← hscore]
    exact le_best inside w hlabels hB hin hqc
  refine ⟨(part1 _).2 ⟨hadm, isMaxOn_iff.2 fun q hq => hmax q hq⟩, ?_, trace_visited inside w S,
    ?_⟩
  · rw [hscore, hweight best.path hnd hsub]
  · have hcard : (support T).card = S.postorder.length := by
      rw [← hsupport, SupportTree.nodes, List.toFinset_card_of_nodup hlabels]
    have hpos : 1 ≤ S.postorder.length := by
      obtain ⟨r, hr, -⟩ := hbase.2.1
      cases S with
      | empty => simp [SupportTree.root] at hr
      | node v l r =>
        simp only [SupportTree.postorder, List.length_append, List.length_singleton]
        omega
    have := trace_length_le inside w S
    rw [hcard]
    omega

end WantedExt.Biology.PrincipalComponentTreeLinesWanted
