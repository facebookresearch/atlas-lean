/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting a binary agreement forest at named branching vertices

An embedding of a common forest identifies each of its branching vertices with a vertex of
both input trees. Give identified vertices the same name; names outside the forest need not
agree. The order of children is only a drawing convention. Cutting records the surviving
vertex names, even when suppression changes the leaf set below a vertex.

We distinguish cutting the incoming edge of a vertex from deleting the vertex. Only the
latter necessarily removes the named branching vertex. The five-leaf example below distinguishes
acyclicity after either operation from being a feedback vertex set.

Source: L. van Iersel, S. Kelk, N. Lekić and C. Scornavacca, *A practical approximation
algorithm for solving massive instances of hybridization number for binary and nonbinary trees*,
BMC Bioinformatics 15:127 (2014), https://doi.org/10.1186/1471-2105-15-127.
-/

@[expose] public section

namespace Phylogenetics.AgreementForest

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- A drawing of a binary tree with taxa `α` at the leaves and names `ι` at its forks.
A phylogenetic input uses each taxon once and each fork name at most once in that tree.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127;
vertex names record the embeddings used to construct the extended inheritance graph. -/
inductive Tree (ι α : Type*) where
  | leaf (a : α)
  | fork (v : ι) (left right : Tree ι α)
  deriving DecidableEq

variable {ι α : Type*}

/-- Forget the fork names, retaining the planar drawing and its leaf labels.
Sources: `MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount`, `PlaneTree`. -/
def Tree.drawing : Tree ι α → PlaneTree α
  | .leaf a => .leaf a
  | .fork _ l r => .node l.drawing r.drawing

/-- The root is either an internal vertex name (left injection) or a taxon (right injection).
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def Tree.root : Tree ι α → ι ⊕ α
  | .leaf a => .inr a
  | .fork v _ _ => .inl v

/-- All outdegree-two vertices of the tree, in preorder; leaves are not included.
Sources: van Iersel et al. (2014), construction before Lemma 3, doi:10.1186/1471-2105-15-127. -/
def Tree.forks : Tree ι α → List ι
  | .leaf _ => []
  | .fork v l r => v :: (l.forks ++ r.forks)

/-- All named vertices of a drawing in preorder, including its labeled leaves.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def vertices : Tree ι α → List (ι ⊕ α)
  | .leaf a => [.inr a]
  | .fork v l r => .inl v :: (vertices l ++ vertices r)

/-- Test whether `y` occurs strictly below a fork named `v` in the tree.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def hasDescendant [DecidableEq ι] [DecidableEq α] (v : ι) (y : ι ⊕ α) : Tree ι α → Bool
  | .leaf _ => false
  | .fork w l r =>
    (w == v && (vertices l ++ vertices r).contains y) || hasDescendant v y l || hasDescendant v y r

/-- Strict ancestry in a named tree: the target is in a child subtree of the source fork.
A leaf is never the source of an arc. With unique vertex names this is a nonempty directed path.
Sources: van Iersel et al. (2014), Preliminaries and Lemma 3, doi:10.1186/1471-2105-15-127. -/
def Tree.above [DecidableEq ι] [DecidableEq α] (t : Tree ι α) : (ι ⊕ α) → (ι ⊕ α) → Bool
  | .inl v, y => hasDescendant v y t
  | .inr _, _ => false

/-- Redraw by interchanging the children of precisely those forks selected by `s`.
Sources: `MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount`, `PlaneTree.Swap`. -/
def Tree.redraw (s : ι → Bool) : Tree ι α → Tree ι α
  | .leaf a => .leaf a
  | .fork v l r =>
    if s v then .fork v (Tree.redraw s r) (Tree.redraw s l)
    else .fork v (Tree.redraw s l) (Tree.redraw s r)

/-- A partially cleaned tree: its optional root component and its detached components.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
abbrev Piece (ι α : Type*) := Option (Tree ι α) × List (Tree ι α)

/-- List the root component, if it exists, followed by all detached components.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def collect (p : Piece ι α) := p.1.toList ++ p.2

/-- Cutting the incoming edge detaches the root component; an uncut edge preserves it.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def detach (cut : Bool) (p : Piece ι α) : Piece ι α :=
  if cut then (none, collect p) else p

/-- At a fork with two surviving child components, retain the fork. With one or zero,
return the only child or the empty component, respectively.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def join (v : ι) : Option (Tree ι α) → Option (Tree ι α) → Option (Tree ι α)
  | some l, some r => some (.fork v l r)
  | some l, none => some l
  | none, r => r

/-- Clean one tree after cutting the edges selected by `cut`, returning its root component
and the components detached below it.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def prune (cut : ι → Bool → Tree ι α → Bool) : Tree ι α → Piece ι α
  | .leaf a => (some (.leaf a), [])
  | .fork v l r =>
    let L := detach (cut v false l) (prune cut l)
    let R := detach (cut v true r) (prune cut r)
    (join v L.1 R.1, L.2 ++ R.2)

/-- Cut the indicated parent-to-child edges in every component of `M` (`false` for a left edge,
`true` for a right one). Suppress unary vertices and discard unlabeled tips. Detached pieces
remain components; an empty piece is not counted. The predicate sees the original child.
Sources: van Iersel et al. (2014), Preliminaries (cleaning up), doi:10.1186/1471-2105-15-127. -/
def cutForest (cut : ι → Bool → Tree ι α → Bool) (M : List (Tree ι α)) : List (Tree ι α) :=
  M.flatMap fun t => collect (prune cut t)

/-- A forest displayed by a named binary tree is obtained by cutting edges and cleaning up,
up to reordering components and redrawing the two children of any forks. Surviving fork names
are retained, i.e. the display includes the embedding of the surviving vertices.
Sources: van Iersel et al. (2014), Preliminaries (forests by edge deletion),
doi:10.1186/1471-2105-15-127. -/
inductive Displays (t : Tree ι α) : List (Tree ι α) → Prop where
  | whole : Displays t [t]
  | cut {M} (h : Displays t M) (c : ι → Bool → Tree ι α → Bool) : Displays t (cutForest c M)
  | perm {M N} (h : Displays t M) (p : M.Perm N) : Displays t N
  | redraw {M} (h : Displays t M) (s : ι → Bool) : Displays t (M.map (Tree.redraw s))

/-- The same named forest is displayed by both input trees. Common names specify which
forks are identified; each display cuts edges, cleans up, and disregards planar ordering.
Sources: van Iersel et al. (2014), Preliminaries, definition of an agreement forest,
doi:10.1186/1471-2105-15-127. -/
def IsAgreement (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) : Prop :=
  Displays t₁ M ∧ Displays t₂ M

variable [DecidableEq ι] [DecidableEq α]

/-- The directed graph on the retained names, with an arc for strict ancestry in either
input tree. Names not satisfying `keep` are isolated.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def graphOn (t₁ t₂ : Tree ι α) (keep : (ι ⊕ α) → Prop) : Digraph (ι ⊕ α) where
  Adj x y := keep x ∧ keep y ∧ (t₁.above x y || t₂.above x y) = true

/-- An arc joins component roots when one is strictly above the other in either input tree.
All names other than component roots are isolated, which does not affect directed cycles.
Sources: van Iersel et al. (2014), Preliminaries (inheritance graph),
doi:10.1186/1471-2105-15-127. -/
def inheritanceGraph (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) : Digraph (ι ⊕ α) :=
  graphOn t₁ t₂ (fun x => x ∈ M.map Tree.root)

/-- In the extended inheritance graph keep the names of forks of `M` other than `V`, and
join two kept names by strict ancestry in either input. Other names are isolated.
Sources: van Iersel et al. (2014), construction before Lemma 3, doi:10.1186/1471-2105-15-127. -/
def residualGraph (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) (V : Finset ι) : Digraph (ι ⊕ α) :=
  graphOn t₁ t₂ fun x => match x with
    | .inl v => v ∈ M.flatMap Tree.forks ∧ v ∉ V
    | .inr _ => False

/-- A set of forks of `M` is a feedback vertex set if deleting it leaves no directed cycle.
Sources: van Iersel et al. (2014), Preliminaries and Lemma 3, doi:10.1186/1471-2105-15-127. -/
def IsFeedbackSet (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) (V : Finset ι) : Prop :=
  (∀ v ∈ V, v ∈ M.flatMap Tree.forks) ∧ (residualGraph t₁ t₂ M V).IsAcyclic

/-- Delete all forks named in `V`, with their incident edges, then clean up. Cutting both
child edges leaves a selected fork with no labeled descendants attached, so cleanup also
removes the fork and its incoming edge, including when the fork was a component root.
Sources: van Iersel et al. (2014), Lemma 3, vertex-deletion interpretation,
doi:10.1186/1471-2105-15-127. -/
def deleteVertices (V : Finset ι) (M : List (Tree ι α)) : List (Tree ι α) :=
  cutForest (fun v _ _ => decide (v ∈ V)) M

private def good (P : ι → Prop) (t : Tree ι α) := ∀ v ∈ t.forks, P v
private def goodPiece (P : ι → Prop) (p : Piece ι α) := ∀ t ∈ collect p, good P t

omit [DecidableEq ι] [DecidableEq α] in
private theorem good_join {P : ι → Prop} {v : ι} (l r : Piece ι α)
    (hv : l.1.isSome → r.1.isSome → P v)
    (hl : goodPiece P l) (hr : goodPiece P r) :
    goodPiece P (join v l.1 r.1, l.2 ++ r.2) := by
  obtain ⟨o, L⟩ := l
  obtain ⟨p, R⟩ := r
  cases o <;> cases p <;>
    simp_all [goodPiece, collect, join, good, Tree.forks, List.mem_append, or_imp, forall_and] <;>
    tauto

omit [DecidableEq ι] [DecidableEq α] in
private theorem good_detach {P : ι → Prop} (cut : Bool) (p : Piece ι α) (h : goodPiece P p) :
    goodPiece P (detach cut p) := by
  cases cut <;> simpa [detach, goodPiece, collect] using h

omit [DecidableEq ι] [DecidableEq α] in
private theorem good_prune {P : ι → Prop} {V : Finset ι} {c : ι → Bool → Tree ι α → Bool}
    (hc : ∀ v ∈ V, ∀ l r, c v false l = true ∨ c v true r = true) (t : Tree ι α)
    (h : ∀ v ∈ t.forks, v ∉ V → P v) : goodPiece P (prune c t) := by
  induction t with
  | leaf a => simp [goodPiece, collect, prune, good, Tree.forks]
  | fork v l r il ir =>
    have hl := il (fun w hw => h w (by simp [Tree.forks, hw]))
    have hr := ir (fun w hw => h w (by simp [Tree.forks, hw]))
    apply good_join _ _ _ (good_detach _ _ hl) (good_detach _ _ hr)
    intro hL hR
    apply h v (by simp [Tree.forks])
    intro hv
    rcases hc v hv l r with e | e
    · simp [detach, e] at hL
    · simp [detach, e] at hR

omit [DecidableEq ι] [DecidableEq α] in
private theorem keep_root {V : Finset ι} {M : List (Tree ι α)} {v : ι}
    {c : ι → Bool → Tree ι α → Bool}
    (hc : ∀ w ∈ V, ∀ l r, c w false l = true ∨ c w true r = true)
    (h : Sum.inl v ∈ (cutForest c M).map Tree.root) : v ∈ M.flatMap Tree.forks ∧ v ∉ V := by
  obtain ⟨t, ht, he⟩ := List.mem_map.mp h
  obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht
  have goodT := good_prune (P := fun w => w ∈ M.flatMap Tree.forks ∧ w ∉ V) hc s
    (fun w hw hn => ⟨List.mem_flatMap.mpr ⟨s, hs, hw⟩, hn⟩) t hst
  cases t with
  | leaf a => simp [Tree.root] at he
  | fork w l r =>
    have : w = v := Sum.inl.inj he
    exact goodT v (by simp [Tree.forks, this])

/-- Suppose both input trees display `M`.
Suppose `V` is a subset of the fork names of `M` and meets every cycle of its extended
inheritance graph.
For every `w ∈ V` and every pair of child trees `l` and `r`, suppose the rule cuts the left
edge to `l` or the right edge to `r` (or both). This is required even for pairs not in `M`.
After these cuts and cleanup, the result is an agreement forest with an acyclic inheritance graph.
Sources: derived here from the cycle-lifting argument for the forward direction of Lemma 3,
van Iersel et al. (2014), doi:10.1186/1471-2105-15-127. -/
theorem cutForest_acyclic_of_feedback {t₁ t₂ : Tree ι α} {M : List (Tree ι α)}
    {V : Finset ι} {c : ι → Bool → Tree ι α → Bool}
    (hm : IsAgreement t₁ t₂ M) (hf : IsFeedbackSet t₁ t₂ M V)
    (hc : ∀ w ∈ V, ∀ l r, c w false l = true ∨ c w true r = true) :
    IsAgreement t₁ t₂ (cutForest c M) ∧ (inheritanceGraph t₁ t₂ (cutForest c M)).IsAcyclic := by
  refine ⟨⟨hm.1.cut _, hm.2.cut _⟩, ?_⟩
  let H := inheritanceGraph t₁ t₂ (cutForest c M)
  let G := residualGraph t₁ t₂ M V
  let kept : (ι ⊕ α) → Prop := fun x => match x with
    | .inl v => v ∈ M.flatMap Tree.forks ∧ v ∉ V
    | .inr _ => False
  have source {x y} (h : H.Adj x y) : kept x := by
    change _ ∧ _ ∧ _ at h
    cases x with
    | inl v => exact keep_root hc h.1
    | inr a => simpa [Tree.above] using h.2.2
  have edge {x y} (e : H.Adj x y) (hy : kept y) : G.Adj x y := by
    change _ ∧ _ ∧ _ at e ⊢
    exact ⟨source e, hy, e.2.2⟩
  have lift {x y} (p : Relation.TransGen H.Adj x y) : kept y → Relation.TransGen G.Adj x y := by
    induction p with
    | single e => exact fun hy => .single (edge e hy)
    | tail _ e ih => exact fun hy => (ih (source e)).tail (edge e hy)
  intro x p
  obtain ⟨y, e, _⟩ := Relation.TransGen.head'_iff.mp p
  exact hf.2 x (lift p (source e))

/-- If `M` is displayed by both input trees and `V` is a feedback vertex set of its extended
inheritance graph, deleting the selected vertices and their incident edges gives a common
forest whose inheritance graph is acyclic.
Sources: van Iersel et al. (2014), Lemma 3, forward implication, doi:10.1186/1471-2105-15-127. -/
theorem deleteVertices_acyclic_of_feedback {t₁ t₂ : Tree ι α} {M : List (Tree ι α)}
    {V : Finset ι} (hm : IsAgreement t₁ t₂ M) (hf : IsFeedbackSet t₁ t₂ M V) :
    IsAgreement t₁ t₂ (deleteVertices V M) ∧
      (inheritanceGraph t₁ t₂ (deleteVertices V M)).IsAcyclic :=
  cutForest_acyclic_of_feedback hm hf (fun _ hw _ _ => Or.inl (decide_eq_true hw))

/-- Split each marked fork by cutting its left child edge. Its right subtree remains attached
until unary vertices are suppressed. In contrast to incident-edge deletion, this operation
makes only one cut per selected fork, even if its parent is unselected.
Sources: one-child-edge realization derived here from the binary split in the proof of
Theorem 1 of van Iersel et al. (2014), doi:10.1186/1471-2105-15-127. -/
def splitForks (V : Finset ι) (M : List (Tree ι α)) : List (Tree ι α) :=
  cutForest (fun v side _ => !side && decide (v ∈ V)) M

omit [DecidableEq α] in
private theorem split_count (V : Finset ι) (t : Tree ι α) :
    let p := prune (fun v side _ => !side && decide (v ∈ V)) t
    p.1.isSome ∧ p.2.length = t.forks.countP (fun v => decide (v ∈ V)) := by
  induction t with
  | leaf a => simp [prune, Tree.forks]
  | fork v l r il ir =>
    dsimp only at il ir ⊢
    obtain ⟨lo, L, eL⟩ : ∃ lo L, prune (fun v side _ => !side && decide (v ∈ V)) l =
        (lo, L) := ⟨_, _, rfl⟩
    obtain ⟨ro, R, eR⟩ : ∃ ro R, prune (fun v side _ => !side && decide (v ∈ V)) r =
        (ro, R) := ⟨_, _, rfl⟩
    cases lo <;> cases ro <;> by_cases hv : v ∈ V <;>
      simp_all [prune, Tree.forks, detach, collect, join]

omit [DecidableEq α] in
private theorem length_split_count (V : Finset ι) (M : List (Tree ι α)) :
    (splitForks V M).length =
      M.length + (M.flatMap Tree.forks).countP (fun v => decide (v ∈ V)) := by
  induction M with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h, k⟩ := split_count V t
    let p := prune (fun v side _ => !side && decide (v ∈ V)) t
    change p.1.isSome at h
    change p.2.length = _ at k
    have hp : p.1.toList.length = 1 := by cases e : p.1 <;> simp_all
    change (collect p ++ splitForks V ts).length = _
    simp only [collect, List.length_append, hp, k, ih, List.length_cons,
      List.flatMap_cons, List.countP_append]
    omega

/-- In a common forest `M` with distinct fork names, splitting one child edge at each member
of a feedback vertex set `V` produces an acyclic agreement forest of exactly `|M| + |V|`
components. No minimality of `V`, and no assumption about its parents, is needed.
Sources: size accounting derived here for the one-child-edge split; compare Theorem 1,
van Iersel et al. (2014), doi:10.1186/1471-2105-15-127. -/
theorem splitForks_spec {t₁ t₂ : Tree ι α} {M : List (Tree ι α)} {V : Finset ι}
    (hm : IsAgreement t₁ t₂ M) (hn : (M.flatMap Tree.forks).Nodup)
    (hf : IsFeedbackSet t₁ t₂ M V) :
    IsAgreement t₁ t₂ (splitForks V M) ∧ (inheritanceGraph t₁ t₂ (splitForks V M)).IsAcyclic ∧
      (splitForks V M).length = M.length + V.card := by
  obtain ⟨ha, hb⟩ := cutForest_acyclic_of_feedback (c := fun v side _ => !side && decide (v ∈ V))
    hm hf (fun _ hw _ _ => Or.inl (by simp [hw]))
  refine ⟨ha, hb, ?_⟩
  have he : (M.flatMap Tree.forks).toFinset.filter (· ∈ V) = V := by
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨And.right, fun hv => ⟨hf.1 v hv, hv⟩⟩
  rw [length_split_count, ← hn.card_eq_countP, he]

private def mass (M : List (Tree ι α)) : ℕ :=
  (M.map (fun t => t.forks.length + 1)).sum

omit [DecidableEq ι] [DecidableEq α] in
private theorem mass_append (A B : List (Tree ι α)) : mass (A ++ B) = mass A + mass B := by
  simp [mass]

omit [DecidableEq ι] [DecidableEq α] in
private theorem mass_eq (M : List (Tree ι α)) :
    mass M = M.length + (M.flatMap Tree.forks).length := by
  induction M with
  | nil => rfl
  | cons t ts ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

omit [DecidableEq ι] [DecidableEq α] in
private theorem mass_join (v : ι) (l r : Piece ι α) :
    mass (collect (join v l.1 r.1, l.2 ++ r.2)) = mass (collect l) + mass (collect r) := by
  obtain ⟨o, L⟩ := l
  obtain ⟨p, R⟩ := r
  cases o <;> cases p <;> simp [mass, collect, join, Tree.forks] <;> omega

omit [DecidableEq ι] [DecidableEq α] in
private theorem mass_detach (b : Bool) (p : Piece ι α) :
    mass (collect (detach b p)) = mass (collect p) := by cases b <;> rfl

omit [DecidableEq ι] [DecidableEq α] in
private theorem mass_prune (c : ι → Bool → Tree ι α → Bool) (t : Tree ι α) :
    mass (collect (prune c t)) = t.forks.length + 1 := by
  induction t with
  | leaf a => rfl
  | fork v l r il ir => simp only [prune, mass_join, mass_detach, il, ir, Tree.forks,
      List.length_cons, List.length_append]; omega

omit [DecidableEq ι] [DecidableEq α] in
private theorem mass_cut (c : ι → Bool → Tree ι α → Bool) (M : List (Tree ι α)) :
    mass (cutForest c M) = mass M := by
  induction M with
  | nil => rfl
  | cons t ts ih =>
    change mass (collect (prune c t) ++ cutForest c ts) = _
    rw [mass_append, mass_prune, ih]
    rfl

omit [DecidableEq ι] [DecidableEq α] in
private theorem redraw_forks (s : ι → Bool) (t : Tree ι α) :
    ((Tree.redraw s t).forks).Perm t.forks := by
  induction t with
  | leaf a => rfl
  | fork v l r il ir =>
    cases h : s v
    · simpa [Tree.redraw, Tree.forks, h] using (il.append ir).cons v
    · simpa [Tree.redraw, Tree.forks, h] using ((ir.append il).trans List.perm_append_comm).cons v

omit [DecidableEq ι] [DecidableEq α] in
private theorem displayed_mass {t : Tree ι α} {M : List (Tree ι α)} (h : Displays t M) :
    mass M = t.forks.length + 1 := by
  induction h with
  | whole => simp [mass]
  | cut _ c ih => exact (mass_cut c _).trans ih
  | perm _ p ih => exact ((p.map _).sum_eq).symm.trans ih
  | redraw _ s ih =>
    convert ih using 1
    simp [mass, Function.comp_def, (redraw_forks s _).length_eq]

omit [DecidableEq ι] [DecidableEq α] in
private theorem displayed_forks {t : Tree ι α} {M : List (Tree ι α)} (h : Displays t M) :
    ∀ v ∈ M.flatMap Tree.forks, v ∈ t.forks := by
  induction h with
  | whole => simp
  | @cut M h c ih =>
    intro v hv
    obtain ⟨w, hw, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨u, hu, hw⟩ := List.mem_flatMap.mp hw
    have hg := good_prune (P := fun v => v ∈ t.forks) (V := ∅) (c := c)
      (fun _ he => (Finset.notMem_empty _ he).elim) u
      (fun v h _ => ih v (List.mem_flatMap.mpr ⟨u, hu, h⟩))
    exact hg w hw v hv
  | perm _ p ih =>
    intro v hv
    obtain ⟨w, hw, hv⟩ := List.mem_flatMap.mp hv
    exact ih v (List.mem_flatMap.mpr ⟨w, p.mem_iff.mpr hw, hv⟩)
  | redraw _ s ih =>
    intro v hv
    obtain ⟨w, hw, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact ih v (List.mem_flatMap.mpr ⟨u, hu, (redraw_forks s u).mem_iff.mp hv⟩)

/-- Suppose the first input tree displays `M` and a comparison forest `A`, and its fork
names and those of `A` are distinct. If the extended graph on the retained names of `A` is
acyclic for this same pair of named input trees, `M` has a feedback set with at most `|A|−1`
vertices: take the forks of `M` not retained in `A`. This requires the same vertex identifications
for both forests; it does not assert that independently chosen embeddings agree.
Sources: comparison derived here from the binary-forest size count and extended inheritance
graph of van Iersel et al. (2014), Theorem 1, doi:10.1186/1471-2105-15-127. -/
theorem exists_feedbackSet_of_common_naming {t₁ t₂ : Tree ι α} {M A : List (Tree ι α)}
    (hm : Displays t₁ M) (ha : Displays t₁ A) (ht : t₁.forks.Nodup)
    (hn : (A.flatMap Tree.forks).Nodup) (hd : (residualGraph t₁ t₂ A ∅).IsAcyclic) :
    ∃ W, IsFeedbackSet t₁ t₂ M W ∧ W.card ≤ A.length - 1 := by
  let m := (M.flatMap Tree.forks).toFinset
  let a := (A.flatMap Tree.forks).toFinset
  let b := t₁.forks.toFinset
  have hmb : m ⊆ b := fun _ hv =>
    List.mem_toFinset.mpr (displayed_forks hm _ (List.mem_toFinset.mp hv))
  have hab : a ⊆ b := fun _ hv =>
    List.mem_toFinset.mpr (displayed_forks ha _ (List.mem_toFinset.mp hv))
  refine ⟨m \ a, ⟨?_, Digraph.isAcyclic_of_le (G := residualGraph t₁ t₂ A ∅) ?_ hd⟩, ?_⟩
  · intro v hv
    exact List.mem_toFinset.mp (Finset.mem_sdiff.mp hv).1
  · have keep {x : ι ⊕ α} : (match x with
        | .inl v => v ∈ M.flatMap Tree.forks ∧ v ∉ m \ a
        | .inr _ => False) → (match x with
        | .inl v => v ∈ A.flatMap Tree.forks ∧ v ∉ (∅ : Finset ι)
        | .inr _ => False) := by
      cases x with
      | inr _ => exact id
      | inl v =>
        rintro ⟨hmv, hn⟩
        have hva : v ∈ a := by
          by_contra hh
          exact hn (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hmv, hh⟩)
        exact ⟨List.mem_toFinset.mp hva, Finset.notMem_empty _⟩
    intro x y h
    exact ⟨keep h.1, keep h.2.1, h.2.2⟩
  · have le : m \ a ⊆ b \ a := fun _ h => Finset.mem_sdiff.mpr
        ⟨hmb (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have eq := displayed_mass ha
    rw [mass_eq] at eq
    calc
      _ ≤ (b \ a).card := Finset.card_le_card le
      _ = b.card - a.card := Finset.card_sdiff_of_subset hab
      _ = _ := by rw [List.toFinset_card_of_nodup ht, List.toFinset_card_of_nodup hn]; omega

/-- Fix a common forest `M` with distinct fork names, a feedback set `V`, and a comparison
cost `k`. Suppose `M` costs at most `c k`, the set `V` is within a factor `d` of every
feedback set, and there exists a feedback set of size at most `k`. For `c ≥ 0` and `d ≥ 1`,
one-child splitting returns an acyclic agreement forest of cost at most `d (c + 1) k`.
In particular, using the optimal acyclic-forest cost for `k` requires a feedback set within
that budget; this theorem does not assert its existence.
Sources: the cost calculation in Theorem 1 of van Iersel et al. (2014),
doi:10.1186/1471-2105-15-127, applied here to one-child-edge splitting. -/
theorem splitForks_approx_of_feedback_budget {t₁ t₂ : Tree ι α} {M : List (Tree ι α)}
    {V : Finset ι} {k : ℕ} {c d : ℝ} (hm : IsAgreement t₁ t₂ M)
    (hn : (M.flatMap Tree.forks).Nodup) (hv : IsFeedbackSet t₁ t₂ M V)
    (hc : 0 ≤ c) (hd : 1 ≤ d) (hM : ((M.length - 1 : ℕ) : ℝ) ≤ c * k)
    (hV : ∀ W, IsFeedbackSet t₁ t₂ M W → (V.card : ℝ) ≤ d * W.card)
    (budget : ∃ W, IsFeedbackSet t₁ t₂ M W ∧ W.card ≤ k) :
    IsAgreement t₁ t₂ (splitForks V M) ∧ (inheritanceGraph t₁ t₂ (splitForks V M)).IsAcyclic ∧
      (((splitForks V M).length - 1 : ℕ) : ℝ) ≤ d * (c + 1) * k := by
  obtain ⟨ha, hb, size⟩ := splitForks_spec hm hn hv
  obtain ⟨W, hw, hk⟩ := budget
  refine ⟨ha, hb, ?_⟩
  have diff : (splitForks V M).length - 1 ≤ (M.length - 1) + V.card := by omega
  have hk' : (W.card : ℝ) ≤ k := by exact_mod_cast hk
  have dpos : 0 ≤ d := zero_le_one.trans hd
  calc
    _ ≤ ((M.length - 1 : ℕ) : ℝ) + V.card := by exact_mod_cast diff
    _ ≤ c * k + d * k := add_le_add hM ((hV W hw).trans (mul_le_mul_of_nonneg_left hk' dpos))
    _ ≤ d * (c + 1) * k := by
      have ck : 0 ≤ c * (k : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) ck]

/-- Let `M` and `A` be agreement forests in the same naming of both input trees. Assume the
first tree, `M` and `A` have no repeated fork names, and the extended graph on the forks of
`A` is acyclic. If `M` costs at most `c` times any common forest, and the feedback set `V`
costs at most `d` times any feedback set, then one-child splitting produces an acyclic common
forest costing at most `d(c+1)(|A|−1)`, for `c ≥ 0` and `d ≥ 1`. The comparator hypothesis
concerns the extended graph under the given naming, not just its component-root graph.
Sources: comparison derived here in the fixed-embedding setting of the reduction in
van Iersel et al. (2014), Theorem 1, doi:10.1186/1471-2105-15-127. -/
theorem splitForks_approx_of_common_naming {t₁ t₂ : Tree ι α} {M A : List (Tree ι α)}
    {V : Finset ι} {c d : ℝ} (hm : IsAgreement t₁ t₂ M) (ha : IsAgreement t₁ t₂ A)
    (ht : t₁.forks.Nodup) (hmn : (M.flatMap Tree.forks).Nodup) (han : (A.flatMap Tree.forks).Nodup)
    (hA : (residualGraph t₁ t₂ A ∅).IsAcyclic) (hv : IsFeedbackSet t₁ t₂ M V)
    (hc : 0 ≤ c) (hd : 1 ≤ d)
    (hM : ∀ F, IsAgreement t₁ t₂ F → ((M.length - 1 : ℕ) : ℝ) ≤ c * (F.length - 1 : ℕ))
    (hV : ∀ W, IsFeedbackSet t₁ t₂ M W → (V.card : ℝ) ≤ d * W.card) :
    IsAgreement t₁ t₂ (splitForks V M) ∧ (inheritanceGraph t₁ t₂ (splitForks V M)).IsAcyclic ∧
      (((splitForks V M).length - 1 : ℕ) : ℝ) ≤ d * (c + 1) * (A.length - 1 : ℕ) :=
  splitForks_approx_of_feedback_budget hm hmn hv hc hd (hM A ha) hV
    (exists_feedbackSet_of_common_naming hm.1 ha.1 ht han hA)

/-! ### A five-leaf witness -/

/-- Two trees on `0,1,2,3,4` (respectively `a,b,c,d,e`), drawn as `((a,(d,e)),(b,c))`
and `((d,(a,(b,c))),e)`. Their surviving branch names are `0` for the root of `abc`, `1`
for that of `de`, and `2` for that of `bc`; `3` names the extra graft vertex in each tree.
Sources: example derived here to test Lemma 3 of van Iersel et al. (2014),
doi:10.1186/1471-2105-15-127. -/
def witnessTrees : Tree ℕ (Fin 5) × Tree ℕ (Fin 5) :=
  let a := Tree.leaf (0 : Fin 5)
  let b := Tree.leaf (1 : Fin 5)
  let c := Tree.leaf (2 : Fin 5)
  let d := Tree.leaf (3 : Fin 5)
  let e := Tree.leaf (4 : Fin 5)
  let u := Tree.fork 2 b c
  let q := Tree.fork 1 d e
  let p := Tree.fork 0 a u
  (.fork 0 (.fork 3 a q) u, .fork 1 (.fork 3 d p) e)

/-- The two-component forest `[(a,(b,c)),(d,e)]` on the five witness taxa, with its three
forks named as in `witnessTrees`.
Sources: example derived here for van Iersel et al. (2014), Lemma 3,
doi:10.1186/1471-2105-15-127. -/
def witnessForest : List (Tree ℕ (Fin 5)) :=
  [.fork 0 (.leaf 0) (.fork 2 (.leaf 1) (.leaf 2)), .fork 1 (.leaf 3) (.leaf 4)]

/-- Cut the incoming edge of the fork named `v`, wherever such an edge exists in the forest.
A component root has no incoming edge in that component, so selecting it makes no cut.
Sources: edge-cut convention for comparison with van Iersel et al. (2014), Preliminaries,
doi:10.1186/1471-2105-15-127. -/
def cutAbove (v : ι) (M : List (Tree ι α)) : List (Tree ι α) :=
  cutForest (fun _ _ t => match t with | .leaf _ => false | .fork w _ _ => w == v) M

private theorem witness_display : IsAgreement witnessTrees.1 witnessTrees.2 witnessForest := by
  constructor
  · exact (Displays.whole (t := witnessTrees.1)).cut
      (fun _ _ t => match t with | .leaf _ => false | .fork w _ _ => w == 1)
  · have h := (Displays.whole (t := witnessTrees.2)).cut
      (fun _ _ t => match t with | .leaf _ => false | .fork w _ _ => w == 0)
    exact h.perm (.swap _ _ [])

private theorem witness_acyclic {M : List (Tree ℕ (Fin 5))}
    (h : ∀ x ∈ M.map Tree.root, ∀ y ∈ M.map Tree.root,
      (witnessTrees.1.above x y || witnessTrees.2.above x y) = true →
        x = .inl 1 ∧ y ≠ .inl 1) :
    (inheritanceGraph witnessTrees.1 witnessTrees.2 M).IsAcyclic := by
  intro x p
  have key {v w}
      (q : Relation.TransGen (inheritanceGraph witnessTrees.1 witnessTrees.2 M).Adj v w) :
      v = .inl 1 ∧ w ≠ .inl 1 := by
    induction q with
    | single e =>
      change _ ∧ _ ∧ _ at e
      exact h _ e.1 _ e.2.1 e.2.2
    | tail _ e ih =>
      change _ ∧ _ ∧ _ at e
      exact ⟨ih.1, (h _ e.1 _ e.2.1 e.2.2).2⟩
  exact (key p).2 (key p).1

/-- For the two displayed five-taxon trees and their common forest, `{2}` does not hit the
cycle between forks `0` and `1`. Yet both cutting the edge above fork `2` and deleting that
fork with all incident edges yield acyclic agreement forests. Thus neither operation supports
the implication from acyclicity of the resulting forest to the feedback-set property.
Sources: counterexample derived here to the converse of van Iersel et al. (2014), Lemma 3,
doi:10.1186/1471-2105-15-127. -/
theorem fiveLeaf_counterexample :
    let t := witnessTrees
    let M := witnessForest
    let V : Finset ℕ := {2}
    IsAgreement t.1 t.2 M ∧ ¬ IsFeedbackSet t.1 t.2 M V ∧
      (IsAgreement t.1 t.2 (cutAbove 2 M) ∧ (inheritanceGraph t.1 t.2 (cutAbove 2 M)).IsAcyclic) ∧
      (IsAgreement t.1 t.2 (deleteVertices V M) ∧
        (inheritanceGraph t.1 t.2 (deleteVertices V M)).IsAcyclic) := by
  dsimp only
  refine ⟨witness_display, ?_, ⟨⟨witness_display.1.cut _, witness_display.2.cut _⟩, ?_⟩,
    ⟨⟨witness_display.1.cut _, witness_display.2.cut _⟩, ?_⟩⟩
  · intro hf
    let G := residualGraph witnessTrees.1 witnessTrees.2 witnessForest {2}
    have e : G.Adj (.inl 0) (.inl 1) := by
      dsimp [G, residualGraph, graphOn]
      decide
    have f : G.Adj (.inl 1) (.inl 0) := by
      dsimp [G, residualGraph, graphOn]
      decide
    exact hf.2 _ ((Relation.TransGen.single e).tail f)
  · apply witness_acyclic
    change ∀ x ∈ [(Sum.inr 0 : ℕ ⊕ Fin 5), .inl 2, .inl 1], ∀ y ∈ [Sum.inr 0, .inl 2, .inl 1], _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> decide
  · apply witness_acyclic
    change ∀ x ∈ [(Sum.inr 0 : ℕ ⊕ Fin 5), .inr 1, .inr 2, .inl 1],
      ∀ y ∈ [Sum.inr 0, .inr 1, .inr 2, .inl 1], _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide

/-- On the five-leaf instance `{1,2}` is a feedback set, but deleting those two forks with
all incident edges leaves five components, not the initial two plus two. Thus the equality
of costs for one-child splitting does not hold for arbitrary incident-edge deletions.
Sources: example derived here for the size calculation in the proof of Theorem 1 of
van Iersel et al. (2014), doi:10.1186/1471-2105-15-127. -/
theorem fiveLeaf_incidentDeletion_size :
    let V : Finset ℕ := {1, 2}
    IsFeedbackSet witnessTrees.1 witnessTrees.2 witnessForest V ∧
      (deleteVertices V witnessForest).length = 5 ∧ witnessForest.length + V.card = 4 := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, by decide, by decide⟩
  · simp [witnessForest, Tree.forks]
  · intro x p
    obtain ⟨y, e, _⟩ := Relation.TransGen.head'_iff.mp p
    change _ ∧ _ ∧ _ at e
    obtain ⟨hx, hy, edge⟩ := e
    cases x <;> cases y <;> simp_all [Tree.forks, witnessForest, Tree.above, hasDescendant,
      witnessTrees, vertices]
    omega

end Phylogenetics.AgreementForest
