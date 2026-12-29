/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Orchard networks and cherry picking

A cherry pick removes a leaf or a reticulation arc, then suppresses unary vertices.
To see why the choice of pair does not matter, track subrelations of the arc relation:
if an arc ends at a sink of such a subrelation, require a second incoming arc at that sink
and require all outgoing arcs of the first arc's source to belong to the subrelation.
A nonempty subrelation with these properties obstructs reduction to a single leaf.

Neither a pick nor a suppression during a pick creates or destroys this obstruction.
Conversely, with no reducible pair, the arcs leading to nonleaves form such a subrelation
unless the network is already the single-leaf tree. Lexicographic decrease of the vertex
and arc counts then shows that every unobstructed network is orchard.

Sources: L. van Iersel, R. Janssen, M. Jones and Y. Murakami, “Orchard networks are trees
with additional horizontal arcs”, Section 2, https://doi.org/10.1007/s11538-022-01037-z;
R. Janssen and Y. Murakami, “On cherry-picking and network containment”, Proposition 1,
https://doi.org/10.1016/j.tcs.2020.12.031. The subrelation argument is given here.
-/

@[expose] public section

namespace WantedExt.Biology.OrchardNetworksWanted

/-- Raw data for a phylogenetic network: a finite set `vertices` of vertices drawn from an ambient
type `V`, a directed graph `graph` on `V` whose arcs run from parent to child (arcs form a relation,
so there are no parallel arcs), a distinguished vertex `root`, a finite set `taxa` of taxa in `X`,
and a partial labelling `label : V → Option X`. No condition relates these fields; `IsNetwork` says
when they form a phylogenetic network. -/
structure NetworkData (V X : Type*) where
  vertices : Finset V
  graph : Digraph V
  root : V
  taxa : Finset X
  label : V → Option X

noncomputable def indegree {V X : Type*} [Fintype V] (N : NetworkData V X)
    (v : V) : ℕ := by
  classical
  exact (N.graph.parentsOf v).card

noncomputable def outdegree {V X : Type*} [Fintype V] (N : NetworkData V X)
    (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (N.graph.Adj v)).card

def IsTreeNode {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.vertices ∧ indegree N v = 1 ∧ 2 ≤ outdegree N v

def IsReticulation {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.vertices ∧ 2 ≤ indegree N v ∧ outdegree N v = 1

def IsLeaf {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.vertices ∧ indegree N v = 1 ∧ outdegree N v = 0

/-- `N` is a phylogenetic network on the taxa `N.taxa` (van Iersel, Janssen, Jones and Murakami
2022, Definition 1): its graph is acyclic and every arc joins two vertices of `N.vertices`; `N.root`
is a vertex with indegree 0 and outdegree 1; every other vertex is a tree node (indegree 1,
outdegree at least 2), a reticulation (indegree at least 2, outdegree 1) or a leaf (indegree 1,
outdegree 0); exactly the leaves carry a label, every label lies in `N.taxa`, and each taxon labels
exactly one vertex, so `label` is a bijection between the leaves and `N.taxa`. Degrees are counted
in the graph on the finite type `V`, which has no parallel arcs. -/
def IsNetwork {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  N.graph.IsAcyclic ∧
  (∀ u v, N.graph.Adj u v → u ∈ N.vertices ∧ v ∈ N.vertices) ∧
  N.root ∈ N.vertices ∧ indegree N N.root = 0 ∧ outdegree N N.root = 1 ∧
  (∀ v ∈ N.vertices, v ≠ N.root →
    IsTreeNode N v ∨ IsReticulation N v ∨ IsLeaf N v) ∧
  (∀ v, (∃ a, N.label v = some a) ↔ IsLeaf N v) ∧
  (∀ v a, N.label v = some a → a ∈ N.taxa) ∧
  (∀ a, a ∈ N.taxa ↔ ∃! v, N.label v = some a)

def IsBinary {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  IsNetwork N ∧ ∀ v, IsTreeNode N v ∨ IsReticulation N v →
    indegree N v + outdegree N v = 3

/-- The number of arcs entering reticulations, minus the number of reticulations. -/
noncomputable def reticulationNumber {V X : Type*} [Fintype V]
    (N : NetworkData V X) : ℕ := by
  classical
  let R := N.vertices.filter (IsReticulation N)
  exact (∑ v ∈ R, indegree N v) - R.card

def IsCherry {V X : Type*} [Fintype V] (N : NetworkData V X) (x y : V) : Prop :=
  x ≠ y ∧ IsLeaf N x ∧ IsLeaf N y ∧ ∃ p, N.graph.Adj p x ∧ N.graph.Adj p y

def IsReticulatedCherry {V X : Type*} [Fintype V] (N : NetworkData V X)
    (x y : V) : Prop :=
  x ≠ y ∧ IsLeaf N x ∧ IsLeaf N y ∧ ∃ px py,
    IsReticulation N px ∧ N.graph.Adj px x ∧ N.graph.Adj py y ∧ N.graph.Adj py px

def IsReduciblePair {V X : Type*} [Fintype V] (N : NetworkData V X)
    (x y : V) : Prop :=
  IsCherry N x y ∨ IsReticulatedCherry N x y

noncomputable def deleteLeaf {V X : Type*} (N : NetworkData V X)
    (x : V) : NetworkData V X := by
  classical
  exact { N with
    vertices := N.vertices.erase x
    graph := ⟨fun u v => u ≠ x ∧ v ≠ x ∧ N.graph.Adj u v⟩
    taxa := N.taxa.filter (fun a => N.label x ≠ some a)
    label := fun v => if v = x then none else N.label v }

def deleteArc {V X : Type*} (N : NetworkData V X) (p q : V) : NetworkData V X :=
  { N with graph := ⟨fun u v => N.graph.Adj u v ∧ ¬ (u = p ∧ v = q)⟩ }

/-- Remove `v` and splice its parent `p` to its child `c`. -/
noncomputable def suppress {V X : Type*} (N : NetworkData V X)
    (v p c : V) : NetworkData V X := by
  classical
  exact { N with
    vertices := N.vertices.erase v
    graph := ⟨fun u w => u ≠ v ∧ w ≠ v ∧
      (N.graph.Adj u w ∨ (u = p ∧ w = c))⟩ }

def SuppressionStep {V X : Type*} [Fintype V]
    (N M : NetworkData V X) : Prop :=
  ∃ v p c, v ∈ N.vertices ∧ indegree N v = 1 ∧ outdegree N v = 1 ∧
    N.graph.Adj p v ∧ N.graph.Adj v c ∧ N.label v = none ∧ M = suppress N v p c

def IsSuppressed {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  ∀ v ∈ N.vertices, ¬ (indegree N v = 1 ∧ outdegree N v = 1)

/-- `M` is obtained from `N` by reducing (picking) the ordered pair of leaves `(x, y)` (van Iersel,
Janssen, Jones and Murakami 2022, Definition 3). If `(x, y)` is a cherry (distinct leaves with a
common parent), delete the leaf `x` with its arcs, its label and its taxon; if `(x, y)` is a
reticulated cherry (distinct leaves such that the parent `p_x` of `x` is a reticulation and `p_x`
and `y` have a common parent `p_y`), delete the arc from `p_y` to `p_x`. Then suppress unlabelled
vertices of indegree 1 and outdegree 1 one at a time (delete the vertex and add an arc from its
parent to its child) until no vertex of `M` has indegree 1 and outdegree 1. -/
def Reduces {V X : Type*} [Fintype V] (N : NetworkData V X)
    (x y : V) (M : NetworkData V X) : Prop :=
  ∃ K : NetworkData V X,
    ((IsCherry N x y ∧ K = deleteLeaf N x) ∨
      (IsReticulatedCherry N x y ∧ ∃ px py,
        IsReticulation N px ∧ N.graph.Adj px x ∧ N.graph.Adj py y ∧
        N.graph.Adj py px ∧ K = deleteArc N py px)) ∧
    Relation.ReflTransGen SuppressionStep K M ∧ IsSuppressed M

def NetworkReductionStep {V X : Type*} [Fintype V]
    (N M : NetworkData V X) : Prop :=
  IsNetwork N ∧ IsNetwork M ∧ ∃ x y, Reduces N x y M

/-- The planted single-leaf tree consists of its root and one labelled leaf. -/
def IsSingleLeafTree {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop := by
  classical
  exact IsNetwork N ∧ ∃ l, l ≠ N.root ∧ N.vertices = {N.root, l} ∧
    ∀ u v, N.graph.Adj u v ↔ u = N.root ∧ v = l

def IsOrchard {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  IsNetwork N ∧ ∃ T : NetworkData V X,
    Relation.ReflTransGen NetworkReductionStep N T ∧ IsSingleLeafTree T

/-! ## The effect of elementary edits on vertices, arcs, and degrees -/

private theorem taxa_eq_of_suppressions {V X : Type*} [Fintype V]
    {K M : NetworkData V X} (h : Relation.ReflTransGen SuppressionStep K M) : M.taxa = K.taxa := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨v, p, c, _, _, _, _, _, _, rfl⟩ := step
    exact ih

private theorem taxa_subset_of_reduces {V X : Type*} [Fintype V]
    {N M : NetworkData V X} {x y : V} (h : Reduces N x y M) : M.taxa ⊆ N.taxa := by
  classical
  obtain ⟨K, pick, path, _⟩ := h
  rw [taxa_eq_of_suppressions path]
  rcases pick with ⟨_, rfl⟩ | ⟨_, px, py, _, _, _, _, rfl⟩
  · exact Finset.filter_subset _ _
  · exact fun _ ha => ha

private noncomputable def arcs {V X : Type*} [Fintype V] (N : NetworkData V X) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V => N.graph.Adj e.1 e.2

private theorem mem_arcs {V X : Type*} [Fintype V] {N : NetworkData V X} {e : V × V} :
    e ∈ arcs N ↔ N.graph.Adj e.1 e.2 := by classical simp [arcs]

private theorem suppressions_vertex_drop {V X : Type*} [Fintype V] {K M : NetworkData V X}
    (h : Relation.ReflTransGen SuppressionStep K M) :
    M = K ∨ M.vertices.card < K.vertices.card := by
  classical
  induction h with
  | refl => exact Or.inl rfl
  | @tail A B _ h ih =>
    obtain ⟨v, p, c, hv, _, _, _, _, _, rfl⟩ := h
    right
    have hdrop : (suppress A v p c).vertices.card < A.vertices.card :=
      Finset.card_erase_lt_of_mem hv
    rcases ih with rfl | hlt
    · exact hdrop
    · exact hdrop.trans hlt

private theorem reduces_decreases {V X : Type*} [Fintype V] {N M : NetworkData V X} {x y : V}
    (h : Reduces N x y M) : M.vertices.card < N.vertices.card ∨
      M.vertices.card = N.vertices.card ∧ (arcs M).card < (arcs N).card := by
  classical
  obtain ⟨K, pick, path, _⟩ := h
  have hs := suppressions_vertex_drop path
  rcases pick with ⟨hc, rfl⟩ | ⟨_, p, q, _, _, _, hqp, rfl⟩
  · have hdrop : (deleteLeaf N x).vertices.card < N.vertices.card :=
      Finset.card_erase_lt_of_mem hc.2.1.1
    rcases hs with rfl | hlt
    · exact Or.inl hdrop
    · exact Or.inl (hlt.trans hdrop)
  · rcases hs with rfl | hlt
    · refine Or.inr ⟨rfl, Finset.card_lt_card ?_⟩
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun e he => mem_arcs.mpr (mem_arcs.mp he).1, ?_⟩
      intro heq
      have he : (q, p) ∈ arcs N := mem_arcs.mpr hqp
      rw [← heq] at he
      exact (mem_arcs.mp he).2 ⟨rfl, rfl⟩
    · exact Or.inl hlt

private theorem suppress_acyclic {V X : Type*} {N : NetworkData V X} {v p c : V}
    (hN : N.graph.IsAcyclic) (hp : N.graph.Adj p v) (hc : N.graph.Adj v c) :
    (suppress N v p c).graph.IsAcyclic := by
  intro w path
  apply hN w
  refine Relation.TransGen.closed (r := (suppress N v p c).graph.Adj) ?_ w w path
  intro a b hab
  rcases hab.2.2 with h | ⟨rfl, rfl⟩
  · exact .single h
  · exact (Relation.TransGen.single hp).tail hc

private noncomputable def count {V : Type*} [Fintype V] (P : V → Prop) : ℕ := by
  classical exact (Finset.univ.filter P).card

private theorem count_congr {V : Type*} [Fintype V] {P Q : V → Prop}
    (h : ∀ a, P a ↔ Q a) : count P = count Q := by
  rw [show P = Q from funext fun a => propext (h a)]

private theorem count_unique {V : Type*} [Fintype V] {P : V → Prop} :
    count P = 1 ↔ ∃! a, P a := by
  classical simp [count, Finset.card_eq_one_iff_existsUnique]

private theorem count_zero {V : Type*} [Fintype V] {P : V → Prop} :
    count P = 0 ↔ ∀ a, ¬ P a := by
  classical simp [count, Finset.filter_eq_empty_iff]

private theorem count_cut {V : Type*} [Fintype V] {P : V → Prop} {v : V} (hv : P v) :
    count (fun a => P a ∧ a ≠ v) + 1 = count P := by
  classical
  unfold count
  calc
    _ = ((Finset.univ.filter P).erase v).card + 1 := by
      congr 2
      ext a
      simp [and_comm]
    _ = _ := Finset.card_erase_add_one (by simpa using hv)

private theorem count_swap {V : Type*} [Fintype V] [DecidableEq V] {P Q : V → Prop} (v w : V)
    (h : ∀ a, P a ↔ Q ((Equiv.swap v w) a)) : count P = count Q := by
  classical
  unfold count
  refine Finset.card_bij' (fun a _ => Equiv.swap v w a) (fun a _ => Equiv.swap v w a) ?_ ?_ ?_ ?_
  · simpa using fun a => (h a).mp
  · intro b hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (h _).mpr ?_⟩
    simpa using (Finset.mem_filter.mp hb).2
  · simp
  · simp

private theorem indeg_cut {V X : Type*} [Fintype V] {N : NetworkData V X} {p q : V}
    (hpq : N.graph.Adj p q) : indegree (deleteArc N p q) q + 1 = indegree N q := by
  change count (fun a => N.graph.Adj a q ∧ ¬ (a = p ∧ q = q)) + 1 = count _
  simpa using (count_cut (P := fun a => N.graph.Adj a q) hpq)

private theorem outdeg_cut {V X : Type*} [Fintype V] {N : NetworkData V X} {p q : V}
    (hpq : N.graph.Adj p q) : outdegree (deleteArc N p q) p + 1 = outdegree N p := by
  change count (fun a => N.graph.Adj p a ∧ ¬ (p = p ∧ a = q)) + 1 = count _
  simpa using (count_cut (P := N.graph.Adj p) hpq)

private theorem indeg_cut_ne {V X : Type*} [Fintype V] (N : NetworkData V X) (p q v : V)
    (h : v ≠ q) : indegree (deleteArc N p q) v = indegree N v := by
  apply count_congr (P := fun a => N.graph.Adj a v ∧ ¬ (a = p ∧ v = q))
  simp [h]

private theorem outdeg_cut_ne {V X : Type*} [Fintype V] (N : NetworkData V X) (p q v : V)
    (h : v ≠ p) : outdegree (deleteArc N p q) v = outdegree N v := by
  apply count_congr (P := fun a => N.graph.Adj v a ∧ ¬ (v = p ∧ a = q))
  simp [h]

private theorem leaf_adj_cut {V X : Type*} [Fintype V] {N : NetworkData V X} {p x : V}
    (hx : IsLeaf N x) (hp : N.graph.Adj p x) (a b : V) :
    (deleteLeaf N x).graph.Adj a b ↔ (deleteArc N p x).graph.Adj a b := by
  obtain ⟨u, _, hu⟩ := (count_unique (P := fun a => N.graph.Adj a x)).mp hx.2.1
  have hn := (count_zero (P := N.graph.Adj x)).mp hx.2.2
  change (a ≠ x ∧ b ≠ x ∧ N.graph.Adj a b) ↔ N.graph.Adj a b ∧ ¬ (a = p ∧ b = x)
  constructor
  · rintro ⟨_, hb, hab⟩
    exact ⟨hab, fun he => hb he.2⟩
  · rintro ⟨hab, h⟩
    refine ⟨fun he => hn b (he ▸ hab), ?_, hab⟩
    intro he
    subst b
    exact h ⟨(hu a hab).trans (hu p hp).symm, rfl⟩

private theorem indeg_suppress_ne {V X : Type*} [Fintype V] {N : NetworkData V X}
    {p v c : V} (hvc : v ≠ c) (hpv : p ≠ v) (hvout : ∀ a, N.graph.Adj v a ↔ a = c)
    (hc : ∀ a, N.graph.Adj a c ↔ a = v) {w : V} (hw : w ≠ v) :
    indegree (suppress N v p c) w = indegree N w := by
  classical
  change count (fun a => a ≠ v ∧ w ≠ v ∧ (N.graph.Adj a w ∨ a = p ∧ w = c)) = count _
  by_cases he : w = c
  · subst w
    apply count_swap v p
    intro a
    rw [hc, hc]
    simp only [hvc.symm, ne_eq, not_false_eq_true, and_true, true_and, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left]
    grind
  · apply count_congr
    intro a
    by_cases ha : a = v
    · subst a
      simp [hvout, he]
    · simp [ha, hw, he]

private theorem outdeg_suppress_ne {V X : Type*} [Fintype V] {N : NetworkData V X}
    {p v c : V} (hvc : v ≠ c) (hpv : p ≠ v)
    (hvin : ∀ a, N.graph.Adj a v ↔ a = p) (hc : ∀ a, N.graph.Adj a c ↔ a = v)
    {w : V} (hw : w ≠ v) : outdegree (suppress N v p c) w = outdegree N w := by
  classical
  change count (fun a => w ≠ v ∧ a ≠ v ∧ (N.graph.Adj w a ∨ w = p ∧ a = c)) = count _
  by_cases he : w = p
  · subst w
    apply count_swap v c
    intro a
    by_cases hav : a = v
    · subst a
      simp [hc, hpv]
    by_cases hac : a = c
    · subst a
      simp [hvc.symm, hpv, hvin]
    · simp [Equiv.swap_apply_of_ne_of_ne hav hac, hav, hac, hpv]
  · apply count_congr
    intro a
    by_cases ha : a = v
    · subst a
      simp [hvin, he]
    · simp [ha, hw, he]

/-! ## Network validity during and after suppression -/

private structure Intermediate {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop where
  acyclic : N.graph.IsAcyclic
  endpoints : ∀ a b, N.graph.Adj a b → a ∈ N.vertices ∧ b ∈ N.vertices
  root_mem : N.root ∈ N.vertices
  root_in : indegree N N.root = 0
  root_out : outdegree N N.root = 1
  shape : ∀ v ∈ N.vertices, v ≠ N.root →
    0 < indegree N v ∧ (outdegree N v ≠ 1 → indegree N v = 1)
  unary : ∀ v ∈ N.vertices, indegree N v = 1 → outdegree N v = 1 →
    ∃ c, N.graph.Adj v c ∧ IsLeaf N c
  labels : ∀ v, (∃ a, N.label v = some a) ↔ IsLeaf N v
  taxon : ∀ v a, N.label v = some a → a ∈ N.taxa
  covers : ∀ a, a ∈ N.taxa ↔ ∃! v, N.label v = some a

private theorem network_of_intermediate {V X : Type*} [Fintype V] {N : NetworkData V X}
    (h : Intermediate N) (hs : IsSuppressed N) : IsNetwork N := by
  refine ⟨h.acyclic, h.endpoints, h.root_mem, h.root_in, h.root_out, ?_,
    h.labels, h.taxon, h.covers⟩
  intro v hv hn
  obtain ⟨hi, ho⟩ := h.shape v hv hn
  by_cases h1 : outdegree N v = 1
  · have hx : indegree N v ≠ 1 := fun e => hs v hv ⟨e, h1⟩
    exact Or.inr (Or.inl ⟨hv, by omega, h1⟩)
  · by_cases h0 : outdegree N v = 0
    · exact Or.inr (Or.inr ⟨hv, ho h1, h0⟩)
    · exact Or.inl ⟨hv, ho h1, by omega⟩

private theorem only_adj {V : Type*} [Fintype V] {P : V → Prop} {v : V} (h : count P = 1)
    (hv : P v) (w : V) : P w ↔ w = v := by
  obtain ⟨z, _, hz⟩ := count_unique.mp h
  exact ⟨fun hw => (hz _ hw).trans (hz _ hv).symm, fun e => e ▸ hv⟩

private theorem intermediate_suppression {V X : Type*} [Fintype V] {N M : NetworkData V X}
    (hN : Intermediate N) (h : SuppressionStep N M) : Intermediate M := by
  classical
  obtain ⟨v, p, c, hv, hi, ho, hp, hc, hl, rfl⟩ := h
  have hpv : p ≠ v := fun e => hN.acyclic.irrefl v (e ▸ hp)
  have hvc : v ≠ c := fun e => hN.acyclic.irrefl c (e ▸ hc)
  have hr : N.root ≠ v := fun e => Nat.zero_ne_one (hN.root_in.symm.trans (e.symm ▸ hi))
  have hin := only_adj (P := fun a => N.graph.Adj a v) hi hp
  have hout := only_adj (P := N.graph.Adj v) ho hc
  obtain ⟨c', hvc', hL⟩ := hN.unary v hv hi ho
  rw [(hout c').mp hvc'] at hL
  have hcin := only_adj (P := fun a => N.graph.Adj a c) hL.2.1 hc
  let M := suppress N v p c
  have di (w : V) (hw : w ≠ v) : indegree M w = indegree N w :=
    indeg_suppress_ne hvc hpv hout hcin hw
  have do' (w : V) (hw : w ≠ v) : outdegree M w = outdegree N w :=
    outdeg_suppress_ne hvc hpv hin hcin hw
  have vm (w : V) : w ∈ M.vertices ↔ w ≠ v ∧ w ∈ N.vertices := Finset.mem_erase
  have lf (w : V) : IsLeaf M w ↔ IsLeaf N w := by
    by_cases hw : w = v
    · subst w
      change ((_ ∈ M.vertices) ∧ _ ∧ _) ↔ (_ ∈ N.vertices ∧ _ ∧ _)
      simp [vm, ho]
    · change (w ∈ M.vertices ∧ indegree M w = 1 ∧ outdegree M w = 0) ↔ _
      simp [vm, hw, di w hw, do' w hw, IsLeaf]
  refine ⟨suppress_acyclic hN.acyclic hp hc, ?_, (vm _).mpr ⟨hr, hN.root_mem⟩,
    (di _ hr).trans hN.root_in, (do' _ hr).trans hN.root_out, ?_, ?_, ?_, hN.taxon, hN.covers⟩
  · intro a b hab
    obtain ⟨ha, hb, hold | ⟨rfl, rfl⟩⟩ := hab
    · obtain ⟨h1, h2⟩ := hN.endpoints _ _ hold
      exact ⟨(vm _).mpr ⟨ha, h1⟩, (vm _).mpr ⟨hb, h2⟩⟩
    · exact ⟨(vm _).mpr ⟨ha, (hN.endpoints _ _ hp).1⟩, (vm _).mpr ⟨hb, hL.1⟩⟩
  · intro w hw hn
    obtain ⟨hne, hw⟩ := (vm _).mp hw
    change 0 < indegree M w ∧ (outdegree M w ≠ 1 → indegree M w = 1)
    rw [di w hne, do' w hne]
    exact hN.shape _ hw hn
  · intro w hw hwi hwo
    obtain ⟨hne, hw⟩ := (vm _).mp hw
    obtain ⟨z, hwz, hz⟩ := hN.unary w hw ((di w hne).symm.trans hwi) ((do' w hne).symm.trans hwo)
    have hzv : z ≠ v := by
      intro e
      subst z
      exact Nat.zero_ne_one (hz.2.2.symm.trans ho)
    exact ⟨z, ⟨hne, hzv, Or.inl hwz⟩, (lf _).mpr hz⟩
  · exact fun w => (hN.labels w).trans (lf w).symm

private theorem intermediate_of_network {V X : Type*} [Fintype V] {N : NetworkData V X}
    (h : IsNetwork N) : Intermediate N ∧ IsSuppressed N := by
  obtain ⟨hd, ha, hr, hi, ho, hk, hl, ht, hu⟩ := h
  have hs : IsSuppressed N := by
    rintro v hv ⟨h1, h2⟩
    by_cases he : v = N.root
    · exact Nat.zero_ne_one (hi.symm.trans (he ▸ h1))
    rcases hk v hv he with ⟨_, _, h3⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3⟩ <;> omega
  refine ⟨⟨hd, ha, hr, hi, ho, ?_, fun v hv h1 h2 => (hs v hv ⟨h1, h2⟩).elim, hl, ht, hu⟩, hs⟩
  intro v hv hn
  rcases hk v hv hn with ⟨_, h, _⟩ | ⟨_, h, h'⟩ | ⟨_, h, _⟩ <;> omega

private theorem intermediate_cut {V X : Type*} [Fintype V] {N K : NetworkData V X}
    (hN : IsNetwork N) {p q z : V} (hpq : N.graph.Adj p q) (hpz : N.graph.Adj p z)
    (hzq : z ≠ q) (hz : IsLeaf N z) (hzk : z ∈ K.vertices)
    (hq : q ∈ K.vertices → IsReticulation N q ∧ ∃ t, N.graph.Adj q t ∧ IsLeaf N t ∧ t ∈ K.vertices)
    (hroot : K.root = N.root) (hr : K.root ∈ K.vertices) (hv : K.vertices ⊆ N.vertices)
    (ha : ∀ a b, K.graph.Adj a b ↔ (deleteArc N p q).graph.Adj a b)
    (ends : ∀ a b, K.graph.Adj a b → a ∈ K.vertices ∧ b ∈ K.vertices)
    (hl : ∀ w, (∃ a, K.label w = some a) ↔ w ∈ K.vertices ∧ ∃ a, N.label w = some a)
    (ht : ∀ w a, K.label w = some a → a ∈ K.taxa)
    (hu : ∀ a, a ∈ K.taxa ↔ ∃! w, K.label w = some a) : Intermediate K := by
  classical
  obtain ⟨h0, hs⟩ := intermediate_of_network hN
  have hpQ : p ≠ q := fun e => h0.acyclic.irrefl q (e ▸ hpq)
  have hp2 : 2 ≤ outdegree N p := by
    change 1 < (Finset.univ.filter (N.graph.Adj p)).card
    apply Finset.one_lt_card_iff.mpr
    exact ⟨z, q, by simpa using hpz, by simpa using hpq, hzq⟩
  have hpR : p ≠ N.root := by intro e; have h := e ▸ hp2; have := h0.root_out; omega
  have hqR : q ≠ N.root := by
    intro he
    have h := (count_zero (P := fun a => N.graph.Adj a N.root)).mp h0.root_in p
    exact h (he ▸ hpq)
  have hp1 := (h0.shape p (h0.endpoints _ _ hpq).1 hpR).2 (by omega)
  have di (w) : indegree K w = indegree (deleteArc N p q) w :=
    count_congr (P := fun a => K.graph.Adj a w) (fun a => ha a w)
  have do' (w) : outdegree K w = outdegree (deleteArc N p q) w :=
    count_congr (P := K.graph.Adj w) (ha w)
  have dni (w) (hw : w ≠ q) := (di w).trans (indeg_cut_ne N p q w hw)
  have dno (w) (hw : w ≠ p) := (do' w).trans (outdeg_cut_ne N p q w hw)
  have dqo : outdegree K q = outdegree N q := dno q hpQ.symm
  have dpi : indegree K p = 1 := (dni p hpQ).trans hp1
  have dcq : indegree K q + 1 = indegree N q := by rw [di]; exact indeg_cut hpq
  have dcp : outdegree K p + 1 = outdegree N p := by rw [do']; exact outdeg_cut hpq
  have lf (w : V) : IsLeaf K w ↔ w ∈ K.vertices ∧ IsLeaf N w := by
    by_cases ew : w = p
    · subst w
      constructor
      · rintro ⟨_, _, h⟩; omega
      · rintro ⟨_, _, _, h⟩; omega
    by_cases eq : w = q
    · subst w
      constructor
      · rintro ⟨hw, _, h⟩
        have := (hq hw).1.2.2
        omega
      · rintro ⟨hw, _, _, h⟩
        have := (hq hw).1.2.2
        omega
    · change (w ∈ K.vertices ∧ indegree K w = 1 ∧ outdegree K w = 0) ↔ _
      rw [dni w eq, dno w ew]
      exact ⟨fun ⟨h, i, o⟩ => ⟨h, hv h, i, o⟩, fun ⟨h, _, i, o⟩ => ⟨h, i, o⟩⟩
  refine ⟨Digraph.isAcyclic_of_le (fun a b he => ((ha a b).mp he).1) h0.acyclic, ends, hr,
    ?_, ?_, ?_, ?_,
    fun w => (hl w).trans ((and_congr_right fun _ => h0.labels w).trans (lf w).symm), ht, hu⟩
  · rw [hroot, dni _ hqR.symm, h0.root_in]
  · rw [hroot, dno _ hpR.symm, h0.root_out]
  · intro w hw hn
    by_cases ep : w = p
    · subst w; omega
    by_cases eq : w = q
    · subst w
      have := (hq hw).1.2.1
      have := (hq hw).1.2.2
      omega
    rw [dni w eq, dno w ep]
    exact h0.shape _ (hv hw) (by simpa [hroot] using hn)
  · intro w hw hi ho
    by_cases ep : w = p
    · subst w
      exact ⟨z, (ha p z).mpr ⟨hpz, fun e => hzq e.2⟩, (lf z).mpr ⟨hzk, hz⟩⟩
    by_cases eq : w = q
    · subst w
      obtain ⟨_, t, hqt, hlt, htk⟩ := hq hw
      exact ⟨t, (ha q t).mpr ⟨hqt, fun e => hpQ e.1.symm⟩, (lf t).mpr ⟨htk, hlt⟩⟩
    exact (hs w (hv hw) ⟨(dni w eq).symm.trans hi, (dno w ep).symm.trans ho⟩).elim

private def RawPick {V X : Type*} [Fintype V] (N : NetworkData V X) (x y : V)
    (K : NetworkData V X) : Prop :=
  (IsCherry N x y ∧ K = deleteLeaf N x) ∨
      (IsReticulatedCherry N x y ∧ ∃ px py,
        IsReticulation N px ∧ N.graph.Adj px x ∧ N.graph.Adj py y ∧
        N.graph.Adj py px ∧ K = deleteArc N py px)

private theorem intermediate_raw {V X : Type*} [Fintype V] {N K : NetworkData V X}
    {x y : V} (hN : IsNetwork N) (pick : RawPick N x y K) : Intermediate K := by
  classical
  obtain ⟨h0, _⟩ := intermediate_of_network hN
  rcases pick with ⟨⟨hxy, hx, hy, p, hpx, hpy⟩, rfl⟩ |
    ⟨⟨hxy, hx, hy, _⟩, q, p, hq, hqx, hpy, hpq, rfl⟩
  · have hrx : N.root ≠ x := fun e => Nat.zero_ne_one (h0.root_in.symm.trans (e.symm ▸ hx.2.1))
    let K := deleteLeaf N x
    have verts (w) : w ∈ K.vertices ↔ w ≠ x ∧ w ∈ N.vertices := Finset.mem_erase
    have lab (w a) : K.label w = some a ↔ w ≠ x ∧ N.label w = some a := by
      by_cases he : w = x <;> simp [K, deleteLeaf, he]
    have tax (a) : a ∈ K.taxa ↔ a ∈ N.taxa ∧ N.label x ≠ some a := Finset.mem_filter
    refine intermediate_cut hN hpx hpy hxy.symm hy ((verts _).mpr ⟨hxy.symm, hy.1⟩)
      (fun hv => (((verts x).mp hv).1 rfl).elim) rfl ((verts _).mpr ⟨hrx, h0.root_mem⟩)
      (fun _ hw => ((verts _).mp hw).2) (leaf_adj_cut hx hpx) ?_ ?_ ?_ ?_
    · intro a b hab
      obtain ⟨hne₁, hne₂, he⟩ := hab
      obtain ⟨h1, h2⟩ := h0.endpoints _ _ he
      exact ⟨(verts _).mpr ⟨hne₁, h1⟩, (verts _).mpr ⟨hne₂, h2⟩⟩
    · intro w
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨hne, hh⟩ := (lab _ _).mp ha
        have hl : ∃ a, N.label w = some a := ⟨a, hh⟩
        exact ⟨(verts _).mpr ⟨hne, ((h0.labels w).mp hl).1⟩, hl⟩
      · rintro ⟨hw, a, ha⟩
        exact ⟨a, (lab _ _).mpr ⟨((verts _).mp hw).1, ha⟩⟩
    · intro w a hwa
      obtain ⟨hne, hwa⟩ := (lab _ _).mp hwa
      have hat := h0.taxon w a hwa
      obtain ⟨z, _, hz⟩ := (h0.covers a).mp hat
      exact (tax _).mpr ⟨hat, fun hxa => hne ((hz _ hwa).trans (hz _ hxa).symm)⟩
    · intro a
      change a ∈ K.taxa ↔ ∃! w, K.label w = some a
      rw [tax]
      constructor
      · rintro ⟨ha, hxa⟩
        obtain ⟨w, hw, hu⟩ := (h0.covers a).mp ha
        exact ⟨w, (lab _ _).mpr ⟨fun e => hxa (e ▸ hw), hw⟩, fun z hz => hu z ((lab _ _).mp hz).2⟩
      · rintro ⟨w, hw, _⟩
        obtain ⟨hne, hwa⟩ := (lab _ _).mp hw
        have hat := h0.taxon w a hwa
        obtain ⟨z, _, hz⟩ := (h0.covers a).mp hat
        exact ⟨hat, fun hxa => hne ((hz _ hwa).trans (hz _ hxa).symm)⟩
  · have hyq : y ≠ q := by
      intro he
      subst y
      exact Nat.zero_ne_one (hy.2.2.symm.trans hq.2.2)
    refine intermediate_cut hN hpq hpy hyq hy hy.1 (fun _ => ⟨hq, x, hqx, hx, hx.1⟩) rfl
      h0.root_mem (fun _ hw => hw) (fun _ _ => Iff.rfl) (fun a b he => h0.endpoints a b he.1)
      (fun w => ⟨fun h => ⟨((h0.labels w).mp h).1, h⟩, And.right⟩) h0.taxon h0.covers

/-! ## An obstruction invariant under every reduction -/

-- An obstruction is an arc subrelation that no first pick can penetrate. At a sink of
-- the subrelation, each incoming arc has a competing parent and its source has no free child.
private structure Locked {V : Type*} (A R : V → V → Prop) : Prop where
  sub : ∀ a b, R a b → A a b
  sink : ∀ a b, R a b → (∀ c, ¬ R b c) →
    (∃ d, d ≠ a ∧ R d b) ∧ (∀ c, A a c → R a c)

private theorem locked_no_in {V : Type*} {A R : V → V → Prop} (h : Locked A R) {b : V}
    (hout : ∀ c, ¬ R b c) (hin : ∀ u v, A u b → A v b → u = v) (a : V) : ¬ R a b := by
  intro hab
  obtain ⟨⟨d, hne, hdb⟩, _⟩ := h.sink _ _ hab hout
  exact hne (hin _ _ (h.sub _ _ hdb) (h.sub _ _ hab))

private theorem locked_no_leaf {V X : Type*} [Fintype V] {N : NetworkData V X}
    {A R : V → V → Prop} (h : Locked A R) (ha : ∀ u v, A u v → N.graph.Adj u v) {b : V}
    (hb : IsLeaf N b) (a : V) : ¬ R a b := by
  obtain ⟨p, _, hp⟩ := (count_unique (P := fun u => N.graph.Adj u b)).mp hb.2.1
  have hnone := (count_zero (P := N.graph.Adj b)).mp hb.2.2
  exact locked_no_in h (fun c hc => hnone c (ha _ _ (h.sub _ _ hc)))
    (fun u v hu hv => (hp _ (ha _ _ hu)).trans (hp _ (ha _ _ hv)).symm) a

private theorem transfer_locked {V : Type*} {A B R : V → V → Prop} (h : Locked A R)
    (hs : ∀ a b, R a b → B a b)
    (fr : ∀ a b, R a b → ∀ c, B a c → A a c ∨ ∃ z, A a z ∧ ¬ R a z) : Locked B R := by
  refine ⟨hs, ?_⟩
  intro a b hab hout
  obtain ⟨h1, h2⟩ := h.sink _ _ hab hout
  refine ⟨h1, fun c hc => ?_⟩
  rcases fr _ _ hab _ hc with h | ⟨z, hz, hn⟩
  · exact h2 _ h
  · exact (hn (h2 _ hz)).elim

private theorem locked_cut {V X : Type*} [Fintype V] {N K : NetworkData V X} {p q z : V}
    (hpz : N.graph.Adj p z) (hzq : z ≠ q) (hz : IsLeaf N z)
    (hq : ∀ w, N.graph.Adj q w → IsLeaf N w)
    (ha : ∀ a b, K.graph.Adj a b ↔ (deleteArc N p q).graph.Adj a b) {R : V → V → Prop} :
    Locked N.graph.Adj R ↔ Locked K.graph.Adj R := by
  have le (a b : V) (h : K.graph.Adj a b) := ((ha a b).mp h).1
  constructor
  · intro h
    have bad (v) (hv : IsLeaf N v) := locked_no_leaf h (fun _ _ he => he) hv
    have none_q (w) (hw : R q w) := bad w (hq w (h.sub _ _ hw)) q hw
    refine transfer_locked h ?_ (fun a _ _ c hc => Or.inl (le a c hc))
    intro a b hab
    refine (ha _ _).mpr ⟨h.sub _ _ hab, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact bad z hz _ ((h.sink _ _ hab none_q).2 z hpz)
  · intro h
    have hkeep := (ha p z).mpr ⟨hpz, fun e => hzq e.2⟩
    refine transfer_locked h (fun a b hab => le _ _ (h.sub a b hab)) ?_
    intro a b hab c hac
    by_cases he : a = p ∧ c = q
    · obtain ⟨rfl, rfl⟩ := he
      exact Or.inr ⟨z, hkeep, locked_no_leaf h le hz _⟩
    · exact Or.inl ((ha a c).mpr ⟨hac, he⟩)

private theorem locked_suppression {V X : Type*} [Fintype V] {N M : NetworkData V X}
    (h0 : Intermediate N) (step : SuppressionStep N M) {R : V → V → Prop} :
    Locked N.graph.Adj R ↔ Locked M.graph.Adj R := by
  classical
  obtain ⟨v, p, c, hv, hi, ho, hp, hc, _, rfl⟩ := step
  have hpv : p ≠ v := fun e => h0.acyclic.irrefl v (e ▸ hp)
  have hvc : v ≠ c := fun e => h0.acyclic.irrefl c (e ▸ hc)
  have hvin := only_adj (P := fun a => N.graph.Adj a v) hi hp
  have hvout := only_adj (P := N.graph.Adj v) ho hc
  obtain ⟨c', hvc', hl⟩ := h0.unary v hv hi ho
  rw [(hvout c').mp hvc'] at hl
  have hcin := only_adj (P := fun a => N.graph.Adj a c) hl.2.1 hc
  let M := suppress N v p c
  have he (a b) : M.graph.Adj a b ↔ a ≠ v ∧ b ≠ v ∧ (N.graph.Adj a b ∨ a = p ∧ b = c) := Iff.rfl
  constructor
  · intro h
    have no_c := locked_no_leaf h (fun _ _ hx => hx) hl
    have no_v (a : V) (hva : R v a) : False := by
      have e := (hvout a).mp (h.sub _ _ hva)
      exact no_c v (e ▸ hva)
    have no_to_v := locked_no_in h no_v
      (fun u t hu ht => ((hvin u).mp hu).trans ((hvin t).mp ht).symm)
    refine transfer_locked h ?_ ?_
    · intro a b hab
      exact ⟨fun e => no_v b (e ▸ hab), fun e => no_to_v a (e ▸ hab), Or.inl (h.sub _ _ hab)⟩
    · intro a b hab w hw
      rcases hw.2.2 with hold | ⟨rfl, rfl⟩
      · exact Or.inl hold
      · exact Or.inr ⟨v, hp, no_to_v _⟩
  · intro h
    have hlM : IsLeaf M c := ⟨Finset.mem_erase.mpr ⟨hvc.symm, hl.1⟩,
      (indeg_suppress_ne hvc hpv hvout hcin hvc.symm).trans hl.2.1,
      (outdeg_suppress_ne hvc hpv hvin hcin hvc.symm).trans hl.2.2⟩
    have no_c := locked_no_leaf h (N := M) (fun _ _ hx => hx) hlM
    refine transfer_locked h ?_ ?_
    · intro a b hab
      rcases (h.sub _ _ hab).2.2 with hx | ⟨rfl, rfl⟩
      · exact hx
      · exact (no_c _ hab).elim
    · intro a b hab w haw
      have hne := (h.sub _ _ hab).1
      by_cases hw : w = v
      · subst w
        have e := (hvin _).mp haw
        subst a
        exact Or.inr ⟨c, (he _ _).mpr ⟨hpv, hvc.symm, Or.inr ⟨rfl, rfl⟩⟩, no_c p⟩
      · exact Or.inl ((he a w).mpr ⟨hne, hw, Or.inl haw⟩)

private theorem locked_raw {V X : Type*} [Fintype V] {N K : NetworkData V X} {x y : V}
    (hxy : IsReduciblePair N x y) (pick : RawPick N x y K) {R : V → V → Prop} :
    Locked N.graph.Adj R ↔ Locked K.graph.Adj R := by
  have leaves : x ≠ y ∧ IsLeaf N x ∧ IsLeaf N y := by
    rcases hxy with ⟨hn, hx, hy, _⟩ | ⟨hn, hx, hy, _⟩ <;> exact ⟨hn, hx, hy⟩
  obtain ⟨hne, hx, hy⟩ := leaves
  rcases pick with ⟨⟨_, _, _, p, hp, hpy⟩, rfl⟩ | ⟨_, q, p, hq, hqx, hpy, _, rfl⟩
  · exact locked_cut hpy hne.symm hy (fun w hw => ((count_zero.mp hx.2.2) w hw).elim)
      (leaf_adj_cut hx hp)
  · have hyq : y ≠ q := by
      rintro rfl
      exact Nat.zero_ne_one (hy.2.2.symm.trans hq.2.2)
    exact locked_cut hpy hyq hy (fun w hw => ((only_adj hq.2.2 hqx w).mp hw).symm ▸ hx)
      (fun _ _ => Iff.rfl)

private theorem finish_pick {V X : Type*} [Fintype V] {N M : NetworkData V X} {x y : V}
    (hN : IsNetwork N) (hxy : IsReduciblePair N x y) (h : Reduces N x y M) {R : V → V → Prop} :
    IsNetwork M ∧ (Locked N.graph.Adj R ↔ Locked M.graph.Adj R) := by
  obtain ⟨K, pick, path, hs⟩ := h
  have hK := intermediate_raw hN pick
  have hL := locked_raw (R := R) hxy pick
  suffices hk : Intermediate M ∧ (Locked K.graph.Adj R ↔ Locked M.graph.Adj R) from
    ⟨network_of_intermediate hk.1 hs, hL.trans hk.2⟩
  clear hs hL pick hxy
  induction path with
  | refl => exact ⟨hK, Iff.rfl⟩
  | tail _ s ih => exact ⟨intermediate_suppression ih.1 s, ih.2.trans (locked_suppression ih.1 s)⟩

private theorem suppress_to_normal {V X : Type*} [Fintype V] (K : NetworkData V X)
    (hK : Intermediate K) : ∃ M, Relation.ReflTransGen SuppressionStep K M ∧ IsSuppressed M := by
  classical
  by_cases h : IsSuppressed K
  · exact ⟨K, .refl, h⟩
  unfold IsSuppressed at h
  push Not at h
  obtain ⟨v, hv, hi, ho⟩ := h
  obtain ⟨p, hp, _⟩ := (count_unique (P := fun a => K.graph.Adj a v)).mp hi
  obtain ⟨c, hc, _⟩ := hK.unary _ hv hi ho
  have hnone : K.label v = none := by
    cases e : K.label v with
    | none => rfl
    | some a => exact (Nat.zero_ne_one (((hK.labels v).mp ⟨a, e⟩).2.2.symm.trans ho)).elim
  have step : SuppressionStep K (suppress K v p c) := ⟨v, p, c, hv, hi, ho, hp, hc, hnone, rfl⟩
  obtain ⟨M, path, hm⟩ := suppress_to_normal _ (intermediate_suppression hK step)
  exact ⟨M, path.head step, hm⟩
termination_by K.vertices.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hv

private theorem exists_reduction {V X : Type*} [Fintype V] {N : NetworkData V X} {x y : V}
    (hN : IsNetwork N) (hp : IsReduciblePair N x y) : ∃ M, Reduces N x y M := by
  have raw : ∃ K, RawPick N x y K := by
    rcases hp with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨q, p, hq, hqx, hpy, hpq⟩ := h.2.2.2
      exact ⟨_, Or.inr ⟨h, q, p, hq, hqx, hpy, hpq, rfl⟩⟩
  obtain ⟨K, hK⟩ := raw
  obtain ⟨M, hs, hm⟩ := suppress_to_normal K (intermediate_raw hN hK)
  exact ⟨M, K, hK, hs, hm⟩

private def HasObstruction {V X : Type*} (N : NetworkData V X) : Prop :=
  ∃ (R : V → V → Prop) (a b : V), Locked N.graph.Adj R ∧ R a b

private theorem obstruction_iff {V X : Type*} [Fintype V] {N M : NetworkData V X} {x y : V}
    (hN : IsNetwork N) (hxy : IsReduciblePair N x y) (h : Reduces N x y M) :
    HasObstruction N ↔ HasObstruction M := by
  constructor <;> rintro ⟨R, a, b, hL, hab⟩
  · exact ⟨R, a, b, (finish_pick hN hxy h).2.mp hL, hab⟩
  · exact ⟨R, a, b, (finish_pick hN hxy h).2.mpr hL, hab⟩

private theorem single_leaf_unobstructed {V X : Type*} [Fintype V] {N : NetworkData V X}
    (h : IsSingleLeafTree N) : ¬ HasObstruction N := by
  obtain ⟨_, l, hne, _, hg⟩ := h
  rintro ⟨R, a, b, hL, hab⟩
  obtain ⟨ha, hb⟩ := (hg _ _).mp (hL.sub _ _ hab)
  have hout (w) (hw : R b w) : False := hne (hb.symm.trans ((hg _ _).mp (hL.sub _ _ hw)).1)
  obtain ⟨d, hd, hdb⟩ := (hL.sink _ _ hab hout).1
  exact hd (((hg _ _).mp (hL.sub _ _ hdb)).1.trans ha.symm)

private theorem orchard_unobstructed {V X : Type*} [Fintype V] {N : NetworkData V X}
    (h : IsOrchard N) : ¬ HasObstruction N := by
  obtain ⟨_, T, path, ht⟩ := h
  apply mt _ (single_leaf_unobstructed ht)
  clear ht
  induction path with
  | refl => exact id
  | tail _ s ih =>
    obtain ⟨hn, _, x, y, hp⟩ := s
    obtain ⟨K, pick, path, hs⟩ := hp
    have hxy : IsReduciblePair _ x y := pick.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    exact fun hb => (obstruction_iff hn hxy ⟨K, pick, path, hs⟩).mp (ih hb)

/-! ## Characterization of irreducible networks and termination -/

private theorem two_adj {V : Type*} [Fintype V] {P : V → Prop} (h : 2 ≤ count P) :
    ∃ a b, P a ∧ P b ∧ a ≠ b := by
  classical
  unfold count at h
  simpa using Finset.one_lt_card_iff.mp h

private theorem has_parent {V X : Type*} [Fintype V] {N : NetworkData V X} {v : V}
    (hi : 0 < indegree N v) : ∃ a, N.graph.Adj a v := by
  by_contra! hn
  have he : indegree N v = 0 := count_zero.mpr hn
  omega

-- In a network with no pick, retain exactly the arcs whose targets are not leaves.
-- At a sink all children are leaves. Two such children give a cherry, so the sink
-- is a reticulation; a leaf child of one of its parents would give a reticulated cherry.
private theorem no_pick_dichotomy {V X : Type*} [Fintype V] {N : NetworkData V X}
    (hN : IsNetwork N) (no : ∀ x y, ¬ IsReduciblePair N x y) :
    IsSingleLeafTree N ∨ HasObstruction N := by
  classical
  obtain ⟨h0, _⟩ := intermediate_of_network hN
  let R := fun a b => N.graph.Adj a b ∧ ¬ IsLeaf N b
  by_cases nonempty : ∃ a b, R a b
  · right
    obtain ⟨a₀, b₀, hab₀⟩ := nonempty
    refine ⟨R, a₀, b₀, ⟨fun _ _ h => h.1, ?_⟩, hab₀⟩
    intro a b hab sink
    obtain ⟨hab, hnot⟩ := hab
    have children (w) (hw : N.graph.Adj b w) : IsLeaf N w := by
      by_contra hn
      exact sink w ⟨hw, hn⟩
    have br : b ≠ N.root := by
      intro he
      exact (count_zero (P := fun u => N.graph.Adj u N.root)).mp h0.root_in a (he ▸ hab)
    have hb := (h0.endpoints a b hab).2
    rcases hN.2.2.2.2.2.1 b hb br with ht | hr | hl
    · obtain ⟨x, y, hx, hy, hn⟩ := two_adj (P := N.graph.Adj b) ht.2.2
      exact (no x y (Or.inl ⟨hn, children x hx, children y hy, b, hx, hy⟩)).elim
    · obtain ⟨u, v, hu, hv, huv⟩ := two_adj (P := fun t => N.graph.Adj t b) hr.2.1
      constructor
      · by_cases hua : u = a
        · exact ⟨v, fun e => huv (hua.trans e.symm), hv, hnot⟩
        · exact ⟨u, hua, hu, hnot⟩
      · intro z haz
        refine ⟨haz, ?_⟩
        intro hz
        obtain ⟨x, hx, _⟩ := (count_unique (P := N.graph.Adj b)).mp hr.2.2
        have hxl := children _ hx
        have hne : x ≠ z := by
          rintro rfl
          have he := (only_adj (P := fun t => N.graph.Adj t x) hxl.2.1 hx a).mp haz
          exact h0.acyclic.irrefl b (he ▸ hab)
        exact no x z (Or.inr ⟨hne, hxl, hz, b, a, hr, hx, haz, hab⟩)
    · exact (hnot hl).elim
  · left
    have targets (a b) (hab : N.graph.Adj a b) : IsLeaf N b := by
      by_contra hn
      exact nonempty ⟨a, b, hab, hn⟩
    have source (a b) (hab : N.graph.Adj a b) : a = N.root := by
      by_contra hn
      obtain ⟨t, ht⟩ := has_parent (h0.shape _ (h0.endpoints _ _ hab).1 hn).1
      exact (count_zero (P := N.graph.Adj a)).mp (targets _ _ ht).2.2 b hab
    obtain ⟨l, hl, hu⟩ := (count_unique (P := N.graph.Adj N.root)).mp h0.root_out
    have adj (a b : V) : N.graph.Adj a b ↔ a = N.root ∧ b = l := by
      constructor
      · intro h
        have he := source _ _ h
        exact ⟨he, hu b (he ▸ h)⟩
      · rintro ⟨rfl, rfl⟩; exact hl
    refine ⟨hN, l, fun e => h0.acyclic.irrefl _ (e ▸ hl), ?_, adj⟩
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      by_cases hr : v = N.root
      · exact Or.inl hr
      obtain ⟨p, hp⟩ := has_parent (h0.shape v hv hr).1
      exact Or.inr ((adj _ _).mp hp).2
    · rintro (rfl | rfl)
      · exact h0.root_mem
      · exact (h0.endpoints _ _ hl).2

private theorem orchard_of_unobstructed {V X : Type*} [Fintype V] (N : NetworkData V X)
    (hN : IsNetwork N) (hfree : ¬ HasObstruction N) : IsOrchard N := by
  classical
  by_cases hp : ∃ x y, IsReduciblePair N x y
  · obtain ⟨x, y, hxy⟩ := hp
    obtain ⟨M, hM⟩ := exists_reduction hN hxy
    have hmnet := (finish_pick (R := fun _ _ => False) hN hxy hM).1
    obtain ⟨_, T, path, ht⟩ := orchard_of_unobstructed M hmnet
      (fun hb => hfree ((obstruction_iff hN hxy hM).mpr hb))
    exact ⟨hN, T, path.head ⟨hN, hmnet, x, y, hM⟩, ht⟩
  · have ht := (no_pick_dichotomy hN (fun x y h => hp ⟨x, y, h⟩)).resolve_right hfree
    exact ⟨hN, N, .refl, ht⟩
termination_by (N.vertices.card, (arcs N).card)
decreasing_by
  rcases reduces_decreases hM with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  · rw [he]; exact Prod.Lex.right _ h

/-- Every reduction of a reducible ordered leaf pair in a finite orchard phylogenetic network
produces an orchard network on a subset of the original taxa. Thus orchard membership is
preserved regardless of which reducible pair is chosen, without requiring identical reduction
sequences. Networks may be nonbinary. We use simple directed graphs, with a planted root and
the two-vertex planted single-leaf tree as the terminal network.

Source: L. van Iersel, R. Janssen, M. Jones and Y. Murakami, "Orchard networks are trees with
additional horizontal arcs", Bulletin of Mathematical Biology 84 (2022), Section 2,
Definitions 1–4 and the order-independence result quoted there,
https://doi.org/10.1007/s11538-022-01037-z. -/
public theorem orchard_of_reduces {V X : Type*} [Fintype V]
    (N : NetworkData V X) (hN : IsOrchard N) (x y : V)
    (hxy : IsReduciblePair N x y) (M : NetworkData V X) (hM : Reduces N x y M) :
    IsOrchard M ∧ M.taxa ⊆ N.taxa := by
  have hmnet := (finish_pick (R := fun _ _ => False) hN.1 hxy hM).1
  refine ⟨orchard_of_unobstructed M hmnet ?_, taxa_subset_of_reduces hM⟩
  exact fun hb => orchard_unobstructed hN ((obstruction_iff hN.1 hxy hM).mpr hb)

end WantedExt.Biology.OrchardNetworksWanted
