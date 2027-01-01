/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.Digraph.ShortWalkCount
public import MathlibExt.Data.Multiset.SymmDiffDistance
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Edge-based μ-distance for semidirected networks

The graph retains directed arc multiplicities, unoriented links and an ordered family of leaf
labels. A vector set is formed by ranging over actual rooted partners: for a reversible edge
both possible orientations contribute, but duplicate *vectors* coalesce. In contrast, edges
and root components contribute with *multiplicity* to the representation. No reconstruction
or separation property is part of the network data.

Reference: M. Maxfield, J. Xu and C. Ané, *A Dissimilarity Measure for Semidirected Networks*,
IEEE Transactions on Computational Biology and Bioinformatics 22 (2025), 684–696,
doi:10.1109/TCBBIO.2025.3534780; numbering as in
arXiv:2405.16035v2.
-/

@[expose] public section

noncomputable section

namespace Phylogenetics.EdgeMu

/-- A mixed multigraph on `V` with `l` designated leaves: directed arc multiplicities,
 undirected links, and the vertex of each leaf label. There are no undirected loops or
 parallel undirected links, since either would allow a cyclic orientation. The conditions for
 this data to form a leaf-labelled semidirected network are imposed by `IsLNetwork`.
Sources: Maxfield, Xu and Ané, Definitions 1–4. -/
@[ext] structure Diagram (l : ℕ) (V : Type*) where
  /-- Nonnegative multiplicity of each ordered pair of vertices as a directed arc.
Sources: Maxfield, Xu and Ané, Definition 1 and §II on parallel edges. -/
  arcs : Matrix V V ℕ
  /-- The undirected edges form a loopless symmetric adjacency relation on `V`.
Sources: Maxfield, Xu and Ané, Definition 1 and Proposition 3. -/
  links : SimpleGraph V
  /-- The vertex assigned to each label in the ordered list of `l` labels.
Sources: Maxfield, Xu and Ané, Definition 4. -/
  leaf : Fin l → V

namespace Diagram

variable {l : ℕ} {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]

open Classical in
/-- Direct all undirected links marked `true` from `u` to `v`, adding one to the existing
 multiplicity there. The marks give a full orientation when exactly one direction per link is true.
Sources: Maxfield, Xu and Ané, Definitions 1–2. -/
def oriented (N : Diagram l V) (s : V → V → Bool) : Matrix V V ℕ :=
  fun u v => N.arcs u v + if N.links.Adj u v ∧ s u v = true then 1 else 0

/-- The marks orient every link exactly once: on adjacent vertices the mark is true in one
 direction precisely when it is false in the other. Marks on nonedges have no effect.
Sources: Maxfield, Xu and Ané, Definitions 1–2. -/
def IsOrientation (N : Diagram l V) (s : V → V → Bool) : Prop :=
  ∀ u v, N.links.Adj u v → (s u v = true ↔ s v u = false)

/-- A full orientation preserves the hybrid edges exactly when every newly oriented link has
 a child of indegree at most one, counting all parallel arcs. On an SDAG these are precisely
 the rooted partners. Acyclicity of *every* orientation is imposed by `IsLNetwork`.
Sources: Maxfield, Xu and Ané, Definition 2 and Proposition 1. -/
def IsRooting (N : Diagram l V) (s : V → V → Bool) : Prop :=
  N.IsOrientation s ∧ ∀ u v, N.links.Adj u v → s u v = true → (∑ w, N.oriented s w v) ≤ 1

/-- A leaf-labelled semidirected network on a finite vertex type: every full orientation is
 acyclic, there exists a hybrid-preserving orientation, the leaf map is injective, and in every
 such orientation its image consists exactly of the sinks. Disconnected graphs are allowed.
Sources: Maxfield, Xu and Ané, Definitions 1–4. -/
def IsLNetwork (N : Diagram l V) : Prop :=
  (∀ s, N.IsOrientation s → (Digraph.mk fun u v => 0 < N.oriented s u v).IsAcyclic) ∧
  (∃ s, N.IsRooting s) ∧ Function.Injective N.leaf ∧
  ∀ s, N.IsRooting s → ∀ v, (∃ i, N.leaf i = v) ↔ ∀ w, N.oriented s v w = 0

/-- A strongly tree-child labelled network is a finite `IsLNetwork` in which, in every rooted
 partner, every vertex with an outgoing arc has a child of indegree at most one.
Sources: Maxfield, Xu and Ané, Definition 5. -/
def StronglyTreeChild (N : Diagram l V) : Prop :=
  N.IsLNetwork ∧ ∀ s, N.IsRooting s → ∀ u, (∃ v, 0 < N.oriented s u v) →
    ∃ v, 0 < N.oriented s u v ∧ (∑ w, N.oriented s w v) ≤ 1

/-- An ordered pair is forced forward if all hybrid-preserving rootings mark it forward; this
 predicate is used only on adjacent endpoints of an undirected link.
Sources: Maxfield, Xu and Ané, Proposition 7 and Definition 8. -/
def forced (N : Diagram l V) (u v : V) : Prop :=
  ∀ s, N.IsRooting s → s u v = true

open Classical in
/-- On a finite leaf-labelled network, completion preserves all directed arcs and directs each
 undirected edge that has the same orientation in every rooted partner. The remaining links are
 precisely the reversible ones. The formula is total on diagrams even without a rooted partner.
Sources: Maxfield, Xu and Ané, Propositions 7–8 and Definition 8. -/
def completion (N : Diagram l V) : Diagram l V where
  arcs u v := N.arcs u v + if N.links.Adj u v ∧ N.forced u v then 1 else 0
  links := {
    Adj := fun u v => N.links.Adj u v ∧ ¬ N.forced u v ∧ ¬ N.forced v u
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun v h => N.links.loopless.irrefl v h.1⟩ }
  leaf := N.leaf

/-- A bijection witnesses an isomorphism of two diagrams on the same label list if it preserves
 arc multiplicities, undirected adjacencies in both directions, and every labelled vertex.
Sources: Maxfield, Xu and Ané, Definition 9 (the underlying labelled graph isomorphism). -/
def Relabels (N : Diagram l V) (M : Diagram l W) (e : V ≃ W) : Prop :=
  (∀ u v, N.arcs u v = M.arcs (e u) (e v)) ∧
  (∀ u v, N.links.Adj u v ↔ M.links.Adj (e u) (e v)) ∧ ∀ i, e (N.leaf i) = M.leaf i

/-- Two finite diagrams on the same labelled leaves are phylogenetically isomorphic if a vertex
 bijection preserves the multiplicities, undirected edges and leaf labels of their completions.
Sources: Maxfield, Xu and Ané, Definition 9. -/
def PhyloIso (N : Diagram l V) (M : Diagram l W) : Prop :=
  ∃ e : V ≃ W, N.completion.Relabels M.completion e

/-- The three distinct tags distinguish tree edges, hybrid edges, and root components.
Sources: Maxfield, Xu and Ané, Definition 13. -/
inductive Tag where
  /-- A tree edge ends at a vertex with at most one incoming arc in the rooting.
Sources: Maxfield, Xu and Ané, Definition 13. -/
  | tree
  /-- A hybrid edge ends at a vertex with at least two incoming arcs.
Sources: Maxfield, Xu and Ané, Definition 13. -/
  | hybrid
  /-- The entry comes from a root component rather than an edge.
Sources: Maxfield, Xu and Ané, Definition 13. -/
  | root
  deriving DecidableEq

open Classical in
/-- For every marked orientation of a finite diagram satisfying `IsRooting`, and every selected
 vertex, collect the tagged vector counting directed walks of length `< |V|` from that vertex
 to each designated vertex. Under `IsLNetwork` these are rooted partners, the designated vertices
 are their labelled leaves, and these walks are all directed paths to the leaves.
Sources: Maxfield, Xu and Ané, Definitions 10–13; finite-set formulation used here. -/
def vectors (N : Diagram l V) (tag : Tag) (p : (V → V → Bool) → V → Prop) :
    Finset ((Fin l → ℕ) × Tag) :=
  (Finset.univ.filter fun q : (V → V → Bool) × V => N.IsRooting q.1 ∧ p q.1 q.2).image
    fun q => (fun i => (N.oriented q.1).shortWalkCount q.2 (N.leaf i), tag)

open Classical in
/-- An entry belongs to the vector set of a finite diagram exactly when a marking satisfying
 `IsRooting` and a selected vertex give its tag and coordinates. The coordinates count directed
 walks of length `< |V|` to the designated vertices. Under `IsLNetwork` this is the vector of
 all paths from that vertex to the labelled leaves in the corresponding rooted partner.
Sources: Maxfield, Xu and Ané, Definitions 10–13. -/
theorem mem_vectors {N : Diagram l V} {tag : Tag} {p : (V → V → Bool) → V → Prop}
    {x : (Fin l → ℕ) × Tag} : x ∈ N.vectors tag p ↔ ∃ s v, N.IsRooting s ∧ p s v ∧
      ((fun i => (N.oriented s).shortWalkCount v (N.leaf i)), tag) = x := by
  simp [vectors, and_assoc]

/-- The directed-edge entry at a child in a completed finite network collects its rooted-partner
 vectors with the hybrid tag if its completed indegree exceeds one, and the tree tag otherwise.
Sources: Maxfield, Xu and Ané, Definitions 10 and 13. -/
def directedEntry (N : Diagram l V) (v : V) :=
  N.vectors (if 1 < ∑ w, N.arcs w v then Tag.hybrid else Tag.tree) (fun _ z => z = v)

/-- For an undirected root-component edge on a finite network, collect the tree-tagged vectors
 of its second endpoint in precisely those rooted partners marking the edge forward.
Sources: Maxfield, Xu and Ané, Proposition 16 and Definition 11. -/
def direction (N : Diagram l V) (u v : V) :=
  N.vectors Tag.tree (fun s z => s u v = true ∧ z = v)

open Classical in
/-- For adjacent endpoints of an undirected link, one multiset occurrence of the union of the
 two directional vector sets; for nonadjacent endpoints the contribution is empty.
Sources: Maxfield, Xu and Ané, Definition 13. -/
def linkTerm (N : Diagram l V) (u v : V) : Multiset (Finset ((Fin l → ℕ) × Tag)) :=
  if N.links.Adj u v then {N.direction u v ∪ N.direction v u} else 0

/-- One bidirectional entry for each unordered pair that is an undirected edge of the finite
 diagram, and an empty multiset for all other unordered pairs.
Sources: Maxfield, Xu and Ané, Definition 13. -/
def linkContribution (N : Diagram l V) : Sym2 V → Multiset (Finset ((Fin l → ℕ) × Tag)) :=
  Sym2.lift ⟨N.linkTerm, fun u v => by
    classical
    by_cases h : N.links.Adj u v
    · simp [linkTerm, h, h.symm, Finset.union_comm]
    · have hv : ¬ N.links.Adj v u := fun hv => h hv.symm
      simp [linkTerm, h, hv]⟩

/-- A finite vertex set is a root component when it is the full undirected component of some
 vertex and no directed edge enters any vertex of the set.
Sources: Maxfield, Xu and Ané, Definition 6 and Proposition 5. -/
def RootComponent (N : Diagram l V) (T : Finset V) : Prop :=
  (∃ u, ∀ v, v ∈ T ↔ Relation.ReflTransGen N.links.Adj u v) ∧ ∀ v ∈ T, ∀ w, N.arcs w v = 0

open Classical in
/-- Each root component of a finite diagram contributes the set of root-tagged path vectors of
 its rooted-partner sources; other vertex subsets contribute the empty multiset.
Sources: Maxfield, Xu and Ané, Lemma 18 and Definitions 12–13. -/
def rootTerm (N : Diagram l V) (T : Finset V) : Multiset (Finset ((Fin l → ℕ) × Tag)) :=
  if N.RootComponent T then {N.vectors Tag.root (fun s z => z ∈ T ∧ ∀ w, N.oriented s w z = 0)}
  else 0

open Classical in
/-- On a complete finite network, sum directed entries with arc multiplicity, the bidirectional
 entries once per undirected edge, and the root entries once per root component.
Sources: Maxfield, Xu and Ané, Definition 13. -/
def entries (N : Diagram l V) : Multiset (Finset ((Fin l → ℕ) × Tag)) :=
  (∑ u, ∑ v, Multiset.replicate (N.arcs u v) (N.directedEntry v)) +
    (∑ a : Sym2 V, N.linkContribution a) + ∑ T : Finset V, N.rootTerm T

/-- The edge representation of a finite leaf-labelled network is computed on its completion.
 Each directed arc contributes the singleton tagged tree/hybrid vector of its child. Each
 undirected edge contributes the set of the two directional child vectors, both tree-tagged.
 Each root component contributes its singleton root-tagged vector. Coordinates count directed
 paths to the indexed leaf (including the empty path). We collect all eligible rooted-partner
 values in a finite set: Propositions 15–16 and Lemma 18 identify these with the indicated
 singletons or directional pair. The outer collection is a multiset, retaining parallel arcs.
Sources: Maxfield, Xu and Ané, Definitions 10–13 and Proposition 5. -/
def edgeRepresentation (N : Diagram l V) : Multiset (Finset ((Fin l → ℕ) × Tag)) :=
  N.completion.entries

/-- The edge-based μ-distance on finite diagrams with the same leaf-label list is the size
 of the multiset symmetric difference of their completed edge representations.
Sources: Maxfield, Xu and Ané, Definition 14. -/
def edgeDistance (N : Diagram l V) (M : Diagram l W) : ℕ :=
  N.edgeRepresentation.symmDiffDistance M.edgeRepresentation

/-- For finite diagrams on the same leaf labels, zero edge distance is exactly equality of
 their full multisets of tagged vector sets, with no tree-child hypothesis.
Sources: Maxfield, Xu and Ané, Definition 14 and proof of Theorem 2. -/
@[simp] theorem edgeDistance_eq_zero {N : Diagram l V} {M : Diagram l W} :
    N.edgeDistance M = 0 ↔ N.edgeRepresentation = M.edgeRepresentation :=
  Multiset.symmDiffDistance_eq_zero

/-- The edge distance is symmetric for all finite diagrams on the same leaf labels.
Sources: Maxfield, Xu and Ané, Theorem 2, symmetric-difference argument. -/
theorem edgeDistance_comm (N : Diagram l V) (M : Diagram l W) :
    N.edgeDistance M = M.edgeDistance N := Multiset.symmDiffDistance_comm ..

/-- On three finite diagrams with common leaf labels, edge distance through the middle diagram
 bounds the direct edge distance from above.
Sources: Maxfield, Xu and Ané, Theorem 2, symmetric-difference argument. -/
theorem edgeDistance_triangle (N : Diagram l V) (M : Diagram l W) (P : Diagram l X) :
    N.edgeDistance P ≤ N.edgeDistance M + M.edgeDistance P := Multiset.symmDiffDistance_triangle ..

private def rename (e : V ≃ W) (s : V → V → Bool) (x y : W) := s (e.symm x) (e.symm y)

omit [Fintype V] [Fintype W] in
private theorem oriented_congr {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) (s : V → V → Bool) (u v : V) :
    N.oriented s u v = M.oriented (rename e s) (e u) (e v) := by
  classical
  by_cases ha : N.links.Adj u v
  · simp [oriented, ha, (h.2.1 u v).mp ha, rename, h.1]
  · have hb : ¬ M.links.Adj (e u) (e v) := fun hb => ha ((h.2.1 u v).mpr hb)
    simp [oriented, ha, hb, h.1]

private theorem rooting_map {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) {s : V → V → Bool} (hs : N.IsRooting s) : M.IsRooting (rename e s) := by
  constructor
  · intro x y hxy
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    simpa only [rename, Equiv.symm_apply_apply] using hs.1 u v ((h.2.1 u v).mpr hxy)
  · intro x y hxy hdir
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    have hd : s u v = true := by simpa only [rename, Equiv.symm_apply_apply] using hdir
    have hsum := Fintype.sum_equiv e (fun w => N.oriented s w v)
      (fun w => M.oriented (rename e s) w (e v)) (fun w => oriented_congr h s w v)
    exact hsum ▸ hs.2 u v ((h.2.1 u v).mpr hxy) hd

omit [Fintype V] [Fintype W] in
/-- A bijection preserving the arc multiplicities, undirected adjacencies and leaf labels of
 two diagrams has an inverse preserving the same data. No finiteness assumption is needed.
Sources: Maxfield, Xu and Ané, Definition 9. -/
theorem relabels_symm {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) : M.Relabels N e.symm := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun i => ?_⟩
  · simpa using (h.1 (e.symm x) (e.symm y)).symm
  · simpa using (h.2.1 (e.symm x) (e.symm y)).symm
  · rw [← h.2.2 i, e.symm_apply_apply]

private theorem vectors_subset {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) (tag : Tag) {p : (V → V → Bool) → V → Prop}
    {q : (W → W → Bool) → W → Prop} (hp : ∀ s v, p s v → q (rename e s) (e v)) :
    N.vectors tag p ⊆ M.vectors tag q := by
  classical
  intro a ha
  obtain ⟨⟨s, v⟩, hsv, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hs, hv⟩ := (Finset.mem_filter.mp hsv).2
  refine Finset.mem_image.mpr ⟨(rename e s, e v), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rooting_map h hs, hp s v hv⟩, ?_⟩
  refine Prod.ext ?_ rfl
  funext i
  simpa only [h.2.2] using
    (Matrix.shortWalkCount_congr e (oriented_congr h s) v (N.leaf i)).symm

private theorem vectors_congr {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) (tag : Tag) {p : (V → V → Bool) → V → Prop}
    {q : (W → W → Bool) → W → Prop} (hp : ∀ s v, p s v ↔ q (rename e s) (e v)) :
    N.vectors tag p = M.vectors tag q := by
  refine Finset.Subset.antisymm (vectors_subset h tag fun s v => (hp s v).mp) ?_
  apply vectors_subset (relabels_symm h)
  intro t w hw
  apply (hp (rename e.symm t) (e.symm w)).mpr
  have hcancel : rename e (rename e.symm t) = t := by funext a b; simp [rename]
  simpa only [hcancel, Equiv.apply_symm_apply] using hw

omit [Fintype V] [Fintype W] in
private theorem reach_congr {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) (u v : V) : Relation.ReflTransGen N.links.Adj u v ↔
      Relation.ReflTransGen M.links.Adj (e u) (e v) := by
  refine ⟨Relation.ReflTransGen.lift e (fun a b => (h.2.1 a b).mp) u v, fun p => ?_⟩
  simpa [Function.onFun] using Relation.ReflTransGen.lift e.symm
    (fun a b => ((relabels_symm h).2.1 a b).mp)
    (e u) (e v) p

omit [Fintype V] [Fintype W] in
private theorem component_map {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) {T : Finset V} (hT : N.RootComponent T) :
    M.RootComponent (e.finsetCongr T) := by
  obtain ⟨⟨u, hu⟩, hzero⟩ := hT
  constructor
  · refine ⟨e u, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    simpa [Equiv.finsetCongr_apply] using (hu v).trans (reach_congr h u v)
  · intro x hx y
    obtain ⟨v, rfl⟩ := e.surjective x
    obtain ⟨w, rfl⟩ := e.surjective y
    rw [← h.1]
    exact hzero v (by simpa [Equiv.finsetCongr_apply] using hx) w

private theorem entries_congr {N : Diagram l V} {M : Diagram l W} {e : V ≃ W}
    (h : N.Relabels M e) : N.entries = M.entries := by
  classical
  unfold entries
  congr 1
  · congr 1
    · refine Fintype.sum_equiv e _ _ fun u => Fintype.sum_equiv e _ _ fun v => ?_
      rw [h.1]
      congr 1
      unfold directedEntry
      rw [Fintype.sum_equiv e (fun w => N.arcs w v) (fun w => M.arcs w (e v))
        (fun w => h.1 w v)]
      exact vectors_congr h _ fun _ z => e.injective.eq_iff.symm
    · have hsurj : Function.Surjective (Sym2.map e) := fun a =>
        ⟨a.map e.symm, by rw [Sym2.map_map]; simp⟩
      refine Fintype.sum_bijective (Sym2.map e) ⟨Sym2.map.injective e.injective, hsurj⟩ _ _
        fun a => Sym2.inductionOn a fun u v => ?_
      change N.linkTerm u v = M.linkTerm (e u) (e v)
      have hd (a b : V) : N.direction a b = M.direction (e a) (e b) := by
        apply vectors_congr h
        intro s z
        simp [rename]
      simp only [linkTerm, h.2.1, hd]
  · refine Fintype.sum_equiv e.finsetCongr _ _ fun T => ?_
    have hc : N.RootComponent T ↔ M.RootComponent (e.finsetCongr T) := by
      refine ⟨component_map h, fun ht => ?_⟩
      have ht' := component_map (relabels_symm h) ht
      simpa only [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply] using ht'
    unfold rootTerm
    rw [hc]
    split
    · congr 1
      apply vectors_congr h
      intro s z
      simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv]
      constructor
      · rintro ⟨hz, hs⟩
        refine ⟨by simpa using hz, fun y => ?_⟩
        obtain ⟨w, rfl⟩ := e.surjective y
        rw [← oriented_congr h, hs]
      · rintro ⟨hz, hs⟩
        exact ⟨by simpa using hz, fun w => (oriented_congr h s w z).trans (hs (e w))⟩
    · rfl

/-- Phylogenetically isomorphic finite diagrams on common leaf labels have equal edge
 representations. In particular this direction does not require tree-childness: the vertex
 bijection of completions transports rooted partners, path counts and root components.
Sources: Maxfield, Xu and Ané, Definitions 9–13 and Theorem 1 (invariance direction). -/
theorem edgeRepresentation_eq_of_phyloIso {N : Diagram l V} {M : Diagram l W}
    (h : N.PhyloIso M) : N.edgeRepresentation = M.edgeRepresentation := by
  obtain ⟨_, he⟩ := h
  exact entries_congr he

/-- Given the reconstruction implication for a pair of diagrams on common finite leaf labels,
 zero edge distance is equivalent to a label-preserving isomorphism after completion. This
 gives separation up to isomorphism once reconstruction for strongly tree-child networks is known.
Sources: Maxfield, Xu and Ané, Theorem 2, reduction to Theorem 1. -/
theorem edgeDistance_eq_zero_iff_phyloIso_of_reconstruction {N : Diagram l V} {M : Diagram l W}
    (reconstruct : N.edgeRepresentation = M.edgeRepresentation → N.PhyloIso M) :
    N.edgeDistance M = 0 ↔ N.PhyloIso M :=
  edgeDistance_eq_zero.trans ⟨reconstruct, edgeRepresentation_eq_of_phyloIso⟩

/-- Presentations of complete strongly tree-child networks on `l` ordered labels, with an
 arbitrary number `n` of vertices numbered by `Fin n`; the mixed graph equals its completion.
Sources: Maxfield, Xu and Ané, Definitions 4–5, 8 and Theorem 2. -/
abbrev CompleteTreeChild (l : ℕ) :=
  {P : (n : ℕ) × Diagram l (Fin n) // P.2.StronglyTreeChild ∧ P.2.completion = P.2}

/-- Two numbered complete strongly tree-child networks on the same leaf labels are equivalent
 exactly when a vertex bijection is a labelled isomorphism of their completions.
Sources: Maxfield, Xu and Ané, Definitions 8–9 and Theorem 2. -/
@[instance_reducible] def isoSetoid (l : ℕ) : Setoid (CompleteTreeChild l) where
  r P Q := P.val.2.PhyloIso Q.val.2
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _, (fun _ _ => rfl), (fun _ _ => Iff.rfl), fun _ => rfl⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, relabels_symm h⟩
    trans := by
      rintro _ _ _ ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e.trans f, (fun u v => (he.1 u v).trans (hf.1 _ _)),
        (fun u v => (he.2.1 u v).trans (hf.2.1 _ _)),
        fun i => (congrArg f (he.2.2 i)).trans (hf.2.2 i)⟩ }

/-- Complete strongly tree-child networks on `l` ordered leaf labels modulo bijective
 relabelling of the vertices that preserves the leaves and the directed and undirected edges.
Sources: Maxfield, Xu and Ané, Definition 9 and Theorem 2. -/
def TreeChildClass (l : ℕ) := Quotient (isoSetoid l)

/-- The edge representation on isomorphism classes of complete strongly tree-child networks
 with a fixed label list is the multiset computed on any representative.
Sources: Maxfield, Xu and Ané, Definitions 9 and 13, Theorem 1 (invariance direction). -/
def classRepresentation : TreeChildClass l → Multiset (Finset ((Fin l → ℕ) × Tag)) :=
  Quotient.lift (s := isoSetoid l) (fun P : CompleteTreeChild l => P.val.2.edgeRepresentation)
    (fun _ _ h => edgeRepresentation_eq_of_phyloIso h)

/-- Given reconstruction from equal edge representations for complete strongly tree-child
 presentations on `l` common labels, the pullback of the multiset symmetric-difference metric
 is a metric on their phylogenetic isomorphism classes, not on vertex-numbered presentations.
Sources: Maxfield, Xu and Ané, Theorem 2, deduced from Theorem 1. -/
@[instance_reducible] def treeChildMetric (reconstruct : ∀ P Q : CompleteTreeChild l,
    P.val.2.edgeRepresentation = Q.val.2.edgeRepresentation → P.val.2.PhyloIso Q.val.2) :
    MetricSpace (TreeChildClass l) :=
  MetricSpace.induced classRepresentation (by
    intro X Y
    induction X, Y using Quotient.inductionOn₂ with
    | _ P Q => exact fun h => Quotient.sound (reconstruct P Q h)) Multiset.symmDiffMetric

/-- Under the reconstruction implication for complete strongly tree-child networks on `l` labels,
 the metric between the classes of any two presentations is their natural edge-based μ-distance
 cast to the reals.
Sources: Maxfield, Xu and Ané, Definition 14 and Theorem 2. -/
theorem treeChildMetric_dist (reconstruct : ∀ P Q : CompleteTreeChild l,
    P.val.2.edgeRepresentation = Q.val.2.edgeRepresentation → P.val.2.PhyloIso Q.val.2)
    (P Q : CompleteTreeChild l) : (treeChildMetric reconstruct).dist
      (Quotient.mk (isoSetoid l) P) (Quotient.mk (isoSetoid l) Q) = P.val.2.edgeDistance Q.val.2 :=
  rfl

end Diagram

end Phylogenetics.EdgeMu
