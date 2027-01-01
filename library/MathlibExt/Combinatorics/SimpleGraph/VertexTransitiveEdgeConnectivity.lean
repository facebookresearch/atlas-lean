/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive
public import MathlibExt.Combinatorics.SimpleGraph.WhitneyConnectivity
public import MathlibExt.Combinatorics.Optimization.ConstrainedForest
import MathlibExt.Combinatorics.EndpointMapMultigraph.CutSubmodular
import Mathlib.Data.Finset.Max

/-!
# Edge connectivity of vertex-transitive graphs

Among all proper nonempty sets with minimum edge boundary, minimize the number of vertices.
Submodularity shows that intersecting automorphic images of this set coincide. In a finite
vertex-transitive graph its stabilizer is therefore transitive on its vertices, and the boundary
counts one copy of the common external degree for each vertex of the set.
-/
namespace SimpleGraph.TransitiveEdgeConnectivity
open Finset MathlibExt.Combinatorics.Optimization.ConstrainedForest
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- **Nontrivial cut shore.** A shore and its complement must both contain a vertex.
The empty and singleton graphs have no such shore.

Source: Burgess, Luther and Pike, [*The Edge-Connectivity of Vertex-Transitive Hypergraphs*, §1, p. 2 and p. 5](https://arxiv.org/pdf/2207.07536v3#page=2). -/
@[expose] public def Shore (S : Finset V) := S.Nonempty ∧ Sᶜ.Nonempty

/-- **Membership in an ordinary graph cut.** The unordered pair must be an edge, with just
one endpoint on the chosen shore. Thus the cut does not count orientations separately.

Source: Burgess, Luther and Pike, [§1, p. 2; Lemma 3, p. 5](https://arxiv.org/pdf/2207.07536v3#page=5). -/
public theorem mem_cut {S : Finset V} {x y : V} : s(x, y) ∈ cutEdges G S ↔ G.Adj x y ∧
    ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) := by
  classical
  rw [cutEdges, mem_filter, mem_edgeFinset, mem_edgeSet]; constructor
  · rintro ⟨ed, a, am, b, bm, eq⟩; rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ed, Or.inl ⟨am, bm⟩⟩
    · exact ⟨ed, Or.inr ⟨am, bm⟩⟩
  · rintro ⟨ed, h | h⟩
    · exact ⟨ed, x, h.1, y, h.2, rfl⟩
    · exact ⟨ed, y, h.1, x, h.2, Sym2.eq_swap⟩
private lemma cut_compl (S : Finset V) : cutEdges G Sᶜ = cutEdges G S := by
  ext e; induction e using Sym2.inductionOn with | _ x y => simp only [mem_cut, mem_compl]; tauto
private noncomputable def endpointCut [Fintype G.edgeSet] (S : Finset V) :=
    EndpointMapMultigraph.cut (fun e : G.edgeSet => e.val.out.1) (fun e => e.val.out.2) S
private lemma endpoint_card [Fintype G.edgeSet] (S : Finset V) : (endpointCut G S).card =
    (cutEdges G S).card := by
  classical
  let f : G.edgeSet → Sym2 V := Subtype.val
  have mem (e : G.edgeSet) : e ∈ endpointCut G S ↔ e.val ∈ cutEdges G S := by
    have pair := Sym2.mk_fst_out_snd_out e.val
    have ed : G.Adj e.val.out.1 e.val.out.2 := G.mem_edgeSet.mp
      (pair.symm ▸ e.prop : s(e.val.out.1, e.val.out.2) ∈ G.edgeSet)
    rw [endpointCut, EndpointMapMultigraph.mem_cut]
    conv_rhs => rw [← pair, mem_cut]
    simp only [ed, true_and, ne_eq, propext_iff]; tauto
  have eq : (endpointCut G S).image f = cutEdges G S := by
    ext e; constructor
    · intro m; obtain ⟨z, zm, rfl⟩ := mem_image.mp m; exact (mem z).mp zm
    · intro m; have ed : e ∈ G.edgeSet := by
        induction e using Sym2.inductionOn with | _ x y => exact (mem_cut G).mp m |>.1
      exact mem_image.mpr ⟨⟨e, ed⟩, (mem ⟨e, ed⟩).mpr m, rfl⟩
  rw [← eq, card_image_of_injective _ (Subtype.val_injective)]
private lemma submod (A B : Finset V) : (cutEdges G (A ∪ B)).card + (cutEdges G (A ∩ B)).card ≤
    (cutEdges G A).card + (cutEdges G B).card := by
  classical
  simp only [← endpoint_card G]
  simpa only [endpointCut, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
    EndpointMapMultigraph.sum_cut_union_add_sum_cut_inter_le (fun e : G.edgeSet => e.val.out.1)
      (fun e => e.val.out.2) (z := fun _ => 1) (fun _ => Nat.zero_le _) A B
omit [Fintype V] [DecidableEq V] in
private lemma path_stays {H : SimpleGraph V} {A : Finset V} (closed :
    ∀ u ∈ A, ∀ v, H.Adj u v → v ∈ A) {x y : V} (p : H.Reachable x y) (xm : x ∈ A) : y ∈ A := by
  obtain ⟨w⟩ := p; induction w with | nil => exact xm | cons e _ ih => exact ih (closed _ xm _ e)
private lemma no_cross (A : Finset V) {x y : V} (xm : x ∈ A) (out : y ∉ A) : ¬(G.deleteEdges
    (cutEdges G A : Set (Sym2 V))).Reachable x y := by
  intro p; apply out; apply path_stays _ p xm; intro a am b e; by_contra bm
  exact (deleteEdges_adj.mp e).2 ((mem_cut G).mpr ⟨e.1, Or.inl ⟨am, bm⟩⟩)
private lemma of_disconnected {D : Set (Sym2 V)} {x y : V} (no :
    ¬(G.deleteEdges D).Reachable x y) : ∃ A : Finset V, Shore A ∧
      (↑(cutEdges G A) : Set (Sym2 V)) ⊆ D := by
  classical
  let A := ({v | (G.deleteEdges D).Reachable x v} : Set V).toFinset
  have spec (v : V) : v ∈ A ↔ (G.deleteEdges D).Reachable x v := Set.mem_toFinset
  refine ⟨A, ⟨⟨x, (spec x).mpr (.refl _)⟩, ⟨y, mem_compl.mpr (mt (spec y).mp no)⟩⟩, ?_⟩
  intro e; induction e using Sym2.inductionOn with
  | _ a b =>
    intro h; obtain ⟨ed, h⟩ := (mem_cut G).mp h; by_contra alive
    have step : (G.deleteEdges D).Adj a b := deleteEdges_adj.mpr ⟨ed, alive⟩
    rcases h with ⟨am, bm⟩ | ⟨bm, am⟩
    · exact bm ((spec b).mpr (((spec a).mp am).trans step.reachable))
    · exact am ((spec a).mpr (((spec b).mp bm).trans step.symm.reachable))

/-- **Cut shores characterize the deletion threshold.** A graph survives every deletion of
fewer than `k` edges exactly when all nontrivial shore boundaries have size at least `k`.
A component of the graph after a separating deletion supplies a witness for the converse.

Source: Burgess, Luther and Pike, [§1, p. 2 and proof of Thm. 2, p. 5](https://arxiv.org/pdf/2207.07536v3#page=5), finite simple graph version. -/
public theorem edgeConnected_iff_cuts (k : ℕ) : G.IsEdgeConnected k ↔ ∀ S :
    Finset V, Shore S → k ≤ (cutEdges G S).card := by
  classical
  constructor
  · intro conn S ⟨⟨x, xm⟩, ⟨y, ym⟩⟩; by_contra! small
    have h : (↑(cutEdges G S) : Set (Sym2 V)).encard < (k : ℕ∞) := by simpa using small
    exact no_cross G S xm (mem_compl.mp ym) (conn x y h)
  · intro lower x y D small; by_contra no
    obtain ⟨A, shore, sub⟩ := of_disconnected G no
    have less := (Set.encard_mono sub).trans_lt small
    exact (not_lt_of_ge (lower A shore)) (by simpa using less)

/-- **A minimum-cut shore.** Minimize the number of unordered crossing edges among both-sided
nonempty cuts. The definition is meaningful without vertex transitivity.

Source: Burgess, Luther and Pike, [proof of Thm. 2, p. 5, condition (i)](https://arxiv.org/pdf/2207.07536v3#page=5). -/
@[expose] public def MinimumShore (A : Finset V) := Shore A ∧ ∀ B : Finset V, Shore B →
    (cutEdges G A).card ≤ (cutEdges G B).card

/-- **Edge atom.** Among the minimum-cut shores take one of smallest vertex cardinality.
Minimality by number of vertices is a separate requirement from minimizing the cut.

Source: Burgess, Luther and Pike, [proof of Thm. 2, p. 5, conditions (i)–(ii)](https://arxiv.org/pdf/2207.07536v3#page=5). -/
@[expose] public def Atom (A : Finset V) := MinimumShore G A ∧ ∀ B :
    Finset V, MinimumShore G B → A.card ≤ B.card
private lemma shore_single [Nontrivial V] (x : V) : Shore ({x} : Finset V) := by
  obtain ⟨y, ne⟩ := exists_ne x; exact ⟨singleton_nonempty _, ⟨y, by simpa using ne⟩⟩
omit [Fintype V] [DecidableEq V] in
private lemma choose_min [Finite V] {P : Finset V → Prop} (ex : ∃ A, P A) (f : Finset V → ℕ) :
    ∃ A, P A ∧ ∀ B, P B → f A ≤ f B := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := ex
  let U := univ.filter P
  obtain ⟨A, am, least⟩ := U.exists_min_image f ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  exact ⟨A, (mem_filter.mp am).2, fun B hb => least B (mem_filter.mpr ⟨mem_univ _, hb⟩)⟩

/-- **Existence of an edge atom.** On at least two finite vertices a singleton has a proper
complement. Thus both nested minima are attained, even for a disconnected graph.

Source: Burgess, Luther and Pike, [selection in the proof of Thm. 2, p. 5](https://arxiv.org/pdf/2207.07536v3#page=5). -/
public theorem exists_atom [Nontrivial V] : ∃ A, Atom G A := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨A, hA⟩ := choose_min ⟨{x}, shore_single x⟩ (fun S => (cutEdges G S).card)
  exact choose_min (P := MinimumShore G) ⟨A, hA⟩ Finset.card

/-- **Distinct minimum-cardinality edge atoms are disjoint.** Two intersecting atoms have a
proper union since their cardinalities are equal and each fits in its complement. Then both
the union and the intersection have minimum boundary by submodularity, so the intersection
cannot be smaller than either atom.

Source: Burgess, Luther and Pike, [Lemma 3 and the atom argument, p. 5](https://arxiv.org/pdf/2207.07536v3#page=5); arbitrary pair of minimum-cardinality shores. -/
public theorem atom_eq_or_disjoint {A B : Finset V} (a : Atom G A) (b : Atom G B) :
    A = B ∨ Disjoint A B := by
  classical
  by_cases dj : Disjoint A B; · exact Or.inr dj
  obtain ⟨v, va, vb⟩ := Finset.not_disjoint_iff.mp dj
  have eqSize := le_antisymm (a.2 B b.1) (b.2 A a.1)
  have eqCut := le_antisymm (a.1.2 B b.1.1) (b.1.2 A a.1.1)
  -- Comparing A with its complement bounds it by half of the vertex set.
  have comp : MinimumShore G Aᶜ := ⟨⟨a.1.1.2, by simpa using
    a.1.1.1⟩, by rw [cut_compl]; exact a.1.2⟩
  have half := a.2 Aᶜ comp; rw [card_compl] at half
  have inter : Shore (A ∩ B) := by
    obtain ⟨u, um⟩ := a.1.1.2
    exact ⟨⟨v, mem_inter.mpr ⟨va, vb⟩⟩,
      ⟨u, mem_compl.mpr (fun m => mem_compl.mp um (mem_inter.mp m).1)⟩⟩
  have pos := card_pos.mpr inter.1; have sizes := card_union_add_card_inter A B
  have sz : (A ∪ B).card < Fintype.card V := by omega
  have union : Shore (A ∪ B) := ⟨⟨v, mem_union_left _ va⟩, card_pos.mp (by rw [card_compl]; omega)⟩
  have sub := submod G A B; have u := a.1.2 _ union
  have least : MinimumShore G (A ∩ B) := ⟨inter, fun C c => (show (cutEdges G (A ∩ B)).card ≤
    (cutEdges G A).card by omega).trans (a.1.2 C c)⟩
  have min := a.2 _ least; have one := eq_of_subset_of_card_le (inter_subset_left : A ∩ B ⊆ A) min
  exact Or.inl (one.symm.trans (eq_of_subset_of_card_le inter_subset_right (eqSize ▸ min)))

private def move (f : G ≃g G) (A : Finset V) := A.image f
private lemma image_mem {α β : Type*} [DecidableEq β] {f : α → β} (inj : Function.Injective f)
    (S : Finset α) (x : α) : f x ∈ S.image f ↔ x ∈ S := by
  constructor
  · intro m; obtain ⟨y, ym, eq⟩ := mem_image.mp m; exact inj eq ▸ ym
  · exact mem_image_of_mem f
omit [Fintype V] in
private lemma moved_mem (f : G ≃g G) {x : V} {A : Finset V} : f x ∈ move G f A ↔ x ∈ A :=
    image_mem f.injective _ _
omit [Fintype V] in
private lemma move_card (f : G ≃g G) (A : Finset V) : (move G f A).card = A.card :=
    card_image_of_injective _ f.injective
private lemma move_shore (f : G ≃g G) {A : Finset V} (s : Shore A) : Shore (move G f A) := by
  obtain ⟨⟨a, am⟩, ⟨b, bm⟩⟩ := s
  exact ⟨⟨f a, (moved_mem G f).mpr am⟩, ⟨f b, mem_compl.mpr (mt (moved_mem G f).mp
    (mem_compl.mp bm))⟩⟩
private lemma move_cut (f : G ≃g G) (A : Finset V) : cutEdges G (move G f A) =
    (cutEdges G A).image (Sym2.map f) := by
  have same (e : Sym2 V) : Sym2.map f e ∈ cutEdges G (move G f A) ↔ e ∈ cutEdges G A := by
    induction e using Sym2.inductionOn with | _ x y => simp only [Sym2.map_mk, mem_cut, moved_mem,
      f.map_adj_iff]
  ext e; induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨a, rfl⟩ := f.surjective x; obtain ⟨b, rfl⟩ := f.surjective y
    change Sym2.map f s(a, b) ∈ _ ↔ Sym2.map f s(a, b) ∈ _
    rw [same, image_mem (Sym2.map.injective f.injective)]
private lemma move_value (f : G ≃g G) (A : Finset V) : (cutEdges G (move G f A)).card =
    (cutEdges G A).card := by
  rw [move_cut, card_image_of_injective _ (Sym2.map.injective f.injective)]
private lemma move_min (f : G ≃g G) {A : Finset V} (s : MinimumShore G A) : MinimumShore G
    (move G f A) := by
  refine ⟨move_shore G f s.1, ?_⟩
  intro B b; rw [move_value]; have h := s.2 _ (move_shore G f.symm b); rwa [move_value] at h
private lemma move_atom (f : G ≃g G) {A : Finset V} (a : Atom G A) : Atom G (move G f A) := by
  refine ⟨move_min G f a.1, ?_⟩
  intro B b; rw [move_card]; have h := a.2 _ (move_min G f.symm b); rwa [move_card] at h

/-- **An edge atom is a block for the automorphism action.** Every image is either the same
set or is disjoint from it. This conclusion uses only that graph automorphisms preserve cuts;
the graph need not be vertex-transitive.

Source: Burgess, Luther and Pike, [proof of Thm. 2, pp. 5–6](https://arxiv.org/pdf/2207.07536v3#page=5). -/
public theorem atom_block {A : Finset V} (a : Atom G A) (f : G ≃g G) : A.image f = A ∨ Disjoint
    (A.image f) A := atom_eq_or_disjoint G (move_atom G f a) a

/-- **The setwise stabilizer acts transitively inside an atom.** In a finite vertex-transitive
graph, given any two vertices of the atom, there is an automorphism taking the first to the
second, and it must carry the whole atom to itself.

Source: Burgess, Luther and Pike, [edge atoms and blocks of imprimitivity, pp. 5–6](https://arxiv.org/pdf/2207.07536v3#page=5). -/
public theorem stabilizer_transitive (vt : G.IsVertexTransitive) {A : Finset V} (a : Atom G A)
    {x y : V} (xm : x ∈ A) (ym : y ∈ A) : ∃ f : G ≃g G, f x = y ∧ A.image f = A := by
  obtain ⟨f, eq⟩ := vt x y; refine ⟨f, eq, (atom_block G a f).resolve_right ?_⟩
  intro dj; exact Finset.disjoint_left.mp dj (mem_image.mpr ⟨x, xm, eq⟩) ym

/-- **Partition of the vertex set into atom images.** Under vertex transitivity, the images
of any one edge atom cover all labels, and two distinct images share no label.

Source: Burgess, Luther and Pike, [Thm. 2, atom argument, pp. 5–6](https://arxiv.org/pdf/2207.07536v3#page=5), orbit partition derived here. -/
public theorem atom_partition (vt : G.IsVertexTransitive) {A : Finset V} (a : Atom G A) :
    (∀ v : V, ∃ f : G ≃g G, v ∈ A.image f) ∧ ∀ f g : G ≃g G, A.image f ≠ A.image g →
      Disjoint (A.image f) (A.image g) := by
  constructor
  · intro v
    obtain ⟨x, xm⟩ := a.1.1.1; obtain ⟨f, eq⟩ := vt x v; exact ⟨f, mem_image.mpr ⟨x, xm, eq⟩⟩
  · intro f g ne; exact (atom_eq_or_disjoint G (move_atom G f a) (move_atom G g a)).resolve_left ne

section Degree
variable [DecidableRel G.Adj]
private def outside (A : Finset V) (x : V) := G.neighborFinset x \ A
private lemma mem_out {A : Finset V} {x y : V} : y ∈ outside G A x ↔ G.Adj x y ∧ y ∉ A := by
  simp [outside]
private lemma move_out (f : G ≃g G) (A : Finset V) (x : V) : outside G (move G f A)
    (f x) = move G f (outside G A x) := by
  ext y
  obtain ⟨z, rfl⟩ := f.surjective y; rw [moved_mem, mem_out, mem_out, f.map_adj_iff, moved_mem]
private lemma constant_out (vt : G.IsVertexTransitive) {A : Finset V} (a : Atom G A) {x y : V}
    (xm : x ∈ A) (ym : y ∈ A) : (outside G A x).card = (outside G A y).card := by
  obtain ⟨f, xy, eq⟩ := stabilizer_transitive G vt a xm ym
  have h := move_out G f A x; change move G f A = A at eq; rw [eq, xy] at h; rw [h, move_card]
private def row (A : Finset V) (x : V) := (outside G A x).image (fun y => s(x, y))
private lemma rows_eq (A : Finset V) : A.biUnion (row G A) = cutEdges G A := by
  ext e; constructor
  · intro m; obtain ⟨x, xm, em⟩ := mem_biUnion.mp m; obtain ⟨y, ym, rfl⟩ := mem_image.mp em
    obtain ⟨ed, out⟩ := (mem_out G).mp ym; exact (mem_cut G).mpr ⟨ed, Or.inl ⟨xm, out⟩⟩
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro m; obtain ⟨ed, h⟩ := (mem_cut G).mp m; rcases h with ⟨xm, yo⟩ | ⟨ym, xo⟩
      · exact mem_biUnion.mpr ⟨x, xm, mem_image.mpr ⟨y, (mem_out G).mpr ⟨ed, yo⟩, rfl⟩⟩
      · exact mem_biUnion.mpr ⟨y, ym, mem_image.mpr ⟨x, (mem_out G).mpr ⟨ed.symm, xo⟩,
          Sym2.eq_swap⟩⟩
private lemma boundary_sum (A : Finset V) : (cutEdges G A).card = ∑ x ∈ A, (outside G A x).card :=
    by
  -- A crossing edge has a unique endpoint in the shore.
  have dj : (↑A : Set V).PairwiseDisjoint (row G A) := by
    intro x xm y ym ne
    apply Finset.disjoint_left.mpr
    intro e a b; obtain ⟨v, vm, rfl⟩ := mem_image.mp a; obtain ⟨w, wm, eq⟩ := mem_image.mp b
    rcases Sym2.eq_iff.mp eq with h | h
    · exact ne h.1.symm
    · exact ((mem_out G).mp vm).2 (h.1 ▸ ym)
  rw [← rows_eq G A, card_biUnion dj]; apply sum_congr rfl; intro x _; unfold row
  apply card_image_of_injective; intro a b h; rcases Sym2.eq_iff.mp h with h | h
  · exact h.2
  · exact h.2.trans h.1
private lemma cut_single (v : V) : (cutEdges G {v}).card = G.degree v := by
  rw [boundary_sum, sum_singleton, ← card_neighborFinset_eq_degree]
  congr 1
  ext x; rw [mem_out, mem_neighborFinset]; exact ⟨And.left, fun m => ⟨m, by simpa using m.ne.symm⟩⟩
omit [DecidableRel G.Adj] in
private lemma pos_cut (conn : G.Connected) {S : Finset V} (s : Shore S) : 0 <
    (cutEdges G S).card := by
  have k : G.IsEdgeConnected (1 : ℕ) := by simpa using conn.preconnected
  exact (edgeConnected_iff_cuts G 1).mp k S s

/-- **Counting the boundary from inside an edge atom.** In a finite vertex-transitive graph
every vertex of the atom has the same number of neighbors outside the atom. That number is
positive if the graph is also connected, and multiplying it by the number of vertices of the
atom gives the entire cut size.

Source: Burgess, Luther and Pike, [Thm. 2, stabilizer argument, pp. 5–6](https://arxiv.org/pdf/2207.07536v3#page=6); simple graph incidence count. -/
public theorem atom_boundary (conn : G.Connected) (vt : G.IsVertexTransitive) {A : Finset V} (a :
    Atom G A) (x : V) (xm : x ∈ A) :
    0 < (G.neighborFinset x \ A).card ∧ (cutEdges G A).card =
      A.card * (G.neighborFinset x \ A).card := by
  change 0 < (outside G A x).card ∧ _ = A.card * (outside G A x).card
  have eq : (cutEdges G A).card = A.card * (outside G A x).card := by
    rw [boundary_sum]; exact sum_const_nat (fun y ym => constant_out G vt a ym xm)
  refine ⟨?_, eq⟩
  have pos := pos_cut G conn a.1.1; rw [eq] at pos; exact Nat.pos_of_mul_pos_left pos
private lemma degree_le_atom (conn : G.Connected) (vt : G.IsVertexTransitive) {A : Finset V} (a :
    Atom G A) {x : V} (xm : x ∈ A) : G.degree x ≤ (cutEdges G A).card := by
  obtain ⟨pos, eq⟩ := atom_boundary G conn vt a x xm
  have sub : (G.neighborFinset x ∩ A) ⊆ A.erase x := by
    intro y ym
    obtain ⟨adj, ya⟩ := mem_inter.mp ym
    exact mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp adj).ne.symm, ya⟩
  have inside := card_le_card sub; have sum := card_sdiff_add_card_inter (G.neighborFinset x) A
  -- At most |A|−1 neighbors are internal. Each vertex of A contributes
  -- the same positive external degree to the cut.
  have size := card_erase_add_one xm
  rw [← card_neighborFinset_eq_degree, eq]; let q := (G.neighborFinset x \ A).card
  have bound : (A.erase x).card ≤ (A.erase x).card * q := by
    simpa using Nat.mul_le_mul_left (A.erase x).card (show 1 ≤ q from pos)
  change _ ≤ A.card * q; rw [← size, Nat.add_mul, one_mul]; change q + _ = _ at sum; omega

/-- **Mader's cut theorem for vertex-transitive graphs.** In a finite connected simple graph
whose automorphisms act transitively on vertices, every nonempty proper shore has at least
the common degree many crossing edges. On at least two vertices, singletons attain the bound;
it need not be true that *only* singletons attain it.

Source: W. Mader (not read; unverified); Burgess, Luther and Pike, [*The Edge-Connectivity of Vertex-Transitive Hypergraphs*, Thm. 1, p. 2](https://arxiv.org/pdf/2207.07536v3#page=2). -/
public theorem mader_cut (conn : G.Connected) (vt : G.IsVertexTransitive) (v : V)
    {S : Finset V} (s : Shore S) : G.degree v ≤ (cutEdges G S).card := by
  obtain ⟨x, xm⟩ := s.1; obtain ⟨y, ym⟩ := s.2
  have ne : x ≠ y := fun h => mem_compl.mp ym (h ▸ xm); let _ : Nontrivial V := ⟨⟨x, y, ne⟩⟩
  obtain ⟨A, a⟩ := exists_atom G; obtain ⟨u, um⟩ := a.1.1.1; obtain ⟨f, eq⟩ := vt u v
  have deg := f.degree_eq u; rw [eq] at deg
  exact deg ▸ (degree_le_atom G conn vt a um).trans (a.1.2 S s)

omit [DecidableEq V] in
/-- **Exact edge-connectivity threshold.** On at least two vertices, the largest natural
`k` for which a connected vertex-transitive simple graph is `k`-edge-connected is its
common degree. The statement uses Mathlib's arbitrary edge-deletion predicate.

Source: W. Mader (not read; unverified); Burgess, Luther and Pike, [Thm. 1, p. 2](https://arxiv.org/pdf/2207.07536v3#page=2). -/
public theorem mader [Nontrivial V] (conn : G.Connected) (vt : G.IsVertexTransitive)
    (v : V) (k : ℕ) : G.IsEdgeConnected k ↔ k ≤ G.degree v := by
  classical
  constructor
  · intro h; exact ((G.whitney_connectivity_inequalities k).2 h).trans (G.minDegree_le_degree v)
  · intro le
    exact (edgeConnected_iff_cuts G k).mpr (fun S shore => le.trans (mader_cut G conn vt v shore))
end Degree

section Certificates
variable [DecidableRel G.Adj]

/-- **Computable enumeration gives the actual graph cut.** Orient a crossing pair from its
unique endpoint in the shore, enumerate the neighbors of that endpoint outside, then forget the
direction. This enumeration can be computed directly from decidable adjacency and agrees with
`ConstrainedForest.cutEdges`. No parallel copies are created by orienting from the shore, and
pairs of nonadjacent vertices are not counted.

Source: Burgess, Luther and Pike, [§1, p. 2; Lemma 3, p. 5](https://arxiv.org/pdf/2207.07536v3#page=5); finite simple graph enumeration and certificate interpretation. -/
public theorem boundary_eq (S : Finset V) :
    (S.biUnion fun x => (G.neighborFinset x \ S).image fun y => s(x, y)) = cutEdges G S :=
  rows_eq G S

/-- **Singletons are minimum shores.** In a finite connected vertex-transitive graph on at least
two vertices, deleting the edges incident with any specified vertex gives a failure witness of
exactly its degree, and no nontrivial shore has fewer crossing edges. The nontriviality condition
is essential: on a single vertex edge deletion cannot separate two vertices.

Source: W. Mader (not read; unverified); Burgess, Luther and Pike, [Thm. 1, p. 2](https://arxiv.org/pdf/2207.07536v3#page=2). -/
public theorem singleton_minimum [Nontrivial V] (conn : G.Connected) (vt :
    G.IsVertexTransitive) (v : V) : MinimumShore G {v} ∧ (cutEdges G {v}).card = G.degree v := by
  refine ⟨⟨shore_single v, ?_⟩, cut_single G v⟩
  intro S s; rw [cut_single]; exact mader_cut G conn vt v s

omit [DecidableEq V] in
/-- **The local deletion threshold between any two distinct vertices.** In a finite connected
vertex-transitive graph, even after fixing both terminals, the exact value is their common
degree. The upper witness is obtained by isolating the first terminal, regardless of which
second terminal was chosen.

Source: Burgess, Luther and Pike, [Thm. 1, p. 2](https://arxiv.org/pdf/2207.07536v3#page=2); fixed-terminal consequence. -/
public theorem mader_pair (conn : G.Connected) (vt : G.IsVertexTransitive) {s t : V} (ne :
    s ≠ t) (k : ℕ) : G.IsEdgeReachable k s t ↔ k ≤ G.degree s := by
  classical
  let _ : Nontrivial V := ⟨⟨s, t, ne⟩⟩
  constructor
  · intro h; by_contra! large
    have small : (↑(cutEdges G {s}) : Set (Sym2 V)).encard < (k : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, cut_single]; exact_mod_cast large
    exact no_cross G {s} (mem_singleton_self s) (by simpa using ne.symm) (h small)
  · intro le; exact (mader G conn vt s k).mpr le s t

/-- **All edge-deletion failures up to the degree bound.** In a finite connected vertex-transitive
graph of degree `d`, among arbitrary finite sets of unordered vertex pairs of size at most `d`,
precisely the full boundaries of minimum shores separate vertices. In particular, an optimal
failure contains no redundant pair or nonedge. It need not isolate a single vertex.

Source: Burgess, Luther and Pike, [Thm. 1, p. 2; minimum shores, p. 5](https://arxiv.org/pdf/2207.07536v3#page=5); finite equality-case certificate. -/
public theorem failure_iff_boundary (conn : G.Connected) (vt : G.IsVertexTransitive) (v : V) (D :
    Finset (Sym2 V)) (limit : D.card ≤ G.degree v) :
    ¬(G.deleteEdges (D : Set (Sym2 V))).Preconnected ↔ ∃ S : Finset V, MinimumShore G S ∧
      cutEdges G S = D ∧ D.card = G.degree v := by
  classical
  constructor
  · intro no; obtain ⟨x, y, bad⟩ : ∃ x y, ¬(G.deleteEdges (D : Set (Sym2 V))).Reachable x y := by
      simpa [Preconnected] using no
    obtain ⟨S, shore, sub⟩ := of_disconnected G bad; have least := mader_cut G conn vt v shore
    have subset : cutEdges G S ⊆ D := sub
    have eq := eq_of_subset_of_card_le subset (limit.trans least)
    have val := le_antisymm limit (eq ▸ least)
    refine ⟨S, ⟨shore, ?_⟩, eq, val⟩; intro B b; rw [eq, val]; exact mader_cut G conn vt v b
  · rintro ⟨S, ⟨⟨⟨x, xm⟩, ⟨y, ym⟩⟩, _⟩, rfl, _⟩ pc; exact no_cross G S xm (mem_compl.mp ym) (pc x y)

/-- **Enumerate cut boundaries of a specified size.** Enumerate nontrivial shores attaining
that size, return their unordered edge sets and remove repeats (in particular the duplicate
from complementary shores). Each cut is enumerated from decidable adjacency as in `boundary_eq`.
The search is exhaustive, not a polynomial-time min-cut algorithm.

Source: Burgess, Luther and Pike, [Thm. 1, p. 2; shore minimization, p. 5](https://arxiv.org/pdf/2207.07536v3#page=5); exhaustive finite evaluator. -/
@[expose] public def minimumFailures (d : ℕ) : Finset (Finset (Sym2 V)) :=
  let cut := fun S : Finset V => S.biUnion fun x => (G.neighborFinset x \ S).image fun y => s(x, y)
  let shores := (univ : Finset V).powerset.filter fun S =>
    S.Nonempty ∧ Sᶜ.Nonempty ∧ (cut S).card = d
  shores.image cut

/-- **Exact specification of the minimum-failure search.** In a connected vertex-transitive
graph, a deletion set occurs in the output precisely when it disconnects the graph using at
most the common degree many unordered pairs. Thus no witness can be smaller than the degree.

Source: Burgess, Luther and Pike, [Thm. 1, p. 2](https://arxiv.org/pdf/2207.07536v3#page=2); exact finite enumeration derived here. -/
public theorem mem_minimumFailures (conn : G.Connected) (vt : G.IsVertexTransitive) (v : V) (D :
    Finset (Sym2 V)) : D ∈ minimumFailures G (G.degree v) ↔ D.card ≤ G.degree v ∧
      ¬(G.deleteEdges (D : Set (Sym2 V))).Preconnected := by
  constructor
  · intro m
    obtain ⟨S, sm, rfl⟩ := mem_image.mp m
    obtain ⟨_, s, t, val⟩ := mem_filter.mp sm; refine ⟨val.le, ?_⟩
    rw [boundary_eq]
    obtain ⟨x, xm⟩ := s
    obtain ⟨y, ym⟩ := t; exact fun pc => no_cross G S xm (mem_compl.mp ym) (pc x y)
  · rintro ⟨limit, bad⟩; obtain ⟨S, h, eq, val⟩ := (failure_iff_boundary G conn vt v D limit).mp bad
    have found := (boundary_eq G S).trans eq
    exact mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h.1.1, h.1.2,
      (congrArg card found).trans val⟩, found⟩
end Certificates

end SimpleGraph.TransitiveEdgeConnectivity
