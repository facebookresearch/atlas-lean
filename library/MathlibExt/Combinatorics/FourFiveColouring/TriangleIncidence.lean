/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.FiniteNibble
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Incidences of a triangle at the anchors of a pair or triple

The support vertices of a gadget are original graph edges and vertex-colour copies. An anchor
is instead an original graph vertex. Counts of arms at an anchor are obtained by fixing a
neighbour or a colour; neither count assumes an original vertex is covered at most once.
-/

@[expose] public section

namespace FourFiveColouring

namespace TriangleIncidence

open Finset

/-- **Incidence data for triangular labels.** Each label $e$ has a three-element vertex set $V_e$,
an assignment $c_e(x,y)$ of colours to ordered pairs, and a set $P_e$ of vertex-colour copies.
Whenever $x,y\in V_e$ are distinct, $(x,c_e(x,y))\in P_e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Chart (E V C : Type*) where
  /-- **Vertex carrier of a triangular label.** The carrier $V_e$ is the set of the three original
  graph vertices belonging to the label $e$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  verts : E → Finset V
  /-- **Edge assignment of a triangular label.** The colour $c_e(x,y)$ is consulted for distinct
  $x,y$ in the triangle of $e$; the assignment is defined on all ordered pairs.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  colour : E → V → V → C
  /-- **Copy coordinates of a triangular label.** For every two distinct vertices $x,y\in V_e$,
  the finite set $P_e$ must contain the endpoint-colour pair $(x,c_e(x,y))$. It may also contain
  other vertex-colour pairs.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  copies : E → Finset (V × C)
  /-- **Size of a triangle carrier.** For every triangular label $e$, its original vertex carrier
  satisfies $|V_e|=3$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  tri : ∀ e, (verts e).card = 3
  /-- **Endpoint-colour incidence.** If $x$ and $y$ are distinct vertices in the carrier of $e$,
  then $(x,c_e(x,y))$ is one of its copy coordinates.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  uses : ∀ e x, x ∈ verts e → ∀ v ∈ verts e, x ≠ v → (x,colour e x v) ∈ copies e

/-- **Support of a triangle in the matching hypergraph.** For label $e$ with carrier $V_e$ and
copy set $P_e$, the support is the disjoint union $\binom{V_e}{2}\sqcup P_e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def Chart.support {E V C : Type*} (G : Chart E V C) (e : E) : Finset (Finset V ⊕ (V × C)) :=
  ((G.verts e).powersetCard 2).disjSum (G.copies e)

/-- **Owners of a graph edge.** From the family $H$ select labels whose carriers contain both $u$
and $v$ if $u\ne v$; for $u=v$ take the empty set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def Chart.edge {E V C : Type*} [DecidableEq V] (G : Chart E V C) (H : Finset E) (u v : V) :=
  H.filter fun e => u ≠ v ∧ u ∈ G.verts e ∧ v ∈ G.verts e

/-- **Owners with a fixed edge colour.** Among the labels of $H$ owning the edge $xu$, select
exactly those assigning colour $i$ in the orientation from $x$ to $u$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def Chart.arm {E V C : Type*} [DecidableEq V] [DecidableEq C] (G : Chart E V C)
    (H : Finset E) (x u : V) (i : C) := (G.edge H x u).filter fun e => G.colour e x u = i

/-- **Capacity of support coordinates.** A finite family $H$ has capacity $D$ when each support
coordinate belongs to at most $D$ labels in $H$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def Chart.Cap {E V C : Type*} [DecidableEq V] [DecidableEq C] (G : Chart E V C)
    (H : Finset E) (D : ℕ) : Prop := ∀ z, (H.filter fun e => z ∈ G.support e).card ≤ D

/-- **Capacity of a matching.** If the supports of distinct labels in $H$ are disjoint, each
coordinate belongs to at most one of those labels.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem Chart.cap_matching {E V C : Type*} [DecidableEq V] [DecidableEq C] (G : Chart E V C)
    (H : Finset E) (h : FiniteNibble.Matching G.support H) : G.Cap H 1 := by
  intro z
  refine card_le_one.mpr fun e he f hf => ?_
  by_contra hne
  obtain ⟨he,hz⟩ := mem_filter.mp he
  obtain ⟨hf,hz'⟩ := mem_filter.mp hf
  exact disjoint_left.mp (h e he f hf hne) hz hz'

/- A subfamily inherits the support capacity of the original family. -/
private theorem Chart.cap_mono {E V C : Type*} [DecidableEq V] [DecidableEq C] (G : Chart E V C)
    {A H : Finset E} (hA : A ⊆ H) {d : ℕ} (hc : G.Cap H d) : G.Cap A d :=
  fun z => (card_le_card (filter_subset_filter _ hA)).trans (hc z)

/-- **Owner count at a fixed edge.** If the family $H$ has support capacity $D$, the number of its
labels owning any fixed edge $uv$ is at most $D$; the diagonal count is zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem Chart.edge_le {E V C : Type*} [DecidableEq V] [DecidableEq C] (G : Chart E V C)
    (H : Finset E) {D : ℕ} (h : G.Cap H D) (u v : V) : (G.edge H u v).card ≤ D := by
  refine (card_le_card (t := H.filter (fun e => Sum.inl ({u,v} : Finset V) ∈ G.support e)) ?_).trans
    (h _)
  intro e he
  obtain ⟨he,huv,hu,hv⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,inl_mem_disjSum.mpr (mem_powersetCard.mpr
    ⟨by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hu hv,card_pair huv⟩)⟩

/- Summing an arm over colours with its neighbour fixed recovers the graph-edge owner count. -/
private theorem Chart.sum_arm_colours {E V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    (G : Chart E V C) (H : Finset E) (x u : V) :
    (∑ i, (G.arm H x u i).card) = (G.edge H x u).card := by
  simpa [Chart.arm] using sum_card_fiberwise_eq_card_filter (G.edge H x u) univ
    (fun e => G.colour e x u)

private def neighbours {E V C : Type*} [DecidableEq V] (G : Chart E V C) (e : E) (x : V) :=
  if x ∈ G.verts e then (G.verts e).erase x else ∅

private theorem mem_neighbours {E V C : Type*} [DecidableEq V] {G : Chart E V C} {e : E} {x u : V} :
    u ∈ neighbours G e x ↔ x ≠ u ∧ x ∈ G.verts e ∧ u ∈ G.verts e := by
  by_cases hx : x ∈ G.verts e <;> simp [neighbours,hx,ne_comm]

private theorem size_neighbours {E V C : Type*} [DecidableEq V] (G : Chart E V C) (e : E) (x : V) :
    (neighbours G e x).card = if x ∈ G.verts e then 2 else 0 := by
  by_cases hx : x ∈ G.verts e <;> simp [neighbours,hx,card_erase_of_mem,G.tri]

private theorem degree_sum {E V C : Type*} [Fintype V] [DecidableEq V] (G : Chart E V C)
    (H : Finset E) (x : V) : (∑ u, (G.edge H x u).card) = ∑ e ∈ H, (neighbours G e x).card := by
  simp only [Chart.edge,card_filter, ← mem_neighbours]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by simp

/- At most two annotated arms per label start at a fixed anchor, without any degree assumption. -/
private theorem Chart.arm_total {E V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C]
    (G : Chart E V C) (H : Finset E) (x : V) : (∑ u, ∑ i, (G.arm H x u i).card) ≤ 2 * H.card := by
  simp_rw [G.sum_arm_colours]
  rw [degree_sum]
  calc
    _ ≤ ∑ _e ∈ H, 2 := sum_le_sum fun e _ => by rw [size_neighbours]; split <;> omega
    _ = _ := by simp [Nat.mul_comm]

/- A triangle label contributes precisely six ordered connector endpoints. -/
private theorem Chart.edge_total {E V C : Type*} [Fintype V] [DecidableEq V] (G : Chart E V C)
    (H : Finset E) : (∑ u, ∑ v, (G.edge H u v).card) = 6 * H.card := by
  simp_rw [degree_sum, size_neighbours]
  rw [sum_comm]
  simp [G.tri, Nat.mul_comm]

/-- **Arms at a fixed endpoint and colour.** In a finite vertex set, if $H$ has support capacity
$D$, then for a fixed vertex $x$ and colour $i$ the sum over all neighbours of the number of
labels giving that arm colour $i$ is at most $2D$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem Chart.arm_colour_le {E V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : Chart E V C) (H : Finset E) {D : ℕ} (hc : G.Cap H D) (x : V) (j : C) :
    (∑ u, (G.arm H x u j).card) ≤ 2 * D := by
  classical
  simp only [Chart.arm,Chart.edge,filter_filter,card_filter, ← mem_neighbours]
  rw [sum_comm]
  calc
    _ ≤ ∑ e ∈ H, if (x,j) ∈ G.copies e then 2 else 0 := by
      refine sum_le_sum fun e _ => ?_
      rw [sum_boole]
      by_cases hp : (x,j) ∈ G.copies e
      · rw [ite_eq_left hp]
        calc
          _ ≤ (neighbours G e x).card := card_le_card fun u hu => (mem_filter.mp hu).2.1
          _ ≤ _ := by rw [size_neighbours]; split <;> omega
      · rw [ite_eq_right hp]
        exact (card_eq_zero.mpr (filter_false_of_mem fun u _ h => by
          obtain ⟨hx,hm,hu⟩ := mem_neighbours.mp h.1
          exact hp (h.2 ▸ G.uses e x hm u hu hx))).le
    _ ≤ _ := by
      rw [← sum_filter, sum_const]
      have hh := hc (Sum.inr (x,j))
      simp only [Chart.support,inr_mem_disjSum] at hh
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm 2 D] using Nat.mul_le_mul_right 2 hh

end TriangleIncidence

attribute [inherit_doc TriangleIncidence.Chart.arm] TriangleIncidence.Chart.arm.eq_1
attribute [inherit_doc TriangleIncidence.Chart.edge] TriangleIncidence.Chart.edge.eq_1
attribute [inherit_doc TriangleIncidence.Chart.support] TriangleIncidence.Chart.support.eq_1

end FourFiveColouring
