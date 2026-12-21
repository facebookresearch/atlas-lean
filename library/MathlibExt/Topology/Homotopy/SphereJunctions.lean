/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Tactic

/-! # The incidence graph of a union of two-spheres -/

public noncomputable section

open Topology Set Function Metric
namespace PointGluedSpheres
local notation "S" => sphere (0:EuclideanSpace ℝ (Fin 3)) 1
/-- **A finite family of embedded two-spheres covering a space.**
For `n` indices, each `sheet i` is a continuous map from the unit sphere of $\mathbb R^3$
to `X` that is a topological embedding. The images of the sheets cover `X`, and the images of
two different sheets meet in at most one point. -/
structure Family (n : ℕ) (X : Type) [TopologicalSpace X] where
  /-- The `i`-th sphere, as a continuous map from the unit sphere of $\mathbb R^3$. -/
  sheet : Fin n → C(S, X)
  /-- Each sheet is a topological embedding. -/
  embedding : ∀ i, IsEmbedding (sheet i)
  /-- Every point of the space lies on some sheet. -/
  covers : ∀ x, ∃ i, x ∈ range (sheet i)
  /-- The images of two different sheets meet in at most one point. -/
  meet : ∀ i j, i ≠ j → (range (sheet i) ∩ range (sheet j)).Subsingleton

namespace Family
variable {n : ℕ} {X : Type} [TopologicalSpace X] (A : Family n X)

/-- **Junctions of a sphere family.**
The points of `X` that lie on at least two different sheets. -/
@[expose]
def Junction :=
  { x : X // ∃ i j : Fin n, i ≠ j ∧ x ∈ range (A.sheet i) ∧ x ∈ range (A.sheet j) }

/-- **Incidences of a sphere family.**
The pairs `(i, p)` of a sheet index `i` and a junction `p` lying on sheet `i`. -/
@[expose]
def Flag :=
  { ij : Fin n × A.Junction // ij.2.val ∈ range (A.sheet ij.1) }

-- An ordered pair of different sheets determines at most one junction.
private def pairOf (p : A.Junction) : Fin n × Fin n :=
  (p.property.choose, p.property.choose_spec.choose)

private lemma pair_prop (p : A.Junction) :
    (pairOf A p).1 ≠ (pairOf A p).2 ∧
      p.val ∈ range (A.sheet (pairOf A p).1) ∧ p.val ∈ range (A.sheet (pairOf A p).2) :=
  p.property.choose_spec.choose_spec

/-- A sphere family has finitely many junctions. -/
instance finiteJunction : Finite A.Junction :=
  Finite.of_injective (pairOf A)
    (by
      intro p q h; have hp := pair_prop A p; have hq := pair_prop A q; rw [← h] at hq
      exact Subtype.ext (A.meet _ _ hp.1 hp.2 hq.2))

/-- A sphere family has finitely many incidences. -/
instance finiteFlag : Finite A.Flag :=
  inferInstanceAs (Finite { ij : Fin n × A.Junction // ij.2.val ∈ range (A.sheet ij.1) })

/-- Junctions carry the discrete topology. -/
instance junctionTopology : TopologicalSpace A.Junction :=
  ⊥

/-- The topology on junctions is discrete. -/
instance junctionDiscrete : DiscreteTopology A.Junction :=
  ⟨rfl⟩

/-- Incidences carry the discrete topology. -/
instance flagTopology : TopologicalSpace A.Flag :=
  ⊥

/-- The topology on incidences is discrete. -/
instance flagDiscrete : DiscreteTopology A.Flag :=
  ⟨rfl⟩

private def adjacent : Fin n ⊕ A.Junction → Fin n ⊕ A.Junction → Prop
  | .inl i, .inr p | .inr p, .inl i => p.val ∈ range (A.sheet i)
  | _, _ => False

/-- **The sphere–junction incidence graph.**
The simple graph whose vertices are the sheet indices and the junctions, in which a sheet `i`
and a junction `p` are adjacent exactly when `p` lies on sheet `i`. No two sheets and no two
junctions are adjacent. -/
def graph : SimpleGraph (Fin n ⊕ A.Junction) where
  Adj := adjacent A
  symm := ⟨by rintro (i | p) (j | q) h <;> exact h⟩
  loopless := ⟨by rintro (i | p) h <;> exact h⟩

/-- **Adjacency in the incidence graph.**
A sheet `i` and a junction `p` are adjacent in `graph` exactly when `p` lies on sheet `i`. -/
lemma incident (i : Fin n) (p : A.Junction) :
    A.graph.Adj (.inl i) (.inr p) ↔ p.val ∈ range (A.sheet i) := by unfold graph; rfl

private def endpoints (e : A.Flag) : Sym2 (Fin n ⊕ A.Junction) :=
  s(.inl e.val.1, .inr e.val.2)

private lemma endpoints_inj : Injective (endpoints A) := by
  rintro ⟨⟨i, p⟩, _⟩ ⟨⟨j, q⟩, _⟩ h
  change s(Sum.inl i, Sum.inr p) = s(Sum.inl j, Sum.inr q) at h
  have eq : i = j ∧ p = q := by simpa [Sym2.eq_iff] using h
  exact Subtype.ext (Prod.ext eq.1 eq.2)

private lemma endpoints_onto (e : A.graph.edgeSet) :
    ∃ a : A.Flag, endpoints A a = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    rcases u with i | p <;> rcases v with j | q
    · exact False.elim he
    · exact ⟨⟨(i, q), he⟩, rfl⟩
    · exact ⟨⟨(j, p), he⟩, Sym2.eq_swap⟩
    · exact False.elim he

private def flagsEquiv : A.Flag ≃ A.graph.edgeSet :=
  Equiv.ofBijective (fun a ↦ ⟨endpoints A a, a.property⟩)
    ⟨fun _ _ e ↦ endpoints_inj A (congrArg Subtype.val e), fun e ↦ by
      obtain ⟨a, ha⟩ := endpoints_onto A e; exact ⟨a, Subtype.ext ha⟩⟩

/-- **The edges of the incidence graph are the incidences.**
The incidence graph has as many edges as the family has incidences. -/
lemma flags_count : Nat.card A.graph.edgeSet = Nat.card A.Flag :=
  Nat.card_congr (flagsEquiv A).symm

private lemma paths_meet {i j : Fin n} {x : X} (hi : x ∈ range (A.sheet i))
    (hj : x ∈ range (A.sheet j)) : A.graph.Reachable (.inl i) (.inl j) := by
  by_cases h : i = j
  · subst j; exact .refl _
  let p : A.Junction := ⟨x, i, j, h, hi, hj⟩
  exact
    ((A.incident i p).mpr hi).reachable.trans ((A.incident j p).mpr hj).reachable.symm

-- The union of the sheets reachable from a vertex is both closed and open:
-- its complement is the finite union of the other compact sphere images.
private def region (v : Fin n ⊕ A.Junction) : Set X :=
  ⋃ i : { i : Fin n // A.graph.Reachable v (.inl i) }, range (A.sheet i.val)

private lemma closed_region [T2Space X] (v : Fin n ⊕ A.Junction) : IsClosed (region A v) :=
  isClosed_iUnion_of_finite
    (fun i ↦ (isCompact_range (A.sheet i.val).continuous).isClosed)

private lemma closed_other [T2Space X] (v : Fin n ⊕ A.Junction) : IsClosed (region A v)ᶜ := by
  have eq :
    (region A v)ᶜ =
      ⋃ j : { i : Fin n // ¬A.graph.Reachable v (.inl i) }, range (A.sheet j.val) := by
    ext x; constructor
    · intro h; obtain ⟨i, hi⟩ := A.covers x; apply mem_iUnion.mpr
      exact ⟨⟨i, fun e ↦ h (mem_iUnion.mpr ⟨⟨i, e⟩, hi⟩)⟩, hi⟩
    · intro h; obtain ⟨⟨j, hj⟩, rj⟩ := mem_iUnion.mp h; intro k
      obtain ⟨⟨i, hi⟩, ri⟩ := mem_iUnion.mp k; exact hj (hi.trans (paths_meet A ri rj))
  rw [eq]
  exact
    isClosed_iUnion_of_finite
      (fun j ↦ (isCompact_range (A.sheet j.val).continuous).isClosed)

/-- **The incidence graph of a connected union of point-glued spheres.**

Let a connected Hausdorff space be the union of a finite indexed family of embedded
two-spheres. Suppose any two different spheres meet in at most one point. Form a bipartite
graph with a vertex for each sphere and one for each distinct point on two or more spheres.
Join a sphere vertex to a point vertex exactly when the sphere contains the point. This graph
is connected.

Source: Derived toward A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 21, printed p. 19. -/
lemma graph_connected [T2Space X] [ConnectedSpace X] : A.graph.Connected := by
  have nonemptyS : Nonempty S := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let z : S := nonemptyS.some
  have ss (i j : Fin n) : A.graph.Reachable (.inl i) (.inl j) := by
    have both : IsClopen (region A (.inl i)) :=
      ⟨closed_region A _, isClosed_compl_iff.mp (closed_other A _)⟩
    have uni : region A (.inl i) = univ :=
      both.eq_univ ⟨A.sheet i z, mem_iUnion.mpr ⟨⟨i, .refl _⟩, ⟨z, rfl⟩⟩⟩
    have mem : A.sheet j z ∈ region A (.inl i) := uni ▸ mem_univ _
    obtain ⟨⟨k, hk⟩, hit⟩ := mem_iUnion.mp mem
    exact hk.trans (paths_meet A hit ⟨z, rfl⟩)
  have rep (v : Fin n ⊕ A.Junction) : ∃ i : Fin n, A.graph.Reachable v (.inl i) := by
    rcases v with i | p
    · exact ⟨i, .refl _⟩
    · obtain ⟨i, _, _, hi, _⟩ := p.property
      exact ⟨i, ((A.incident i p).mpr hi).reachable.symm⟩
  have : Nonempty (Fin n) := ⟨(A.covers (Classical.arbitrary X)).choose⟩
  exact
    ⟨fun v w ↦ by
      obtain ⟨i, hi⟩ := rep v; obtain ⟨j, hj⟩ := rep w
      exact (hi.trans (ss i j)).trans hj.symm⟩

-- Compactness and Hausdorff separation give the topology of the original union.
private def joint : C(Fin n × S, X) :=
  ⟨fun z ↦ A.sheet z.1 z.2,
    continuous_prod_of_discrete_left.mpr (fun i ↦ (A.sheet i).continuous)⟩

private lemma jointQ [T2Space X] : IsQuotientMap (joint A) := by
  apply IsQuotientMap.of_surjective_continuous _ (joint A).continuous; intro x
  obtain ⟨i, s, rfl⟩ := A.covers x; exact ⟨(i, s), rfl⟩

/-- **The marked point of an incidence.**
For an incidence `(i, p)`, a chosen point of the unit sphere that sheet `i` sends to `p`. -/
def mark (a : A.Flag) : S :=
  a.property.choose

/-- **The marked point lies over its junction.**
Sheet `i` sends the marked point of an incidence `(i, p)` to `p`. -/
lemma at_mark (a : A.Flag) : A.sheet a.val.1 (A.mark a) = a.val.2.val :=
  a.property.choose_spec

/-- **Incidences on one sheet have distinct marks.**
Two incidences with the same sheet and the same marked point are equal. -/
lemma marks_distinct {a b : A.Flag} (h : a.val.1 = b.val.1) (e : A.mark a = A.mark b) :
    a = b := by
  apply Subtype.ext; apply Prod.ext h; apply Subtype.ext
  rw [← A.at_mark a, ← A.at_mark b, h, e]

/-- **Maps out of a Hausdorff union of the spheres.**
Let `X` be Hausdorff and let `g i` be continuous maps from the unit sphere to a space `Z` such
that any two incidences with the same junction have marked points with the same image under
their sheets' maps. Then there is a unique continuous map `u : X → Z` with
`u (sheet i y) = g i y` for every `i` and `y`. -/
lemma glue_maps [T2Space X] {Z : Type} [TopologicalSpace Z] (g : Fin n → C(S, Z))
    (h :
      ∀ a b : A.Flag, a.val.2 = b.val.2 → g a.val.1 (A.mark a) = g b.val.1 (A.mark b)) :
    ∃! u : C(X, Z), ∀ i y, u (A.sheet i y) = g i y := by
  let f : C(Fin n × S, Z) :=
    ⟨fun p ↦ g p.1 p.2, continuous_prod_of_discrete_left.mpr (fun i ↦ (g i).continuous)⟩
  have fac : FactorsThrough f (joint A) := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e; change A.sheet i s = A.sheet j t at e; by_cases eq : i = j
    · subst j; exact congrArg (g i) ((A.embedding i).injective e)
    · let p : A.Junction := ⟨A.sheet i s, i, j, eq, ⟨s, rfl⟩, ⟨t, e.symm⟩⟩
      let a : A.Flag := ⟨(i, p), s, rfl⟩; let b : A.Flag := ⟨(j, p), t, e.symm⟩
      have ha : A.mark a = s := (A.embedding i).injective (A.at_mark a)
      have hb : A.mark b = t := (A.embedding j).injective ((A.at_mark b).trans e)
      have k := h a b rfl; change g i (A.mark a) = g j (A.mark b) at k
      change g i s = g j t; simpa only [ha, hb] using k
  let u := (jointQ A).lift f fac
  have hu (i : Fin n) (z : S) : u (A.sheet i z) = g i z :=
    DFunLike.congr_fun ((jointQ A).lift_comp f fac) (i, z)
  refine ⟨u, hu, ?_⟩; intro v hv; apply ContinuousMap.ext; intro x
  obtain ⟨i, z, rfl⟩ := A.covers x; exact (hv i z).trans (hu i z).symm

/-- **The multiplicity of a junction.**
The number of sheets that contain the junction. -/
def multiplicity (p : A.Junction) : ℕ :=
  Nat.card { i : Fin n // p.val ∈ range (A.sheet i) }

/-- **Every junction lies on at least two sheets.**
The multiplicity of a junction is at least two. -/
lemma two_le_multiplicity (p : A.Junction) : 2 ≤ A.multiplicity p := by
  classical
  obtain ⟨i, j, ne, hi, hj⟩ := p.property
  let a : { i : Fin n // p.val ∈ range (A.sheet i) } := ⟨i, hi⟩
  let b : { i : Fin n // p.val ∈ range (A.sheet i) } := ⟨j, hj⟩
  have ab : a ≠ b := fun h ↦ ne (congrArg Subtype.val h)
  let _ : Nontrivial { i : Fin n // p.val ∈ range (A.sheet i) } := ⟨a, b, ab⟩
  change 1 < Nat.card { i : Fin n // p.val ∈ range (A.sheet i) }
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private def flagsByPoint :
    A.Flag ≃ Σ p : A.Junction, { i : Fin n // p.val ∈ range (A.sheet i) } where
  toFun a := ⟨a.val.2, a.val.1, a.property⟩
  invFun a := ⟨(a.2.val, a.1), a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Incidences counted by multiplicities.**
The number of incidences is the sum of the multiplicities of the junctions. -/
lemma count_flags [Fintype A.Junction] :
    Nat.card A.Flag = ∑ p : A.Junction, A.multiplicity p := by
  rw [Nat.card_congr (flagsByPoint A), Nat.card_sigma]; rfl

/-- **The cycle rank of the incidence graph.**
The number of incidences plus one, minus the number of sheets plus the number of junctions,
with truncated subtraction of natural numbers. -/
def cycleRank : ℕ :=
  Nat.card A.Flag + 1 - (n + Nat.card A.Junction)

private lemma tree_count {T : SimpleGraph (Fin n ⊕ A.Junction)} (hT : T.IsTree) :
    Nat.card T.edgeSet + 1 = n + Nat.card A.Junction := by
  simpa using (SimpleGraph.isTree_iff_connected_and_card.mp hT).2

private lemma sum_excess [Fintype A.Junction] :
    (∑ p : A.Junction, (A.multiplicity p - 1)) + Nat.card A.Junction = Nat.card A.Flag := by
  classical
  rw [count_flags, Nat.card_eq_fintype_card]
  calc
    _ = (∑ p : A.Junction, (A.multiplicity p - 1)) + ∑ _ : A.Junction, (1 : ℕ) := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
      have := A.two_le_multiplicity p; omega

/-- **The cycle rank from the multiplicities.**
The cycle rank equals $\sum_p (m_p-1)+1-n$, with truncated subtraction of natural numbers,
where $n$ is the number of sheets and $m_p$ is the multiplicity of the junction $p$. -/
lemma cycle_rank_eq [Fintype A.Junction] :
    A.cycleRank = (∑ p : A.Junction, (A.multiplicity p - 1)) + 1 - n := by
  have := sum_excess A; unfold cycleRank; omega

/-- **Edges outside a spanning tree.**
If a subgraph `T` of the incidence graph, on all of its vertices, is a tree, then the number
of edges of the incidence graph that are not edges of `T` is the cycle rank. -/
lemma omitted_edges (T : SimpleGraph (Fin n ⊕ A.Junction)) (hle : T ≤ A.graph)
    (ht : T.IsTree) : (A.graph.edgeSet \ T.edgeSet).ncard = A.cycleRank := by
  have inc : T.edgeSet ⊆ A.graph.edgeSet := SimpleGraph.edgeSet_mono hle
  have h := Set.ncard_sdiff_add_ncard_of_subset inc
  have t := tree_count A ht; have e := A.flags_count
  change
    (A.graph.edgeSet \ T.edgeSet).ncard + Nat.card T.edgeSet =
      Nat.card A.graph.edgeSet at h
  unfold cycleRank; omega

/-- **Extra incidence edges counted by the multiplicities of shared points.**

For a connected Hausdorff union of $n$ embedded two-spheres with pairwise intersections of at
most one point, the sphere–junction incidence graph has a spanning tree $T$ such that the
number of edges outside $T$, plus $n$, equals $1+\sum_p(m_p-1)$. The sum runs over distinct
shared points and $m_p$ is the number of spheres containing $p$.

Source: Derived toward A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 21, printed p. 19. -/
lemma spanning_tree_rank [T2Space X] [ConnectedSpace X] [Fintype A.Junction] :
    ∃ T : SimpleGraph (Fin n ⊕ A.Junction),
      T ≤ A.graph ∧
        T.IsTree ∧
          (A.graph.edgeSet \ T.edgeSet).ncard + n =
            (∑ p : A.Junction, (A.multiplicity p - 1)) + 1 := by
  obtain ⟨T, hle, ht⟩ := A.graph_connected.exists_isTree_le; refine ⟨T, hle, ht, ?_⟩
  have inc : T.edgeSet ⊆ A.graph.edgeSet := SimpleGraph.edgeSet_mono hle
  have h := Set.ncard_sdiff_add_ncard_of_subset inc
  change
    (A.graph.edgeSet \ T.edgeSet).ncard + Nat.card T.edgeSet =
      Nat.card A.graph.edgeSet at h
  have t := tree_count A ht; have e := A.flags_count; have sub := sum_excess A
  omega

/-- **Spheres meeting at one common point have a tree as incidence graph.**

If at least two embedded two-spheres cover a space, all contain the same point, and every two
meet in at most one point, their sphere–junction incidence graph is a tree. A point on three
or more spheres is represented by a single junction, not a separate vertex for each pair.

Source: Derived toward A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 21, printed p. 19. -/
lemma common_point_tree (x : X) (h : ∀ i, x ∈ range (A.sheet i)) (hn : 2 ≤ n) :
    A.graph.IsTree := by
  classical
  have singleton (p : A.Junction) : p.val = x := by
    obtain ⟨i, j, ne, hi, hj⟩ := p.property; exact A.meet i j ne ⟨hi, hj⟩ ⟨h i, h j⟩
  let i : Fin n := ⟨0, by omega⟩; let j : Fin n := ⟨1, by omega⟩
  let p : A.Junction :=
    ⟨x, i, j, by intro e; have := congrArg Fin.val e; contradiction, h i, h j⟩
  let _ : Unique A.Junction := ⟨⟨p⟩, fun a ↦ Subtype.ext (singleton a)⟩
  have conn : A.graph.Connected := by
    have atHub (v : Fin n ⊕ A.Junction) : A.graph.Reachable v (.inr p) := by
      rcases v with k | a
      · exact ((A.incident k p).mpr (h k)).reachable
      · exact (Subsingleton.elim a p) ▸ (SimpleGraph.Reachable.refl _)
    exact ⟨fun v w ↦ (atHub v).trans (atHub w).symm⟩
  apply SimpleGraph.isTree_iff_connected_and_card.mpr; refine ⟨conn, ?_⟩
  let e : A.Flag ≃ Fin n :=
    { toFun := fun a ↦ a.val.1, invFun := fun i ↦ ⟨(i, p), h i⟩,
      left_inv := fun a ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim ..)),
      right_inv := fun _ ↦ rfl }
  rw [A.flags_count, Nat.card_congr e]; simp

/-- **An incidence tree has cycle rank zero.**
If the incidence graph is a tree, its cycle rank is zero. -/
lemma cycle_rank_tree (h : A.graph.IsTree) : A.cycleRank = 0 := by
  rw [← A.omitted_edges A.graph le_rfl h]; simp

end Family
end PointGluedSpheres
