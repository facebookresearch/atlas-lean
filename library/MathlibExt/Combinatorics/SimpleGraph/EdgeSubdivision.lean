/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Subdividing edges of a simple graph

Subdividing an edge $uv$ of a graph deletes it, adds a new vertex $z$ and adds the edges $uz$ and
$zv$. `SimpleGraph.IsSubdivisionStep S S' ι` says that `S'` arises from `S` in this way, with `ι`
sending each vertex of `S` to the corresponding vertex of `S'`, and
`SimpleGraph.IsSubdivision T S φ` says that `S` arises from `T` by finitely many such steps, with
`φ` sending each vertex of `T` to the vertex of `S` it becomes. The vertices of `S` outside the
image of `φ` are the vertices created by the steps.

## Main results

* `SimpleGraph.IsSubdivision.encard_neighborSet_apply`: the vertices of `T` keep their degrees.
* `SimpleGraph.IsSubdivision.encard_neighborSet_of_notMem_range`: the created vertices have
  degree $2$.
* `SimpleGraph.IsSubdivision.isTree_iff`: on a finite vertex set, `S` is a tree exactly when `T`
  is.
* `SimpleGraph.IsTree.exists_isSubdivision`: suppressing the vertices of degree $2$ of a finite
  tree gives a tree without vertices of degree $2$ from which it arises by subdividing edges.

## Implementation notes

Degrees are the cardinalities `Set.encard` of neighbour sets. The number of edges of a subdivided
graph is computed from the sum of the degrees (`SimpleGraph.sum_degrees_eq_twice_card_edges`), and
trees are recognized by `SimpleGraph.isTree_iff_connected_and_card`. The vertex types of a graph
and of the graphs it is subdivided into lie in one universe, as the inductive predicate
`SimpleGraph.IsSubdivision` requires.

## References

* [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*
  (Definition 2.2)][hendriksen2017treebased]
-/

@[expose] public section

universe u

namespace SimpleGraph

variable {V V' : Type*}

/-- **Subdividing one edge of a graph.** The graph $S'$ on a vertex set $V'$ arises from the graph
$S$ on a vertex set $V$ by subdividing one edge, with the map $\iota : V \to V'$ sending each vertex
of $S$ to the corresponding vertex of $S'$, when $\iota$ is injective and, for some edge $uv$ of
$S$ and some vertex $z \in V'$,

* the values of $\iota$ are exactly the vertices other than $z$;
* for vertices $a, b$ of $S$, the vertices $\iota(a)$ and $\iota(b)$ are adjacent in $S'$ exactly
  when $a$ and $b$ are adjacent in $S$ and $\{a, b\} \ne \{u, v\}$;
* the neighbours of $z$ in $S'$ are exactly $\iota(u)$ and $\iota(v)$.

Up to renaming the vertices by $\iota$, $S'$ is obtained from $S$ by deleting the edge $uv$, adding
the new vertex $z$ and adding the edges $uz$ and $zv$.

Source: introduced here, for the subdivision of an edge in [M. Hendriksen, *Tree-Based Unrooted
Nonbinary Phylogenetic Networks* (Definition 2.2, p. 3)][hendriksen2017treebased], which is
defined there for unrooted phylogenetic networks and calls the new vertex an attachment point. -/
def IsSubdivisionStep (S : SimpleGraph V) (S' : SimpleGraph V') (ι : V → V') : Prop :=
  Function.Injective ι ∧ ∃ u v z, S.Adj u v ∧ (∀ x, x ∈ Set.range ι ↔ x ≠ z) ∧
    (∀ a b, S'.Adj (ι a) (ι b) ↔ S.Adj a b ∧ s(a, b) ≠ s(u, v)) ∧
    ∀ a, S'.Adj z (ι a) ↔ a = u ∨ a = v

/-- **Subdividing edges of a graph.** The graph $S$ on a vertex set $V$ arises from the graph $T$
on a vertex set $W$ by subdividing edges, with the map $\varphi : W \to V$ sending each vertex of
$T$ to the vertex of $S$ it becomes, when either $S = T$ and $\varphi$ is the identity, or, for
some graph $S_0$ on a vertex set $V_0$ that arises from $T$ by subdividing edges with a map
$\varphi_0 : W \to V_0$, the graph $S$ arises from $S_0$ by subdividing one edge with a map
$\iota : V_0 \to V$ and $\varphi = \iota \circ \varphi_0$. Subdividing one edge $uv$ deletes it,
adds a new vertex $z$ and adds the edges $uz$ and $zv$, up to renaming the vertices by $\iota$
(which is injective and misses only $z$). In other words, $S$ arises from $T$ by finitely many
single subdivisions, possibly of edges created by earlier ones.

Source: introduced here, for the subdivision of edges in [M. Hendriksen, *Tree-Based Unrooted
Nonbinary Phylogenetic Networks* (Definition 2.2, p. 3)][hendriksen2017treebased], which is
defined there for unrooted phylogenetic networks. -/
inductive IsSubdivision {W : Type u} (T : SimpleGraph W) :
    {V : Type u} → SimpleGraph V → (W → V) → Prop
  /-- The graph `T` arises from itself by subdividing no edge. -/
  | refl : IsSubdivision T T id
  /-- Subdividing one more edge. -/
  | step {V V' : Type u} {S : SimpleGraph V} {S' : SimpleGraph V'} {φ : W → V} {ι : V → V'} :
      IsSubdivision T S φ → IsSubdivisionStep S S' ι → IsSubdivision T S' (ι ∘ φ)

namespace IsSubdivisionStep

variable {S : SimpleGraph V} {S' : SimpleGraph V'} {ι : V → V'}

section Data

variable {u v : V} {z : V'} (hinj : Function.Injective ι) (huv : S.Adj u v)
  (hrange : ∀ x, x ∈ Set.range ι ↔ x ≠ z)
  (hadj : ∀ a b, S'.Adj (ι a) (ι b) ↔ S.Adj a b ∧ s(a, b) ≠ s(u, v))
  (hz : ∀ a, S'.Adj z (ι a) ↔ a = u ∨ a = v)
include hinj huv hrange hadj hz

private lemma neighborSet_of_ne {a : V} (hau : a ≠ u) (hav : a ≠ v) :
    S'.neighborSet (ι a) = ι '' S.neighborSet a := by
  ext x
  by_cases hx : x = z
  · subst hx
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro h
      exact absurd ((hz a).mp h.symm) (by tauto)
    · rintro ⟨b, -, hb⟩
      exact absurd ((hrange _).mp ⟨b, hb⟩) (not_not.mpr rfl)
  · obtain ⟨b, rfl⟩ := (hrange x).mpr hx
    simp only [mem_neighborSet, Set.mem_image, hinj.eq_iff, exists_eq_right, hadj]
    refine ⟨fun h => h.1, fun h => ⟨h, fun he => ?_⟩⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hau rfl
    · exact hav rfl

private lemma neighborSet_left :
    S'.neighborSet (ι u) = insert z (ι '' (S.neighborSet u \ {v})) := by
  ext x
  by_cases hx : x = z
  · subst hx
    simp only [mem_neighborSet, Set.mem_insert_iff, true_or, iff_true]
    exact ((hz u).mpr (Or.inl rfl)).symm
  · obtain ⟨b, rfl⟩ := (hrange x).mpr hx
    simp only [mem_neighborSet, Set.mem_insert_iff, hx, false_or, Set.mem_image,
      Set.mem_sdiff, Set.mem_singleton_iff, hinj.eq_iff, exists_eq_right, hadj]
    refine and_congr_right fun _ => ⟨fun h hb => h (hb ▸ rfl), fun h he => h ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd rfl huv.ne

private lemma encard_neighborSet_left :
    (S'.neighborSet (ι u)).encard = (S.neighborSet u).encard := by
  rw [neighborSet_left hinj huv hrange hadj hz, Set.encard_insert_of_notMem, hinj.encard_image,
    Set.encard_sdiff_singleton_add_one huv]
  rintro ⟨b, -, hb⟩
  exact (hrange _).mp ⟨b, hb⟩ rfl

omit huv hadj in
private lemma neighborSet_center : S'.neighborSet z = {ι u, ι v} := by
  ext x
  by_cases hx : x = z
  · subst hx
    simp only [mem_neighborSet, SimpleGraph.irrefl, Set.mem_insert_iff, Set.mem_singleton_iff,
      false_iff, not_or]
    exact ⟨fun h => (hrange _).mp ⟨u, h.symm⟩ rfl, fun h => (hrange _).mp ⟨v, h.symm⟩ rfl⟩
  · obtain ⟨b, rfl⟩ := (hrange x).mpr hx
    simp only [mem_neighborSet, hz, Set.mem_insert_iff, Set.mem_singleton_iff, hinj.eq_iff]

end Data

/-- Subdividing one edge keeps the degrees of the old vertices. -/
private theorem encard_neighborSet_apply' (h : IsSubdivisionStep S S' ι) (a : V) :
    (S'.neighborSet (ι a)).encard = (S.neighborSet a).encard := by
  obtain ⟨hinj, u, v, z, huv, hrange, hadj, hz⟩ := h
  by_cases hau : a = u
  · subst hau
    exact encard_neighborSet_left hinj huv hrange hadj hz
  by_cases hav : a = v
  · subst hav
    refine encard_neighborSet_left (u := a) (v := u) hinj huv.symm hrange (fun c d => ?_)
      (fun c => (hz c).trans or_comm)
    rw [hadj, Sym2.eq_swap (a := a) (b := u)]
  rw [neighborSet_of_ne hinj huv hrange hadj hz hau hav, hinj.encard_image]

/-- The vertex created by subdividing one edge has degree `2`. -/
private theorem encard_neighborSet_of_notMem_range' (h : IsSubdivisionStep S S' ι) {x : V'}
    (hx : x ∉ Set.range ι) : (S'.neighborSet x).encard = 2 := by
  obtain ⟨hinj, u, v, z, huv, hrange, hadj, hz⟩ := h
  obtain rfl : x = z := not_not.mp fun h => hx ((hrange x).mpr h)
  rw [neighborSet_center hinj hrange hz, Set.encard_pair (hinj.ne huv.ne)]


/-- `encard_neighborSet_apply'` for finite degrees. -/
private lemma degree_apply [Fintype V] [Fintype V'] [DecidableRel S.Adj] [DecidableRel S'.Adj]
    (h : IsSubdivisionStep S S' ι) (a : V) : S'.degree (ι a) = S.degree a := by
  have := h.encard_neighborSet_apply' a
  rw [encard_neighborSet, encard_neighborSet] at this
  exact_mod_cast this

/-- Subdividing one edge adds one vertex. -/
private lemma natCard_eq_add_one [Finite V'] (h : IsSubdivisionStep S S' ι) :
    Nat.card V' = Nat.card V + 1 := by
  obtain ⟨hinj, u, v, z, -, hrange, -, -⟩ := h
  have : Finite V := Finite.of_injective ι hinj
  have := Fintype.ofFinite V
  have hne : ∀ a, ι a ≠ z := fun a => (hrange _).mp ⟨a, rfl⟩
  rw [Nat.card_eq_fintype_card (α := V), ← Fintype.card_option, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (fun o : Option V => o.elim z ι) ⟨?_, ?_⟩)).symm
  · rintro (_ | a) (_ | b) hab
    · rfl
    · exact absurd hab.symm (hne b)
    · exact absurd hab (hne a)
    · exact congrArg some (hinj hab)
  · intro x
    by_cases hx : x = z
    · exact ⟨none, hx.symm⟩
    · obtain ⟨a, rfl⟩ := (hrange x).mpr hx
      exact ⟨some a, rfl⟩

/-- Subdividing one edge adds one edge. -/
private theorem ncard_edgeSet [Finite V'] (h : IsSubdivisionStep S S' ι) :
    S'.edgeSet.ncard = S.edgeSet.ncard + 1 := by
  classical
  have : Finite V := Finite.of_injective ι h.1
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  have hsum : ∑ x : V', S'.degree x = ∑ a : V, S.degree a + 2 := by
    obtain ⟨hinj, u, v, z, huv, hrange, hadj, hz⟩ := h
    have hne : ∀ a, ι a ≠ z := fun a => (hrange _).mp ⟨a, rfl⟩
    let e : Option V ≃ V' := Equiv.ofBijective (fun o : Option V => o.elim z ι) ⟨by
      rintro (_ | a) (_ | b) hab
      · rfl
      · exact absurd hab.symm (hne b)
      · exact absurd hab (hne a)
      · exact congrArg some (hinj hab), by
      intro x
      by_cases hx : x = z
      · exact ⟨none, hx.symm⟩
      · obtain ⟨a, rfl⟩ := (hrange x).mpr hx
        exact ⟨some a, rfl⟩⟩
    have hz2 : S'.degree z = 2 := by
      have := encard_neighborSet_of_notMem_range' ⟨hinj, u, v, z, huv, hrange, hadj, hz⟩
        (x := z) fun ⟨a, ha⟩ => hne a ha
      rw [encard_neighborSet] at this
      exact_mod_cast this
    rw [← e.sum_comp, Fintype.sum_option]
    change S'.degree z + ∑ a : V, S'.degree (ι a) = _
    rw [hz2, add_comm]
    exact congrArg (· + 2) (Finset.sum_congr rfl fun a _ =>
      degree_apply ⟨hinj, u, v, z, huv, hrange, hadj, hz⟩ a)
  have h1 := S'.sum_degrees_eq_twice_card_edges
  have h2 := S.sum_degrees_eq_twice_card_edges
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card]
  omega

/-- Subdividing one edge preserves and reflects connectedness. -/
private theorem connected_iff (h : IsSubdivisionStep S S' ι) : S.Connected ↔ S'.Connected := by
  classical
  obtain ⟨hinj, u, v, z, huv, hrange, hadj, hz⟩ := h
  -- reachability lifts along `ι`
  have hlift : ∀ a b, S.Reachable a b → S'.Reachable (ι a) (ι b) := by
    intro a b ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a c b hac _ ih =>
      refine Reachable.trans ?_ ih
      by_cases he : s(a, c) = s(u, v)
      · have h1 : S'.Adj z (ι a) := (hz a).mpr (by
          rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
        have h2 : S'.Adj z (ι c) := (hz c).mpr (by
          rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp)
        exact h1.symm.reachable.trans h2.reachable
      · exact ((hadj a c).mpr ⟨hac, he⟩).reachable
  -- projection back to `S`
  let proj : V' → V := fun x => if hx : x ∈ Set.range ι then hx.choose else u
  have hproj : ∀ a, proj (ι a) = a := fun a => by
    simp only [proj, Set.mem_range_self, dite_true]
    exact hinj (Set.mem_range_self a).choose_spec
  have hprojz : proj z = u := dite_eq_right fun hx => (hrange z).mp hx rfl
  have hstep : ∀ x y, S'.Adj x y → S.Reachable (proj x) (proj y) := by
    intro x y hxy
    by_cases hx : x = z
    · subst hx
      obtain ⟨b, rfl⟩ := (hrange y).mpr fun h => S'.irrefl (h ▸ hxy)
      rw [hprojz, hproj]
      rcases (hz b).mp hxy with rfl | rfl
      · rfl
      · exact huv.reachable
    · obtain ⟨a, rfl⟩ := (hrange x).mpr hx
      by_cases hy : y = z
      · subst hy
        rw [hprojz, hproj]
        rcases (hz a).mp hxy.symm with rfl | rfl
        · rfl
        · exact huv.symm.reachable
      · obtain ⟨b, rfl⟩ := (hrange y).mpr hy
        rw [hproj, hproj]
        exact ((hadj a b).mp hxy).1.reachable
  have hdown : ∀ x y, S'.Reachable x y → S.Reachable (proj x) (proj y) := by
    intro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (hstep _ _ hxy).trans ih
  constructor
  · intro hS
    rw [connected_iff_exists_forall_reachable]
    refine ⟨ι u, fun x => ?_⟩
    by_cases hx : x = z
    · subst hx
      exact ((hz u).mpr (Or.inl rfl)).symm.reachable
    · obtain ⟨a, rfl⟩ := (hrange x).mpr hx
      exact hlift u a (hS.preconnected u a)
  · intro hS'
    rw [connected_iff_exists_forall_reachable]
    refine ⟨u, fun a => ?_⟩
    have := hdown _ _ (hS'.preconnected (ι u) (ι a))
    rwa [hproj, hproj] at this

/-- Subdividing one edge of a graph on finitely many vertices preserves and reflects trees. -/
private theorem isTree_iff [Finite V'] (h : IsSubdivisionStep S S' ι) : S.IsTree ↔ S'.IsTree := by
  have : Finite V := Finite.of_injective ι h.1
  rw [isTree_iff_connected_and_card, isTree_iff_connected_and_card, h.connected_iff,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, h.ncard_edgeSet, h.natCard_eq_add_one]
  exact and_congr_right fun _ => by omega

end IsSubdivisionStep

namespace IsSubdivision

variable {W : Type u} {T : SimpleGraph W}

theorem injective {V : Type u} {S : SimpleGraph V} {φ : W → V} (h : IsSubdivision T S φ) :
    Function.Injective φ := by
  induction h with
  | refl => exact Function.injective_id
  | step _ hstep ih => exact hstep.1.comp ih

/-- **Subdividing edges keeps the degrees of the original vertices.** Let the graph $S$ on a vertex
set $V$ arise from the graph $T$ on a vertex set $W$ by subdividing edges, with $\varphi : W \to V$
sending each vertex of $T$ to the vertex of $S$ it becomes. Then every vertex $w$ of $T$ has as
many neighbours in $T$ as $\varphi(w)$ has in $S$, the two numbers being possibly infinite.
Subdividing edges means applying finitely many times the operation that deletes an edge $uv$, adds
a new vertex $z$ and adds the edges $uz$ and $zv$.

Source: derived here. -/
theorem encard_neighborSet_apply {V : Type u} {S : SimpleGraph V} {φ : W → V}
    (h : IsSubdivision T S φ) (w : W) :
    (S.neighborSet (φ w)).encard = (T.neighborSet w).encard := by
  induction h with
  | refl => rfl
  | step _ hstep ih => exact (hstep.encard_neighborSet_apply' _).trans ih

/-- **Subdividing edges creates vertices of degree two.** Let the graph $S$ on a vertex set $V$
arise from the graph $T$ on a vertex set $W$ by subdividing edges, with $\varphi : W \to V$
sending each vertex of $T$ to the vertex of $S$ it becomes. Then every vertex of $S$ that is not a
value of $\varphi$ has exactly two neighbours in $S$. Subdividing edges means applying finitely many
times the operation that deletes an edge $uv$, adds a new vertex $z$ and adds the edges $uz$ and
$zv$.

Source: derived here. -/
theorem encard_neighborSet_of_notMem_range {V : Type u} {S : SimpleGraph V} {φ : W → V}
    (h : IsSubdivision T S φ) {x : V} (hx : x ∉ Set.range φ) : (S.neighborSet x).encard = 2 := by
  induction h with
  | refl => exact absurd ⟨x, rfl⟩ hx
  | @step V V' S S' φ ι _ hstep ih =>
    by_cases hι : x ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hι
      rw [hstep.encard_neighborSet_apply']
      exact ih fun ⟨w, hw⟩ => hx ⟨w, by simp [hw]⟩
    · exact hstep.encard_neighborSet_of_notMem_range' hι

/-- `isTree_iff` with the finiteness of the vertex set as a hypothesis, for the induction. -/
private lemma isTree_iff_aux {V : Type u} {S : SimpleGraph V} {φ : W → V}
    (h : IsSubdivision T S φ) : Finite V → (T.IsTree ↔ S.IsTree) := by
  induction h with
  | refl => exact fun _ => Iff.rfl
  | @step V V' S S' φ ι _ hstep ih =>
    intro _
    have : Finite V := Finite.of_injective ι hstep.1
    exact (ih this).trans hstep.isTree_iff

/-- **Subdividing edges preserves and reflects trees.** Let the graph $S$ on a finite vertex set
$V$ arise from the graph $T$ on a vertex set $W$ by subdividing edges, with a map $W \to V$ sending
each vertex of $T$ to the vertex of $S$ it becomes. Then $S$ is a tree exactly when $T$ is a tree.
Subdividing edges means applying finitely many times the operation that deletes an edge $uv$, adds
a new vertex $z$ and adds the edges $uz$ and $zv$.

Source: derived here. -/
theorem isTree_iff {V : Type u} [Finite V] {S : SimpleGraph V} {φ : W → V}
    (h : IsSubdivision T S φ) : T.IsTree ↔ S.IsTree :=
  h.isTree_iff_aux ‹_›

end IsSubdivision

/-- **Suppressing the vertices of degree two of a finite tree.** Let $S$ be a tree on a finite
vertex set $V$. Then there are a graph $T$ on a vertex set $W$ and a map $\varphi : W \to V$ such
that $S$ arises from $T$ by subdividing edges, with $\varphi$ sending each vertex of $T$ to the
vertex of $S$ it becomes, $T$ is a tree, no vertex of $T$ has degree $2$, and the values of
$\varphi$ are exactly the vertices of $S$ whose degree is not $2$. Subdividing edges means applying
finitely many times the operation that deletes an edge $uv$, adds a new vertex $z$ and adds the
edges $uz$ and $zv$; the degree of a vertex is the number of its neighbours.

Source: derived here. -/
theorem IsTree.exists_isSubdivision {V : Type u} [Finite V] {S : SimpleGraph V}
    (hS : S.IsTree) : ∃ (W : Type u) (T : SimpleGraph W) (φ : W → V), IsSubdivision T S φ ∧
      T.IsTree ∧ (∀ w, (T.neighborSet w).encard ≠ 2) ∧
      Set.range φ = {x | (S.neighborSet x).encard ≠ 2} := by
  suffices h : ∀ (n : ℕ) (V : Type u) [Finite V] (S : SimpleGraph V), S.IsTree →
      {x | (S.neighborSet x).encard = 2}.ncard = n →
      ∃ (W : Type u) (T : SimpleGraph W) (φ : W → V), IsSubdivision T S φ ∧
        Set.range φ = {x | (S.neighborSet x).encard ≠ 2} by
    obtain ⟨W, T, φ, hsub, hrange⟩ := h _ V S hS rfl
    refine ⟨W, T, φ, hsub, hsub.isTree_iff.mpr hS, fun w => ?_, hrange⟩
    rw [← hsub.encard_neighborSet_apply]
    exact (Set.ext_iff.mp hrange (φ w)).mp ⟨w, rfl⟩
  intro n
  induction n with
  | zero =>
    intro V _ S _ hn
    have hempty := (Set.ncard_eq_zero (Set.toFinite _)).mp hn
    refine ⟨V, S, id, .refl, ?_⟩
    ext x
    simp only [Set.range_id, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    intro hx
    exact (Set.eq_empty_iff_forall_notMem.mp hempty) x hx
  | succ n ih =>
    intro V _ S hS hn
    classical
    obtain ⟨z, hz⟩ : ∃ z, (S.neighborSet z).encard = 2 := by
      by_contra h
      simp only [not_exists] at h
      have : {x | (S.neighborSet x).encard = 2} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => h x hx
      rw [this, Set.ncard_empty] at hn
      exact absurd hn (by omega)
    obtain ⟨u, v, huv, hzuv⟩ := Set.encard_eq_two.mp hz
    have hzu : S.Adj z u := show u ∈ S.neighborSet z from hzuv ▸ Or.inl rfl
    have hzv : S.Adj z v := show v ∈ S.neighborSet z from hzuv ▸ Or.inr rfl
    have hu : u ≠ z := hzu.ne.symm
    have hv : v ≠ z := hzv.ne.symm
    -- no triangle in a tree, so `u` and `v` are not adjacent
    have hnuv : ¬ S.Adj u v := fun h =>
      hS.isAcyclic.cliqueFree_three {z, u, v} (is3Clique_triple_iff.mpr ⟨hzu, hzv, h⟩)
    -- suppress `z`: delete it and join `u` to `v`
    let S₀ : SimpleGraph {x // x ≠ z} :=
      SimpleGraph.fromRel fun a b => S.Adj a b ∨ (a.1 = u ∧ b.1 = v)
    have hstep : IsSubdivisionStep S₀ S Subtype.val := by
      refine ⟨Subtype.val_injective, ⟨u, hu⟩, ⟨v, hv⟩, z, ?_, fun x => ?_, fun a b => ?_,
        fun a => ?_⟩
      · rw [fromRel_adj]
        exact ⟨fun h => huv (congrArg Subtype.val h), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      · simp
      · rw [fromRel_adj]
        constructor
        · intro h
          refine ⟨⟨fun hab => h.ne (congrArg Subtype.val hab), Or.inl (Or.inl h)⟩, fun he => ?_⟩
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnuv h
          · exact hnuv h.symm
        · rintro ⟨⟨-, (h | ⟨ha, hb⟩) | (h | ⟨hb, ha⟩)⟩, he⟩
          · exact h
          · exact absurd (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)) he
          · exact h.symm
          · exact absurd (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)) he
      · have : S.Adj z a ↔ (a : V) ∈ ({u, v} : Set V) := by rw [← hzuv]; rfl
        rw [this]
        simp [Subtype.ext_iff]
    have hS₀ : S₀.IsTree := hstep.isTree_iff.mpr hS
    have hdeg : ∀ a : {x // x ≠ z},
        (S₀.neighborSet a).encard = (S.neighborSet a).encard := fun a =>
      (hstep.encard_neighborSet_apply' a).symm
    have hcount : {a : {x // x ≠ z} | (S₀.neighborSet a).encard = 2}.ncard = n := by
      have : {a : {x // x ≠ z} | (S₀.neighborSet a).encard = 2} =
          Subtype.val ⁻¹' ({x | (S.neighborSet x).encard = 2} \ {z}) := by
        ext a
        simp [hdeg, a.2]
      rw [this, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
        (by intro x hx; exact ⟨⟨x, hx.2⟩, rfl⟩), Set.ncard_sdiff_singleton_of_mem hz, hn,
        Nat.add_sub_cancel]
    obtain ⟨W, T, φ, hsub, hrange⟩ := ih _ S₀ hS₀ hcount
    refine ⟨W, T, Subtype.val ∘ φ, .step hsub hstep, ?_⟩
    ext x
    rw [Set.range_comp, hrange]
    simp only [Set.mem_image, Set.mem_ofPred_eq, hdeg, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨-, hx⟩
      exact hx
    · intro hx
      exact ⟨fun h => hx (h ▸ hz), hx⟩

end SimpleGraph
