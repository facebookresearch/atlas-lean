/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Data.Fintype.Sum

/-!
# Simultaneous hypergraph profiles for functional dependencies

Given a family of hypergraphs on a common vertex set, put one new attribute in the schema for
each index. A relation realizes the family when a nontrivial dependency to an index attribute
holds exactly when the vertex part of its determinant meets every edge at that index. No
nontrivial dependency to a vertex attribute holds in the constructed relation.

## References

* [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and Discovery
  in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9)][blasius2021dependency].
-/

@[expose] public section

namespace Cslib.Databases.FDHypergraphProfile

variable {A I : Type*}

/-- **Attributes of the profile relation.** For a vertex set $A$ and an index set $I$, the
attributes are the vertices $a \in A$ together with one new attribute $x_i$ for each index
$i \in I$.

Source: [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and
Discovery in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9,
p. 21)][blasius2021dependency], which takes the schema $V \cup \{x_1, \dots, x_d\}$; indexing the
new attributes by an arbitrary set $I$ is derived here. -/
abbrev Attr (A I : Type*) := A ⊕ I

/-- **Values of the profile relation.** For a vertex set $A$ and an index set $I$, the values are
a zero value (an ordinary value, not a missing one), a tag for each pair $(i, E)$ of an index
$i \in I$ and a finite set $E \subseteq A$, and two further marks: one used at the index attributes
and one used at the vertices.

Source: derived here, as an encoding of the values $0$, $j$, $1$ and $\times$ of the construction in
[T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and Discovery in
Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9,
pp. 21–22)][blasius2021dependency]. -/
abbrev Value (A I : Type*) := Option ((I × Finset A) ⊕ Bool)

/-- **Rows of the profile relation.** For a vertex set $A$ and an index set $I$, a row assigns a
value (the zero value, an edge tag or one of the two marks) to every vertex $a \in A$ and to every
index attribute $x_i$, $i \in I$.

Source: defined here. -/
abbrev Row (A I : Type*) := Attr A I → Value A I

/-- **The zero row.** The row of the profile relation whose value at every attribute is the zero
value.

Source: [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and
Discovery in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9, the zero row,
p. 21)][blasius2021dependency], where this row is called $r_0$. -/
def zeroRow : Row A I := fun _ => none

/-- **Row of an edge.** For an index $i$ and a finite set $E$ of vertices, the row of the profile
relation that takes the tag of $(i, E)$ at every vertex of $E$, the index mark at $x_i$, and the
zero value at every other attribute.

Source: [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and
Discovery in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9, the edge rows,
p. 22)][blasius2021dependency], where the edges are numbered and the row $r_j$ of the edge $E_j$
takes the value $j$ on $E_j$; tagging by the pair $(i, E)$ is derived here. -/
def edgeRow [DecidableEq A] [DecidableEq I] (i : I) (E : Finset A) : Row A I
  | .inl a => if a ∈ E then some (.inl (i, E)) else none
  | .inr j => if j = i then some (.inr true) else none

/-- **Row of a vertex.** For a vertex $a$, the row of the profile relation that takes the vertex
mark at $a$ and the zero value at every other attribute.

Source: [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and
Discovery in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9, the vertex rows,
p. 22)][blasius2021dependency], where the row of a vertex $v$ is called $r_v$. -/
def bumpRow [DecidableEq A] (a : A) : Row A I
  | .inl b => if b = a then some (.inr false) else none
  | .inr _ => none

/-- **Profile relation of a family of hypergraphs.** Let $A$ and $I$ be finite sets and, for each
$i \in I$, let $H_i$ be a hypergraph on $A$, a finite set of finite subsets of $A$. The profile
relation is the finite set of rows made of the zero row, the row of each vertex $a \in A$ (the
vertex mark at $a$, zero elsewhere) and the row of each pair $(i, E)$ with $E \in H_i$ (the tag of
$(i, E)$ on $E$, the index mark at $x_i$, zero elsewhere).

Source: [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and
Discovery in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9 and Figure 4,
pp. 21–22)][blasius2021dependency]. -/
def relationOf [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) : Finset (Row A I) :=
  insert zeroRow ((Finset.univ.image bumpRow) ∪
    (Finset.univ.biUnion fun i => (H i).image (edgeRow i)))

/-- **The vertices of a determinant meet every edge.** For a family of hypergraphs $H_i$ on a
vertex set $A$, a set $X$ of attributes (vertices and index attributes) and an index $i$, the
vertices in $X$ meet every edge of $H_i$: every $E \in H_i$ contains a vertex that lies in $X$.

Source: defined here. -/
def Hits (H : I → Finset (Finset A)) (X : Finset (Attr A I)) (i : I) : Prop :=
  ∀ E ∈ H i, ∃ a ∈ E, Sum.inl a ∈ X

/-- **Profile of a determinant.** For a family of hypergraphs $H_i$ on a vertex set $A$ and a set
$X$ of attributes, the profile of $X$ is false at every vertex attribute, and holds at the index
attribute $x_i$ exactly when the vertices in $X$ meet every edge of $H_i$.

Source: defined here, after [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of
Dependency Detection and Discovery in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of
Lemma 9, pp. 22–23)][blasius2021dependency], where the minimal valid non-trivial dependencies of the
relation built there are the $T \to x_i$ with $T$ a minimal transversal of $H_i$. -/
def Profile (H : I → Finset (Finset A)) (X : Finset (Attr A I)) : Attr A I → Prop
  | .inl _ => False
  | .inr i => Hits H X i

private theorem edge_vertex_on [DecidableEq A] [DecidableEq I]
    {i : I} {E : Finset A} {a : A} (ha : a ∈ E) :
    edgeRow i E (.inl a) = some (.inl (i, E)) := ite_eq_left ha

private theorem zero_mem [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) : zeroRow ∈ relationOf H := Finset.mem_insert_self _ _

private theorem bump_mem [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) (a : A) : bumpRow a ∈ relationOf H :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem bumpRow (Finset.mem_univ a)))

private theorem edge_mem [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {i : I} {E : Finset A} (hE : E ∈ H i) :
    edgeRow i E ∈ relationOf H :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem (edgeRow i) hE⟩))

private theorem row_cases [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {t : Row A I} (ht : t ∈ relationOf H) :
    t = zeroRow ∨ (∃ a : A, t = bumpRow a) ∨ ∃ i : I, ∃ E ∈ H i, t = edgeRow i E := by
  simpa [relationOf, eq_comm] using ht

private theorem row_eq_of_tag [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {t : Row A I} (ht : t ∈ relationOf H)
    {i : I} {E : Finset A} {a : A} (h : t (.inl a) = some (.inl (i, E))) :
    t = edgeRow i E := by
  rcases row_cases ht with rfl | ⟨b, rfl⟩ | ⟨j, S, _, rfl⟩
  · cases h
  · by_cases hab : a = b <;> simp [bumpRow, hab] at h
  · by_cases ha : a ∈ S
    · obtain ⟨rfl, rfl⟩ : j = i ∧ S = E := by simpa [edgeRow, ha] using h
      rfl
    · simp [edgeRow, ha] at h

private theorem index_row_cases [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {t : Row A I} (ht : t ∈ relationOf H) (i : I) :
    (∃ E ∈ H i, t = edgeRow i E) ∨ t (.inr i) = none := by
  rcases row_cases ht with rfl | ⟨b, rfl⟩ | ⟨j, S, hS, rfl⟩
  · exact Or.inr rfl
  · exact Or.inr rfl
  · by_cases hj : i = j
    · subst j
      exact Or.inl ⟨S, hS, rfl⟩
    · exact Or.inr (ite_eq_right hj)

private theorem eq_of_agree_on_hit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {i : I} {E : Finset A}
    (hhit : Hits H X i) (hE : E ∈ H i) {t : Row A I} (ht : t ∈ relationOf H)
    (h : ∀ b ∈ X, edgeRow i E b = t b) : t = edgeRow i E := by
  obtain ⟨a, ha, haX⟩ := hhit E hE
  exact row_eq_of_tag ht ((h (.inl a) haX).symm.trans (edge_vertex_on ha))

private theorem holds_at_index_of_hits [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {i : I} (h : Hits H X i) :
    (⟨X, {Sum.inr i}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I)) := by
  intro t ht u hu hag b hb
  have he : b = Sum.inr i := Finset.mem_singleton.mp hb
  subst b
  have ht' := Finset.mem_coe.mp ht
  have hu' := Finset.mem_coe.mp hu
  rcases index_row_cases ht' i with ⟨E, hE, rfl⟩ | htn
  · exact congrArg (fun w : Row A I => w (.inr i)) (eq_of_agree_on_hit h hE hu' hag).symm
  · rcases index_row_cases hu' i with ⟨E, hE, rfl⟩ | hun
    · have heq := eq_of_agree_on_hit h hE ht' (fun b hb => (hag b hb).symm)
      exact congrArg (fun w : Row A I => w (.inr i)) heq
    · exact htn.trans hun.symm

private theorem hits_of_holds_at_index [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {i : I} (hi : Sum.inr i ∉ X)
    (h : (⟨X, {Sum.inr i}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I))) :
    Hits H X i := by
  intro E hE
  by_contra hmiss
  have hag : ∀ b ∈ X, zeroRow b = edgeRow i E b := by
    rintro (a | j) hb
    · exact (ite_eq_right fun ha => hmiss ⟨a, ha, hb⟩).symm
    · exact (ite_eq_right fun hji : j = i => hi (hji ▸ hb)).symm
  have he := h zeroRow (Finset.mem_coe.mpr (zero_mem H))
    (edgeRow i E) (Finset.mem_coe.mpr (edge_mem hE)) hag (.inr i) (Finset.mem_singleton_self _)
  simp [zeroRow, edgeRow] at he

private theorem not_holds_at_vertex [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {a : A} (ha : Sum.inl a ∉ X) :
    ¬ (⟨X, {Sum.inl a}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I)) := by
  intro h
  have hag : ∀ b ∈ X, zeroRow b = bumpRow a b := by
    rintro (b | j) hb
    · exact (ite_eq_right fun hba : b = a => ha (hba ▸ hb)).symm
    · rfl
  have he := h zeroRow (Finset.mem_coe.mpr (zero_mem H))
    (bumpRow a) (Finset.mem_coe.mpr (bump_mem H a)) hag (.inl a) (Finset.mem_singleton_self _)
  simp [zeroRow, bumpRow] at he

/-- **Functional dependencies of the profile relation.** Let $A$ and $I$ be finite sets and, for
each $i \in I$, let $H_i$ be a hypergraph on $A$. Take the profile relation over the attributes
$A \cup \{x_i : i \in I\}$: an all-zero row, for each vertex $a$ a row that differs from it only
at $a$, and for each edge $E$ of each $H_i$ a row with a tag of its own on $E$, a mark at $x_i$ and
zeros elsewhere. For every set $X$ of attributes and every attribute $b$, the functional dependency
$X \to b$ holds in this relation if and only if $b \in X$, or $b = x_i$ for some $i \in I$ and the
vertices in $X$ meet every edge of $H_i$.

Source: [T. Bläsius, T. Friedrich and M. Schirneck, *The Complexity of Dependency Detection and
Discovery in Relational Databases*, arXiv:2103.13331v1, 2021 (proof of Lemma 9, the reverse
construction, pp. 21–23, and Figure 4)][blasius2021dependency]; the formulation for all
determinants, including the trivial and vertex cases, is derived here. -/
theorem holdsIn_profile_iff [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) (X : Finset (Attr A I)) (b : Attr A I) :
    (⟨X, {b}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I)) ↔
      b ∈ X ∨ Profile H X b := by
  by_cases hb : b ∈ X
  · constructor
    · intro _
      exact Or.inl hb
    · intro _ t _ u _ h a ha
      have he : a = b := Finset.mem_singleton.mp ha
      subst a
      exact h b hb
  · constructor
    · intro h
      apply Or.inr
      cases b with
      | inl _ => exact not_holds_at_vertex hb h
      | inr _ => exact hits_of_holds_at_index hb h
    · rintro (h | h)
      · exact (hb h).elim
      · cases b with
        | inl _ => exact False.elim h
        | inr _ => exact holds_at_index_of_hits h

end Cslib.Databases.FDHypergraphProfile
