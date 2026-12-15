/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Data.List.Chain
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Logic.Relation

/-!
# Serre graphs and inversion-free group actions

A Serre graph has vertices, oriented edges with origin and terminus maps, and a fixed-point-free
edge-reversal involution `e ↦ ē` with `o(ē) = t(e)`. A group acting by Serre-graph automorphisms
acts without inversions if no group element sends an oriented edge to its reverse; the quotient by
such an action is again a Serre graph.

Inserting a midpoint vertex on every geometric edge `{e, ē}` gives the barycentric subdivision,
on which every action induced from an action on the original graph is without inversions.
-/

@[expose] public section

namespace MathlibExt.GroupTheory

/-- **Serre graph.** A Serre graph `Y = (V, E, o, t, e ↦ ē)` has a vertex type `V`, an oriented
edge type `E`, origin and terminus maps `o, t : E → V`, and an involution `e ↦ ē` on `E` with
`ē ≠ e`, `(ē)‾ = e` and `o(ē) = t(e)`. Loops and multiple edges are allowed.

Source: [C. Houdayer and S. Raum, *Locally compact groups acting on trees, the type I conjecture
and non-amenable von Neumann algebras* (§2.3, p. 6)][houdayer2019locally]. -/
structure SerreGraph (V E : Type*) where
  /-- The origin of an oriented edge. -/
  o : E → V
  /-- The terminus of an oriented edge. -/
  t : E → V
  /-- The reverse `ē` of an oriented edge. -/
  bar : E → E
  bar_ne : ∀ e, bar e ≠ e
  bar_bar : ∀ e, bar (bar e) = e
  o_bar : ∀ e, o (bar e) = t e

variable {V E : Type*} (Y : SerreGraph V E)

namespace SerreGraph

theorem t_bar (e : E) : Y.t (Y.bar e) = Y.o e := by
  rw [← Y.o_bar, Y.bar_bar]

/-- An **orientation** of `Y` is a set `E⁺` of oriented edges meeting each pair `{e, ē}` in exactly
one element, as on the page. -/
def IsOrientation (Eplus : Set E) : Prop :=
  ∀ e, e ∈ Eplus ↔ Y.bar e ∉ Eplus

/-- A list `(e₁, …, e_n)` of oriented edges is a **path** if `t(eᵢ) = o(eᵢ₊₁)` for consecutive
edges.

Source: [C. Houdayer and S. Raum, *Locally compact groups acting on trees, the type I conjecture
and non-amenable von Neumann algebras* (§2.3, p. 6, paths as maps from segments)]
[houdayer2019locally]. -/
def IsPath (p : List E) : Prop :=
  p.IsChain fun a b => Y.t a = Y.o b

/-- A path is **without backtracking** (reduced) if no edge is immediately followed by its
reverse, as on the page. -/
def IsReduced (p : List E) : Prop :=
  p.IsChain fun a b => b ≠ Y.bar a

/-- `Y` is **connected** if any two vertices are joined by a finite sequence of oriented edges.

Source: [C. Houdayer and S. Raum, *Locally compact groups acting on trees, the type I conjecture
and non-amenable von Neumann algebras* (§2.3, p. 6)][houdayer2019locally]. -/
def IsConnected : Prop :=
  ∀ v w : V, Relation.ReflTransGen (fun a b => ∃ e, Y.o e = a ∧ Y.t e = b) v w

/-- **Tree.** A Serre graph is a tree if it is nonempty, connected, and has no nonempty reduced
closed path: a reduced path `(e₁, …, e_n)` with `n ≥ 1` never has `o(e₁) = t(e_n)`. This is the
page's formulation by reduced closed paths. Houdayer and Raum (§2.3, p. 6) define a tree as a
connected nonempty graph without circuits; that formulation is not used here. -/
def IsTree : Prop :=
  Nonempty V ∧ Y.IsConnected ∧
    ∀ (e : E) (p : List E), Y.IsPath (e :: p) → Y.IsReduced (e :: p) →
      Y.o e ≠ Y.t ((e :: p).getLast (List.cons_ne_nil e p))

variable (G : Type*) [Group G] [MulAction G V] [MulAction G E]

/-- `G` acts on `Y` by **Serre-graph automorphisms** when its actions on vertices and on oriented
edges commute with origin, terminus and reversal. Houdayer and Raum (§2.3, p. 6) define graph
homomorphisms by commuting with origin and terminus only; the reversal clause is the page's, and
with multiple edges the two notions differ. -/
def IsAutomorphismAction : Prop :=
  ∀ (g : G) (e : E), Y.o (g • e) = g • Y.o e ∧ Y.t (g • e) = g • Y.t e ∧
    Y.bar (g • e) = g • Y.bar e

/-- **Action without inversions.** An action of `G` on `Y` by Serre-graph automorphisms is without
inversions if `g • e ≠ ē` for all `g ∈ G` and every oriented edge `e`. This is the page's form for
arbitrary Serre graphs. Houdayer and Raum (§2.4, p. 7) state the condition for actions on trees
through the stabilizers of geometric edges, which must fix each of the two ends separately. This is
equivalent there because a tree has no loops; with loops the two conditions differ. -/
def IsWithoutInversions : Prop :=
  Y.IsAutomorphismAction G ∧ ∀ (g : G) (e : E), g • e ≠ Y.bar e

variable {Y G}

/-- **Quotient graph.** When `G` acts on `Y` without inversions, the orbit spaces of vertices and
oriented edges, with the induced origin, terminus and reversal, form a Serre graph `G \ Y`, as on
the page. -/
def quotient (h : Y.IsWithoutInversions G) :
    SerreGraph (MulAction.orbitRel.Quotient G V) (MulAction.orbitRel.Quotient G E) where
  o := Quotient.map Y.o fun a b ⟨g, hg⟩ => ⟨g, by beta_reduce at hg ⊢; rw [← hg, (h.1 g b).1]⟩
  t := Quotient.map Y.t fun a b ⟨g, hg⟩ => ⟨g, by beta_reduce at hg ⊢; rw [← hg, (h.1 g b).2.1]⟩
  bar := Quotient.map Y.bar fun a b ⟨g, hg⟩ => ⟨g, by beta_reduce at hg ⊢; rw [← hg, (h.1 g b).2.2]⟩
  bar_ne q := by
    induction q using Quotient.inductionOn with
    | h e =>
      intro heq
      obtain ⟨g, hg⟩ := Quotient.exact heq
      exact h.2 g e hg
  bar_bar q := by
    induction q using Quotient.inductionOn with
    | h e => exact congrArg _ (Y.bar_bar e)
  o_bar q := by
    induction q using Quotient.inductionOn with
    | h e => exact congrArg _ (Y.o_bar e)

variable (Y) in
/-- The geometric edges of `Y`: oriented edges up to `e ~ ē`. -/
def GeomEdge : Type _ :=
  Quot fun a b : E => b = Y.bar a

variable (Y) in
/-- The geometric edge `{e, ē}` of an oriented edge `e`. -/
def geomEdge (e : E) : Y.GeomEdge :=
  Quot.mk _ e

theorem geomEdge_bar (e : E) : Y.geomEdge (Y.bar e) = Y.geomEdge e :=
  (Quot.sound (r := fun a b : E => b = Y.bar a) (a := e) (b := Y.bar e) rfl).symm

variable (Y) in
/-- **Barycentric subdivision.** Insert a midpoint vertex on every geometric edge `{e, ē}`: the
vertices are `V ⊕ GeomEdge`, and each oriented edge `e` is split into `(e, false)` from `o(e)` to
the midpoint and `(e, true)` from the midpoint to `t(e)`, with reversal `(e, b) ↦ (ē, !b)`. -/
def barycentricSubdivision : SerreGraph (V ⊕ Y.GeomEdge) (E × Bool) where
  o
    | (e, false) => Sum.inl (Y.o e)
    | (e, true) => Sum.inr (Y.geomEdge e)
  t
    | (e, false) => Sum.inr (Y.geomEdge e)
    | (e, true) => Sum.inl (Y.t e)
  bar p := (Y.bar p.1, !p.2)
  bar_ne p h := by
    have := congrArg Prod.snd h
    cases hp : p.2 <;> simp_all
  bar_bar p := by simp [Y.bar_bar]
  o_bar
    | (e, false) => by simp [Y.geomEdge_bar]
    | (e, true) => by simp [Y.o_bar]

/-- The action on geometric edges induced by an automorphism action. -/
@[instance_reducible]
def geomEdgeAction (h : Y.IsAutomorphismAction G) : MulAction G Y.GeomEdge where
  smul g := Quot.map (g • ·) fun a b hab => by
    show g • b = Y.bar (g • a)
    rw [hab, (h g a).2.2]
  one_smul q := by
    induction q using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (one_smul G a)
  mul_smul g k q := by
    induction q using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (mul_smul g k a)

variable (E) in
/-- The action on the edges `(e, b)` of the barycentric subdivision: `g • (e, b) = (g • e, b)`. -/
@[instance_reducible]
def subdivisionEdgeAction : MulAction G (E × Bool) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul G p.1) rfl
  mul_smul g k p := Prod.ext (mul_smul g k p.1) rfl

/-- **Barycentric subdivision removes inversions.** If a group `G` acts on a Serre graph `Y` by
automorphisms, then the induced action on the barycentric subdivision `Y'` of `Y` is without
inversions. The induced action sends a vertex `v` to `g • v`, the midpoint of a geometric edge
`{e, ē}` to the midpoint of `{g • e, g • ē}`, and the half-edge `(e, b)` to `(g • e, b)`. In
particular, this holds for every action of `G` on a tree. -/
theorem barycentricSubdivision_isWithoutInversions (h : Y.IsAutomorphismAction G) :
    letI := Y.geomEdgeAction h
    letI := subdivisionEdgeAction E (G := G)
    Y.barycentricSubdivision.IsWithoutInversions G := by
  refine ⟨fun g p => ?_, fun g p hp => ?_⟩
  · obtain ⟨e, b⟩ := p
    cases b
    · refine ⟨?_, rfl, ?_⟩
      · change Sum.inl (Y.o (g • e)) = Sum.inl (g • Y.o e)
        rw [(h g e).1]
      · change (Y.bar (g • e), true) = (g • Y.bar e, true)
        rw [(h g e).2.2]
    · refine ⟨rfl, ?_, ?_⟩
      · change Sum.inl (Y.t (g • e)) = Sum.inl (g • Y.t e)
        rw [(h g e).2.1]
      · change (Y.bar (g • e), false) = (g • Y.bar e, false)
        rw [(h g e).2.2]
  · have := congrArg Prod.snd hp
    change p.2 = !p.2 at this
    cases hb : p.2 <;> simp_all

end SerreGraph

end MathlibExt.GroupTheory
