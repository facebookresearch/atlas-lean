/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.LabeledDigraph
public import CSLibExt.AutomatedReasoning.AbstractReductionSystem
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.Finset.Basic

/-! Double-pushout rewriting of finite labeled directed multigraphs, with termination
and cyclicity interpreted through the existing abstract reduction system relations. -/

@[expose] public section

namespace MathlibExt.ComputerScience.DoublePushoutGraphRewritingWanted

open CategoryTheory

/-- A finite directed multigraph over vertex and edge alphabets `Fin v` and `Fin e`.
Finite carriers are numbered; no condition excludes loops or parallel edges. -/
structure Graph (v e : ℕ) where
  vertexCount : ℕ
  edgeCount : ℕ
  edges : MetaMathlibExt.LabeledDigraph (Fin vertexCount) (Fin edgeCount) (Fin e)
  vertexLabel : Fin vertexCount → Fin v

/-- A morphism preserves sources, targets, vertex labels and edge labels. -/
@[ext]
structure Hom {v e : ℕ} (G H : Graph v e) where
  vertex : Fin G.vertexCount → Fin H.vertexCount
  edge : Fin G.edgeCount → Fin H.edgeCount
  source_eq : ∀ x, H.edges.src (edge x) = vertex (G.edges.src x)
  target_eq : ∀ x, H.edges.tgt (edge x) = vertex (G.edges.tgt x)
  vertexLabel_eq : ∀ x, H.vertexLabel (vertex x) = G.vertexLabel x
  edgeLabel_eq : ∀ x, H.edges.label (edge x) = G.edges.label x

/-- The identity graph morphism. -/
def Hom.id {v e : ℕ} (G : Graph v e) : Hom G G where
  vertex := fun x => x
  edge := fun x => x
  source_eq _ := rfl
  target_eq _ := rfl
  vertexLabel_eq _ := rfl
  edgeLabel_eq _ := rfl

/-- Composition of graph morphisms. -/
def Hom.comp {v e : ℕ} {G H J : Graph v e} (f : Hom G H) (g : Hom H J) : Hom G J where
  vertex := g.vertex ∘ f.vertex
  edge := g.edge ∘ f.edge
  source_eq x := by rw [Function.comp_apply, g.source_eq, f.source_eq]; rfl
  target_eq x := by rw [Function.comp_apply, g.target_eq, f.target_eq]; rfl
  vertexLabel_eq x := by rw [Function.comp_apply, g.vertexLabel_eq, f.vertexLabel_eq]
  edgeLabel_eq x := by rw [Function.comp_apply, g.edgeLabel_eq, f.edgeLabel_eq]

instance graphCategory (v e : ℕ) : Category (Graph v e) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

/-- An inclusion exhibits its domain, through its image, as a subgraph with restricted maps. -/
def Inclusion {v e : ℕ} {G H : Graph v e} (f : G ⟶ H) : Prop :=
  Function.Injective f.vertex ∧ Function.Injective f.edge

/-- A rule is a span with injective interface inclusions. -/
structure Rule (v e : ℕ) where
  left : Graph v e
  interface : Graph v e
  right : Graph v e
  leftInclusion : interface ⟶ left
  rightInclusion : interface ⟶ right
  left_injective : Inclusion leftInclusion
  right_injective : Inclusion rightInclusion

/-- Matched items outside the matched interface are deleted. -/
def Deleted {I L G : Type} (k : I → L) (f : L → G) : Set G :=
  Set.range f \ Set.range (f ∘ k)

/-- Distinct identified items must both be in the interface. -/
def Identification {I L G : Type} (k : I → L) (f : L → G) : Prop :=
  ∀ x y, x ≠ y → f x = f y → x ∈ Set.range k ∧ y ∈ Set.range k

/-- Edges outside the matched edge image avoid deleted vertices. -/
def Dangling {v e : ℕ} (r : Rule v e) {G : Graph v e} (f : r.left ⟶ G) : Prop :=
  ∀ x, x ∉ Set.range f.edge →
    G.edges.src x ∉ Deleted r.leftInclusion.vertex f.vertex ∧
    G.edges.tgt x ∉ Deleted r.leftInclusion.vertex f.vertex

/-- A match `f` of a rule's left graph satisfies the gluing condition when it satisfies the dangling
condition and the identification condition holds for its vertex map and, separately, for its edge
map. -/
def Gluing {v e : ℕ} (r : Rule v e) {G : Graph v e} (f : r.left ⟶ G) : Prop :=
  Dangling r f ∧ Identification r.leftInclusion.vertex f.vertex ∧
    Identification r.leftInclusion.edge f.edge

/-- The retained subgraph contains exactly the items not deleted by the match. -/
def Deletion {v e : ℕ} (r : Rule v e) {G D : Graph v e}
    (f : r.left ⟶ G) (d : D ⟶ G) : Prop :=
  Inclusion d ∧
    (∀ x, x ∈ Set.range d.vertex ↔ x ∉ Deleted r.leftInclusion.vertex f.vertex) ∧
    (∀ x, x ∈ Set.range d.edge ↔ x ∉ Deleted r.leftInclusion.edge f.edge)

/-- For maps `k : I → R`, `a : I → D`, `b : D → H` and `c : R → H`: `b` is injective, so retained
items stay distinct; fresh right-hand items (those outside the image of `k`) are disjoint from
retained items and from each other; interface items are attached through the interface map
(`c (k i) = b (a i)`), and the two images cover the result. -/
def AddsItems {I R D H : Type} (k : I → R) (a : I → D) (b : D → H) (c : R → H) : Prop :=
  Function.Injective b ∧
    (∀ i, c (k i) = b (a i)) ∧
    (∀ x, c x ∈ Set.range b ↔ x ∈ Set.range k) ∧
    (∀ x y, c x = c y → x = y ∨ (x ∈ Set.range k ∧ y ∈ Set.range k)) ∧
    (∀ z, z ∈ Set.range b ∨ z ∈ Set.range c)

/-- Disjoint addition of vertices and edges, with incidence and labels preserved by morphisms. -/
def Addition {v e : ℕ} (r : Rule v e) {D H : Graph v e}
    (a : r.interface ⟶ D) (b : D ⟶ H) (c : r.right ⟶ H) : Prop :=
  AddsItems r.rightInclusion.vertex a.vertex b.vertex c.vertex ∧
    AddsItems r.rightInclusion.edge a.edge b.edge c.edge

/-- A rule `r` directly derives `H` from `G` through a match `f` of its left graph in `G` that
satisfies the gluing condition: a graph `D` with morphisms `a` from the interface and `d : D → G`,
where the left inclusion followed by `f` equals `a` followed by `d`, is the retained subgraph
(deletion of the matched noninterface items), and morphisms `b` from `D` and `c` from the right
graph into a graph `J` add the fresh right-hand items (addition); `H` may be any graph isomorphic to
`J`. -/
def DirectlyDerives {v e : ℕ} (r : Rule v e) (G H : Graph v e) : Prop :=
  ∃ f : r.left ⟶ G, Gluing r f ∧
    ∃ (D J : Graph v e) (a : r.interface ⟶ D) (d : D ⟶ G)
      (b : D ⟶ J) (c : r.right ⟶ J),
      r.leftInclusion ≫ f = a ≫ d ∧ Deletion r f d ∧
        Addition r a b c ∧ Nonempty (J ≅ H)

/-- `G` and `H` are related by a double pushout of a rule `r` when there are a match `f` of its left
graph in `G`, a graph `D` and morphisms `a` from the interface to `D`, `d : D → G`, `b : D → H` and
`c` from the right graph to `H` such that the square formed by the left inclusion, `a`, `f` and `d`
and the square formed by the right inclusion, `a`, `c` and `b` are both pushouts in the category of
finite labeled directed multigraphs, including their colimit universal properties. -/
def DoublePushout {v e : ℕ} (r : Rule v e) (G H : Graph v e) : Prop :=
  ∃ (f : r.left ⟶ G) (D : Graph v e) (a : r.interface ⟶ D)
    (d : D ⟶ G) (b : D ⟶ H) (c : r.right ⟶ H),
    IsPushout r.leftInclusion a f d ∧ IsPushout r.rightInclusion a c b

/-- A rewriting system consists of finite alphabets and a finite set of rules. -/
structure System (v e : ℕ) where
  rules : Finset (Rule v e)

/-- A system step applies one of its rules. -/
def Step {v e : ℕ} (s : System v e) (G H : Graph v e) : Prop :=
  ∃ r ∈ s.rules, DirectlyDerives r G H

/-- Cyclicity is a positive-length derivation returning to an isomorphic graph. -/
def Cyclic {v e : ℕ} (s : System v e) : Prop :=
  ∃ G H : Graph v e, Relation.TransGen (Step s) G H ∧ Nonempty (G ≅ H)

/-- Double-pushout graph rewriting over finite, possibly empty alphabets and finite graphs.
Numbered carriers represent arbitrary finite label sets and graphs up to isomorphism.
Injective interface morphisms represent subgraph inclusions; matches need not be injective.
A match admits a direct derivation exactly when it satisfies dangling and identification.
Deletion and disjoint addition give exactly the double-pushout derivations. System steps
are the union of rule steps. Termination, using the existing abstract-reduction-system
predicate, excludes every infinite forward derivation from every finite graph. Cyclicity
requires positive length and implies nontermination; some nonterminating system is not cyclic.
The path-swapping example is explanatory context rather than an additional claim here.

Source: Detlef Plump, "Termination of graph rewriting is undecidable",
Fundamenta Informaticae 33(2), 201–209 (1998), Section 2 and Section 4 before Theorem 4.1,
https://doi.org/10.3233/FI-1998-33204;
accepted version: https://eprints.whiterose.ac.uk/id/eprint/243324/. -/
public theorem_wanted double_pushout_graph_rewriting_characterizations :
    (∀ (v e : ℕ) (r : Rule v e) (G : Graph v e) (f : r.left ⟶ G),
      Gluing r f ↔ ∃ (D H : Graph v e) (a : r.interface ⟶ D) (d : D ⟶ G)
        (b : D ⟶ H) (c : r.right ⟶ H),
        IsPushout r.leftInclusion a f d ∧ IsPushout r.rightInclusion a c b) ∧
    (∀ (v e : ℕ) (r : Rule v e) (G H : Graph v e),
      DirectlyDerives r G H ↔ DoublePushout r G H) ∧
    (∀ (v e : ℕ) (s : System v e),
      Relation.Terminating (Step s) ↔
        ¬ ∃ chain : ℕ → Graph v e, ∀ n, Step s (chain n) (chain (n + 1))) ∧
    (∀ (v e : ℕ) (s : System v e), Cyclic s → ¬ Relation.Terminating (Step s)) ∧
    (∃ (v e : ℕ) (s : System v e), ¬ Relation.Terminating (Step s) ∧ ¬ Cyclic s)

end MathlibExt.ComputerScience.DoublePushoutGraphRewritingWanted
