/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.Supergraph
public import CSLibExt.Languages.StaticAnalysis.RepresentationRelations
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Opposite

/-!
# Interprocedural finite distributive subset problems

The meet ranges over valid paths from the start of main. Each edge carries a
function on sets of facts. Complementing the edge functions reduces intersection
problems to union problems on the same supergraph.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.StaticAnalysis

/-- The two allowed meets on sets of dataflow facts. -/
inductive IFDSMeet where
  | union
  | intersection

variable {P D : Type*}

/-- Combine two sets by union or by intersection according to the selected meet. -/
def IFDSMeet.combine : IFDSMeet → Set D → Set D → Set D
  | .union => (· ∪ ·)
  | .intersection => (· ∩ ·)

/-- The initial fact set is empty for union and universal for intersection. -/
def IFDSMeet.top : IFDSMeet → Set D
  | .union => ∅
  | .intersection => Set.univ

/-- The top element is a two-sided identity for the chosen meet, by `Set.union_empty`,
`Set.empty_union`, `Set.inter_univ` and `Set.univ_inter`. -/
theorem IFDSMeet.top_identity (m : IFDSMeet) (X : Set D) :
    m.combine m.top X = X ∧ m.combine X m.top = X := by
  cases m with
  | union => exact ⟨Set.empty_union X, Set.union_empty X⟩
  | intersection => exact ⟨Set.univ_inter X, Set.inter_univ X⟩

/-- **IFDS problems and the meet-over-all-valid-paths solution.** On a supergraph $G$
and a finite, possibly empty fact type $D$, choose union or intersection as meet.
Every function in the supplied family on subsets of $D$ distributes over that binary
meet. Each edge is assigned a member of the family. `IFDS.solution` combines the path
functions on valid paths from the start of main.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis
via Graph Reachability* (POPL 1995, §2, Definitions 2.4–2.6, with examples in the
abstract and introduction)][reps1995precise] (not read; unverified). -/
structure IFDS (G : Supergraph P) (D : Type*) [Finite D] where
  /-- The meet used throughout the problem. -/
  meet : IFDSMeet
  /-- Permitted dataflow functions. -/
  family : Set (Set D → Set D)
  /-- Every permitted function preserves the chosen binary meet. -/
  distributive : ∀ f ∈ family, ∀ X Y, f (meet.combine X Y) = meet.combine (f X) (f Y)
  /-- A function from the family for each edge, including edges with the same endpoints. -/
  transfer : ∀ {a b : G.Node}, G.Edge a b → family

namespace IFDS

variable {G : Supergraph P} [Finite D] (I : IFDS G D) {a b : G.Node}

/-- The path function applies edge transfers in traversal order. The opposite monoid
makes the last edge act last in `Quiver.Path.weight`. -/
def pathFunction (q : Quiver.Path a b) : Set D → Set D :=
  MulOpposite.unop (q.weight (R := (Function.End (Set D))ᵐᵒᵖ)
    (fun e => MulOpposite.op (I.transfer e).val))

/-- The empty path acts by the identity, by `Quiver.Path.weight_nil`. -/
@[simp] theorem pathFunction_nil (a : G.Node) :
    I.pathFunction (Quiver.Path.nil : Quiver.Path a a) = id := by
  rw [pathFunction, Quiver.Path.weight_nil]
  rfl

/-- Appending an edge applies its transfer after the prefix, by `Quiver.Path.weight_cons`. -/
@[simp] theorem pathFunction_cons {c : G.Node} (q : Quiver.Path a b) (e : G.Edge b c)
    (X : Set D) :
    I.pathFunction (q.cons e) X = (I.transfer e).val (I.pathFunction q X) := by
  unfold pathFunction
  rw [Quiver.Path.weight_cons]
  rfl

/-- Every path function distributes over the problem's binary meet. -/
theorem pathFunction_distributive (q : Quiver.Path a b) (X Y : Set D) :
    I.pathFunction q (I.meet.combine X Y) =
      I.meet.combine (I.pathFunction q X) (I.pathFunction q Y) := by
  induction q with
  | nil => simp
  | cons q e ih =>
    rw [pathFunction_cons, ih, I.distributive _ (I.transfer e).property,
      pathFunction_cons, pathFunction_cons]

/-- For a union problem the representation relation recovers the path function.
This is `interpRel_reprRel` applied to the composite transfer. -/
theorem interpRel_reprRel_pathFunction (h : I.meet = .union) (q : Quiver.Path a b) :
    interpRel (reprRel (I.pathFunction q)) = I.pathFunction q := by
  apply interpRel_reprRel
  intro X Y
  simpa only [h, IFDSMeet.combine] using I.pathFunction_distributive q X Y

/-- The meet-over-all-valid-paths solution at a node combines the path functions
applied to the top element over exactly `Supergraph.ivp` from the start of main.
Mismatched returns are excluded, while calls may remain pending. With no valid path
the result is empty for union and universal for intersection. -/
def solution (b : G.Node) : Set D :=
  match I.meet with
  | .union => ⋃ q ∈ Supergraph.ivp ⟨G.main, .start⟩ b, I.pathFunction q I.meet.top
  | .intersection => ⋂ q ∈ Supergraph.ivp ⟨G.main, .start⟩ b, I.pathFunction q I.meet.top

/-- The complementary union problem for an intersection problem has the same graph
and facts. Its family and edge transfers complement both input and output. -/
def dual (h : I.meet = .intersection) : IFDS G D where
  meet := .union
  family := (fun (f : Set D → Set D) X => (f Xᶜ)ᶜ) '' I.family
  distributive := by
    rintro _ ⟨f, hf, rfl⟩ X Y
    have hd := I.distributive f hf
    rw [h] at hd
    change ∀ X Y, f (X ∩ Y) = f X ∩ f Y at hd
    change (f (X ∪ Y)ᶜ)ᶜ = (f Xᶜ)ᶜ ∪ (f Yᶜ)ᶜ
    rw [Set.compl_union, hd, Set.compl_inter]
  transfer e := ⟨_, (I.transfer e).val, (I.transfer e).property, rfl⟩

/-- On every path of an intersection problem, the dual path function returns the
complement of the original path function on the complementary input. -/
theorem dual_pathFunction (h : I.meet = .intersection) (q : Quiver.Path a b) (X : Set D) :
    (I.dual h).pathFunction q X = (I.pathFunction q Xᶜ)ᶜ := by
  induction q with
  | nil => simp
  | cons q e ih =>
    rw [pathFunction_cons, pathFunction_cons]
    change ((I.transfer e).val ((I.dual h).pathFunction q X)ᶜ)ᶜ = _
    rw [ih, compl_compl]

/-- At every node the union solution of the dual problem is the complement of the
intersection solution. Thus a fact may be absent exactly when it need not be present. -/
theorem dual_solution (h : I.meet = .intersection) (b : G.Node) :
    (I.dual h).solution b = (I.solution b)ᶜ := by
  change (⋃ q ∈ Supergraph.ivp ⟨G.main, .start⟩ b,
    (I.dual h).pathFunction q ∅) = (I.solution b)ᶜ
  simp only [solution, h, IFDSMeet.top, Set.compl_iInter, I.dual_pathFunction, Set.compl_empty]

/-- Gen/kill problems, such as reaching definitions, available expressions and live
variables, admit either meet. At each edge the supplied generated set is added to
the facts surviving its kill set. -/
def ofGenKill (m : IFDSMeet)
    (gen kill : ∀ {a b : G.Node}, G.Edge a b → Set D) : IFDS G D where
  meet := m
  family := {f | ∃ A B : Set D, f = fun X => A ∪ (X \ B)}
  distributive := by
    rintro _ ⟨A, B, rfl⟩ X Y
    cases m with
    | union =>
      simp only [IFDSMeet.combine, Set.union_sdiff_distrib]
      rw [Set.union_union_distrib_left]
    | intersection =>
      simp only [IFDSMeet.combine, Set.sdiff_eq]
      rw [Set.inter_inter_distrib_right, Set.union_inter_distrib_left]
  transfer e := ⟨_, gen e, kill e, rfl⟩

/-- Union problems can also propagate one fact to another, as in true liveness,
copy-constant propagation and possibly-uninitialized variables. Each edge uses
`interpRel` on a relation between facts augmented by the generation marker `none`. -/
def ofRelations (R : ∀ {a b : G.Node}, G.Edge a b → SetRel (Option D) (Option D)) :
    IFDS G D where
  meet := .union
  family := Set.range interpRel
  distributive := by
    rintro _ ⟨S, rfl⟩ X Y
    simp only [IFDSMeet.combine, interpRel_eq_preimage_image, Set.image_union,
      Set.insert_union_distrib, SetRel.image_union, Set.preimage_union]
  transfer e := ⟨_, R e, rfl⟩

end IFDS

end Cslib.StaticAnalysis
