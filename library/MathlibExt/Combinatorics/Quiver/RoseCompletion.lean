/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Quiver.Schreier
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Completing a finite immersion into a labelled rose -/

public noncomputable section
open Function Quiver
namespace Quiver.RoseCompletion

variable {V L : Type*} [Quiver V] (π : V ⥤q SingleObj L)

private abbrev Edge (l : L) := {e : Σ x y : V, x ⟶ y // π.map e.2.2 = l}
private abbrev src (l : L) (e : Edge π l) := e.val.1
private abbrev dst (l : L) (e : Edge π l) := e.val.2.1

private lemma src_inj (out : ∀ x, Injective (π.star x)) (l : L) : Injective (src π l) := by
  rintro ⟨⟨x, y, e⟩, he⟩ ⟨⟨x', y', e'⟩, he'⟩ h
  change x = x' at h; subst x'
  have eq : (⟨y, e⟩ : Star x) = ⟨y', e'⟩ := out x <|
    Sigma.ext (Subsingleton.elim ..) (he.trans he'.symm).heq
  exact Subtype.ext (congrArg (Sigma.mk x) eq)

private lemma dst_inj (inc : ∀ x, Injective (π.costar x)) (l : L) : Injective (dst π l) := by
  rintro ⟨⟨x, y, e⟩, he⟩ ⟨⟨x', y', e'⟩, he'⟩ h
  change y = y' at h; subst y'
  have eq : (⟨x, e⟩ : Costar y) = ⟨x', e'⟩ := inc y <|
    Sigma.ext (Subsingleton.elim ..) (he.trans he'.symm).heq
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp eq; cases h; rfl

/-- **A finite labelled rose immersion completes to a covering without adding vertices.**
Take a quiver with finitely many vertices and map it to the rose with one vertex and a
loop for each label. If no two incoming edges at a vertex have the same label, and likewise
for outgoing edges, complete each label to a permutation of the original vertices. All
original edges retain their labels, sources, and targets, and the resulting Schreier
projection is a covering on both stars and costars. With finitely many labels it is a finite
graph. Loops and different labels joining the same two vertices are allowed.

Source: Combinatorial form of the completion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 10, p. 87, for a finite connected subgraph of a cover of a finite
rose. The immersion formulation without connectedness is derived here. -/
theorem complete [Finite V] (out : ∀ x, Injective (π.star x)) (inc : ∀ x, Injective (π.costar x)) :
    ∃ (σ : L → Equiv.Perm V) (j : V ⥤q SchreierGraph V σ),
      (∀ x, (j.obj x).toVertex = x) ∧ (∀ x y, Injective (@j.map x y)) ∧
      j ⋙q SchreierGraph.labelling V σ = π ∧ (SchreierGraph.labelling V σ).IsCovering := by
  have extend (l : L) : ∃ σ : Equiv.Perm V, ∀ e : Edge π l, σ (src π l e) = dst π l e := by
    let _ : Finite (Edge π l) := Finite.of_injective _ (src_inj π out l)
    exact Equiv.Perm.exists_extending_pair _ _ (src_inj π out l) (dst_inj π inc l)
  choose σ hσ using extend
  let j : V ⥤q SchreierGraph V σ :=
    { obj := SchreierGraph.ofVertex
      map := fun {x y} e ↦ ⟨π.map e, SchreierGraph.ext (hσ _ ⟨⟨x, y, e⟩, rfl⟩)⟩ }
  refine ⟨σ, j, fun _ ↦ rfl, ?_, ?_, SchreierGraph.labelling_isCovering σ⟩
  · intro x y e f he
    have eq : π.map e = π.map f := congrArg Subtype.val he
    have stars := out x (show π.star x ⟨y, e⟩ = π.star x ⟨y, f⟩ from congrArg (Sigma.mk _) eq)
    exact Sigma.mk.inj_iff.mp stars |>.2.eq
  · exact Prefunctor.ext (fun _ ↦ Subsingleton.elim ..) fun x y e ↦ by
      cases π.obj x; cases π.obj y; rfl

private lemma star_of_embedding {E : Type*} [Quiver E] (i : V ⥤q E)
    (iv : Injective i.obj) (ie : ∀ x y, Injective (@i.map x y)) (x : V) : Injective (i.star x) := by
  rintro ⟨y, e⟩ ⟨z, f⟩ h
  obtain rfl := iv (congrArg Sigma.fst h)
  have eq := (Sigma.mk.inj_iff.mp h).2.eq
  exact congrArg (Sigma.mk _) (ie x y eq)

private lemma costar_of_embedding {E : Type*} [Quiver E] (i : V ⥤q E)
    (iv : Injective i.obj) (ie : ∀ x y, Injective (@i.map x y)) (y : V) :
    Injective (i.costar y) := by
  rintro ⟨x, e⟩ ⟨z, f⟩ h
  obtain rfl := iv (congrArg Sigma.fst h)
  have eq := (Sigma.mk.inj_iff.mp h).2.eq
  exact congrArg (Sigma.mk _) (ie x y eq)

/-- **A connected finite subgraph of a rose cover embeds vertex-bijectively in a finite cover.**
Choose an orientation of each loop of a finite rose and use directed edges with those labels.
Given a finite connected subgraph of a possibly infinite covering quiver, its projection
factors through a connected covering quiver on the same vertices (via the vertex tag).
The factor is injective on each set of arrows. Connectedness means reachability after
allowing reverse traversals, not directed reachability.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 10, p. 87, for a finite rose. Here a graph cover is expressed by
bijective incoming and outgoing stars. The same factorization for an arbitrary label type is
derived here; the completed graph has finitely many edges when the label type is finite. -/
theorem of_subcover [Finite V] {E : Type*} [Quiver E] (i : V ⥤q E) (p : E ⥤q SingleObj L)
    (iv : Injective i.obj) (ie : ∀ x y, Injective (@i.map x y)) (cover : p.IsCovering)
    (conn : ∀ a b : Symmetrify V, Reachable a b) :
    ∃ (σ : L → Equiv.Perm V) (j : V ⥤q SchreierGraph V σ),
      (∀ x, (j.obj x).toVertex = x) ∧ (∀ x y, Injective (@j.map x y)) ∧
      j ⋙q SchreierGraph.labelling V σ = i ⋙q p ∧ (SchreierGraph.labelling V σ).IsCovering ∧
      ∀ a b : Symmetrify (SchreierGraph V σ), Reachable a b := by
  obtain ⟨σ, j, hj, inj, eq, cov⟩ := complete (i ⋙q p)
    (fun x ↦ (cover.star_bijective _).injective.comp (star_of_embedding i iv ie x))
    (fun x ↦ (cover.costar_bijective _).injective.comp (costar_of_embedding i iv ie x))
  refine ⟨σ, j, hj, inj, eq, cov, fun a b ↦ ?_⟩
  obtain ⟨path⟩ := conn (Symmetrify.of.obj a.toVertex) (Symmetrify.of.obj b.toVertex)
  have ha : j.obj a.toVertex = a := SchreierGraph.ext (hj _)
  have hb : j.obj b.toVertex = b := SchreierGraph.ext (hj _)
  exact ⟨(j.symmetrify.mapPath path).cast (congrArg Symmetrify.of.obj ha)
    (congrArg Symmetrify.of.obj hb)⟩

/-- **A retained signed path stays the unique lift of its label path in the completed cover.**
In a same-vertex completion over a rose, map each original edge path, including backwards
traversals, into the completed graph. Its image is the unique lift of its signed label path
from the original start. This preserves walks with backtracking as paths, not just their
reduced words or homotopy classes.

Source: Derived path statement for the graph completion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 10, p. 87. -/
theorem unique_signed {σ : L → Equiv.Perm V} (j : V ⥤q SchreierGraph V σ)
    (comm : j ⋙q SchreierGraph.labelling V σ = π) {a : Symmetrify V}
    (p : PathStar a) (q : PathStar (j.symmetrify.obj a)) :
    (SchreierGraph.labelling V σ).symmetrify.pathStar _ q = π.symmetrify.pathStar _ p ↔
      q = j.symmetrify.pathStar a p := by
  subst π
  have agree : (j ⋙q SchreierGraph.labelling V σ).symmetrify =
      j.symmetrify ⋙q (SchreierGraph.labelling V σ).symmetrify := by
    refine Prefunctor.ext (F := (j ⋙q SchreierGraph.labelling V σ).symmetrify)
      (G := j.symmetrify ⋙q (SchreierGraph.labelling V σ).symmetrify) (fun _ ↦ rfl) ?_
    rintro x y (e | e) <;> rfl
  rw [agree]; change _ ↔ _
  have lifted := (SchreierGraph.labelling_isCovering (V := V) σ).symmetrify.pathStar_bijective
    (j.symmetrify.obj a)
  rw [show (j.symmetrify ⋙q (SchreierGraph.labelling V σ).symmetrify).pathStar a p =
    (SchreierGraph.labelling V σ).symmetrify.pathStar _ (j.symmetrify.pathStar a p) from
      Sigma.ext rfl ((Prefunctor.mapPath_comp_apply ..).heq)]
  exact lifted.injective.eq_iff

end Quiver.RoseCompletion
end
