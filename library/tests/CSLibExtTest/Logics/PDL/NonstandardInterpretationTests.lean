/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Hoare
public import CSLibExt.Logics.PDL.NonstandardInterpretation

/-!
# Tests for nonstandard interpretations of PDL

The standard semantics of every PDL model, with satisfaction for truth and `ProgRel` for programs,
satisfies the predicate. A second instance lives on two worlds built from a one-world model:
atomic actions and tests keep the world, while every iteration relates any two worlds. There the
iteration of an atomic action relates the two worlds although the reflexive-transitive closure of
the action's relation does not, so the predicate does not force the standard meaning of iteration.
Two boundary cases: on an empty type of worlds every pair of assignments satisfies the predicate,
and on a nonempty one the assignment of the empty relation to every program never does, since
iterations must be reflexive.
-/

set_option autoImplicit false

open Cslib.PDL Cslib.PDL.NonstandardInterpretationWanted

namespace CSLibExtTest.Logics.PDL.NonstandardInterpretation

universe u v w

variable {World : Type u} {Atom : Type v} {Label : Type w}

/-- The standard semantics of a PDL model is a nonstandard interpretation. -/
private theorem standard (M : Model World Atom Label) :
    (nonstandardInterpretation World Atom Label).1 (fun φ => {w | Sat M φ w}) (ProgRel M) := by
  refine ((nonstandardInterpretation World Atom Label).2 _ _).2
    ⟨Set.eq_empty_of_forall_notMem fun _ h => h, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ _ => Relation.ReflTransGen.refl, fun _ _ _ _ h₁ h₂ => h₁.trans h₂,
      fun _ _ _ h => Relation.ReflTransGen.single h, fun _ _ _ => sat_box_star_unfold M,
      fun _ _ x => ⟨fun h => ⟨h x Relation.ReflTransGen.refl,
        fun _ hxy hy z hyz => h z (hxy.tail hyz)⟩,
        fun ⟨hφ, hstep⟩ => sat_box_star_induction hstep hφ⟩⟩

/-- Program relations of the collapsed interpretation of a one-world model `M₀` on the two
worlds `false` and `true`: atomic actions and tests keep the world, and every iteration relates
any two worlds. -/
private def collapsedRel (M₀ : Model Unit Atom Label) : Program Atom Label → Bool → Bool → Prop
  | .atomic a, x, y => M₀.rel a () () ∧ x = y
  | .seq α β, x, y => ∃ z, collapsedRel M₀ α x z ∧ collapsedRel M₀ β z y
  | .choice α β, x, y => collapsedRel M₀ α x y ∨ collapsedRel M₀ β x y
  | .star _, _, _ => True
  | .test θ, x, y => x = y ∧ Sat M₀ θ ()

/-- A program can be run from a world of the collapsed interpretation exactly when it can be run
in the one-world model. -/
private theorem exists_collapsedRel_iff (M₀ : Model Unit Atom Label) :
    (α : Program Atom Label) → (x : Bool) →
      ((∃ y, collapsedRel M₀ α x y) ↔ ProgRel M₀ α () ())
  | .atomic _, x => ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨x, h, rfl⟩⟩
  | .seq α β, x => by
      constructor
      · rintro ⟨y, z, hα, hβ⟩
        exact ⟨(), (exists_collapsedRel_iff M₀ α x).1 ⟨z, hα⟩,
          (exists_collapsedRel_iff M₀ β z).1 ⟨y, hβ⟩⟩
      · rintro ⟨⟨⟩, hα, hβ⟩
        obtain ⟨z, hz⟩ := (exists_collapsedRel_iff M₀ α x).2 hα
        obtain ⟨y, hy⟩ := (exists_collapsedRel_iff M₀ β z).2 hβ
        exact ⟨y, z, hz, hy⟩
  | .choice α β, x => by
      constructor
      · rintro ⟨y, hy | hy⟩
        · exact Or.inl ((exists_collapsedRel_iff M₀ α x).1 ⟨y, hy⟩)
        · exact Or.inr ((exists_collapsedRel_iff M₀ β x).1 ⟨y, hy⟩)
      · rintro (h | h)
        · obtain ⟨y, hy⟩ := (exists_collapsedRel_iff M₀ α x).2 h
          exact ⟨y, Or.inl hy⟩
        · obtain ⟨y, hy⟩ := (exists_collapsedRel_iff M₀ β x).2 h
          exact ⟨y, Or.inr hy⟩
  | .star _, x => ⟨fun _ => Relation.ReflTransGen.refl, fun _ => ⟨x, trivial⟩⟩
  | .test _, x => ⟨fun ⟨_, _, h⟩ => ⟨rfl, h⟩, fun ⟨_, h⟩ => ⟨x, rfl, h⟩⟩

/-- The collapsed interpretation is a nonstandard interpretation: a formula holds at both worlds
when it holds in the one-world model, and at neither otherwise. -/
private theorem collapsed (M₀ : Model Unit Atom Label) :
    (nonstandardInterpretation Bool Atom Label).1 (fun φ => {_x | Sat M₀ φ ()})
      (collapsedRel M₀) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hunfold, hinduction⟩ :=
    ((nonstandardInterpretation Unit Atom Label).2 _ _).1 (standard M₀)
  refine ((nonstandardInterpretation Bool Atom Label).2 _ _).2
    ⟨Set.eq_empty_of_forall_notMem fun _ h => h, fun _ _ _ => Iff.rfl,
      fun α _ x => ⟨fun h y hy => h () ((exists_collapsedRel_iff M₀ α x).1 ⟨y, hy⟩),
        fun h _ hu => ((exists_collapsedRel_iff M₀ α x).2 hu).elim fun y hy => h y hy⟩,
      fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial,
      fun α φ _ => hunfold α φ (), fun α φ _ => hinduction α φ ()⟩

/-- The collapsed interpretation of a one-world model is a nonstandard interpretation in which the
iteration of an atomic action `a` relates `false` to `true`, while the reflexive-transitive closure
of the relation of `a` does not: the relation of an iteration may strictly contain that closure. -/
example (M₀ : Model Unit Atom Label) (a : Label) :
    (nonstandardInterpretation Bool Atom Label).1 (fun φ => {_x | Sat M₀ φ ()})
        (collapsedRel M₀) ∧
      collapsedRel M₀ (.star (.atomic a)) false true ∧
      ¬ Relation.ReflTransGen (collapsedRel M₀ (.atomic a)) false true := by
  refine ⟨collapsed M₀, trivial, fun h => Bool.false_ne_true ?_⟩
  exact Relation.reflTransGen_le_of_equivalence_of_le eq_equivalence (fun _ _ hxy => hxy.2) _ _ h

/-- With no worlds, every truth assignment and program relation form a nonstandard
interpretation. -/
example (truth : Formula Atom Label → Set Empty)
    (rel : Program Atom Label → Empty → Empty → Prop) :
    (nonstandardInterpretation Empty Atom Label).1 truth rel :=
  ((nonstandardInterpretation Empty Atom Label).2 truth rel).2
    ⟨Set.eq_empty_of_isEmpty _, fun _ _ x => x.elim, fun _ _ x => x.elim, fun _ _ x => x.elim,
      fun _ _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim,
      fun _ x => x.elim, fun _ _ x => x.elim, fun _ _ x => x.elim⟩

/-- With a world `x`, assigning the empty relation to every program never gives a nonstandard
interpretation, whatever the truth assignment: iterations must be reflexive. -/
example (truth : Formula Atom Label → Set World) (x : World) :
    ¬ (nonstandardInterpretation World Atom Label).1 truth (fun _ _ _ => False) := by
  intro h
  obtain ⟨-, -, -, -, -, -, hrefl, -⟩ := ((nonstandardInterpretation World Atom Label).2 _ _).1 h
  exact hrefl (.test .bot) x

end CSLibExtTest.Logics.PDL.NonstandardInterpretation
