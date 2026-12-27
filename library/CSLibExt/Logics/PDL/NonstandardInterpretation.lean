/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Basic

/-!
# Nonstandard interpretations of propositional dynamic logic

A nonstandard interpretation of PDL on a type of worlds assigns a set of worlds to every formula
and a binary relation on worlds to every program. Falsity, implication, boxes, choice, sequence and
tests keep their compositional meanings, while the truth sets of atoms and the relations of atomic
programs are unconstrained. The relation of an iteration `α*` need not be the reflexive-transitive
closure of the relation of `α`: it must be reflexive and transitive, contain the relation of `α`,
and satisfy, for every formula `φ` and at every world, the unfolding equation
`[α*]φ ↔ φ ∧ [α][α*]φ` and the induction equation `[α*]φ ↔ φ ∧ [α*](φ → [α]φ)`.

`nonstandardInterpretation World Atom Label` packages the predicate on pairs of such assignments
with its characterization by these clauses. The predicate is defined as their conjunction, so the
characterization holds by definition.
-/

@[expose] public section

namespace Cslib.PDL.NonstandardInterpretationWanted

universe u v w

/-- The predicate classifying nonstandard PDL interpretations on worlds `World`, with
propositional atoms `Atom` and atomic program labels `Label`. A supplied truth assignment
and program relation satisfy this predicate exactly when falsity, implication, boxes,
choice, sequence and tests have their ordinary compositional meanings; every star
relation is reflexive and transitive and contains its underlying program relation; and
both `[α*]φ ↔ φ ∧ [α][α*]φ` and `[α*]φ ↔ φ ∧ [α*](φ → [α]φ)` hold at every world.
Atomic assignments are unrestricted, and iteration need not be the reflexive-transitive
closure. There is no finiteness or nonemptiness assumption on `World`.

Source: D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000,
§6.3, pp. 199–200, definition of a nonstandard Kripke frame and equations (6.3.2)–(6.3.3). -/
def nonstandardInterpretation
    (World : Type u) (Atom : Type v) (Label : Type w) :
    { isNonstandard : (Formula Atom Label → Set World) →
        (Program Atom Label → World → World → Prop) → Prop //
      ∀ (truth : Formula Atom Label → Set World)
        (rel : Program Atom Label → World → World → Prop),
      isNonstandard truth rel ↔
        truth .bot = ∅ ∧
        (∀ (φ ψ : Formula Atom Label) (x : World),
          x ∈ truth (.imp φ ψ) ↔ (x ∈ truth φ → x ∈ truth ψ)) ∧
        (∀ (α : Program Atom Label) (φ : Formula Atom Label) (x : World),
          x ∈ truth (.box α φ) ↔ ∀ y : World, rel α x y → y ∈ truth φ) ∧
        (∀ (α β : Program Atom Label) (x y : World),
          rel (.choice α β) x y ↔ rel α x y ∨ rel β x y) ∧
        (∀ (α β : Program Atom Label) (x y : World),
          rel (.seq α β) x y ↔ ∃ z : World, rel α x z ∧ rel β z y) ∧
        (∀ (θ : Formula Atom Label) (x y : World),
          rel (.test θ) x y ↔ x = y ∧ x ∈ truth θ) ∧
        (∀ (α : Program Atom Label) (x : World), rel (.star α) x x) ∧
        (∀ (α : Program Atom Label) (x y z : World),
          rel (.star α) x y → rel (.star α) y z → rel (.star α) x z) ∧
        (∀ (α : Program Atom Label) (x y : World), rel α x y → rel (.star α) x y) ∧
        (∀ (α : Program Atom Label) (φ : Formula Atom Label) (x : World),
          x ∈ truth (.box (.star α) φ) ↔
            x ∈ truth φ ∧ x ∈ truth (.box α (.box (.star α) φ))) ∧
        (∀ (α : Program Atom Label) (φ : Formula Atom Label) (x : World),
          x ∈ truth (.box (.star α) φ) ↔
            x ∈ truth φ ∧ x ∈ truth (.box (.star α) (.imp φ (.box α φ)))) } :=
  ⟨fun truth rel =>
    truth .bot = ∅ ∧
    (∀ (φ ψ : Formula Atom Label) (x : World),
      x ∈ truth (.imp φ ψ) ↔ (x ∈ truth φ → x ∈ truth ψ)) ∧
    (∀ (α : Program Atom Label) (φ : Formula Atom Label) (x : World),
      x ∈ truth (.box α φ) ↔ ∀ y : World, rel α x y → y ∈ truth φ) ∧
    (∀ (α β : Program Atom Label) (x y : World),
      rel (.choice α β) x y ↔ rel α x y ∨ rel β x y) ∧
    (∀ (α β : Program Atom Label) (x y : World),
      rel (.seq α β) x y ↔ ∃ z : World, rel α x z ∧ rel β z y) ∧
    (∀ (θ : Formula Atom Label) (x y : World),
      rel (.test θ) x y ↔ x = y ∧ x ∈ truth θ) ∧
    (∀ (α : Program Atom Label) (x : World), rel (.star α) x x) ∧
    (∀ (α : Program Atom Label) (x y z : World),
      rel (.star α) x y → rel (.star α) y z → rel (.star α) x z) ∧
    (∀ (α : Program Atom Label) (x y : World), rel α x y → rel (.star α) x y) ∧
    (∀ (α : Program Atom Label) (φ : Formula Atom Label) (x : World),
      x ∈ truth (.box (.star α) φ) ↔
        x ∈ truth φ ∧ x ∈ truth (.box α (.box (.star α) φ))) ∧
    (∀ (α : Program Atom Label) (φ : Formula Atom Label) (x : World),
      x ∈ truth (.box (.star α) φ) ↔
        x ∈ truth φ ∧ x ∈ truth (.box (.star α) (.imp φ (.box α φ)))),
    fun _ _ => Iff.rfl⟩

end Cslib.PDL.NonstandardInterpretationWanted
