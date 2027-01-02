/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.Synthesis.CEGIS
public import Mathlib.ModelTheory.LanguageMap

/-!
# Extension by definition of a function symbol: the extended language and theory

Let `L` be a first-order language and `ψ(x₁, …, xₙ, y)` an `L`-formula with free variables indexed
by `Fin (n + 1)`, the last one being `y`. This file defines the language `L* = L ∪ {f}` with a new
`n`-ary function symbol `f`, the sentence `∀ x₁ ⋯ ∀ xₙ ∃! y ψ(x₁, …, xₙ, y)`, the defining axiom
`ϑ_f = ∀ x₁ ⋯ ∀ xₙ ∀ y (f(x₁, …, xₙ) = y ↔ ψ(x₁, …, xₙ, y))`, and the extended theory
`T* = T ∪ {ϑ_f}` of an `L`-theory `T`.

## Main definitions

* `extendedLanguage L n`: the language `L* = L ∪ {f}`, the sum of `L` and the language with one
  `n`-ary function symbol (`Cslib.Synthesis.fnSymbolLanguage`).
* `newFunction L n`: the new function symbol `f`.
* `existsUniqueSentence ψ`: the `L`-sentence `∀ x₁ ⋯ ∀ xₙ ∃! y ψ`, with `∃! y ψ` read as
  `∃ y (ψ(x̄, y) ∧ ∀ z (ψ(x̄, z) → z = y))`.
* `definingAxiom ψ`: the defining axiom `ϑ_f`.
* `extendedTheory T ψ`: the theory `T* = T ∪ {ϑ_f}` in the language `L*`.

## References

* L. Halbeisen and R. Krapf, *Gödel's Theorems and Zermelo's Axioms: A Firm Foundation of
  Mathematics*, Birkhäuser, Basel, 2020 (not read; unverified).
* L. Halbeisen, ETH Zürich lecture notes, Chapter 6,
  <https://people.math.ethz.ch/~halorenz/4students/LogikGT/Ch06.pdf>, Theorem 6.2,
  pp. 71–73 (not read; unverified).
* L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5,
  extension by a definition of a function symbol, p. 71 (not read; unverified).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Cslib.Logic.FOL.DefinedFunctionSymbol

universe u v

/-- **Language extended by one function symbol.** For a first-order language `L` and a natural
number `n`, the language `L* = L ∪ {f}`: the sum of `L` and the language whose only symbol is one
`n`-ary function symbol `f`.

Source: introduced here, for the language of an extension by a definition of a function symbol of
L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5, p. 71
(not read; unverified). -/
abbrev extendedLanguage (L : Language.{u, v}) (n : ℕ) : Language.{u, v} :=
  L.sum (Cslib.Synthesis.fnSymbolLanguage n)

/-- **The new function symbol.** The `n`-ary function symbol `f` of `L* = L ∪ {f}`.

Source: introduced here, for the new symbol of an extension by a definition of a function symbol
of L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5, p. 71
(not read; unverified). -/
def newFunction (L : Language.{u, v}) (n : ℕ) : (extendedLanguage L n).Functions n :=
  Sum.inr ⟨rfl⟩

/-- **Unique existence of a value.** For an `L`-formula `ψ(x₁, …, xₙ, y)` with free variables
indexed by `Fin (n + 1)`, the last one being `y`, the `L`-sentence
`∀ x₁ ⋯ ∀ xₙ ∃ y (ψ(x₁, …, xₙ, y) ∧ ∀ z (ψ(x₁, …, xₙ, z) → z = y))`, that is,
`∀ x₁ ⋯ ∀ xₙ ∃! y ψ(x₁, …, xₙ, y)`.

Source: introduced here, for the hypothesis of an extension by a definition of a function symbol
of L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5, p. 71
(not read; unverified). -/
def existsUniqueSentence {L : Language.{u, v}} {n : ℕ} (ψ : L.Formula (Fin (n + 1))) :
    L.Sentence :=
  let atY : L.BoundedFormula Empty (n + 1) :=
    BoundedFormula.relabel (fun i : Fin (n + 1) => (Sum.inr i : Empty ⊕ Fin (n + 1))) ψ
  let atZ : L.BoundedFormula Empty (n + 2) :=
    BoundedFormula.relabel
      (Fin.snoc (α := fun _ => Empty ⊕ Fin (n + 2))
        (fun i : Fin n => Sum.inr i.castSucc.castSucc) (Sum.inr (Fin.last (n + 1)))) ψ
  let zEqY : L.BoundedFormula Empty (n + 2) :=
    Term.bdEqual (&(Fin.last (n + 1))) (&((Fin.last n).castSucc))
  (BoundedFormula.ex (atY ⊓ BoundedFormula.all (atZ.imp zEqY))).alls

/-- **Defining axiom of a function symbol.** For an `L`-formula `ψ(x₁, …, xₙ, y)` with free
variables indexed by `Fin (n + 1)`, the last one being `y`, the `L*`-sentence
`∀ x₁ ⋯ ∀ xₙ ∀ y (f(x₁, …, xₙ) = y ↔ ψ(x₁, …, xₙ, y))`, with `f` the new function symbol.

Source: introduced here, for the defining axiom of L. van den Dries, *Mathematical Logic
(Math 570) Lecture Notes*, Fall 2007, Section 4.5, p. 71 (not read; unverified). -/
def definingAxiom {L : Language.{u, v}} {n : ℕ} (ψ : L.Formula (Fin (n + 1))) :
    (extendedLanguage L n).Sentence :=
  (BoundedFormula.iff
    (Term.bdEqual (Term.func (newFunction L n) fun i : Fin n => &(i.castSucc)) (&(Fin.last n)))
    (LHom.sumInl.onBoundedFormula
      (BoundedFormula.relabel (fun i : Fin (n + 1) => (Sum.inr i : Empty ⊕ Fin (n + 1))) ψ))).alls

/-- **Extended theory.** For an `L`-theory `T` and an `L`-formula `ψ(x₁, …, xₙ, y)`, the theory
`T* = T ∪ {ϑ_f}` in the language `L* = L ∪ {f}`: the axioms of `T`, carried into `L*`, together
with the defining axiom `ϑ_f` of the new function symbol.

Source: introduced here, for the theory of an extension by a definition of a function symbol of
L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5, p. 71
(not read; unverified). -/
def extendedTheory {L : Language.{u, v}} {n : ℕ} (T : L.Theory) (ψ : L.Formula (Fin (n + 1))) :
    (extendedLanguage L n).Theory :=
  LHom.sumInl.onTheory T ∪ {definingAxiom ψ}

end Cslib.Logic.FOL.DefinedFunctionSymbol
