/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Syntax
public import MathlibExt.ModelTheory.RelationalLanguage

/-!
# Extension by definition of a relation symbol: the extended language and theory

Let `L` be a first-order language, `n` a natural number and `ψ(x₁, …, xₙ)` an `L`-formula with
free variables indexed by `Fin n`. This file defines the language `L* = L ∪ {R}` with a new
`n`-ary relation symbol `R`, the defining axiom `ϑ_R = ∀ x₁ ⋯ ∀ xₙ (R(x₁, …, xₙ) ↔ ψ(x₁, …, xₙ))`,
and the extended theory `T* = T ∪ {ϑ_R}` of an `L`-theory `T`.

## Main definitions

* `extendedLanguage L n`: the language `L* = L ∪ {R}`, the sum of `L` and the relational language
  `FirstOrder.Language.ofArity` with one relation symbol, of arity `n`.
* `newRelation L n`: the new relation symbol `R`.
* `definingAxiom ψ`: the defining axiom `ϑ_R`.
* `extendedTheory T ψ`: the theory `T* = T ∪ {ϑ_R}` in the language `L*`.

## References

* L. Halbeisen and R. Krapf, *Gödel's Theorems and Zermelo's Axioms: A Firm Foundation of
  Mathematics*, Birkhäuser, Basel, 2020 (not read; unverified).
* L. Halbeisen, ETH Zürich lecture notes, Chapter 6,
  <https://people.math.ethz.ch/~halorenz/4students/LogikGT/Ch06.pdf>, Theorem 6.1,
  pp. 69–71 (not read; unverified).
* L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5,
  extension by a definition of a relation symbol, p. 71 (not read; unverified).
-/

@[expose] public section

namespace FirstOrder.Language.DefinedRelationSymbol

universe u v

/-- **Language extended by one relation symbol.** For a first-order language `L` and a natural
number `n`, the language `L* = L ∪ {R}`: the sum of `L` and the relational language whose only
symbol is one `n`-ary relation symbol `R`.

Source: introduced here, for the language of an extension by a definition of a relation symbol
of L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5,
p. 71 (not read; unverified). -/
abbrev extendedLanguage (L : Language.{u, v}) (n : ℕ) : Language.{u, v} :=
  L.sum (ofArity fun _ : Unit => n)

/-- **The new relation symbol.** The `n`-ary relation symbol `R` of `L* = L ∪ {R}`.

Source: introduced here, for the new symbol of an extension by a definition of a relation symbol
of L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5,
p. 71 (not read; unverified). -/
def newRelation (L : Language.{u, v}) (n : ℕ) : (extendedLanguage L n).Relations n :=
  Sum.inr ⟨(), rfl⟩

/-- **Defining axiom of a relation symbol.** For an `L`-formula `ψ(x₁, …, xₙ)` with free
variables indexed by `Fin n`, the `L*`-sentence `∀ x₁ ⋯ ∀ xₙ (R(x₁, …, xₙ) ↔ ψ(x₁, …, xₙ))`, with
`R` the new relation symbol.

Source: introduced here, for the defining axiom of L. van den Dries, *Mathematical Logic
(Math 570) Lecture Notes*, Fall 2007, Section 4.5, p. 71 (not read; unverified). -/
def definingAxiom {L : Language.{u, v}} {n : ℕ} (ψ : L.Formula (Fin n)) :
    (extendedLanguage L n).Sentence :=
  (BoundedFormula.iff ((newRelation L n).boundedFormula fun i => &i)
    (LHom.sumInl.onBoundedFormula
      (BoundedFormula.relabel (fun i : Fin n => (Sum.inr i : Empty ⊕ Fin n)) ψ))).alls

/-- **Extended theory.** For an `L`-theory `T` and an `L`-formula `ψ(x₁, …, xₙ)`, the theory
`T* = T ∪ {ϑ_R}` in the language `L* = L ∪ {R}`: the axioms of `T`, carried into `L*`, together
with the defining axiom `ϑ_R` of the new relation symbol.

Source: introduced here, for the theory of an extension by a definition of a relation symbol of
L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007, Section 4.5, p. 71
(not read; unverified). -/
def extendedTheory {L : Language.{u, v}} {n : ℕ} (T : L.Theory) (ψ : L.Formula (Fin n)) :
    (extendedLanguage L n).Theory :=
  LHom.sumInl.onTheory T ∪ {definingAxiom ψ}

end FirstOrder.Language.DefinedRelationSymbol
