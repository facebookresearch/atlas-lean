/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.Consistency
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Satisfiability
public import MathlibExt.ModelTheory.DefinedRelationSymbol

/-!
# Extension by definition of a relation symbol

Let `L` be a first-order language, `T` a consistent `L`-theory, `n ≥ 1`, and `ψ` an `L`-formula
with free variables among `x₁, …, xₙ` (indexed by `Fin n`). Add a new `n`-ary relation symbol `R`
to get `L* = L ∪ {R}`, and let `T* = T ∪ {ϑ_R}` with the defining axiom
`ϑ_R = ∀ x₁ ⋯ ∀ xₙ (R(x₁, …, xₙ) ↔ ψ(x₁, …, xₙ))`. Then every nonempty model of `T` expands uniquely
to a model of `T*`, interpreting `R` as the relation defined by `ψ`; every `L*`-formula is
`T*`-equivalent to an `L`-formula with no new free variables, which equals it when `R` does not
occur and is provable from `T` whenever the original is provable from `T*` (so `T*` is
conservative over `T`); and the expansion has the same `0`-definable relations as the model.

The language `L*`, the symbol `R`, the defining axiom and `T*` are those of
`MathlibExt/ModelTheory/DefinedRelationSymbol` (`extendedLanguage L n` is the sum of `L` with the
relational language `ofArity` having one relation symbol, of arity `n`). Formulas are Mathlib's
first-order formulas (with equality, built from atomic formulas by `⊥`, `→` and `∀`), provability
is main's natural deduction `Cslib.Logic.FOL.Provable`, consistency is
`Cslib.Logic.FOL.Consistent`, and `0`-definability is Mathlib's `Set.Definable ∅`. Provability and
consistency are over the variables `v₀, v₁, v₂, …`, indexed by `ℕ`: the formulas of clause 2 have
free variables there, and the sentences of `T` and `T*`, and the sentence `σ` of the
conservativity claim, are read as such formulas by `Formula.relabel Empty.elim`, the repository's
standard provability for theories.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cslib.Logic.FOL FirstOrder.Language.DefinedRelationSymbol

namespace WantedExt.Logic.ExtensionByDefinedRelationWanted

universe u v w

/-- **Extension by definition of a relation symbol preserves provability and definability.**
Let `L` be a first-order language, `T` a consistent `L`-theory, `n ≥ 1`, `ψ` an `L`-formula with
free variables indexed by `Fin n`, `L* = L ∪ {R}` for a new `n`-ary relation symbol `R`, and
`T* = T ∪ {ϑ_R}` (`extendedTheory T ψ`). Consistency and provability are over variables indexed
by `ℕ`, sentences being read as formulas by `Formula.relabel Empty.elim`.

1. Every nonempty model `M` of `T` has exactly one `L*`-structure that expands its `L`-structure
   and is a model of `T*`, and in it `R(a₁, …, aₙ)` holds exactly when `M ⊨ ψ(a₁, …, aₙ)`.
2. For every `L*`-formula `φ` there is an `L`-formula `φ̃` whose free variables are among those of
   `φ`, with `φ̃ = φ` whenever `R` does not occur in `φ` (`φ` is the image of an `L`-formula), such
   that `T* ⊢ φ ↔ φ̃`, and `T ⊢ φ̃` whenever `T* ⊢ φ`. In particular, for every `L`-sentence `σ`,
   `T* ⊢ σ` if and only if `T ⊢ σ`.
3. For every nonempty model `M` of `T` with its expansion to a model of `T*`, every `k` and every
   `S ⊆ Mᵏ`, `S` is `0`-definable in `M` if and only if it is `0`-definable in the expansion.

Sources:
- L. Halbeisen and R. Krapf, *Gödel's Theorems and Zermelo's Axioms: A Firm Foundation of
  Mathematics*, Birkhäuser, Basel, 2020 (not read; unverified); L. Halbeisen's ETH Zürich lecture
  notes, Chapter 6, <https://people.math.ethz.ch/~halorenz/4students/LogikGT/Ch06.pdf>,
  Theorem 6.1 and its proof, pp. 69–71 (not read; unverified).
- L. van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall 2007,
  <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>, Section 4.5,
  Proposition 4.5.2, p. 71 (not read; unverified). -/
public theorem_wanted extension_by_defined_relation (L : Language.{u, v}) (T : L.Theory)
    (hT : Consistent (Formula.relabel (Empty.elim : Empty → ℕ) '' T)) (n : ℕ) (hn : 1 ≤ n)
    (ψ : L.Formula (Fin n)) :
    (∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T →
      (∃! S : (extendedLanguage L n).Structure M,
        @LHom.IsExpansionOn L (extendedLanguage L n) LHom.sumInl M _ S ∧
          @Theory.Model (extendedLanguage L n) M S (extendedTheory T ψ)) ∧
      ∀ S : (extendedLanguage L n).Structure M,
        @LHom.IsExpansionOn L (extendedLanguage L n) LHom.sumInl M _ S →
          @Theory.Model (extendedLanguage L n) M S (extendedTheory T ψ) →
            ∀ a : Fin n → M, S.RelMap (newRelation L n) a ↔ ψ.Realize a) ∧
    (∀ φ : (extendedLanguage L n).Formula ℕ, ∃ φ' : L.Formula ℕ,
      φ'.freeVarFinset ⊆ φ.freeVarFinset ∧
      (∀ χ : L.Formula ℕ, φ = LHom.sumInl.onFormula χ → φ' = χ) ∧
      Provable (Formula.relabel Empty.elim '' extendedTheory T ψ)
        (φ.iff (LHom.sumInl.onFormula φ')) ∧
      (Provable (Formula.relabel Empty.elim '' extendedTheory T ψ) φ →
        Provable (Formula.relabel Empty.elim '' T) φ')) ∧
    (∀ σ : L.Sentence,
      Provable (α := ℕ) (Formula.relabel Empty.elim '' extendedTheory T ψ)
          (Formula.relabel Empty.elim (LHom.sumInl.onSentence σ)) ↔
        Provable (α := ℕ) (Formula.relabel Empty.elim '' T) (Formula.relabel Empty.elim σ)) ∧
    ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ S : (extendedLanguage L n).Structure M,
        @LHom.IsExpansionOn L (extendedLanguage L n) LHom.sumInl M _ S →
          @Theory.Model (extendedLanguage L n) M S (extendedTheory T ψ) →
            ∀ (k : ℕ) (s : Set (Fin k → M)),
              (Set.Definable (∅ : Set M) L s ↔
                letI := S; Set.Definable (∅ : Set M) (extendedLanguage L n) s)

end WantedExt.Logic.ExtensionByDefinedRelationWanted
