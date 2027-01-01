/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.VerificationModuloAxioms

@[expose] public section

universe u v w

namespace WantedExt.ComputerScience.EffectivelyPropositionalAxiomsWanted

open UninterpretedPrograms UninterpretedPrograms.ModuloAxioms

/-- **Variable or constant term.** A term $t$ qualifies exactly when it is a variable $x$ or a
constant symbol $c$ applied to no arguments. The test is syntactic: it does not ask whether $t$
is equal in some model to a constant. -/
def variableOrConstant {L : FirstOrder.Language.{u, v}} {α : Type w}
    (t : L.Term α) : Prop :=
  (∃ x : α, t = .var x) ∨ ∃ c : L.Constants, t = .func c Fin.elim0

/-- **Quantifier-free matrix over variables and constants.** A formula qualifies exactly when it
is built from falsity, equalities and relation atoms by implication, contains no quantifier, and
every term in its atoms is a variable or a constant. Falsity and implication are the primitive
Boolean connectives of bounded formulas. -/
def flatMatrix {L : FirstOrder.Language.{u, v}} {α : Type w} :
    {n : Nat} → L.BoundedFormula α n → Prop
  | _, .falsum => True
  | _, .equal s t => variableOrConstant s ∧ variableOrConstant t
  | _, .rel _ ts => ∀ i, variableOrConstant (ts i)
  | _, .imp φ ψ => flatMatrix φ ∧ flatMatrix ψ
  | _, .all _ => False

/-- **Universal block over a matrix.** For $m\ge 0$, a formula qualifies exactly when it is
$\forall y_1\cdots\forall y_m.\,\psi$ with exactly $m$ universal quantifiers and $\psi$ a
quantifier-free matrix over variables and constants; no existential quantifier follows the
universal block. -/
def universalTail {L : FirstOrder.Language.{u, v}} {α : Type w} :
    Nat → {n : Nat} → L.BoundedFormula α n → Prop
  | 0, _, φ => flatMatrix φ
  | m + 1, n, φ =>
      ∃ ψ : L.BoundedFormula α (n + 1), φ = .all ψ ∧ universalTail m ψ

/-- **Quantifier blocks of prescribed lengths.** A formula has shape $(k,m)$ if it consists
of $k$ existential quantifiers followed by $m$ universal quantifiers and a quantifier-free
Boolean combination of equalities and relation atoms. Every term in an atom must be a
variable or a constant. Both block lengths may be zero. -/
def HasPrefixShape {L : FirstOrder.Language.{u, v}} {α : Type w} :
    Nat → Nat → {n : Nat} → L.BoundedFormula α n → Prop
  | 0, m, _, φ => universalTail m φ
  | k + 1, m, n, φ =>
      ∃ ψ : L.BoundedFormula α (n + 1), φ = ψ.ex ∧ HasPrefixShape k m ψ

/-- **Effectively propositional axioms.** A sentence is admitted exactly when it has the form
$\exists x_1\cdots\exists x_k\,\forall y_1\cdots\forall y_m.\,\psi$, where $k,m\geq 0$
and $\psi$ is a quantifier-free Boolean combination of equalities and relation atoms whose
terms are variables and constants only.

Fix a finite set of variables, an algebraic signature with a distinct initial-value constant
for each variable, and relation symbols of specified arities. For a list $A$ of admitted
sentences, use the ordinary verification predicate modulo the set of entries of $A$, on
programs coherent modulo that set and Boolean equality-and-relation postconditions. The list
may be empty, and neither order nor repetitions affect the theory. Only the axioms are
restricted: program assignments may still apply positive-arity function symbols.

Sources: U. Mathur, P. Madhusudan and M. Viswanathan, *What's Decidable About Program
Verification Modulo Axioms?*, TACAS 2020, §§3.1, 3.3 and 5.1; arXiv:1910.10889v2,
Appendix B.1. Y. M. Y. Feldman, O. Padon, N. Immerman, M. Sagiv and S. Shoham,
*Bounded Quantifier Instantiation for Checking Inductive Invariants*, LMCS 15(3), 2019,
§2.1. -/
def_wanted effectivelyPropositionalAxioms {V : Type v} [Fintype V]
    (S : Signature.{u, v} V) (R : Nat → Type u) :
    let L := relationalLanguage S R
    (E : {p : L.Sentence → Prop //
      ∀ θ, p θ ↔ ∃ k m : Nat, HasPrefixShape k m θ}) ×
      ((A : List L.Sentence) → (∀ θ ∈ A, E.val θ) →
        let T : L.Theory := {θ | θ ∈ A}
        {verifies :
            {s : RelationalProgram S R // ProgramCoherentModulo.{u, v, w} S R T s} →
              RelationalPostcondition V R → Prop //
          verifies = (verificationModuloAxioms.{u, v, w} S R T).val})

end WantedExt.ComputerScience.EffectivelyPropositionalAxiomsWanted
