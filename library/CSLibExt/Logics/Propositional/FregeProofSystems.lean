/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CookReckhowProperties
public import CSLibExt.Logics.Propositional.NaturalDeduction.FunctionalCompleteness

/-!
# Frege proof systems

A Frege system is a finite collection of sound rule schemes that is implicationally complete.
Derivations are finite formula sequences whose lines are premises or substitution instances of
rules with earlier premises; proofs are premise-free derivations. Length counts lines and size
counts occurrences of units and propositional variables.

The formula language fixes the complete basis $\bot, \wedge, \vee, \to$ used by the repository's
Cook–Reckhow specialization. A primitive negation translates as $\neg A := A \to \bot$. The
source's size counts occurrences of units, atoms and variables, whereas an all-symbols convention
also counts binary connectives; for a formula these counts differ by the linear relation
$2s-1$, where $s$ is the source's count.

## Main definitions

* `Cslib.Logic.Frege.FregeRule`, `Cslib.Logic.Frege.FregeRule.IsSound`.
* `Cslib.Logic.Frege.IsFregeSystem`.
* `Cslib.Logic.Frege.IsDerivation`, `Cslib.Logic.Frege.IsProof`.
* `Cslib.Logic.Frege.length`, `Cslib.Logic.Frege.size`.

## References

* Paola Bruscoli and Alessio Guglielmi, "On the proof complexity of deep inference",
  *ACM Transactions on Computational Logic* 10(2):14, 2009, Definition 4.1 and Remark 4.5,
  https://doi.org/10.1145/1462179.1462186.
-/

@[expose] public section

namespace Cslib.Logic.Frege

open Cslib.Logic.LegacyPL (Proposition)

/-- Formulas for Frege rule schemes: natural-number variables over the functionally complete
basis $\bot, \wedge, \vee, \to$. A primitive negation is represented by $\neg A := A \to \bot$.

Source: Bruscoli and Guglielmi, Definition 4.1 (complete connective basis) and Remark 4.5
(formula variables may replace the atom-variable distinction). -/
abbrev FregeFormula := Proposition (WithBot ℕ)

/-- Uniformly replace the natural-number variables of a Frege formula, leaving falsum fixed.

Source: Bruscoli and Guglielmi, Definition 4.1 and Remark 4.5. -/
def substitute (σ : ℕ → FregeFormula) : FregeFormula → FregeFormula :=
  Proposition.subst (WithBot.recBotCoe (⊥ : FregeFormula) σ)

/-- Semantic consequence for finite lists of Frege formulas: every Boolean valuation that sends
falsum to false and makes each premise true also makes the conclusion true.

Source: Bruscoli and Guglielmi, Definition 4.1, which phrases this as validity of the implication
from the conjunction of the premises to the conclusion. -/
def SemanticallyEntails (Γ : List FregeFormula) (A : FregeFormula) : Prop :=
  ∀ v : WithBot ℕ → Bool, v ⊥ = false →
    (∀ B ∈ Γ, B.evalBool v = true) → A.evalBool v = true

/-- A Frege rule scheme, with a finite list of premise schemes and one conclusion scheme. An empty
premise list is an axiom scheme; the conclusion makes the source's tuple nonempty.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
structure FregeRule where
  /-- The premise schemes. -/
  premises : List FregeFormula
  /-- The conclusion scheme. -/
  conclusion : FregeFormula
  deriving DecidableEq

namespace FregeRule

/-- An instance of a rule scheme whose instantiated premises all occur among the earlier lines.
One uniform substitution is shared by the premises and conclusion.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
def IsInstance (r : FregeRule) (earlier : List FregeFormula) (A : FregeFormula) : Prop :=
  ∃ σ : ℕ → FregeFormula,
    substitute σ r.conclusion = A ∧ ∀ B ∈ r.premises, substitute σ B ∈ earlier

/-- A rule scheme is sound when every uniform substitution instance preserves truth.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
def IsSound (r : FregeRule) : Prop :=
  ∀ σ : ℕ → FregeFormula,
    SemanticallyEntails (r.premises.map (substitute σ)) (substitute σ r.conclusion)

end FregeRule

/-- A derivation from premises $\Gamma$ is a formula sequence in which each line belongs to
$\Gamma$, or is the conclusion of one substitution instance of a system rule whose instantiated
premises occur earlier in the sequence.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
def IsDerivation (F : Finset FregeRule) (Γ d : List FregeFormula) : Prop :=
  ∀ i : Fin d.length,
    d.get i ∈ Γ ∨ ∃ r ∈ F, r.IsInstance (d.take i) (d.get i)

/-- A proof of $A$ is a derivation from no premises whose final line is $A$.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
def IsProof (F : Finset FregeRule) (A : FregeFormula) (d : List FregeFormula) : Prop :=
  IsDerivation F [] d ∧ d.getLast? = some A

/-- The length of a derivation is its number of formula lines.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
def length (d : List FregeFormula) : ℕ := d.length

/-- The number of unit and propositional-variable occurrences in a Frege formula. Binary
connectives are not counted. Thus the corresponding all-symbols count is $2s-1$ for a formula of
source size $s$.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
def formulaSize : FregeFormula → ℕ
  | .atom _ => 1
  | .and A B | .or A B | .imp A B => formulaSize A + formulaSize B

/-- The size of a derivation is the total number of unit and propositional-variable occurrences in
its lines. An all-symbols convention is linearly related because each formula with source size $s$
has $s-1$ binary-connective occurrences.

Source: Bruscoli and Guglielmi, Definition 4.1. -/
def size (d : List FregeFormula) : ℕ := (d.map formulaSize).sum

/-- **Frege proof system.** A finite collection of rule schemes is a Frege system exactly when each
rule is sound and the collection is implicationally complete: every semantic consequence of a
finite premise list has a derivation ending in that conclusion.

Source: Paola Bruscoli and Alessio Guglielmi, "On the proof complexity of deep inference",
*ACM Transactions on Computational Logic* 10(2):14, 2009, Definition 4.1,
https://doi.org/10.1145/1462179.1462186. -/
def IsFregeSystem (F : Finset FregeRule) : Prop :=
  (∀ r ∈ F, r.IsSound) ∧
    ∀ Γ A, SemanticallyEntails Γ A → ∃ d, IsDerivation F Γ d ∧ d.getLast? = some A

end Cslib.Logic.Frege
