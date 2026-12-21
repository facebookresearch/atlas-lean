/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.NonperiodicIndependentSize

/-!
# Periodicity and sizes of independent systems

The two targets concern solutions on two unknowns and the comparison obtained by
forgetting the nonperiodicity requirement, respectively.
-/

public section

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

/-- **Periodicity for two unknowns.** Let $u = v$ be a constant-free equation over two
unknowns with $u \ne v$. For any alphabet, if substituting words for the unknowns makes
both sides equal, both words are powers of a single word. The empty word is allowed
as an image and exponents may be zero.

Source: [Š. Holub and J. Žemlička, *Algebraic properties of word equations*
(§1, p. 1 and §2, p. 2)][holubZemlicka2014equations]. -/
theorem_wanted Equation.isPeriodicSubstitution_of_satisfiedBy {A : Type*}
    {e : Equation (Fin 2)} {σ : Fin 2 → List A} (hne : ¬ e.IsTrivial) (hs : e.SatisfiedBy σ) :
    IsPeriodicSubstitution σ

/-- **Dropping the nonperiodic solution requirement.** Whenever the primed size is defined
(at least two letters in the alphabet $A$ and at least two unknowns), it is at most the
unrestricted size: $\mathrm{IS}'(n) \le \mathrm{IS}(n)$. Both sizes count equations in an
independent system of constant-free word equations over $n$ unknowns. Only the primed
size requires a solution whose images are not all powers of one word. Finite sizes precede
unbounded finite sizes, which in turn precede the existence of an infinite system.

Source: [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
(§2, p. 3 and §4, pp. 4–5, first inequality)][karhumakiSaarela2015chains]. -/
theorem_wanted nonperiodicIndependentSize_le_independentSize {A : Type*} {n : ℕ} {m : SizeLimit}
    (hm : nonperiodicIndependentSize A n = some m) : m ≤ independentSize A (Fin n) false

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
