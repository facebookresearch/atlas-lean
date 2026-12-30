/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.NonperiodicIndependentSize
public import CSLibExt.TheoryOfComputation.IndependentWordEquationSystemsNonperiodicIndependentSizeLeIndependentSize

/-!
# Periodicity of solutions on two unknowns

The target concerns the solutions of a nontrivial constant-free equation on two unknowns.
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

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
