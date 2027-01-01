/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.IndependentWordEquationSystems

/-!
# Independent systems admitting a nonperiodic solution

`System` is a set of constant-free equations. `Solves` tests one substitution on the
whole set, and `Independent` rules out a proper subsystem with the same solutions.
The supremum in `independentSize` assigns zero to an empty family of systems. For the
primed extremum we distinguish that case from a maximum attained by the empty system.
-/

public section

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

/-- **Size of independent systems with a nonperiodic solution.** For an alphabet $A$ with
at least two letters and $n \ge 2$ unknowns, $\mathrm{IS}'(n)$ measures the sizes of
independent systems of constant-free word equations admitting a common solution whose
images are not all powers of one word. Substitutions may erase unknowns. Independence
compares all solutions, not just nonperiodic ones, over the same alphabet.

The value is infinity if such a system can be infinite, otherwise $\mathrm{ub}$ if the
finite sizes are unbounded, and otherwise the largest size. Here each natural number is
below $\mathrm{ub}$, which is below infinity. With fewer than two unknowns or fewer than
two letters every substitution is periodic. We use `none` in these cases, not a maximum
of zero: even the empty system fails the nonperiodicity requirement.

Source: [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
(§2, pp. 2–3 and §4, p. 4)][karhumakiSaarela2015chains]. The empty-family convention is ours. -/
noncomputable def nonperiodicIndependentSize (A : Type*) (n : ℕ) : Option SizeLimit := by
  classical
  exact if 2 ≤ n ∧ Nontrivial A then some (independentSize A (Fin n) true) else none

open scoped Classical in
-- Unfold the domain check without exposing the implementation of the size function.
lemma nonperiodicIndependentSize_def (A : Type*) (n : ℕ) :
    nonperiodicIndependentSize A n =
      if 2 ≤ n ∧ Nontrivial A then some (independentSize A (Fin n) true) else none := by
  simp only [nonperiodicIndependentSize]

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
