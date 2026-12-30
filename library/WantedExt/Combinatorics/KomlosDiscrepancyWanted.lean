/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.KomlosSublogUpperBound
public import MathlibExt.Combinatorics.KuniskyKomlosLowerBound
public import MathlibExt.Combinatorics.NikolovVectorColoring
public import MathlibExt.Combinatorics.VectorDiscrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.KomlosDiscrepancyBdg2019NumericalSqrtLogUpperBoundHolds
public import MathlibExt.Combinatorics.KomlosConstantBound

/-!
# Source requests for the Komlós discrepancy constant

The actual finite matrix and Euclidean vector optimizers are implemented
upstream. These source propositions and private ProofWanted records are not
proofs, assumptions, or claims of verified numerical certificates.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MatrixDiscrepancy

namespace KomlosDiscrepancyWanted

/-- **Statement of Banaszczyk's Komlós bound.** The proposition that there are a real constant
$c > 0$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$, the Komlós
constant in dimension $n$ is at most $c \sqrt{\log n}$, where $\log$ is the natural logarithm.

Source: optimization catalogue C24a, line 36, Banaszczyk (1998), also reported
in retained BJ2025 introduction and BDG2019 Theorem `komlos`. -/
def banaszczyk1998SqrtLogUpperBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal (c * Real.sqrt (Real.log n))

/-- **Banaszczyk's bound for the Komlós problem.** There are a real constant $c > 0$ and a
natural number $N \ge 3$ such that for every natural number $n \ge N$, the Komlós constant in
dimension $n$ is at most $c \sqrt{\log n}$, where $\log$ is the natural logarithm.

Source: optimization catalogue C24a, line 36, Banaszczyk (1998). -/
theorem_wanted banaszczyk1998SqrtLogUpperBound_holds : banaszczyk1998SqrtLogUpperBound

end KomlosDiscrepancyWanted
