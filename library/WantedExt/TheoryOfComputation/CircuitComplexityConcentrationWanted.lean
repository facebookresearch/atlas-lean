/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Circuit.MinimumCircuitSize
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Concentration of circuit complexity under product distributions
-/

@[expose] public section

namespace WantedExt.TheoryOfComputation.CircuitComplexityConcentration

open Cslib.CircuitComplexityWanted (circuitComplexity)
open MeasureTheory

set_option autoImplicit false

/-- Golovnev et al. give the following concentration bound. For $n \ge 1$, put $N = 2^n$ and
sample the $N$ entries of a Boolean truth table independently, with any probability law on each
entry. Let $s(T)$ be the minimum number of operation gates in a De Morgan circuit computing the
$n$-variable function with lexicographically ordered truth table $T$. The allowed gates are binary
AND, binary OR, NOT and the constants. If $m$ is the expectation of $s(T)$ under the product law,
then $|s(T) - m| \le \sqrt{N}\, n^2$ with probability at least $1 - 2^{-n}$.

Source: [A. Golovnev, R. Ilango, R. Impagliazzo, V. Kabanets, A. Kolokolova and A. Tal,
*AC^0[p] Lower Bounds Against MCSP via the Coin Problem*, ICALP 2019
(Theorems 2.3 and 3.1)][golovnev2019mcspcoin] (not read; unverified). -/
theorem_wanted circuitComplexity_concentration (n : ℕ) (hn : 1 ≤ n)
    (μ : Fin (2 ^ n) → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)] :
    let spec := circuitComplexity n
    let size : (Fin (2 ^ n) → Bool) → ℝ := fun T => spec.complexity (spec.truthTableEquiv.symm T)
    let P := Measure.pi μ
    let mean := ∫ T, size T ∂P
    1 - ((2 : ℝ) ^ n)⁻¹ ≤ P.real {T | |size T - mean| ≤ Real.sqrt (2 ^ n) * (n : ℝ) ^ 2}

end WantedExt.TheoryOfComputation.CircuitComplexityConcentration

end
