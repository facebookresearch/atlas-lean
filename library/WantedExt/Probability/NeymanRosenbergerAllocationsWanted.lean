/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr

namespace WantedExt.Probability.NeymanRosenbergerAllocationsWanted

/-- **Neyman and Rosenberger optimal binary-trial allocations.** For success probabilities
`pA, pB ∈ (0, 1)`, put `qA = 1 - pA`, `qB = 1 - pB`,
`V ρ = pA * qA / ρ + pB * qB / (1 - ρ)` and
`F ρ = (ρ * qA + (1 - ρ) * qB) * V ρ`.
On `(0, 1)`, `V` is strictly convex and has the unique global minimizer
`ρN = √(pA * qA) / (√(pA * qA) + √(pB * qB))`.
The unique global minimizer of `F` is
`ρR = √pA / (√pA + √pB)`, and `ρR > 1 / 2` if and only if `pA > pB`.
Both minimizers belong to `(0, 1)`.
For every positive variance bound `v₀` and interior allocation `ρ`, the real-valued
sample size `n = V ρ / v₀` is positive, satisfies `V ρ / n = v₀`, and has expected
failures `n * (ρ * qA + (1 - ρ) * qB) = F ρ / v₀`.
Fixed power is interpreted through this Wald variance surrogate.

Source: W. F. Rosenberger, N. Stallard, A. Ivanova, C. N. Harper, and M. L. Ricks,
"Optimal adaptive designs for binary response trials", Biometrics 57(3) (2001),
909–913, Section 2, https://doi.org/10.1111/j.0006-341X.2001.00909.x.

Source: F. Hu and W. F. Rosenberger, The Theory of Response-Adaptive Randomization in
Clinical Trials, Wiley (2006), Chapter 2, https://doi.org/10.1002/047005588X. -/
public theorem_wanted neyman_rosenberger_optimal_allocations
    (pA pB : ℝ) (hpA : pA ∈ Set.Ioo 0 1) (hpB : pB ∈ Set.Ioo 0 1) :
    let qA := 1 - pA
    let qB := 1 - pB
    let V : ℝ → ℝ := fun ρ => pA * qA / ρ + pB * qB / (1 - ρ)
    let F : ℝ → ℝ := fun ρ => (ρ * qA + (1 - ρ) * qB) * V ρ
    let ρN := Real.sqrt (pA * qA) / (Real.sqrt (pA * qA) + Real.sqrt (pB * qB))
    let ρR := Real.sqrt pA / (Real.sqrt pA + Real.sqrt pB)
    StrictConvexOn ℝ (Set.Ioo 0 1) V ∧
    (ρN ∈ Set.Ioo 0 1 ∧ IsMinOn V (Set.Ioo 0 1) ρN ∧
      ∀ ρ ∈ Set.Ioo 0 1, V ρ = V ρN ↔ ρ = ρN) ∧
    (ρR ∈ Set.Ioo 0 1 ∧ IsMinOn F (Set.Ioo 0 1) ρR ∧
      ∀ ρ ∈ Set.Ioo 0 1, F ρ = F ρR ↔ ρ = ρR) ∧
    ((1 : ℝ) / 2 < ρR ↔ pB < pA) ∧
    ∀ v₀ : ℝ, 0 < v₀ → ∀ ρ ∈ Set.Ioo 0 1,
      let n := V ρ / v₀
      0 < n ∧ V ρ / n = v₀ ∧ n * (ρ * qA + (1 - ρ) * qB) = F ρ / v₀

end WantedExt.Probability.NeymanRosenbergerAllocationsWanted
