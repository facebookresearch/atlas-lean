/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Moments.Variance

/-!
# The Lawler–Sokal form of Cheeger's inequality for reversible Markov kernels

For a Markov kernel `P` on a probability space `(X, π)`, reversible with respect to `π`, the
spectral gap `γ` (the infimum of the Dirichlet form over the variance on `L²(π)`) and the
Lawler–Sokal conductance `k` (the infimum over measurable sets `A` with `0 < π(A) < 1` of the
flow out of `A` over `π(A) π(Aᶜ)`) satisfy `k² / 8 ≤ γ ≤ k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.ReversibleKernelCheeger

/-- **The Lawler–Sokal form of Cheeger's inequality for reversible Markov kernels.**
Let `π` be a probability measure on a measurable space `X` and `P` a Markov kernel on `X` that is
reversible with respect to `π` (Mathlib's `Kernel.IsReversible`: the flow `∫_A P(x, B) π(dx)`
from `A` to `B` equals the flow from `B` to `A` for all measurable `A` and `B`). Write
`ℰ(f) = ½ ∫∫ |f(x) - f(y)|² P(x, dy) π(dx)` for the Dirichlet form, `γ` for the infimum of
`ℰ(f) / Var_π(f)` over the `f ∈ L²(π)` with nonzero variance, and `k` for the infimum of
`(∫_A P(x, Aᶜ) π(dx)) / (π(A) π(Aᶜ))` over the measurable sets `A` with `0 < π(A) < 1`.
Then `k² / 8 ≤ γ ≤ k`. All these quantities are taken in `[0, ∞]`, so an empty infimum is `∞`,
and the variance is Mathlib's `evariance` of the representative of `f`.

Source: G. F. Lawler and A. D. Sokal, *Bounds on the L² spectrum for Markov chains and Markov
processes: a generalization of Cheeger's inequality*, Trans. Amer. Math. Soc. 309 (1988),
557–580, Theorem 2.1, as reported by M.-F. Chen and F.-Y. Wang, *Cheeger's inequalities for
general symmetric forms and existence criteria for spectral gap*, arXiv:math/9804150v1, §1, the
theorem of Lawler and Sokal, inequality (1.7) with `J(dx, dy) = π(dx) P(x, dy)`, no killing
measure and `M = 1`; their `λ₁` and `k` are (1.2) and (1.4). -/
public theorem_wanted cheeger_inequality {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π] (P : Kernel X X) [IsMarkovKernel P] (hP : P.IsReversible π) :
    let dirichletForm : (X → ℝ) → ℝ≥0∞ := fun f =>
      2⁻¹ * ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 ∂(P x) ∂π
    let gap : ℝ≥0∞ := ⨅ (f : Lp ℝ 2 π) (_ : evariance f π ≠ 0),
      dirichletForm f / evariance f π
    let conductance : ℝ≥0∞ :=
      ⨅ (A : Set X) (_ : MeasurableSet A) (_ : 0 < π A) (_ : π A < 1),
        (∫⁻ x in A, P x Aᶜ ∂π) / (π A * π Aᶜ)
    conductance ^ 2 / 8 ≤ gap ∧ gap ≤ conductance

end MathlibExt.Probability.ReversibleKernelCheeger
