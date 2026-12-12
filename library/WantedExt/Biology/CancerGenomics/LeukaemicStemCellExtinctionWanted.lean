/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

/-!
# Extinction threshold of the leukaemic stem cell model

Doumic-Jauffret, Kim and Perthame's stability results for the zero steady state of the reduced
PDE model of leukaemic stem cells,
`Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction.Model`: quiescent cells `A(t)` and
proliferating cells of maturity `x ∈ [0, 1]` with density `Ω(x, t)`,

  `dA/dt = -ω(Ω_tot) A + ∫₀¹ α(x, A) Ω(x, t) dx`, `∂ₜΩ + ρd ∂ₓΩ = (b - α(x, A)) Ω`,
  `Ω(0, t) = (ω(Ω_tot) / ρd) A(t)`, `Ω_tot(t) = ∫₀¹ Ω(x, t) dx`,

with the reproduction threshold
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`. If `ℛ ≤ 1`, the zero steady state
is globally attractive among nonnegative solutions; if `ℛ > 1`, it is unstable. Since a nonzero
steady state exists, and is then unique, exactly when `ℛ > 1` (`Model.steadyState_threshold`), the
zero state is stable exactly when it is the only steady state.

Solutions are the nonnegative solutions of `Model.IsSolution`: continuous, with the transport
equation read along the characteristic direction `(ρd, 1)`. Global attractivity is the
convergence of `A(t)` and of the total proliferating population `∫₀¹ Ω(x, t) dx` to `0`
(`Model.ZeroGloballyAttractive`); instability is the failure of Lyapunov stability for the total
population `A + ∫₀¹ Ω` (`Model.ZeroStable`), which includes the existence of nonnegative
solutions from arbitrarily small initial data.

## References

* M. Doumic-Jauffret, P. S. Kim and B. Perthame, "Stability Analysis of a Simplified Yet Complete
  Model for Chronic Myelegenous Leukemia", arXiv:0909.0637 (2009),
  <https://doi.org/10.48550/arXiv.0909.0637>, Section 3.3 (Approximation 3, equations
  (3.10)–(3.12)) and Proposition 5.5 with its following Remark.
-/

open Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted

/-- **Extinction below the threshold** (Doumic-Jauffret, Kim and Perthame, Proposition 5.5). In the
leukaemic stem cell model (`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return
rate `α(x, A)` continuous, positive, strictly decreasing in `A` and tending to `0`, and activation
rate `ω(y)` continuous, positive, strictly decreasing in `y` and tending to `0`, on `x ∈ [0, 1]` and
`A, y ≥ 0`), if `ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx ≤ 1`, then the zero
steady state is globally attractive: every nonnegative solution has `A(t) → 0` and
`∫₀¹ Ω(x, t) dx → 0` as `t → ∞`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.5. -/
theorem_wanted zeroGloballyAttractive_of_reproductionNumber_le_one (M : Model)
    (h : M.reproductionNumber ≤ 1) : M.ZeroGloballyAttractive

/-- **Instability above the threshold** (Doumic-Jauffret, Kim and Perthame, Proposition 5.5).
In the leukaemic stem cell model
(`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` continuous,
positive, strictly decreasing in `A` and tending to `0`, and activation rate `ω(y)` continuous,
positive, strictly decreasing in `y` and tending to `0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), if
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx > 1`, then the zero steady state is
unstable: it is not Lyapunov stable among nonnegative solutions for the total population
`A(t) + ∫₀¹ Ω(x, t) dx`. The source's proof of Proposition 5.5 uses a bound on `∂α/∂A`, which
`Model` does not assume: it does not require `α` to be differentiable in `A`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.5. -/
theorem_wanted not_zeroStable_of_one_lt_reproductionNumber (M : Model)
    (h : 1 < M.reproductionNumber) : ¬ M.ZeroStable

end WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted
