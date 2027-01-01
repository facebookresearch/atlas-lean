/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Economics.AbatementPermitTradingWanted

open Filter MeasureTheory Set
open scoped Topology

noncomputable def h (r T t : ℝ) : ℝ :=
  r * Real.exp (r * t) / (Real.exp (r * T) - Real.exp (r * t))

noncomputable def correction (r ν ϱ T : ℝ) (σi σI : ℝ → ℝ) (s : ℝ) : ℝ :=
  r * ν * ϱ * (σi s) ^ 2 / ((Real.exp (r * T) - Real.exp (r * s)) * (ν + ϱ)) +
    2 * ϱ ^ 2 * h r T s * σi s * σI s * Real.exp (-r * s) / (ν + ϱ) +
    ϱ ^ 2 * (h r T s) ^ 2 * (σI s) ^ 2 * (1 - Real.exp (r * (T - s))) /
      (r * Real.exp (r * s) * (ν + ϱ))

noncomputable def value (r ν ϱ T : ℝ) (σi σI : ℝ → ℝ) (t R p π : ℝ) : ℝ :=
  r * ν * ϱ * R ^ 2 / ((Real.exp (r * T) - Real.exp (r * t)) * (ν + ϱ)) +
    Real.exp (-r * t) * (π + ϱ * (p - π) / (ν + ϱ)) * R +
    (1 - Real.exp (r * (T - t))) * (p - π) ^ 2 /
      (4 * r * Real.exp (r * t) * (ν + ϱ)) +
    ∫ s in t..T, correction r ν ϱ T σi σI s

/-- **Closed-form value function for abatement and permit trading.** For positive
`r`, `ν`, `ϱ`, and `T`, assume deterministic volatilities continuous on `[0, T]`
and zero on `[t₀, T]`, where `0 ≤ t₀ < T`. Continuity is an additional hypothesis
for the classical pointwise HJB formulation. The correction is interval integrable
on every `[t, T]` with `0 ≤ t < T`. The displayed value function has all ordinary
partial derivatives occurring in the minimized HJB on `0 < t < T`, satisfies
that equation, and gives both feedback identities from its residual derivative.
Its left terminal limit is zero for zero residual and positive infinity for
nonzero residual, with prices fixed.
Source: S. Kollenberg and L. Taschini, "Emissions trading systems with cap
adjustments", Journal of Environmental Economics and Management 80 (2016),
20–36, https://doi.org/10.1016/j.jeem.2016.09.003, accepted manuscript,
Appendix A, equations (7)–(10), Lemma 1 and Theorem 2. -/
theorem_wanted closed_form_value_and_feedback
    (r ν ϱ T t₀ : ℝ) (σi σI : ℝ → ℝ)
    (hr : 0 < r) (hν : 0 < ν) (hϱ : 0 < ϱ) (hT : 0 < T)
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ < T)
    (hσi : ContinuousOn σi (Icc 0 T)) (hσI : ContinuousOn σI (Icc 0 T))
    (hcutoff : ∀ s ∈ Icc t₀ T, σi s = 0 ∧ σI s = 0) :
    let w := value r ν ϱ T σi σI
    (∀ t ∈ Ico 0 T, IntervalIntegrable (correction r ν ϱ T σi σI) volume t T) ∧
      (∀ t ∈ Ioo 0 T, ∀ R p π : ℝ,
        let dt := deriv (fun s => w s R p π) t
        let dR := deriv (fun x => w t x p π) R
        let dp := deriv (fun x => w t R x π) p
        let dπ := deriv (fun x => w t R p x) π
        let dRR := deriv (fun x => deriv (fun y => w t y p π) x) R
        let dpR := deriv (fun x => deriv (fun y => w t y x π) R) p
        let dpp := deriv (fun x => deriv (fun y => w t R y π) x) p
        DifferentiableAt ℝ (fun s => w s R p π) t ∧
          DifferentiableAt ℝ (fun x => w t x p π) R ∧
          DifferentiableAt ℝ (fun x => w t R x π) p ∧
          DifferentiableAt ℝ (fun x => w t R p x) π ∧
          DifferentiableAt ℝ (fun x => deriv (fun y => w t y p π) x) R ∧
          DifferentiableAt ℝ (fun x => deriv (fun y => w t y x π) R) p ∧
          DifferentiableAt ℝ (fun x => deriv (fun y => w t R y π) x) p ∧
          (0 = Real.exp (r * t) * (dt + r * p * dp + r * π * dπ) +
            Real.exp (r * t) / 2 *
              ((σi t) ^ 2 * dRR + 4 * ϱ * h r T t * σi t * σI t * dpR +
                4 * ϱ ^ 2 * (h r T t) ^ 2 * (σI t) ^ 2 * dpp) -
            (Real.exp (r * t) * dR - π) ^ 2 / (4 * ϱ) -
            (p - Real.exp (r * t) * dR) ^ 2 / (4 * ν)) ∧
          (Real.exp (r * t) * dR - π) / (2 * ϱ) =
            (p - π) / (2 * (ν + ϱ)) + ν / (ν + ϱ) * h r T t * R ∧
          (p - Real.exp (r * t) * dR) / (2 * ν) =
            (p - π) / (2 * (ν + ϱ)) - ϱ / (ν + ϱ) * h r T t * R) ∧
      (∀ p π : ℝ, Tendsto (fun t => w t 0 p π) (𝓝[<] T) (𝓝 0)) ∧
      (∀ R p π : ℝ, R ≠ 0 → Tendsto (fun t => w t R p π) (𝓝[<] T) atTop)

end WantedExt.Economics.AbatementPermitTradingWanted
