/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LevyKhintchinUniqueness
public import MathlibExt.Probability.LevyKhintchin
import Mathlib.Tactic

/-!
# Tests for the uniqueness of the Lévy–Khintchin triple

The triple of a Dirac mass `δ_a` is `(a, 0, 0)`: every triple representing its characteristic
function equals it. With `MetaMathlibExt.levy_Khintchin`, an infinitely divisible probability
measure on `ℝ` has exactly one triple. Two exponents with the same `σ` and `ν` and the same
exponential have the same drift.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.LevyKhintchinUniqueness

namespace MathlibExtTest.Probability.LevyKhintchinUniqueness

/-- The triple `(a, 0, 0)` represents the characteristic function of `δ_a`. -/
theorem charFun_dirac_eq (a t : ℝ) :
    charFun (Measure.dirac a) t =
      Complex.exp (Complex.I * (a : ℂ) * (t : ℂ) - ((((0 : ℝ) ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x)
          ∂(0 : Measure ℝ)) := by
  rw [charFun_dirac, integral_zero_measure, Real.inner_apply]
  congr 1
  push_cast
  ring

/-- Every triple `(γ, σ, ν)` with `σ ≥ 0`, `ν({0}) = 0` and `∫ min(1, x²) dν < ∞` that represents
the characteristic function of `δ_a` is `(a, 0, 0)`. -/
example (a γ σ : ℝ) (ν : Measure ℝ) (hσ : 0 ≤ σ) (hν0 : ν {0} = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞)
    (h : ∀ t : ℝ, charFun (Measure.dirac a) t =
      Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν)) :
    γ = a ∧ σ = 0 ∧ ν = 0 :=
  levyKhintchin_triple_unique (Measure.dirac a) hσ le_rfl hν0 (by simp) hν (by simp) h
    (charFun_dirac_eq a)

/-- With `MetaMathlibExt.levy_Khintchin`, an infinitely divisible probability measure `μ` on `ℝ`
has a triple `(γ, σ, ν)` with `σ ≥ 0`, `ν({0}) = 0` and `∫ min(1, x²) dν < ∞` that represents its
characteristic function, and every such triple that represents it equals `(γ, σ, ν)`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ.IsInfinitelyDivisible) :
    ∃ γ σ : ℝ, ∃ ν : Measure ℝ, 0 ≤ σ ∧ ν {0} = 0 ∧
      (∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) ∧
      (∀ t : ℝ, charFun μ t =
        Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
          ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
            Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν)) ∧
      ∀ γ' σ' : ℝ, ∀ ν' : Measure ℝ, 0 ≤ σ' → ν' {0} = 0 →
        (∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν' < ∞) →
        (∀ t : ℝ, charFun μ t =
          Complex.exp (Complex.I * (γ' : ℂ) * (t : ℂ) - (((σ' ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
            ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
              Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x)
              ∂ν')) →
        γ' = γ ∧ σ' = σ ∧ ν' = ν := by
  obtain ⟨γ, σ, hσ, ν, hν0, hν, h⟩ := (MetaMathlibExt.levy_Khintchin μ inferInstance).mp hμ
  exact ⟨γ, σ, ν, hσ, hν0, hν, h, fun γ' σ' ν' hσ' hν'0 hν' h' =>
    levyKhintchin_triple_unique μ hσ' hσ hν'0 hν0 hν' hν h' h⟩

/-- Two Lévy–Khintchin exponents with the same `σ ≥ 0` and `ν`, where `ν({0}) = 0` and
`∫ min(1, x²) dν < ∞`, and the same exponential at every `t` have the same drift. -/
example (γ γ' σ : ℝ) (ν : Measure ℝ) (hσ : 0 ≤ σ) (hν0 : ν {0} = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞)
    (h : ∀ t : ℝ,
      Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν) =
      Complex.exp (Complex.I * (γ' : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν)) :
    γ = γ' :=
  (levyKhintchin_triple_unique_of_exp_eq hσ hσ hν0 hν0 hν hν h).1

end MathlibExtTest.Probability.LevyKhintchinUniqueness
