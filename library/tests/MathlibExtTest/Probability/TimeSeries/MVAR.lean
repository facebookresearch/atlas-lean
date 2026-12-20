/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.TimeSeries.MVAR
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Tests for multivariate autoregressive processes

* The companion matrix of an AR(2) recursion, as a $2 \times 2$ matrix.
* The companion form holds along every path of an $\mathrm{MVAR}(p)$ process.
* $\mathrm{MVAR}(p)$ processes exist: with zero coefficient matrices, the Rademacher white noise
  of independent fair signs (on the product of fair coins indexed by `ℤ`) is one, with
  innovation covariance `1`.
-/

open MeasureTheory ProbabilityTheory Matrix MathlibExt.Probability.TimeSeries
open scoped ENNReal

namespace MathlibExtTest.Probability.TimeSeries.MVAR

-- The companion matrix of `x_t = φ₁ x_{t-1} + φ₂ x_{t-2} + e_t` is `!![φ₁, φ₂; 1, 0]`.
example (φ₁ φ₂ : ℝ) :
    MVAR.companion ![!![φ₁], !![φ₂]] = of fun i j => !![φ₁, φ₂; 1, 0] i.1 j.1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [MVAR.companion]

-- Every path of an `MVAR(p)` process satisfies the first-order recursion of its stacked vectors.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d p : ℕ}
    {A : Fin p → Matrix (Fin d) (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    {ε X : ℤ → Ω → Fin d → ℝ} (h : IsMVAR μ A S ε X) (ω : Ω) (t : ℤ) :
    MVAR.stack p (fun s => X s ω) t =
      MVAR.companion A *ᵥ MVAR.stack p (fun s => X s ω) (t - 1) +
        MVAR.stackInnovation p (fun s => ε s ω) t :=
  MVAR.stack_eq_companion_mulVec_add A _ _ (fun s => h.recursion s ω) t

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The sign of a coin toss. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Rademacher white noise in `ℝ¹`: the signs of independent fair coins indexed by `ℤ`. -/
def rademacher (t : ℤ) (ω : ℤ → Bool) : Fin 1 → ℝ := fun _ => sign (ω t)

lemma integral_sign : ∫ b, sign b ∂coin = 0 := by
  rw [integral_fintype .of_finite]
  simp [coin, sign, Measure.real]

lemma integral_sign_comp (t : ℤ) :
    ∫ ω, sign (ω t) ∂(Measure.infinitePi fun _ : ℤ => coin) = 0 := by
  rw [← integral_map (measurable_pi_apply t).aemeasurable
    (measurable_of_countable sign).aestronglyMeasurable, Measure.infinitePi_map_eval,
    integral_sign]

-- With zero coefficient matrices, Rademacher white noise is an `MVAR(p)` process with innovation
-- covariance `1`.
example (p : ℕ) :
    IsMVAR (Measure.infinitePi fun _ : ℤ => coin) (fun _ : Fin p => (0 : Matrix (Fin 1) (Fin 1) ℝ))
      1 rademacher rademacher where
  isProbabilityMeasure := inferInstance
  posDef := PosDef.one
  memLp t i := by
    refine MemLp.of_bound ((measurable_of_countable sign).comp
      (measurable_pi_apply t)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rcases Bool.eq_false_or_eq_true (ω t) with h | h <;> simp [rademacher, sign, h]
  integral_eq_zero t i := integral_sign_comp t
  integral_mul t s i j := by
    by_cases hts : t = s
    · subst hts
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      have h1 : ∀ ω : ℤ → Bool, rademacher t ω 0 * rademacher t ω 0 = 1 := fun ω => by
        rcases Bool.eq_false_or_eq_true (ω t) with h | h <;> simp [rademacher, sign, h]
      simp [h1]
    · have hind : IndepFun (fun ω : ℤ → Bool => sign (ω t)) (fun ω => sign (ω s))
          (Measure.infinitePi fun _ : ℤ => coin) :=
        ((iIndepFun_infinitePi (X := fun _ (b : Bool) => b) fun _ => measurable_id).indepFun
          hts).comp (measurable_of_countable sign) (measurable_of_countable sign)
      simp only [rademacher, hts, ite_false]
      rw [hind.integral_fun_mul_eq_mul_integral
        ((measurable_of_countable sign).comp (measurable_pi_apply t)).aestronglyMeasurable
        ((measurable_of_countable sign).comp (measurable_pi_apply s)).aestronglyMeasurable]
      simp [integral_sign_comp]
  measurable t := measurable_pi_iff.mpr fun _ =>
    (measurable_of_countable sign).comp (measurable_pi_apply t)
  recursion t ω := by simp

end MathlibExtTest.Probability.TimeSeries.MVAR
