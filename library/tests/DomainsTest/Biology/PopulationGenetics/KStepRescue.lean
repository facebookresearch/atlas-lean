/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.KStepRescue

/-!
# Tests for the probability of `k`-step evolutionary rescue

* the noncentral `χ²` density with noncentrality `0` is the central `χ²` density;
* `p(-1, 3/2) = 1 - e^{-1}`, `p_est(1/2) = 1 - e^{-1}` and `p_est(-1) = 0`;
* the parameters of the source's simulations (`n = 4`, `λ = 0.005`, `m_max = 0.5`,
  `U = 0.002`) satisfy `Params`, the rates of `k`-step rescue vanish without mutation, and the
  recursion unfolds as in Eqs. 5–7;
* the constant process is a Feller process of `IsFellerProcess` started at `0`: this witness
  covers only the starting point `0`, the construction of the diffusion started at `1` being out of
  scope.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Domains.Biology.PopulationGenetics.KStepRescue

namespace DomainsTest.Biology.PopulationGenetics.KStepRescue

/-- Without noncentrality, the noncentral `χ²` density is the central one. -/
theorem noncentralChiSqPDF_zero (n : ℕ) (x : ℝ) :
    noncentralChiSqPDF n 0 x = gammaPDFReal ((n : ℝ) / 2) (1 / 2) x := by
  unfold noncentralChiSqPDF
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

/-- `p(-1, 3/2) = 1 - e^{-1}`: `|m| = 1` and `√(m² + 2Λ) = √4 = 2`. -/
example : rescueProb (-1) (3 / 2) = 1 - Real.exp (-1) := by
  have h : Real.sqrt (((-1 : ℝ)) ^ 2 + 2 * (3 / 2)) = 2 := by
    rw [show ((-1 : ℝ)) ^ 2 + 2 * (3 / 2) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [rescueProb, h]
  norm_num

/-- `p_est(1/2) = 1 - e^{-1}` and `p_est(-1) = 0`. -/
example : establishmentProb (1 / 2) = 1 - Real.exp (-1) := by
  simp [establishmentProb]

example : establishmentProb (-1) = 0 := by
  simp [establishmentProb]

/-- The parameters of the simulations of the source. -/
def params : Params where
  n := 4
  lam := 0.005
  mmax := 0.5
  U := 0.002
  n_pos := by norm_num
  lam_pos := by norm_num
  mmax_pos := by norm_num
  U_nonneg := by norm_num

/-- With no rescue genotypes produced the population is not rescued. -/
example (N₀ : ℕ) (m₀ : ℝ) : rescueProbability N₀ m₀ 0 = 0 := rescueProbability_zero_rate N₀ m₀

/-- Without mutation, there is no `k`-step rescue. -/
theorem stepRate_of_U_eq_zero (P : Params) (hU : P.U = 0) (k : ℕ) (m : ℝ) :
    stepRate P k m = 0 := by
  cases k <;> simp [stepRate, hU]

/-- The recursion of the source, Eq. 6: the two-step rate from the one-step rate. -/
example (m₀ : ℝ) : stepRate params 1 m₀ = params.U * ∫ m in Iic params.mmax,
    mutantPDF params.n params.lam params.mmax m₀ m * (1 - establishmentProb m) *
      rescueProb m (stepRate params 0 m) := rfl

/-- `Z ≡ 0` is Feller's diffusion started at `0`. -/
example (m : ℝ) : IsFellerProcess m 0 (Measure.dirac ()) (fun _ _ => (0 : ℝ)) where
  measurable _ := stronglyMeasurable_const
  continuous _ := continuous_const
  nonneg _ _ := le_rfl
  initial := Filter.Eventually.of_forall fun _ => rfl
  martingale f _ := by
    have h : (fun (t : ℝ≥0) (w : Unit) =>
        f ((fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) t w) -
          ∫ s in (0 : ℝ)..t, fellerGenerator m f
            ((fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) s.toNNReal w)) = fun _ _ => f 0 := by
      funext t w
      simp [fellerGenerator]
    rw [h]
    exact martingale_const _ _ _

end DomainsTest.Biology.PopulationGenetics.KStepRescue
