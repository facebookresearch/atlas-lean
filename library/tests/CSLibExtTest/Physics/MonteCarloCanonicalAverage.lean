/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Physics.MonteCarloCanonicalAverage
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Tests for Monte Carlo canonical averages

A Gaussian observable with nonzero mean and variance exercises all finite-sample
identities and the deviation bound. Its product-coordinate samples also exercise
strong consistency. Positive oscillator parameters exercise the energy moments
and the standard deviation at every positive sample size.

Source: N. Metropolis and S. Ulam, "The Monte Carlo Method", Journal of the American
Statistical Association 44 (1949), 335–341, doi:10.1080/01621459.1949.10483310.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open Cslib.MachineLearning.Sampling

namespace CSLibExtTest.Physics.MonteCarloCanonicalAverage

example (n : ℕ) (hn : 1 ≤ n) :
    let ν := gaussianReal 2 3
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    (∫ ω, mcEstimate (fun x : ℝ => x) (fun k ω => ω k) n ω ∂P) = 2 ∧
    variance (mcEstimate (fun x : ℝ => x) (fun k ω => ω k) n) P = 3 / (n : ℝ) ∧
    ∀ ε : ℝ, 0 < ε → P {ω | ε ≤ |mcEstimate (fun x : ℝ => x) (fun k ω => ω k) n ω - 2|} ≤
      ENNReal.ofReal (3 / ((n : ℝ) * ε ^ 2)) := by
  let ν := gaussianReal 2 3
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  have h := CSLibExt.Physics.monteCarlo_canonicalAverage P ν (fun x : ℝ => x)
    (fun k ω => ω k) (fun k => measurable_pi_apply k)
    (fun k => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).map_eq)
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id))
  have hf : MemLp (fun x : ℝ => x) 2 ν := by
    simpa only [show (id : ℝ → ℝ) = (fun x => x) from rfl] using
      memLp_id_gaussianReal' (μ := 2) (v := 3) 2 (by norm_num)
  have hv : (∫ x, (x - 2) ^ 2 ∂ν) = 3 := by
    have h := variance_fun_id_gaussianReal (μ := 2) (v := 3)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at h
    simpa using h
  have hi : (∫ x, x ∂ν) = 2 := integral_id_gaussianReal
  simpa only [hi, hv] using h.1 hf n hn

example :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => gaussianReal 2 3)),
      Tendsto (fun n => mcEstimate (fun x : ℝ => x) (fun k ω => ω k) n ω)
        atTop (𝓝 2) := by
  let ν := gaussianReal 2 3
  have h := CSLibExt.Physics.monteCarlo_canonicalAverage
    (Measure.infinitePi fun _ : ℕ => ν) ν (fun x : ℝ => x)
    (fun k ω => ω k) (fun k => measurable_pi_apply k)
    (fun k => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).map_eq)
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id))
  have hf : Integrable (fun x : ℝ => x) ν := by
    exact (memLp_id_gaussianReal (μ := 2) (v := 3) 2).integrable (by norm_num)
  have hi : (∫ x, x ∂ν) = 2 := integral_id_gaussianReal
  simpa only [hi] using h.2.1 hf

example :
    let ν := gaussianReal 0 6
    (∫ x, x ^ 2 ∂ν) = 6 ∧
    (∫ x, (x ^ 2 - 6) ^ 2 ∂ν) = 72 ∧
    ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (variance (mcEstimate (fun x : ℝ => x ^ 2) (fun k ω => ω k) n)
        (Measure.infinitePi fun _ : ℕ => ν)) = Real.sqrt (2 / (n : ℝ)) * 6 := by
  let μ := gaussianReal 2 3
  have h := CSLibExt.Physics.monteCarlo_canonicalAverage
    (Measure.infinitePi fun _ : ℕ => μ) μ (fun x : ℝ => x)
    (fun k ω => ω k) (fun k => measurable_pi_apply k)
    (fun k => (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).map_eq)
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id))
  have ho := h.2.2 2 3 4 (by norm_num) (by norm_num) (by norm_num)
  norm_num at ho ⊢
  exact ho

end CSLibExtTest.Physics.MonteCarloCanonicalAverage
