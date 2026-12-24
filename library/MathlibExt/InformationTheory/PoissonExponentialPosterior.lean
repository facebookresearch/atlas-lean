/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- **Exponential mixing of a Poisson mean gives geometric evidence and a gamma posterior.**
Give the nonnegative intensity an exponential prior of rate $r>0$ and observe one Poisson
count $k$. The joint slice at $k$ equals the gamma probability measure of shape $k+1$ and
rate $r+1$, scaled by $r/(r+1)^{k+1}$. In particular this scalar is the count probability.
Conditionally on the count, the posterior squared risk of a real report $a$ is the variance
$(k+1)/(r+1)^2$ plus $(a-(k+1)/(r+1))^2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177, specifies a Poisson observation with a unit-rate
exponential intensity and asks for mutual information; the mutual information itself is not
asserted here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
The gamma posterior is the classical Poisson–gamma conjugacy, and the geometric
evidence is the gamma–Poisson (negative binomial) mixture of Greenwood and Yule (1920)
(not read; unverified), both taken at shape one with prior rate $r$. Compare
`ProbabilityTheory.gammaPDFReal_posterior` and `ProbabilityTheory.poissonMixtureReal_gammaMeasure`.
The risk identity is the bias–variance decomposition for this gamma law. -/
public theorem poisson_exponential_posterior (r : ℝ) (hr : 0 < r) (k : ℕ) :
    let L := fun x : ℝ => if 0 ≤ x then ENNReal.ofReal (exp (-x) * x^k / k.factorial) else 0
    let z := ENNReal.ofReal (r / (r+1)^(k+1))
    let post := gammaMeasure ((k:ℝ)+1) (r+1)
    let J := (expMeasure r).withDensity L
    (∀ x : ℝ≥0, L (x : ℝ) = poissonMeasure x {k}) ∧ J = z • post ∧ J univ = z ∧
      ∀ a : ℝ, (∫ x, (x-a)^2 ∂post) = ((k:ℝ)+1)/(r+1)^2 + (a-((k:ℝ)+1)/(r+1))^2 := by
  intro L z post J
  have rk : 0 < (k:ℝ)+1 := by positivity
  have rp : 0 < r+1 := by linarith
  let _ : IsProbabilityMeasure post := isProbabilityMeasure_gammaMeasure rk rp
  have mL : Measurable L := by
    apply Measurable.ite (measurableSet_le measurable_const measurable_id) _ measurable_const
    fun_prop
  have eq : J = z • post := by
    change ((volume.withDensity (gammaPDF 1 r)).withDensity L) = z • volume.withDensity _
    have density_meas (a t : ℝ) : Measurable (gammaPDF a t) :=
      (measurable_gammaPDFReal a t).ennreal_ofReal
    rw [← withDensity_mul volume (density_meas 1 r) mL,
      ← withDensity_smul z (density_meas ((k:ℝ)+1) (r+1))]
    apply congrArg volume.withDensity; funext x
    change gammaPDF 1 r x * L x = z * gammaPDF ((k:ℝ)+1) (r+1) x
    by_cases h : 0 ≤ x
    · simp only [gammaPDF, gammaPDFReal, ite_eq_left h, Gamma_one, div_one, sub_self, rpow_zero,
        rpow_one, mul_one, add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial, L,z]
      rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (exp_pos _).le),
        ← ENNReal.ofReal_mul (div_nonneg hr.le (pow_pos rp _).le)]
      congr 1
      rw [show -((r+1)*x) = -(r*x) + (-x) by ring, exp_add,
        show (k:ℝ)+1 = ((k+1:ℕ):ℝ) by simp, rpow_natCast]
      field_simp [rp.ne', Nat.factorial_ne_zero k]
    · simp [L,gammaPDF,gammaPDFReal,h]
  refine ⟨fun x => by rw [poissonMeasure_singleton]; exact ite_eq_left x.property,
    eq, by rw [eq,smul_apply,measure_univ,smul_eq_mul,mul_one], ?_⟩
  intro a
  have lp : MemLp id 2 post := memLp_id_gammaMeasure rk rp
  have hi : Integrable (fun x : ℝ => x) post := lp.integrable (by norm_num)
  have hsq : Integrable (fun x : ℝ => x^2) post := lp.integrable_sq
  have lin : Integrable (fun x : ℝ => x^2 - (2*a)*x) post := hsq.sub (hi.const_mul _)
  have ext : (fun x : ℝ => (x-a)^2) = fun x => (x^2 - (2*a)*x) + a^2 := by funext x; ring
  rw [ext, integral_add lin (integrable_const _), integral_sub hsq (hi.const_mul _),
    integral_const_mul, integral_const,probReal_univ,one_smul]
  dsimp only [post]
  rw [integral_sq_gammaMeasure rk rp, integral_id_gammaMeasure rk rp]
  field_simp [rp.ne']; ring

end InformationTheory
