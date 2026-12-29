/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Set

/-- **Taking the logarithm of a gamma variable changes its density and its mode.**
For a gamma law of positive shape $a$ and rate $r>0$, the natural logarithm of the variable
has real-line density $g(z)=r^a\exp(az-r e^z)/\Gamma(a)$. Integrating any real test function
against this density is the same as integrating the test of the log under the gamma law
(with the usual zero convention for nonintegrable Bochner integrals). The density integrates
to one and has its unique maximum at $\log(a/r)$, including for shapes no larger than one.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §23.3, (23.15)–(23.19), pp. 313–314 (not read; unverified), gives the
density in log coordinates, its normalization and its unimodality.

Source: R. Kaneko, “Elaboration of the Coale-McNeil Nuptiality Model as the Generalized Log
Gamma Distribution: A New Identity and Empirical Enhancements,” *Demographic Research* 9
(2003), §2.2, pp. 228–230, (7) and the mode and log-gamma specialization on p. 230,
<https://www.demographic-research.org/volumes/vol9/10/9-10.pdf> The stated log-gamma density
and mode give this law after translating the unit-rate log variate by $-\log r$; that
translation is derived here. -/
public theorem logarithmic_gamma_law (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    let g := fun z => r ^ a / Gamma a * exp (a * z - r * exp z)
    let m := log (a / r)
    (∀ f : ℝ → ℝ, (∫ z : ℝ, g z * f z) = ∫ x, f (log x) ∂gammaMeasure a r) ∧
      (∫ z : ℝ, g z) = 1 ∧ ∀ z, g z ≤ g m ∧ (g z = g m ↔ z = m) := by
  intro g m
  have gp := Gamma_pos_of_pos ha
  have atom z : exp z * gammaPDFReal a r (exp z) = g z := by
    rw [gammaPDFReal,ite_eq_left (exp_pos z).le,← exp_mul]; dsimp only [g]
    have eq : a*z-r*exp z=z+(z*(a-1)+ -(r*exp z)) := by ring
    rw [eq,exp_add,exp_add]; ring
  have changeVar (f : ℝ → ℝ) : (∫ z : ℝ, g z*f z) = ∫ x, f (log x) ∂gammaMeasure a r := by
    rw [integral_gammaMeasure_eq_integral_smul]; simp_rw [toReal_gammaPDF ha hr,smul_eq_mul]
    let F := fun x : ℝ => gammaPDFReal a r x * f (log x)
    have e := integral_comp_exp F
    have s : (∫ x in Ioi 0, F x) = ∫ x, F x := by
      rw [← integral_Ici_eq_integral_Ioi]; apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx; have lt : x < 0 := lt_of_not_ge hx; simp [F,gammaPDFReal,lt.not_ge]
    have h z : exp z • F (exp z) = g z*f z := by
      dsimp only [F]; rw [log_exp,smul_eq_mul,← mul_assoc,atom]
    simpa only [h] using e.trans s
  have prob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have norm := changeVar (fun _ => 1)
  simp only [mul_one,integral_const,probReal_univ,one_smul] at norm
  refine ⟨changeVar,norm,?_⟩; intro z
  have em : exp m=a/r := exp_log (div_pos ha hr)
  have scale : r*exp m=a := by rw [em]; field_simp
  have ex : r*exp z=a*exp (z-m) := by rw [exp_sub,em]; field_simp
  have diff : (a*m-r*exp m)-(a*z-r*exp z) = a*(exp (z-m)-1-(z-m)) := by rw [scale,ex]; ring
  have bound := add_one_le_exp (z-m)
  have pos := div_pos (rpow_pos_of_pos hr a) gp
  have sl := mul_nonneg ha.le (by linarith : 0≤exp (z-m)-1-(z-m))
  have le : a*z-r*exp z ≤ a*m-r*exp m := by linarith
  refine ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr le) pos.le,?_⟩
  constructor
  · intro eq; have h := exp_injective (mul_left_cancel₀ pos.ne' eq); by_contra ne
    have strict := add_one_lt_exp (sub_ne_zero.mpr ne)
    nlinarith [mul_pos ha (by linarith : 0<exp (z-m)-1-(z-m))]
  · rintro rfl; rfl

end InformationTheory
