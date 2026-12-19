/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp

/-!
# An explicit disk bound for finite tails of genus-one factors

## References

* B. Green, *The Prime Number Theorem*, Oxford C3.8 (Hilary 2018), Appendix B.
-/

namespace Complex
open MeasureTheory Set Finset

private lemma factor_bound (w : ℂ) : ‖(1-w)*exp w - 1‖ ≤ Real.exp ‖w‖ * ‖w‖^2 / 2 := by
  let f (t : ℝ) := (1-(t : ℂ)*w)*exp ((t : ℂ)*w)
  let g (t : ℝ) := -(t : ℂ)*w^2*exp ((t : ℂ)*w)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hw := ((hasDerivAt_id (t : ℂ)).mul_const w)
    have H := (((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub hw).mul hw.cexp).comp_ofReal
    convert H using 1 <;> dsimp [f,g]; ring
  have gc : Continuous g := by dsimp [g]; fun_prop
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd t) (gc.intervalIntegrable ..)
  have bound (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ‖g t‖ ≤ t*(Real.exp ‖w‖ * ‖w‖^2) := by
    dsimp [g]; rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht.1,norm_pow,Complex.norm_exp]
    have hh : ((t:ℂ)*w).re ≤ ‖w‖ := by
      calc _ ≤ ‖(t:ℂ)*w‖ := re_le_norm _
           _ = t*‖w‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
           _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg w)]
    have H := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh)
      (mul_nonneg ht.1.le (sq_nonneg ‖w‖))
    linarith
  have ic : IntervalIntegrable (fun t : ℝ => t*(Real.exp ‖w‖ * ‖w‖^2)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable ..
  have HB := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (Filter.Eventually.of_forall bound) ic
  rw [eqn] at HB
  simpa [f,intervalIntegral.integral_mul_const, integral_id,div_eq_mul_inv,mul_comm] using HB

/-- **Explicit uniform tail bound for genus-one factors on a disk.**
Let $S$ be a finite index set with nonzero complex numbers $\rho_i$ for $i\in S$. Let $R,\eta$
be real with $0\le R$ and $R/|\rho_i|\le\eta$. For every complex $z$ with $|z|\le R$,
the modulus of $\prod_{i\in S}(1-z/\rho_i)\exp(z/\rho_i)-1$ is at most
$\exp((e^\eta R^2/2)\sum_{i\in S}|\rho_i|^{-2})-1$. The sum and product allow repeated
zeros, represented by different indices.

Source: B. Green, [*The Prime Number Theorem*](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf), Oxford C3.8 (Hilary 2018), Appendix B, Lemma B.1 and (B.1) in the proof of Proposition B.1, pp. 69–70. The explicit coefficient is derived here by integrating the primary factor's derivative. -/
public theorem genus_one_product_explicit_tail {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    (z : ℂ) {R η : ℝ} (hz : ‖z‖ ≤ R) (hρ : ∀ i ∈ S, ρ i ≠ 0) (hη : ∀ i ∈ S, R / ‖ρ i‖ ≤ η) :
    ‖(∏ i ∈ S, (1 - z / ρ i) * exp (z / ρ i)) - 1‖ ≤
      Real.exp ((Real.exp η * R ^ 2 / 2) * ∑ i ∈ S, (‖ρ i‖ ^ 2)⁻¹) - 1 := by
  let d i := (1-z/ρ i)*exp (z/ρ i)-1
  have hp := S.norm_prod_one_add_sub_one_le d
  simp only [d,add_sub_cancel] at hp
  apply hp.trans; apply sub_le_sub_right; apply Real.exp_le_exp.mpr
  rw [mul_sum]; apply sum_le_sum; intro i hi
  apply (factor_bound _).trans
  have hn : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ i hi)
  have hw : ‖z/ρ i‖ ≤ R/‖ρ i‖ := by rw [norm_div]; gcongr
  have h := mul_le_mul (Real.exp_le_exp.mpr (hw.trans (hη i hi)))
    (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) (Real.exp_nonneg _)
  calc _ ≤ Real.exp η * (R/‖ρ i‖)^2 / 2 := by linarith
       _ = _ := by field_simp

end Complex
