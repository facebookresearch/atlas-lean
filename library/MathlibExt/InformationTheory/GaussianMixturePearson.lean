/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- **Pearson divergence of a finite Gaussian location mixture.**
Mix Gaussian laws of positive common variance $v$ with means $m_i$ and probability weights
$a_i$ on a finite index set. Relative to the centered Gaussian of variance $v$, the mixture's
Pearson divergence is $\sum_{i,j}a_i a_j\exp(m_i m_j/v)-1$. Here the divergence integrates
the squared difference between the density ratio and one against the reference Gaussian.
The means may coincide and the mixing weights may vanish.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.7, (7.43) and (7.45), p. 134, for finite scalar mixtures.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_mixture_pearson {I : Type*} [Fintype I] (a m : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (an : ∑ i, a i = 1) (v : ℝ≥0) (hv : 0 < v) :
    let mix := fun x => ∑ i, a i*gaussianPDFReal (m i) v x
    let L := fun x => mix x/gaussianPDFReal 0 v x
    (∀ x, 0 ≤ mix x) ∧ (∫ x, (L x-1)^2 ∂gaussianReal 0 v) =
      (∑ i, ∑ j, a i*a j*exp (m i*m j/v))-1 := by
  intro mix L
  let μ := gaussianReal 0 v
  have v0 : 0<(v:ℝ) := hv
  let lr := fun u x : ℝ => exp (x*(u/v)-u^2/(2*v))
  have shift u x : gaussianPDFReal u v x/gaussianPDFReal 0 v x = lr u x := by
    simp only [gaussianPDFReal_def,sub_zero,lr]
    rw [mul_div_mul_left _ _ (inv_ne_zero (sqrt_pos_of_pos (by positivity)).ne'),← exp_sub]
    congr 1; field_simp; ring
  have lm x : L x = ∑ i, a i*lr (m i) x := by
    dsimp only [L,mix]; rw [sum_div]; simp_rw [mul_div_assoc,shift]
  have law u (x : ℝ) : lr u x = exp (-u^2/(2*v))*exp ((u/v)*x) := by
    dsimp only [lr]; rw [← exp_add]; congr 1; ring
  have integr u : Integrable (lr u) μ :=
    ((integrable_exp_mul_gaussianReal (μ := 0) (v := v) (u/v)).const_mul _).congr
      (ae_of_all _ fun x => (law u x).symm)
  have one u : (∫ x, lr u x ∂μ) = 1 := by
    simp_rw [law]; rw [integral_const_mul]; change exp _*mgf id μ (u/v) = 1
    dsimp only [μ]; rw [mgf_id_gaussianReal]; dsimp; rw [← exp_add]
    convert exp_zero using 1; congr 1; field_simp; ring
  have product u z x : lr u x*lr z x = exp (u*z/v)*lr (u+z) x := by
    dsimp only [lr]; rw [← exp_add,← exp_add]; congr 1; field_simp; ring
  have avg : (∫ x, L x ∂μ) = 1 := by
    simp_rw [lm]; rw [integral_finsetSum univ (fun i _ => (integr (m i)).const_mul (a i))]
    simp_rw [integral_const_mul,one,mul_one,an]
  have mom x : (L x)^2 = ∑ i, ∑ j, (a i*a j*exp (m i*m j/v))*lr (m i+m j) x := by
    rw [lm,sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro j _
    calc _ = (a i*a j)*(lr (m i) x*lr (m j) x) := by ring
         _ = _ := by rw [product]; ring
  have int1 : Integrable L μ :=
    (integrable_finsetSum univ fun i _ => (integr (m i)).const_mul (a i)).congr
      (ae_of_all _ fun x => (lm x).symm)
  have pair i j := (integr (m i+m j)).const_mul (a i*a j*exp (m i*m j/v))
  have int2 : Integrable (fun x => (L x)^2) μ :=
    (integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => pair i j).congr
      (ae_of_all _ fun x => (mom x).symm)
  have moment : (∫ x, (L x)^2 ∂μ) = ∑ i, ∑ j, a i*a j*exp (m i*m j/v) := by
    simp_rw [mom]
    rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ fun j _ => pair i j)]
    simp_rw [integral_finsetSum univ (fun j _ => pair _ j),integral_const_mul,one,mul_one]
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (ha i) (gaussianPDFReal_nonneg ..),?_⟩
  have row x : (L x-1)^2 = (L x)^2-2*L x+1 := by ring
  have diff : Integrable (fun x => (L x)^2-2*L x) μ := int2.sub (int1.const_mul _)
  simp_rw [row]
  rw [integral_add diff (integrable_const (1:ℝ)),integral_sub int2 (int1.const_mul 2),
    integral_const_mul,avg,moment,integral_const]; simp [μ]; ring

end InformationTheory
