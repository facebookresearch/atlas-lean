/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import MathlibExt.Probability.Distributions.StdGaussianHyperplane
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Distributions.StdGaussianHyperplane
open scoped BigOperators

/-- **The expected Walsh energies of a Gaussian sign field come from its correlation kernel.**
Use a shared Gaussian hyperplane to round the unit feature vector with coordinates
$a_S\chi_S(x)$ at each cube input $x$. Set $K(z)=\sum_S a_S^2\chi_S(z)$. The expected
squared coefficient at $T$ is the $T$ coefficient of $1-2\arccos(K)/\pi$. In particular
all coefficients of this transformed kernel are nonnegative.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Sheppard's formula on p. 120 and its sign-disagreement form (11.2), p.
332, give the two-input Gaussian sign correlation. The full expected squared Walsh coefficient
table after rounding a Gaussian-weighted Walsh field is proved here, not asserted by the
two-input formula. -/
theorem gaussian_sign_walsh_energy_law {n : ℕ} (a : Finset (Fin n) → ℝ)
    (unit : (∑ S, a S ^ 2) = 1) :
    let E := EuclideanSpace ℝ (Finset (Fin n))
    let v := fun x : BoolCube n => (WithLp.toLp 2 (fun S => a S*cubeChi n S x) : E)
    let g := fun (z : E) x => if 0 ≤ inner ℝ (v x) z then (1:ℝ) else -1
    let K := fun x => ∑ S,a S^2*cubeChi n S x
    let h := fun x => 1-2*arccos (K x)/π
    ∀ T,(∫ z,boolFourierCoeff n (g z) T^2 ∂stdGaussian E)=boolFourierCoeff n h T ∧
      0≤boolFourierCoeff n h T := by
  classical
  intro E v g K h T
  let μ := stdGaussian E
  have norm x : ‖v x‖=1 := by
    have s := EuclideanSpace.real_norm_sq_eq (v x); change _=∑ S,(a S*cubeChi n S x)^2 at s
    simp_rw [mul_pow,sq (cubeChi n _ x),cubeChi_mul_self,mul_one,unit] at s
    nlinarith only [s,norm_nonneg (v x)]
  have prod x y : inner ℝ (v x) (v y)=K (cubeMul x y) := by
    rw [PiLp.inner_apply]; dsimp only [K,v]; simp only [Real.inner_apply,cubeChi_cubeMul]
    apply sum_congr rfl; intro S _; ring
  let event := fun x y => {z : E | (0 ≤ inner ℝ (v x) z)≠(0 ≤ inner ℝ (v y) z)}
  have meas x y : MeasurableSet (event x y) := measurableSet_sign_ne (by fun_prop) (by fun_prop)
  have pts x y z : g z x*g z y=1-2*(event x y).indicator (fun _ => (1:ℝ)) z := by
    dsimp only [event,g]; by_cases l : 0 ≤ inner ℝ (v x) z <;> by_cases r : 0 ≤ inner ℝ (v y) z <;>
      norm_num [l,r,Set.indicator_apply]
  have int x y : Integrable (fun z : E => g z x*g z y) μ := by
    simp_rw [pts]
    exact (integrable_const _).sub (((integrable_const _).indicator (meas x y)).const_mul _)
  have cor x y : (∫ z,g z x*g z y ∂μ)=h (cubeMul x y) := by
    simp_rw [pts]
    rw [integral_sub (integrable_const _) (((integrable_const _).indicator (meas x y)).const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,
      integral_indicator_const _ (meas x y),
      smul_eq_mul,mul_one]
    dsimp only [measureReal_def,μ,event,h]
    rw [stdGaussian_sign_ne (norm x) (norm y),
      ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) pi_pos.le),prod]; ring
  let D := (2:ℝ)^n
  have expand z : boolFourierCoeff n (g z) T^2= (∑ x : BoolCube n,∑ y : BoolCube n,
      (cubeChi n T x*cubeChi n T y)*(g z x*g z y))/D^2 := by
    rw [boolFourierCoeff_eq_sum_div_two_pow,div_pow,sq (∑ _,_)]; dsimp only [D]; congr 1
    rw [sum_mul]; apply sum_congr rfl; intro x _; rw [mul_sum]; apply sum_congr rfl; intro y _; ring
  have diagonal x : (∑ y : BoolCube n,(cubeChi n T x*cubeChi n T y)*h (cubeMul x y))=
      ∑ y,cubeChi n T y*h y := by
    simp_rw [←cubeChi_cubeMul,cubeMul_comm x]
    have tr : Function.Involutive (fun y : BoolCube n => cubeMul y x) :=
      fun _ => cubeMul_cubeMul_self ..
    exact Fintype.sum_bijective _ tr.bijective _ _ (fun _ => rfl)
  have val : (∫ z,boolFourierCoeff n (g z) T^2 ∂μ)=boolFourierCoeff n h T := by
    simp_rw [expand]; rw [integral_div]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => (int x y).const_mul _))]
    simp_rw [integral_finsetSum _ (fun y _ => (int _ y).const_mul _),
      integral_const_mul,cor,diagonal]
    rw [sum_const,nsmul_eq_mul,card_univ,card_boolCube,boolFourierCoeff_eq_sum_div_two_pow]
    push_cast; dsimp only [D]; rw [sum_congr rfl (fun x _ => mul_comm (cubeChi n T x) (h x))]
    field_simp
  exact ⟨val,val ▸ integral_nonneg (fun _ => sq_nonneg _)⟩

end BooleanCube
