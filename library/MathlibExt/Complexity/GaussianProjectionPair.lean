/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-- **Two Gaussian projection tests depend jointly only on their correlation.**
Let $u,v$ be unit vectors in a real space of finite dimension; write $r$ for their
inner product. The two projections of one standard Gaussian vector onto these directions
have the same joint law as $(g,rg+\sqrt{1-r^2}h)$ for independent standard normals
$g,h$. This includes the coincident and opposite direction cases.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 11.7, p. 330. It gives the two-unit-vector representation of a
correlated pair and the two-coordinate realization, including correlations ±1. The equality of
pushforward probability laws is the formulation used here. -/
theorem gaussian_projection_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let r := ⟪u,v⟫_ℝ
    let μ := gaussianReal 0 1
    (stdGaussian E).map (fun x => (⟪x,u⟫_ℝ, ⟪x,v⟫_ℝ)) =
      (μ.prod μ).map (fun z => (z.1, r*z.1+sqrt (1-r^2)*z.2)) := by
  intro r μ; let c := sqrt (1-r^2)
  have bd : |r| ≤ 1 := by simpa [r,hu,hv] using abs_real_inner_le_norm u v
  have sc : c^2=1-r^2 := sq_sqrt (by nlinarith only [sq_le_sq' (abs_le.mp bd).1 (abs_le.mp bd).2])
  apply Measure.ext_of_charFunDual; funext L
  let a := L (1,0); let b := L (0,1)
  have linear (x y : ℝ) : L (x,y)=a*x+b*y := by
    have e : (x,y)=x • ((1,0):ℝ × ℝ)+y • (0,1) := by ext <;> simp
    rw [e,map_add,map_smul,map_smul]; dsimp only [a,b]; simp only [smul_eq_mul]; ring
  rw [charFunDual_apply,charFunDual_apply,integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  let t := a • u+b • v
  have norm : ‖t‖^2=(a+b*r)^2+(b*c)^2 := by
    rw [show ‖t‖^2=‖a • u‖^2+2*⟪a • u,b • v⟫_ℝ+‖b • v‖^2 from norm_add_sq_real ..]
    simp only [norm_smul,Real.norm_eq_abs,hu,hv,mul_one,sq_abs,
      real_inner_smul_left,real_inner_smul_right]
    dsimp only [r] at sc ⊢; linear_combination -b^2*sc
  have left x : L (⟪x,u⟫_ℝ,⟪x,v⟫_ℝ)=⟪x,t⟫_ℝ := by
    rw [linear]; simp [t,inner_add_right,real_inner_smul_right]
  have right (z : ℝ × ℝ) : L (z.1,r*z.1+c*z.2)=z.1*(a+b*r)+z.2*(b*c) := by rw [linear]; ring
  simp_rw [left]; rw [← charFun_apply,charFun_stdGaussian]
  change _=∫ z, Complex.exp ((L (z.1,r*z.1+c*z.2):ℝ)*Complex.I) ∂μ.prod μ
  simp_rw [right,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((x*(a+b*r):ℝ)*Complex.I))
    (fun x : ℝ => Complex.exp ((x*(b*c):ℝ)*Complex.I))]
  have cf (θ : ℝ) : (∫ x : ℝ,Complex.exp ((x*θ:ℝ)*Complex.I) ∂μ)=charFun μ θ := by
    rw [charFun_apply_real]; simp only [Complex.ofReal_mul,mul_comm (θ:ℂ)]
  rw [cf,cf]
  simp only [μ,charFun_gaussianReal,Complex.ofReal_zero,NNReal.coe_one,
    Complex.ofReal_one,one_mul, ← Complex.exp_add]
  congr 1; rw [← Complex.ofReal_pow,norm]; push_cast; ring

end MathlibExt.Complexity
