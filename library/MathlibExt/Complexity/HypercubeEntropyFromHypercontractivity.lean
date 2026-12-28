/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real StatMech.Probability Filter Finset
open scoped Topology BigOperators

/-- **Differentiating the fair-cube norm comparison gives the logarithmic Sobolev bound.**
For a real function $f$ on $\{-1,1\}^n$, with $\mathbb E$ the uniform average over the cube,
write $M=\mathbb E f^2$ and $E=\mathbb E[f^2\ln(f^2)]-M\ln M$, with $0\ln 0=0$. Let $T_\rho$ be
the noise operator and $I(f)$ the total influence of $f$. Then the derivative at $t=0$ of
$\|T_{e^{-t}}f\|_2^2=\mathbb E[(T_{e^{-t}}f)^2]$ is $-2I(f)$, the derivative at $t=0$ of
$\|f\|_{1+e^{-2t}}^2=(\mathbb E|f|^{1+e^{-2t}})^{2/(1+e^{-2t})}$ is $-E$, and $E\le2\,I(f)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.23(a–c), p. 320, which asks to derive the fair-cube
logarithmic Sobolev inequality by comparing the derivatives of the two hypercontractive norm
curves. The source poses (a)–(c) as an exercise for every real-valued $f$, with $0\ln 0 = 0$. -/
theorem hypercube_entropy_from_hypercontractivity {n : ℕ} (f : BoolCube n → ℝ) :
    let M := 𝔼 x, f x ^ 2
    let E := (𝔼 x, f x ^ 2 * log (f x ^ 2)) - M * log M
    let p := fun t : ℝ => 1 + exp (-2*t)
    let L := fun t : ℝ => 𝔼 x, (boolNoiseOp (exp (-t)) f x)^2
    let R := fun t : ℝ => (𝔼 x, |f x| ^ p t) ^ (2 / p t)
    HasDerivAt L (-2 * boolTotalInfluence f) 0 ∧ HasDerivAt R (-E) 0 ∧
      E ≤ 2 * boolTotalInfluence f := by
  intro M E p L R
  have ep (a : ℝ) : HasDerivAt (fun t : ℝ => exp (a*t)) a 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul a).exp
  have exp2 t : exp (-(2:ℝ)*t) = exp (-t)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have left t : L t = ∑ S, exp ((-2*(S.card:ℝ))*t)*boolFourierCoeff n f S^2 := by
    dsimp only [L]; rw [← boolNoiseStab_sq_eq_expect_sq,boolNoiseStab_eq_sum]; apply sum_congr rfl
    intro S _; rw [← exp2,← exp_nat_mul]; congr 2; ring
  have dl : HasDerivAt L (-2*boolTotalInfluence f) 0 := by
    rw [funext left,boolTotalInfluence_eq_sum_card_mul_sq,mul_sum]
    convert HasDerivAt.fun_sum (u := univ) (fun S _ => (ep (-2*(S.card:ℝ))).mul_const
      (boolFourierCoeff n f S^2)) using 1
    exact sum_congr rfl fun S _ => by ring
  have p0 : p 0=2 := by norm_num [p]
  have dp : HasDerivAt p (-2) 0 := by simpa [p] using (ep (-2)).const_add 1
  let A t := 𝔼 x, |f x|^p t
  let J := 𝔼 x, f x ^ 2 * log (f x ^ 2)
  have a0 : A 0=M := by simp [A,M,p0,sq_abs]
  have dm : HasDerivAt A (-J) 0 := by
    have term x : HasDerivAt (fun t => |f x|^p t) (-(f x^2*log (f x^2))) 0 := by
      by_cases z : f x=0
      · have eq : (fun t => |f x|^p t) = fun _ => (0:ℝ) := by
          funext t; simp [z,zero_rpow (by dsimp [p]; positivity : p t ≠ 0)]
        rw [eq,z]; simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
      · have d := dp.const_rpow (abs_pos.mpr z); rw [p0,rpow_two,sq_abs] at d
        convert d using 1; rw [log_pow, ← log_abs]; ring
    dsimp only [A,J]; simp only [expect_eq_sum_div_two_pow]
    convert (HasDerivAt.fun_sum (u := univ) fun x _ => term x).div_const ((2:ℝ)^n) using 1
    rw [sum_neg_distrib,neg_div]
  have non : 0≤M := expect_nonneg fun _ _ => sq_nonneg _
  have dr : HasDerivAt R (-E) 0 := by
    rcases non.eq_or_lt with h|hp
    · have all (x : BoolCube n) : f x=0 := by
        have hsum : (∑ y,f y^2)=0 := by
          dsimp only [M] at h; rw [expect_eq_sum_div_two_pow] at h
          exact (div_eq_zero_iff.mp h.symm).resolve_right (by positivity)
        have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (f y)).mp hsum x (mem_univ x)
        exact pow_eq_zero_iff (by decide : 2≠0) |>.mp this
      have pp t : 0<p t := by dsimp [p]; positivity
      have eq : R=fun _ => (0:ℝ) := by
        funext t; simp [R,all,zero_rpow (pp t).ne',zero_rpow (by positivity : 2/p t≠0)]
      simp [eq,E,all,← h,hasDerivAt_const]
    · have exponent := (hasDerivAt_const (0:ℝ) (2:ℝ)).div dp (by rw [p0]; norm_num)
      have d := dm.rpow exponent (a0.symm ▸ hp)
      convert d using 1; simp only [Pi.div_apply,a0,p0]; norm_num [E,J]; ring
  refine ⟨dl,dr,?_⟩
  have le t (ht : 0≤t) : L t ≤ R t := by
    have pp : 1 ≤ p t := by dsimp [p]; linarith [exp_pos (-2*t)]
    have cap : p t ≤ 2 := by dsimp [p]; have := exp_le_one_iff.mpr (by linarith : -2*t≤0); linarith
    have hc := hypercontractivity_theorem f pp cap (exp_pos (-t)).le (by
      dsimp only [p]; rw [show (2:ℝ)-1=1 by norm_num,div_one,add_sub_cancel_left,exp2,
        sqrt_sq (exp_pos (-t)).le] : exp (-t) ≤ sqrt ((p t-1)/(2-1)))
    have sq := pow_le_pow_left₀ (bnt_qnorm_nonneg ..) hc 2
    simp only [bnt_qnorm, ← rpow_mul_natCast (bnt_qnormPow_nonneg ..)] at sq
    convert sq using 1 <;>
      simp [L,R,bnt_qnormPow,bnt_uexp,expect_eq_sum_div_two_pow,sq_abs]; ring
  have base : L 0=R 0 := by simp [L,R,p0,sq_abs]
  have comp := le_of_tendsto_of_tendsto dl.tendsto_slope_zero_right dr.tendsto_slope_zero_right (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add,smul_eq_mul]; rw [base]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le t ht.le) _) (inv_nonneg.mpr ht.le))
  linarith only [comp]

end BooleanCube
