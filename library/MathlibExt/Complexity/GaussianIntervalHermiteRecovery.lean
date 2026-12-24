/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Polynomial MeasureTheory ProbabilityTheory intervalIntegral Real

/-- **Four nonconstant Gaussian Hermite moments identify both endpoints of an interval.**
The integral of $H_{k+1}$ against the standard normal density on $[a,b]$ is the difference
of the endpoint values of $H_k$ times that density. For a nondegenerate bounded interval,
the first four nonconstant moments determine the interval. The boundary moments through
degree two have determinant $-\varphi(a)\varphi(b)(a-b)^2<0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Equation (11.10), p. 338, relates the probabilists' Hermite polynomials
to derivatives of the Gaussian density. The interval endpoint formula and determination of both
endpoints of a bounded nondegenerate interval from its first four nonconstant unnormalized
Hermite moments are proved here. -/
theorem gaussian_interval_hermite_recovery (a b : ℝ) (ab : a < b) :
    let p := gaussianPDFReal 0 1
    let H := fun k (x : ℝ) => aeval x (hermite k)
    let M := fun l r k => ∫ x in l..r,H k x * p x
    let B := fun k : ℕ => p a*a^k-p b*b^k
    (∀ k,M a b (k+1)=p a*H k a-p b*H k b) ∧
      B 0*B 2-(B 1)^2= -(p a*p b)*(a-b)^2 ∧ B 0*B 2-(B 1)^2<0 ∧
      ∀ l r : ℝ,l<r → ((∀ k : Fin 4,M l r (k.val+1)=M a b (k.val+1)) ↔ l=a ∧ r=b) := by
  intro p H M B
  have pos x : 0<p x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have pc : Continuous p := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_gaussianPDFReal_argument 0 1 x).continuousAt)
  have flux l r k : M l r (k+1)=p l*H k l-p r*H k r := by
    have der x : HasDerivAt (fun x => -(H k x*p x)) (H (k+1) x*p x) x := by
      have d := (((hermite k).hasDerivAt_aeval x).mul
        (hasDerivAt_gaussianPDFReal_argument 0 1 x)).neg
      apply d.congr_deriv; dsimp only [H,p]
      simp only [hermite_succ,map_sub,map_mul,aeval_X,NNReal.coe_one,zero_sub,div_one]; ring
    dsimp only [M]; rw [integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (Continuous.intervalIntegrable (by dsimp [H]; fun_prop) ..)]; ring
  have det : B 0*B 2-(B 1)^2= -(p a*p b)*(a-b)^2 := by dsimp only [B]; ring
  refine ⟨flux a b,det,det ▸ mul_neg_of_neg_of_pos ?_ ?_,?_⟩
  · exact (neg_lt_zero.mpr (mul_pos (pos a) (pos b)))
  · exact sq_pos_of_ne_zero (sub_ne_zero.mpr ab.ne)
  · intro l r lr; constructor
    · intro eq; have z k (small : k<4) := eq (⟨k,small⟩ : Fin 4)
      have c0 := z 0 (by decide); have c1 := z 1 (by decide)
      have c2 := z 2 (by decide); have c3 := z 3 (by decide)
      simp only [flux] at c0 c1 c2 c3
      have h0 x : H 0 x=1 := by simp [H]
      have h1 x : H 1 x=x := by simp [H]
      have h2 x : H 2 x=x^2-1 := by dsimp [H]; norm_num [hermite_succ,hermite_one]; ring
      have h3 x : H 3 x=x^3-3*x := by dsimp [H]; norm_num [hermite_succ,hermite_one]; ring
      simp only [h0,mul_one] at c0; simp only [h1] at c1; simp only [h2] at c2; simp only [h3] at c3
      let F := fun x : ℝ => (x-a)*(x-b)
      have v : p l*F l-p r*F r=0 := by dsimp [F]; linear_combination c2-(a+b)*c1+(a*b+1)*c0
      have w : l*(p l*F l)-r*(p r*F r)=0 := by
        dsimp [F]; linear_combination c3-(a+b)*c2+(a*b+3)*c1-(a+b)*c0
      have zz : (l-r)*(p l*F l)=0 := by linear_combination w-r*v
      have pzero := (mul_eq_zero.mp zz).resolve_left (sub_ne_zero.mpr lr.ne)
      have fl := (mul_eq_zero.mp pzero).resolve_left (pos l).ne'
      have pr : p r*F r=0 := by rw [fl,mul_zero] at v; linarith only [v]
      have fr := (mul_eq_zero.mp pr).resolve_left (pos r).ne'
      rcases mul_eq_zero.mp fl with h|h <;> rcases mul_eq_zero.mp fr with k|k <;>
        constructor <;> linarith
    · rintro ⟨rfl,rfl⟩ k; rfl

end MathlibExt.Probability
