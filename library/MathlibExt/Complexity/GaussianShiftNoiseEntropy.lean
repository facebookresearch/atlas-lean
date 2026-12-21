/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory

/-- **Gaussian noise multiplies the entropy distance between unit-variance shifts by $r^2$.**
Let $D(a,b)$ denote the expected log density ratio of $N(a,1)$ to $N(b,1)$ under the first
law. Then $D(a,b)=(a-b)^2/2$. A Gaussian noise step of rate $|r|\le1$ sends each mean $m$
to $rm$ without changing the unit variance. The new divergence is $r^2D(a,b)$, so every
pair with different means realizes exactly that contraction ratio.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.12, p. 330, represents Gaussian noise by affine
resampling. The exact expected log density ratio for two unit-variance location laws, their
transported laws and the sharp contraction factor within this family are proved here; no
inequality for general densities is claimed. -/
theorem gaussian_shift_noise_entropy (a b r : ℝ) (hr : |r| ≤ 1) :
    let G := fun m : ℝ => gaussianReal m 1
    let D := fun m n => ∫ x, log (gaussianPDFReal m 1 x / gaussianPDFReal n 1 x) ∂G m
    let step := fun m : ℝ => ((G m).map (fun x => r*x)) ∗
      ((G 0).map (fun x => sqrt (1-r^2)*x))
    (∀ m, step m=G (r*m)) ∧ D a b=(a-b)^2/2 ∧ D (r*a) (r*b)=r^2*D a b ∧
      (a≠b → D (r*a) (r*b)/D a b=r^2) := by
  intro G D step
  have plus : 0 ≤ 1+|r| := by positivity
  have sd := sq_sqrt (show 0 ≤ 1-r^2 by
    nlinarith only [sq_abs r,mul_nonneg (sub_nonneg.mpr hr) plus])
  have transport m : step m=G (r*m) := by
    dsimp only [step,G]; rw [gaussianReal_map_const_mul,gaussianReal_map_const_mul,
      gaussianReal_conv_gaussianReal,mul_zero,add_zero,mul_one,mul_one]
    congr 1; ext; simp [sd]
  have divergence m n : D m n=(m-n)^2/2 := by
    have ratio x : log (gaussianPDFReal m 1 x / gaussianPDFReal n 1 x)=(m-n)*x+(n^2-m^2)/2 := by
      simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one]
      rw [log_div (by positivity) (by positivity),log_mul (by positivity) (exp_ne_zero _),
        log_mul (by positivity) (exp_ne_zero _),log_exp,log_exp]; ring
    have ii : Integrable (fun x : ℝ => x) (G m) :=
      (memLp_id_gaussianReal 1).integrable (by norm_num)
    dsimp only [D]; simp_rw [ratio]; rw [integral_add (ii.const_mul _) (integrable_const _),
      integral_const_mul,integral_id_gaussianReal,integral_const,probReal_univ,one_smul]; ring
  refine ⟨transport,divergence a b,?_,?_⟩
  · rw [divergence,divergence]; ring
  · intro ne; rw [divergence,divergence]; field_simp [sub_ne_zero.mpr ne]

end MathlibExt.Probability
