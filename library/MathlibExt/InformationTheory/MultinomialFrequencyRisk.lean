/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real ProbabilityTheory

/-- **Exact quadratic risk of empirical frequencies and square-root smoothing.**
Take $n>0$ independent samples from a law $p$ on $k>0$ categories. Under the sum of squared
coordinate errors, empirical frequencies have expected loss $(1-\sum_i p_i^2)/n$, at most
$(1-1/k)/n$. Instead add $\sqrt n/k$ to each count and divide by $n+\sqrt n$. The resulting
law has the same risk $(1-1/k)/(1+\sqrt n)^2$ for every source law, including those with zero
probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §29.4, proof of Theorem 29.5, p. 583, for the exact empirical risk and
its upper bound. The remark on p. 584 states the finite minimax value; Exercise VI.7(h),
(VI.14), p. 664, asks for its attainment by additive smoothing. The constant risk of the
smoothed estimator at every law is computed here; no minimax lower bound is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem multinomial_frequency_risk {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n : ℕ} (hn : 0 < n) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (pn : ∑ j, p j = 1) :
    let k := (Fintype.card J : ℝ)
    let est := fun (b : ℝ) (x : J → ℕ) j => ((x j : ℝ)+b/k)/(n+b)
    let risk := fun b => ∑ x ∈ piAntidiag univ n, (∑ j, (est b x j-p j)^2)*multinomialReal n p x
    risk 0 = (1-∑ j, (p j)^2)/n ∧ risk 0 ≤ (1-1/k)/n ∧
      risk (√n) = (1-1/k)/(1+√n)^2 := by
  intro k est risk
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have k0 : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  let s := ∑ j, (p j)^2
  have bias : ∑ j, (1/k-p j)^2 = s-1/k := by
    have eq j : (1/k-p j)^2 = (p j)^2-2/k*p j+1/k^2 := by ring
    simp_rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,pn]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change s-2/k*1+k*(1/k^2)=s-1/k; field_simp; ring
  have general (b : ℝ) (hb : 0 ≤ b) : risk b = ((n:ℝ)*(1-s)+b^2*(s-1/k))/(n+b)^2 := by
    have den := (add_pos_of_pos_of_nonneg n0 hb).ne'
    let v := fun j (x : J → ℕ) => (x j : ℝ)-n*p j
    let m := multinomialReal n p
    have moment j : ∑ x ∈ piAntidiag univ n, (v j x)^2*m x = n*(p j-(p j)^2) := by
      simpa [v,m,sq] using sum_covariance_multinomialReal (N := n) pn hp j j
    have mean j : ∑ x ∈ piAntidiag univ n, v j x*m x = 0 := by
      dsimp [v,m]; simp_rw [sub_mul,sum_sub_distrib,← mul_sum,sum_multinomialReal pn,
        sum_mul_multinomialReal pn hp,mul_one,sub_self]
    have atom j x : (est b x j-p j)^2*m x =
        ((v j x)^2*m x + (2*b*(1/k-p j))*(v j x*m x)+(b^2*(1/k-p j)^2)*m x)/(n+b)^2 := by
      dsimp only [est,v]; field_simp [den,k0.ne']; ring
    dsimp only [risk]; simp_rw [sum_mul]; rw [sum_comm]
    change (∑ j, ∑ x ∈ piAntidiag univ n, (est b x j-p j)^2*m x) = _
    simp only [atom,← sum_div,sum_add_distrib,← mul_sum,moment,mean,mul_zero,add_zero,
      show ∑ x ∈ piAntidiag univ n, m x = 1 from sum_multinomialReal pn,mul_one]
    rw [sum_sub_distrib,pn,bias]
  have emp := general 0 le_rfl
  have val : risk 0=(1-s)/n := by rw [emp]; simp; field_simp
  refine ⟨val,?_,?_⟩
  · rw [val]; apply div_le_div_of_nonneg_right _ n0.le
    have hh := sum_nonneg (s := univ) fun j _ => sq_nonneg (1/k-p j); linarith
  · rw [general _ (sqrt_nonneg _),sq_sqrt n0.le]
    have z := sqrt_pos_of_pos n0; have eq := sq_sqrt n0.le
    have f : (n:ℝ)+√n = √n*(1+√n) := by nlinarith
    rw [f,mul_pow,eq]; field_simp; ring

end InformationTheory
