/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.InformationTheory.RenyiDivergence
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **Chernoff information of Gaussian shifts with equal variance.**
Let $P,Q$ have normal densities with means $a,b$ and the same positive variance $v$. For
real $t$, the geometric density $P^{1-t}Q^t$ is a normal density of variance $v$ and mean
$(1-t)a+tb$, multiplied by $\exp[-t(1-t)(a-b)^2/(2v)]$. Maximizing the negative logarithm
of its integral over $0\le t\le1$ gives $(a-b)^2/(8v)$ nats. The midpoint attains it and
is the unique maximizing parameter unless the means agree. The first conjunct restates
`MathlibExt.InformationTheory.RenyiDivergence.gaussianPDFReal_rpow_mul_rpow` with the
exponents in this order.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, (16.2), p. 315, and Exercise III.19(c), p. 334. The exercise asks for the
Chernoff exponent of the unit-variance shift from zero, with a log-base conversion factor.
The common-variance case reduces to the exercise by invariance under bijective
transformations, named at the opening of Chapter 7, p. 115; the midpoint value is also (7.41),
p. 134. The characterization of all optimizers is proved here; this is not an operational
error limit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_shift_chernoff (a b : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    let F := fun t x => gaussianPDFReal a v x ^ (1 - t) * gaussianPDFReal b v x ^ t
    let C := fun t => -log (∫ x : ℝ, F t x)
    (∀ t x, F t x = exp (-(t * (1 - t) * (a - b) ^ 2) / (2 * v)) *
      gaussianPDFReal ((1 - t) * a + t * b) v x) ∧
      IsGreatest (C '' Icc 0 1) ((a - b) ^ 2 / (8 * v)) ∧
      ∀ t, C t = (a - b) ^ 2 / (8 * v) ↔ a = b ∨ t = 1 / 2 := by
  intro F C
  have v0 : 0 < (v:ℝ) := hv
  have row t x : F t x = exp (-(t*(1-t)*(a-b)^2)/(2*v))*
      gaussianPDFReal ((1-t)*a+t*b) v x := by
    have h := MathlibExt.InformationTheory.RenyiDivergence.gaussianPDFReal_rpow_mul_rpow
      b a hv.ne' t x
    dsimp only [F]
    rw [mul_comm, h, show t * b + (1 - t) * a = (1 - t) * a + t * b by ring,
      show t * (t - 1) * (b - a) ^ 2 = -(t * (1 - t) * (a - b) ^ 2) by ring]
  have val t : C t = (a-b)^2/(2*v)*(t*(1-t)) := by
    dsimp only [C]; simp_rw [row]; rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ hv.ne',
      mul_one,log_exp]; ring
  have gap t : (a-b)^2/(8*v)-C t=((a-b)*(t-1/2))^2/(2*v) := by rw [val]; ring
  refine ⟨row,⟨⟨1/2,by constructor <;> norm_num,by rw [val]; ring⟩,?_⟩,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    linarith [gap t,div_nonneg (sq_nonneg ((a-b)*(t-1/2))) (by positivity : 0≤2*(v:ℝ))]
  · intro t; constructor
    · intro e; have h := gap t; rw [e,sub_self,eq_comm,div_eq_zero_iff] at h
      rcases h with h|h
      · rcases mul_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp h) with h|h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (sub_eq_zero.mp h)
      · exact ((show (0:ℝ)<2*v by positivity).ne' h).elim
    · rintro (rfl|rfl) <;> rw [val] <;> ring

end InformationTheory
