/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BrownianMotion.BrownianMomentBound
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Polynomial Real Finset

/-- **The three-node Gauss–Hermite rule for the standard normal law is exact on every polynomial of
degree at most five.**
The rule puts weights $1/6,2/3,1/6$ at $-\sqrt3,0,\sqrt3$. Its values agree with the Gaussian
integral on every real polynomial of degree at most five. Moreover, for $b>0$ and real $w$,
$2wb^2=1$ and $2wb^4=3$ hold exactly when $b=\sqrt3$ and $w=1/6$.

Source: the classical three-node Gauss–Hermite quadrature rule, rescaled to the standard
Gaussian; M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*,
eq. 25.4.46 (not read; unverified). R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §11.2, eq. (11.5), p. 336, gives the cubic Hermite polynomial
$(z^3-3z)/\sqrt6$ of the orthonormal basis for the standard Gaussian, whose zeros are the nodes. -/
theorem gaussian_three_node_quintics :
    let μ := gaussianReal 0 1
    let a := sqrt 3
    let Q := fun (f : ℝ → ℝ) => (f (-a)+4*f 0+f a)/6
    (∀ P : ℝ[X], P.natDegree ≤ 5 → (∫ x,P.eval x ∂μ)=Q P.eval) ∧
      ∀ b w : ℝ, 0 < b → (2*w*b^2=1 ∧ 2*w*b^4=3 ↔ b=a ∧ w=1/6) := by
  intro μ a Q
  have a2 : a^2=3 := sq_sqrt (by norm_num)
  have a4 : a^4=9 := by calc a^4=(a^2)^2 := by ring
                             _ = _ := by rw [a2]; norm_num
  have one : (∫ x : ℝ,x^2 ∂μ)=1 := by
    have h := variance_eq_integral (μ := μ) (X := (fun x : ℝ => x)) measurable_id.aemeasurable
    simpa [μ,integral_id_gaussianReal,variance_fun_id_gaussianReal] using h.symm
  have four : (∫ x : ℝ,x^4 ∂μ)=3 := by simpa [μ] using StatMech.SLE.integral_pow_four_gaussianReal 1
  have oddM (k : ℕ) (hk : Odd k) : (∫ x : ℝ,x^k ∂μ)=0 := by
    have eq : μ.map (fun x : ℝ => -x)=μ := by simp [μ,gaussianReal_map_neg]
    have h := integral_map (μ := μ) (φ := fun x : ℝ => -x) (f := fun x : ℝ => x^k)
      (by fun_prop) (by fun_prop)
    rw [eq] at h; simp_rw [hk.neg_pow,integral_neg] at h; linarith only [h]
  have mon (k : ℕ) (hk : k<6) : (∫ x : ℝ,x^k ∂μ)=Q (fun x => x^k) := by
    have first : (∫ x : ℝ,x ∂μ)=0 := integral_id_gaussianReal
    dsimp only [Q]; interval_cases k <;> norm_num [first,one,four,a2,a4,
      oddM 3 (by decide),oddM 5 (by decide)] <;> ring
  constructor
  · intro P degree; let c := P.coeff
    have expan x : P.eval x=∑ k∈range 6,c k*x^k := Polynomial.eval_eq_sum_range' (by omega) x
    have int k : Integrable (fun x : ℝ => x^k) μ := integrable_pow_of_mem_interior_integrableExpSet
      (X := fun x : ℝ => x) (by simp [μ]) k
    dsimp only [Q]; simp_rw [expan]; rw [integral_finsetSum _ (fun k _ => (int k).const_mul _)]
    simp_rw [integral_const_mul]; rw [mul_sum,←sum_add_distrib,←sum_add_distrib,sum_div]
    apply sum_congr rfl; intro k hk; rw [mon k (mem_range.mp hk)]; dsimp only [Q]; ring
  · intro b w bp; constructor
    · rintro ⟨two,fourth⟩; have b2 : b^2=3 := by nlinarith only [fourth,congrArg (· * b^2) two]
      have ba := (sq_eq_sq₀ bp.le (sqrt_nonneg _)).mp (b2.trans a2.symm)
      exact ⟨ba,by rw [b2] at two; linarith only [two]⟩
    · rintro ⟨rfl,rfl⟩; rw [a2,a4]; norm_num

end MathlibExt.Probability
