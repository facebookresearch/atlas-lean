/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real

/-- **Two-sided Bayes boundary for a Gaussian shift of unknown sign.**
Compare a standard normal observation with an equal mixture of its translates by $a$ and
$-a$, for $a>0$ and equal hypothesis priors. Common density constants cancel. The standard
density is at most the mixture density exactly when $|x|\ge c$, where
$c=\operatorname{arcosh}(\exp(a^2/2))/a$, and the rule that chooses the mixture exactly when
$|x|\ge c$ attains the pointwise minimum of the two densities.
For every randomized decision the pointwise excess risk density equals the difference in
the two likelihoods in absolute value times the probability of departing from the chosen
Bayes action. The displayed risk omits the common prior and Gaussian normalizing factors.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.5, p. 330, asks about testing a normal mean against one fixed
shift. Their §14.4, pp. 283–284, minimizes the Bayes error over randomized tests point by point
and shows that the likelihood-ratio indicator is optimal; this gives the pointwise optimality
and the excess-risk form here (see also Theorem 7.7, (7.19), p. 122, and Exercise III.7(b)–(d),
pp. 330–331). The symmetric sign-mixture boundary is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unknown_sign_gaussian_test (a : ℝ) (ha : 0 < a) :
    let f := fun x : ℝ => exp (-(x^2)/2)
    let g := fun x => (f (x-a) + f (x+a))/2
    let c := arcosh (exp (a^2/2))/a
    let b := fun x : ℝ => if c ≤ |x| then (1:ℝ) else 0
    let L := fun x t => t*f x + (1-t)*g x
    (∀ x, g x / f x = exp (-(a^2)/2)*cosh (a*x)) ∧
      (∀ x, f x ≤ g x ↔ c ≤ |x|) ∧ ∀ x, ∀ t ∈ Set.Icc (0:ℝ) 1,
        L x (b x) = min (f x) (g x) ∧ L x t-L x (b x) = |f x-g x| * |t-b x| := by
  intro f g c b L
  have ep : 1 ≤ exp (a^2/2) := one_le_exp (by positivity)
  have ratio x : g x / f x = exp (-(a^2)/2)*cosh (a*x) := by
    have h₁ : -(x-a)^2/2 = -x^2/2+(-a^2/2+a*x) := by ring
    have h₂ : -(x+a)^2/2 = -x^2/2+(-a^2/2+ -(a*x)) := by ring
    dsimp only [g,f]; rw [h₁,h₂,cosh_eq,exp_add,exp_add,exp_add,exp_add]; field_simp
  have thresh x : f x ≤ g x ↔ c ≤ |x| := by
    have pos : 0 < f x := exp_pos _
    rw [←one_le_div pos,ratio,show -(a^2)/2 = -(a^2/2) by ring, exp_neg,←div_eq_inv_mul,
      one_le_div (exp_pos _),←cosh_arcosh ep,cosh_le_cosh,abs_of_nonneg (arcosh_nonneg ep),
      abs_mul,abs_of_pos ha]; dsimp only [c]; rw [div_le_iff₀ ha,mul_comm |x| a]
  refine ⟨ratio,thresh,?_⟩; intro x t ht
  by_cases h : c ≤ |x|
  · have order := (thresh x).mpr h
    simp only [b,ite_eq_left h,L,one_mul,sub_self,zero_mul,add_zero,min_eq_left order,
      abs_of_nonpos (sub_nonpos.mpr order),abs_of_nonpos (sub_nonpos.mpr ht.2)]
    exact ⟨trivial,by ring⟩
  · have order : g x ≤ f x := le_of_not_ge (fun e => h ((thresh x).mp e))
    simp only [b,ite_eq_right h,L,zero_mul,sub_zero,one_mul,zero_add,min_eq_right order,
      abs_of_nonneg (sub_nonneg.mpr order),abs_of_nonneg ht.1]
    exact ⟨trivial,by ring⟩

end InformationTheory
