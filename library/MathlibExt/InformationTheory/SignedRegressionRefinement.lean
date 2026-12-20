/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **A binary refinement detects the regression error hidden by a compressed feature.**
On finite input and response spaces, let a predictor use only a deterministic feature of
the input. Append the sign of the discrepancy between the conditional response mean and
the predictor. Among corrections that add or subtract the same scalar using this bit, the
largest drop in squared risk is the square of the mean absolute discrepancy. In particular,
if no predictor using any one-bit refinement improves squared risk by more than $d$, the
mean absolute discrepancy is at most $\sqrt d$. No bounded-response assumption is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.62(c–d), p. 190, asks how binary events control prediction
error after compression. The exact squared-risk gain for the signed scalar correction is
proved here; an information-complexity objective is not assumed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem signed_regression_refinement {X Y U : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1)
    (K : X → Y → ℝ) (kn : ∀ x, ∑ y, K x y = 1) (label : Y → ℝ)
    (u : X → U) (predict : U → ℝ) :
    let base := fun x => predict (u x)
    let mean := fun x => ∑ y, K x y * label y
    let bit := fun x => decide (base x ≤ mean x)
    let step := fun t x => base x + if bit x then t else -t
    let risk := fun g : X → ℝ => ∑ x, p x * ∑ y, K x y * (label y - g x)^2
    let err := ∑ x, p x * |mean x - base x|
    (∀ t : ℝ, risk (step t) + 2*t*err = risk base + t^2) ∧
      IsGreatest (Set.range fun t => risk base - risk (step t)) (err^2) ∧
      ∀ d : ℝ, (∀ (b : X → Bool) (g : U → Bool → ℝ),
        risk base - risk (fun x => g (u x) (b x)) ≤ d) → err ≤ Real.sqrt d := by
  classical
  intro base mean bit step risk err
  have row (x : X) (t : ℝ) :
      (∑ y, K x y * (label y - step t x)^2) =
        (∑ y, K x y * (label y - base x)^2) + t^2 - 2*t*|mean x-base x| := by
    let z := if bit x then t else -t
    have zz : z^2 = t^2 := by dsimp only [z]; split_ifs <;> ring
    have dir : z*(mean x-base x) = t*|mean x-base x| := by
      by_cases h : base x ≤ mean x
      · simp [z,bit,h,abs_of_nonneg (sub_nonneg.mpr h)]
      · simp [z,bit,h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
    have lin : (∑ y, K x y * (label y - base x)) = mean x-base x := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, kn, one_mul, mean]
    have atom y : K x y * (label y - step t x)^2 =
        K x y*(label y-base x)^2 + K x y*z^2 - 2*z*(K x y*(label y-base x)) := by
      change K x y * (label y - (base x + z))^2 = _; ring
    simp_rw [atom]; rw [sum_sub_distrib, sum_add_distrib, ←sum_mul, kn, one_mul,
      ←mul_sum, lin, zz]; linarith only [dir]
  have all (t : ℝ) : risk (step t) + 2*t*err = risk base + t^2 := by
    dsimp only [risk]; simp_rw [row]; simp only [mul_sub, mul_add, sum_sub_distrib,
      sum_add_distrib, ←sum_mul, pn, one_mul]
    have pull : (∑ x, p x*(2*t*|mean x-base x|)) = 2*t*err := by
      dsimp only [err]; rw [mul_sum]; apply sum_congr rfl; intro x _; ring
    rw [pull]; ring
  have equality : risk base - risk (step err) = err^2 := by nlinarith only [all err]
  refine ⟨all, ⟨⟨err,equality⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t,rfl⟩; nlinarith only [all t, sq_nonneg (t-err)]
  · intro d h
    have bound : risk base - risk (step err) ≤ d :=
      h bit (fun a b => predict a + if b then err else -err)
    rw [equality] at bound
    have nn : 0 ≤ err := sum_nonneg fun x _ => mul_nonneg (hp x) (abs_nonneg _)
    exact (Real.le_sqrt nn (le_trans (sq_nonneg _) bound)).2 bound

end InformationTheory
