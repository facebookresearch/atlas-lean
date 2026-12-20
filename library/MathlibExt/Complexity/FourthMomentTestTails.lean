/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PaleyZygmund
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real MeasureTheory ProbabilityTheory

/-- **Two tail bounds for a score with controlled fourth moment.**
Let $X$ be real on a probability space, with a finite fourth moment and positive second
moment $m$. Suppose its fourth moment is at most $Bm^2$ for $B>0$. The probability of
$|X|\ge t\sqrt m$ is at most $B/t^4$ for $t>0$. For $0\le t\le1$, the probability
of the strict event $|X|>t\sqrt m$ is at least $(1-t^2)^2/B$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Propositions 9.3 and 9.4, p. 249. -/
theorem fourth_moment_test_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (mom : MemLp (fun x => X x ^ 2) 2 μ)
    (B : ℝ) (bp : 0 < B) :
    let m := ∫ x, X x ^ 2 ∂μ
    0 < m → (∫ x, X x ^ 4 ∂μ) ≤ B*m^2 →
      (∀ t : ℝ, 0 < t → μ.real {x | t*sqrt m ≤ |X x|} ≤ B/t^4) ∧
      ∀ t : Set.Icc (0 : ℝ) 1, (1-(t:ℝ)^2)^2/B ≤ μ.real {x | (t:ℝ)*sqrt m < |X x|} := by
  intro m mp bound
  have four : Integrable (fun x => X x^4) μ := by
    simpa only [← pow_mul] using mom.integrable_sq
  have root := sq_sqrt mp.le
  constructor
  · intro t tp; let a := t*sqrt m; have ap : 0<a := mul_pos tp (sqrt_pos.mpr mp)
    have eq : {x | a≤|X x|}={x | a^4≤X x^4} := by
      ext x; change a ≤ |X x| ↔ a^4 ≤ X x^4
      rw [show X x^4 = |X x|^4 by rw [pow_abs,abs_of_nonneg (by positivity)]]
      exact (pow_le_pow_iff_left₀ ap.le (abs_nonneg _) (by decide : 4≠0)).symm
    have M := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x =>
      show 0≤X x^4 by positivity) four (a^4)
    change μ.real {x | a≤|X x|}≤_; rw [eq]; apply (le_div_iff₀ (pow_pos tp 4)).2
    have A : a^4=t^4*m^2 := by
      dsimp only [a]; rw [mul_pow,show sqrt m^4 = (sqrt m^2)^2 by ring,root]
    rw [A] at M ⊢; apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos mp))
    nlinarith only [M,bound]
  · intro t; have tn := t.property.1; have upper :=  t.property.2
    have P := paley_zygmund (μ := μ) (Z := fun x => X x^2)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) mom (sq_nonneg (t:ℝ))
      (show (t:ℝ)^2≤1 by nlinarith [mul_nonneg tn (sub_nonneg.mpr upper)])
    have eq : {x | (t:ℝ)^2*m < X x^2}={x | (t:ℝ)*sqrt m < |X x|} := by
      ext x; change (t:ℝ)^2*m < X x^2 ↔ (t:ℝ)*sqrt m < |X x|
      rw [show (t:ℝ)^2*m=((t:ℝ)*sqrt m)^2 by rw [mul_pow,root], ← sq_abs (X x)]
      exact sq_lt_sq₀ (mul_nonneg tn (sqrt_nonneg _)) (abs_nonneg _)
    change (1-(t:ℝ)^2)^2*m^2 ≤ (∫ x,(X x^2)^2 ∂μ)*μ.real {x | (t:ℝ)^2*m < X x^2} at P
    simp only [← pow_mul] at P; rw [eq] at P
    apply (div_le_iff₀ bp).mpr; apply le_of_mul_le_mul_right _ (sq_pos_of_pos mp)
    nlinarith only [P,mul_le_mul_of_nonneg_right bound (measureReal_nonneg (μ := μ)
      (s := {x | (t:ℝ)*sqrt m < |X x|}))]

end MathlibExt.Complexity
