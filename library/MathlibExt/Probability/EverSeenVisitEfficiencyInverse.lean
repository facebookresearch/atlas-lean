/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Ever-detected sites at two detector intensities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting, pp. 35–37. Vadhan considers hitting in finite walks. The
imperfect detector, its two-intensity calibration and the killed-kernel inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.EverSeenVisitEfficiencyInverse
open Matrix

/-- **Probability of ever reporting a visited mark.** The first-hit probability
is $h$. Conditional on a hit, visits renew with escape probability $s$ after each visit, and
each detection is a fresh Bernoulli$(d)$ trial independent of the walk and the other trials.
This gives the first-step equation below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting, pp. 35–37. Vadhan studies finite walks and hitting. The
imperfect visit-detection experiment is defined here. -/
noncomputable def seen (h s d : ℝ) := h*d/(s+(1-s)*d)

/-- **Two detection intensities identify the escape, detector, and Green table.**
At each marked site the escape chance and full detector efficiency are strictly positive
and at most one. Observations start at every named site, including the mark itself. Use
full and half detector intensity there. The two diagonal readings give both unknown local
parameters, and full-intensity readings from all starts then give first-hit probabilities.
The expected visits are the first-hit chance divided by escape chance. If this matrix is
a fundamental matrix for a killed transition table, it identifies that table as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and hitting, pp. 35–37. Vadhan discusses finite hitting events. The
imperfect-detector calibration and matrix recovery are proved here. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (H : Matrix I I ℝ) (s a : I → ℝ)
    (own : ∀ j, H j j = 1) (p : ∀ j, s j ∈ Set.Ioc (0 : ℝ) 1) (q : ∀ j, a j ∈ Set.Ioc (0 : ℝ) 1) :
    let F := fun i j ↦ seen (H i j) (s j) (a j); let L := fun j ↦ seen (H j j) (s j) (a j/2)
    let S := fun j ↦ 1-(2/F j j-1/L j); let A := fun j ↦ S j/(1/L j-1/F j j)
    let G : Matrix I I ℝ := fun i j ↦ F i j/F j j/S j
    (∀ j t,0 < t → t ≤ 1 → (t=t*(1-a j)*(1-s j)+a j ↔ t=F j j)) ∧
      S=s ∧ A=a ∧ (∀ i j,F i j/F j j=H i j ∧ G i j=H i j/s j) ∧
      ∀ Q : Matrix I I ℝ,(1-Q)*G=1 → Q=1-G⁻¹ := by
  classical
  intro F L S A G
  have den j : 0 < s j+(1-s j)*a j := add_pos_of_pos_of_nonneg (p j).1
    (mul_nonneg (sub_nonneg.mpr (p j).2) (q j).1.le)
  have half j : 0 < s j+(1-s j)*(a j/2) := add_pos_of_pos_of_nonneg (p j).1
    (mul_nonneg (sub_nonneg.mpr (p j).2) (by linarith only [(q j).1]))
  have rates j : S j=s j ∧ 1/L j-1/F j j=s j/a j := by
    dsimp [S,L,F,seen]; rw [own]; constructor <;>
      field_simp [(q j).1.ne',(den j).ne',(half j).ne'] <;> ring
  refine ⟨?_,funext (fun j ↦ (rates j).1),?_,?_,?_⟩
  · intro j t _ _; dsimp [F,seen]; rw [own,one_mul,eq_div_iff (den j).ne']; constructor <;>
      intro e <;> linear_combination e
  · funext j; dsimp only [A]; rw [(rates j).1,(rates j).2]; field_simp [(p j).1.ne',(q j).1.ne']
  · intro i j; have ratio : F i j/F j j=H i j := by
      dsimp only [F,seen]; rw [own,one_mul];
      rw [div_div_div_cancel_right₀ (den j).ne',mul_div_cancel_right₀ _ (q j).1.ne']
    exact ⟨ratio,by dsimp only [G]; rw [ratio,(rates j).1]⟩
  · intro Q eq; have unit : IsUnit G := isUnit_of_mul_isUnit_right
      (show IsUnit ((1-Q)*G) by rw [eq]; exact isUnit_one)
    have hit := congrArg (fun B : Matrix I I ℝ ↦ B*G⁻¹) eq
    rw [mul_assoc,mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp unit),
      mul_one,one_mul] at hit
    exact eq_sub_of_add_eq (by rw [← hit]; abel)

end MathlibExt.Probability.EverSeenVisitEfficiencyInverse
