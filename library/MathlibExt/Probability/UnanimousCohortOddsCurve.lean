/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Unoriented unanimity cohorts of three lengths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated decisions, pp. 22–23. Vadhan repeats independent decisions. This inverse uses
only the retained label composition in three uncalibrated cohorts.
-/

@[expose] public section
namespace MathlibExt.Probability.UnanimousCohortOddsCurve
open Finset

/-- **Label mass retained when a batch of coin trials is unanimous.** Draw one label of mass
$w$. Given that label, run $n\ge1$ independent Bernoulli trials with common parameter $p$.
Both unanimous outcomes count, so complementing any label's coin is invisible. The unknown
normalizer of a retained-label histogram is common to all labels at that length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated decisions, pp. 22–23. Vadhan repeats binary decisions for amplification. This
observation retains labels but erases the direction of unanimous votes. -/
def raw (w p : ℝ) (n : ℕ) := w*(p^n+(1-p)^n)

private theorem cubic (x : ℕ → ℝ) (sep : ∀ i < 4, ∀ j < i, x i ≠ x j) (a b c d : ℝ)
    (zero : ∀ i < 4, a * x i ^ 3 + b * x i ^ 2 + c * x i + d = 0) : a = 0 ∧ d = 0 := by
  have l i (h : i < 4) (p : 0 < i) : a*(x i^2+x i*x 0+x 0^2)+b*(x i+x 0)+c=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (sep i h 0 p))
    linear_combination zero i h-zero 0 (by decide)
  have k i (h : i < 4) (p : 1 < i) : a*(x i+x 1+x 0)+b=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (sep i h 1 p))
    linear_combination l i h (by omega)-l 1 (by decide) (by decide)
  have z : a=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (sep 3 (by decide) 2 (by decide)))
    linear_combination k 3 (by decide) (by decide)-k 2 (by decide) (by decide)
  subst a; have B := k 2 (by decide) (by decide); simp only [zero_mul,zero_add] at B; subst b
  have C := l 1 (by decide) (by decide); simp only [zero_mul,zero_add] at C; subst c
  exact ⟨rfl,by simpa using zero 0 (by decide)⟩

private noncomputable def odds (p : ℝ) := (p^3+(1-p)^3)/(p^2+(1-p)^2)
private theorem denom (p : ℝ) : 0<p^2+(1-p)^2 := by nlinarith only [sq_nonneg (p-1/2)]
private theorem curve (p : ℝ) : let r := odds p
    (p^4+(1-p)^4)/(p^2+(1-p)^2)*(3-2*r)= -2*r^2+4*r-1 := by
  dsimp only [odds]; field_simp [(denom p).ne']; ring

/-- **Three separately normalized unanimity histograms determine the prior and folded biases.**
Use this same per-label experiment at each length. Assume finitely many labels with positive
weights of unit sum and four distinct ratios of three-trial to two-trial unanimity
probabilities. Two models have the same label histograms at
lengths two, three and four (positive unnormalized columns proportional at each length) exactly
when all weights agree and each coin agrees up to complement. No total probability of any
retention event is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated decisions, pp. 22–23. Vadhan considers independent trial repetition. The
three-length inverse for separately selected cohorts with anonymous verdicts is derived here. -/
theorem recover {I : Type*} [Fintype I] (w W p P : I → ℝ) (o : ℕ → I)
    (weight : ∀ i, 0 < w i ∧ 0 < W i) (unit : (∑ i, w i) = 1 ∧ (∑ i, W i) = 1)
    (sep : ∀ i < 4, ∀ j < i,
      (p (o i) ^ 3 + (1 - p (o i)) ^ 3) / (p (o i) ^ 2 + (1 - p (o i)) ^ 2) ≠
      (p (o j) ^ 3 + (1 - p (o j)) ^ 3) / (p (o j) ^ 2 + (1 - p (o j)) ^ 2)) :
    (∀ n∈[(2:ℕ),3,4],∃ g>0,∀ i,raw (W i) (P i) n=g*raw (w i) (p i) n) ↔
      w=W ∧ ∀ i,P i=p i ∨ P i=1-p i := by
  constructor
  · intro obs; obtain ⟨a,pa,A⟩ := obs 2 (by simp); obtain ⟨b,pb,B⟩ := obs 3 (by simp)
    obtain ⟨c,_,C⟩ := obs 4 (by simp); let s := b/a; let t := c/a
    let h := fun z : ℝ ↦ (z^4+(1-z)^4)/(z^2+(1-z)^2)
    have ratio n g (eq : ∀ i,raw (W i) (P i) n=g*raw (w i) (p i) n) i :
        (P i^n+(1-P i)^n)/(P i^2+(1-P i)^2)=(g/a)*((p i^n+(1-p i)^n)/(p i^2+(1-p i)^2)) := by
      field_simp [(denom _).ne',pa.ne']; apply mul_left_cancel₀ (weight i).2.ne'
      have u := A i; have v := eq i; dsimp only [raw] at u v
      linear_combination a*(p i^2+(1-p i)^2)*v-g*(p i^n+(1-p i)^n)*u
    have r i : odds (P i)=s*odds (p i) := ratio 3 b B i
    have f i : h (P i)=t*h (p i) := ratio 4 c C i
    have ident i : (4*s^2-4*t*s)*odds (p i)^3+(-6*s^2-8*s+8*t*s+6*t)*odds (p i)^2+
        (12*s+2-12*t-2*t*s)*odds (p i)+(3*t-3)=0 := by
      have l := curve (p i); have u := curve (P i); change h _*(3-2*odds _)=_ at l u
      rw [r,f] at u; linear_combination t*(3-2*s*odds (p i))*l-(3-2*odds (p i))*u
    have coeff := cubic (fun j ↦ odds (p (o j))) sep _ _ _ _ (fun j _ ↦ ident (o j))
    have T : t=1 := by linarith only [coeff.2]
    have S : s=1 := by
      apply mul_left_cancel₀ (div_pos pb pa).ne'; have z := coeff.1; rw [T] at z
      linear_combination z/4
    have coins i : P i=p i ∨ P i=1-p i := by
      have z := r i; rw [S,one_mul] at z; dsimp only [odds] at z; field_simp [(denom _).ne'] at z
      have v : (P i-p i)*(P i+p i-1)=0 := by linear_combination z
      rcases mul_eq_zero.mp v with l|l
      · exact .inl (sub_eq_zero.mp l)
      · exact .inr (by linarith only [l])
    have mass i : W i=a*w i := by
      have z := A i; dsimp only [raw] at z
      apply mul_right_cancel₀ (denom (p i)).ne'
      rcases coins i with l|l <;> rw [l] at z <;> linear_combination z
    have n := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ mass i)
    rw [←mul_sum,unit.1,unit.2,mul_one] at n
    exact ⟨funext (fun i ↦ by simpa [←n] using (mass i).symm),coins⟩
  · rintro ⟨rfl,z⟩ n _; refine ⟨1,zero_lt_one,?_⟩
    intro i; rcases z i with h|h <;> simp [h,raw,add_comm]

end MathlibExt.Probability.UnanimousCohortOddsCurve
