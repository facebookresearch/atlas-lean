/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two censored maximum histograms on an ordered alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan studies repeated finite sampling. The
tie-censored maximum experiment and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UniqueMaximumTwoThreeCalibration
open Finset

/-- **Label mass for a unique largest observation in an iid batch.** Label $j$
must occur once while every other observation is strictly smaller. Include the possible
locations of that winning draw but do not divide by the chance of keeping the batch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan samples independently from finite
populations. This unique-winner readout is defined here. -/
noncomputable def win (p : ℕ → ℝ) (j k : ℕ) := (k+1:ℕ)*p j*(∑ i ∈ range j,p i)^k

/-- **The conditional laws of two- and three-draw unique maxima identify the source.**
Use positive masses on the ordered labels zero through $n$, with $n$ at least two. Model
unobserved acceptance rates by allowing a separate positive scaling for each histogram.
If both scaled histograms agree, the mass tables and the two raw histogram scales agree.
With only two labels, every retained winner is the upper label: different source laws then
fit both conditional histograms. The lowest label has zero unique-win probability in both.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan considers independent finite samples. The
two tie-censored maxima and their identifiability threshold are proved here. -/
theorem recover (n : ℕ) (many : 2 ≤ n) (p q : ℕ → ℝ)
    (pos : ∀ j, j ≤ n → 0 < p j ∧ 0 < q j) (np : (∑ i ∈ range (n + 1), p i) = 1)
    (nq : (∑ i ∈ range (n + 1), q i) = 1) :
    (∀ a b : ℝ,0 < a → 0 < b →
      (∀ j,j ≤ n → win q j 1=a*win p j 1 ∧ win q j 2=b*win p j 2) →
      a=1 ∧ b=1 ∧ ∀ j,j ≤ n → p j=q j) ∧
      ∃ f g : ℕ → ℝ,(f 0+f 1=1 ∧ g 0+g 1=1) ∧ f 0≠g 0 ∧
        (∀ j,j ≤ 1 → 0 < f j ∧ 0 < g j) ∧ ∃ a b : ℝ,0 < a ∧ 0 < b ∧
          ∀ j,j ≤ 1 → win g j 1=a*win f j 1 ∧ win g j 2=b*win f j 2 := by
  constructor
  · intro a b pa pb obs
    let P := fun j ↦ ∑ i ∈ range j,p i; let Q := fun j ↦ ∑ i ∈ range j,q i
    have pp (j : ℕ) (lo : 0 < j) (hi : j ≤ n) : 0 < P j :=
      sum_pos (fun i h ↦ (pos i ((mem_range.mp h).le.trans hi)).1) (nonempty_range_iff.mpr lo.ne')
    have eq j (cap : j ≤ n) : q j*Q j=a*p j*P j ∧ q j*(Q j)^2=b*p j*(P j)^2 := by
      obtain ⟨u,v⟩ := obs j cap; simp only [win,pow_one] at u v; dsimp only [P,Q]
      constructor <;> first | linear_combination u/2 | linear_combination v/3
    let t := b/a; have tp : 0 < t := div_pos pb pa
    have pre j (lo : 0 < j) (hi : j ≤ n) : Q j=t*P j := by
      obtain ⟨u,v⟩ := eq j hi; have z : (a*Q j-b*P j)*(p j*P j)=0 := by linear_combination v-Q j*u
      have e := (mul_eq_zero.mp z).resolve_right (mul_pos (pos j hi).1 (pp j lo hi)).ne'
      dsimp [t]; field_simp; linear_combination e
    have unit j (lt : j<n) : q j=t*p j := by
      have u := pre (j+1) (by omega) lt
      change (∑ i ∈ range (j+1),q i)=t*(∑ i ∈ range (j+1),p i) at u
      rw [sum_range_succ,sum_range_succ] at u
      by_cases zero : j=0; · simpa [zero] using u
      have prev := pre j (by omega) lt.le; dsimp [P,Q] at prev; linear_combination u-prev
    have u := (eq 1 (by omega)).1; rw [unit 1 (by omega),pre 1 (by omega) (by omega)] at u
    have e : (t*t-a)*(p 1*P 1)=0 := by linear_combination u
    have scale := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
      (mul_pos (pos 1 (by omega)).1 (pp 1 (by omega) (by omega))).ne')
    have z := (eq n le_rfl).1; rw [pre n (by omega) le_rfl,← scale] at z
    have last : q n=t*p n := by
      apply mul_right_cancel₀ (mul_pos tp (pp n (by omega) le_rfl)).ne'; linear_combination z
    have all j (le : j ≤ n) : q j=t*p j := by rcases le.lt_or_eq with l|rfl; exacts [unit j l,last]
    have sum : (∑ i ∈ range (n+1),q i)=t*∑ i ∈ range (n+1),p i := by
      rw [mul_sum]; exact sum_congr rfl (fun i hi ↦ all i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [np,nq,mul_one] at sum; have T := sum.symm; rw [T,one_mul] at scale
    have B : b=1 := by change b/a=1 at T; rw [← scale,div_one] at T; exact T
    exact ⟨scale.symm,B,fun j h ↦ by rw [all j h,T,one_mul]⟩
  · let f := fun j : ℕ ↦ if j=0 then (1/2:ℝ) else 1/2
    let g := fun j : ℕ ↦ if j=0 then (1/4:ℝ) else 3/4
    refine ⟨f,g,by norm_num [f,g],by norm_num [f,g],?_,3/4,3/8,by norm_num,by norm_num,?_⟩
    all_goals intro j h; interval_cases j <;> norm_num [f,g,win,sum_range_succ]

end MathlibExt.Probability.UniqueMaximumTwoThreeCalibration
