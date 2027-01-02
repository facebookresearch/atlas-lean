/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Parity readings with a duplicated follower clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition of independent decisions, pp. 22–23. Vadhan discusses repeating independent
trials. The parity of the first failed parallel tick and the private detectors are introduced
here.
-/

@[expose] public section
namespace MathlibExt.Probability.DoubledFollowerClockParityCalibration
open Polynomial

/-- **Affine detector for an odd stopping time in a parallel clock panel.** For iid
ticks with survival probability $0\le z<1$, counting from tick one, the first failed
tick is odd with probability $1/(1+z)$. With one lead, $k$ follower copies and mutually
independent lead and follower outcomes per tick one has $z=a x^k$. Each lead uses its
own gain and background in both surveys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition of independent decisions, pp. 22–23. Vadhan uses repeated independent trials.
Recording only the stopping parity, with a doubled follower and a private detector per lead, is
defined here. -/
noncomputable def oddRead (f g a x : ℝ) (k : ℕ) := f+g/(1+a*x^k)

private theorem rigid (a b c d : ℝ) (nz : b * c - a * d ≠ 0) (x X : Fin 5 → ℝ)
    (sep : Function.Injective x) (live : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ X i ∈ Set.Ioo (0 : ℝ) 1)
    (one : ∀ i, a + b * x i = X i * (c + d * x i))
    (two : ∀ i, a + b * (x i) ^ 2 = (X i) ^ 2 * (c + d * (x i) ^ 2)) :
    a=0 ∧ d=0 ∧ b=c := by
  let E : ℝ[X] := (C a+C b*Polynomial.X^2)*(C c+C d*Polynomial.X)^2-
    (C c+C d*Polynomial.X^2)*(C a+C b*Polynomial.X)^2
  have atX i : E.eval (x i)=0 := by
    simp only [E,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X]; rw [one,two]; ring
  have degree : E.natDegree≤4 := by dsimp only [E]; compute_degree!
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero E sep atX
    (by simpa using Nat.lt_succ_of_le degree)
  let f := fun t : ℝ ↦ (a+b*t^2)*(c+d*t)^2-(c+d*t^2)*(a+b*t)^2
  have all t : f t=0 := by
    have h := congrArg (eval t) zero
    simpa only [E,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,eval_zero] using h
  have o := all 0; have l := all (-1); have r := all 1; have L := all (-2); have R := all 2
  dsimp only [f] at o l r L R
  have c0 : a*c*(c-a)=0 := by linear_combination o
  have c1 : a*c*(d-b)=0 := by linear_combination (8*r-8*l-R+L)/24
  have c3 : b*d*(c-a)=0 := by linear_combination (R-L-2*r+2*l)/24
  have c4 : b*d*(d-b)=0 := by linear_combination (R+L-4*r-4*l+6*o)/24
  have ac : a*c=0 := by
    by_contra h; apply nz
    rw [sub_eq_zero.mp ((mul_eq_zero.mp c0).resolve_left h),
      sub_eq_zero.mp ((mul_eq_zero.mp c1).resolve_left h)]; ring
  have bd : b*d=0 := by
    by_contra h; apply nz
    rw [sub_eq_zero.mp ((mul_eq_zero.mp c3).resolve_left h),
      sub_eq_zero.mp ((mul_eq_zero.mp c4).resolve_left h)]; ring
  have h := one 0; have k := two 0; obtain ⟨⟨px,lx⟩,⟨pX,lX⟩⟩ := live 0
  rcases mul_eq_zero.mp ac with za|zc <;> rcases mul_eq_zero.mp bd with zb|zd
  · simp [za,zb] at nz
  · subst a; subst d; simp only [zero_mul,add_zero,zero_add,sub_zero] at h k nz
    have eq : x 0=X 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul nz) px.ne')
      linear_combination k+(X 0)*(-h)
    rw [←eq] at h; exact ⟨rfl,rfl,by apply mul_right_cancel₀ px.ne'; linear_combination h⟩
  · subst c; subst b; simp only [zero_mul,mul_zero,zero_add,add_zero,zero_sub,neg_ne_zero] at h k nz
    have eq : X 0*x 0=1 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero pX.ne' px.ne') (right_ne_zero_of_mul nz))
      linear_combination h-k
    nlinarith only [eq,mul_pos pX (sub_pos.mpr lx),lX]
  · simp [zc,zd] at nz

/-- **Five followers with distinct survival probabilities remove all private parity-meter
ambiguities.** One and two follower copies are tested for each lead. With at least one lead and
five pairwise distinct follower survival probabilities, positive gains and interior survival
probabilities, both banks and the affine detectors are uniquely identified. A single-copy survey
alone is algebraically unchanged by reciprocal rescaling of the two survival banks. Such a scale
is admissible only if it keeps both banks interior: two infinite banks approaching one may force
scale one. Whenever another scale is admissible, the single-copy survey does not supply the same
calibration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition of independent decisions, pp. 22–23. Vadhan analyzes independent repetition.
Here doubling a follower forces a fractional-linear ambiguity to commute with squaring at the
observed five points. -/
theorem recover {I J : Type*} (o : I) (pick : Fin 5 → J) (a A g G f F : I → ℝ) (x X : J → ℝ)
    (lead : ∀ i, 0 < a i ∧ 0 < A i ∧ 0 < g i ∧ 0 < G i)
    (live : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 ∧ X j ∈ Set.Ioo (0 : ℝ) 1)
    (sep : Function.Injective (fun n ↦ x (pick n))) :
    ((∀ i j,∀ k∈[1,2],oddRead (f i) (g i) (a i) (x j) k=oddRead (F i) (G i) (A i) (X j) k) ↔
      a=A ∧ g=G ∧ f=F ∧ x=X) ∧
      ∀ t>0,∀ i j,oddRead (f i) (g i) (a i*t) (x j/t) 1=oddRead (f i) (g i) (a i) (x j) 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs
    have row i := by
      let v := f i-F i; let l := G i-v-g i; let b := (G i-v)*a i
      let c := A i*(v+g i); let d := A i*v*a i
      have det : b*c-l*d≠0 := by
        have e : b*c-l*d=A i*a i*G i*g i := by dsimp only [b,c,d,l]; ring
        rw [e]
        exact (mul_pos (mul_pos (mul_pos (lead i).2.1 (lead i).1) (lead i).2.2.2)
          (lead i).2.2.1).ne'
      have data j k (h : k∈[1,2]) : l+b*(x j)^k=(X j)^k*(c+d*(x j)^k) := by
        have e := obs i j k h; dsimp only [oddRead] at e
        have pa := (lead i).1; have pA := (lead i).2.1
        have px := (live j).1.1; have pX := (live j).2.1
        field_simp at e; dsimp only [l,b,c,d,v]; linear_combination -e
      obtain ⟨zl,zd,bc⟩ := rigid l b c d det (fun n ↦ x (pick n)) (fun n ↦ X (pick n)) sep
        (fun n ↦ live (pick n)) (fun n ↦ by simpa using data (pick n) 1 (by simp))
        (fun n ↦ data (pick n) 2 (by simp))
      · have zv : v=0 := by
          rcases mul_eq_zero.mp zd with m|n
          · exact (mul_eq_zero.mp m).resolve_left (lead i).2.1.ne'
          · exact False.elim ((lead i).1.ne' n)
        have gg : G i=g i := by dsimp only [l] at zl; linarith only [zl,zv]
        have aa : a i=A i := by
          dsimp only [b,c] at bc; rw [zv,gg] at bc
          apply mul_right_cancel₀ (lead i).2.2.1.ne'; linear_combination bc
        have xx j : x j=X j := by
          have h := data j 1 (by simp); rw [zl,zd,bc] at h
          simp only [pow_one,zero_add,zero_mul,add_zero] at h
          apply mul_right_cancel₀ (by
            dsimp [c]; rw [zv]; positivity [(lead i).2.1,(lead i).2.2.1] : c≠0)
          linear_combination h
        exact show a i=A i ∧ g i=G i ∧ f i=F i ∧ ∀ j,x j=X j from ⟨aa,gg.symm,sub_eq_zero.mp zv,xx⟩
    exact ⟨funext fun i ↦ (row i).1,funext fun i ↦ (row i).2.1,
      funext fun i ↦ (row i).2.2.1,funext (row o).2.2.2⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; intros; rfl
  · intro t pt i j; dsimp [oddRead]; field_simp

end MathlibExt.Probability.DoubledFollowerClockParityCalibration
