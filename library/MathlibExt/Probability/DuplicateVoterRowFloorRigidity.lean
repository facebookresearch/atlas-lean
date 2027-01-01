/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Majority calibration on repeated-voter rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority repetition, pp. 22–23. Vadhan motivates majority voting for two-sided error
reduction. The duplicate-row design and uncalibrated per-row floors are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DuplicateVoterRowFloorRigidity

/-- **Majority meter for two row ballots and one column ballot.** The three ballots are mutually
independent: two row ballots of reliability $x$ and one column ballot of reliability $y$, also
when the row and column labels coincide. Two row successes suffice without the column; exactly one
row success lets the column decide. The row-specific offset $f$ and common positive gain $g$ are
applied after the majority decision.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority repetition, pp. 22–23. Vadhan uses majority voting under repeated trials. The
restricted table with two independent copies of the row voter is defined here. -/
def meter (x y g f : ℝ) := f+g*(x^2+2*x*(1-x)*y)

private theorem quad (x y z a b c : ℝ) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (l : a * x ^ 2 + b * x + c = 0)
    (m : a * y ^ 2 + b * y + c = 0) (n : a * z ^ 2 + b * z + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have d : a*(x+y)+b=0 := by apply mul_right_cancel₀ (sub_ne_zero.mpr xy); linear_combination l-m
  have e : a*(x+z)+b=0 := by apply mul_right_cancel₀ (sub_ne_zero.mpr xz); linear_combination l-n
  have h : a=0 := by apply mul_right_cancel₀ (sub_ne_zero.mpr yz); linear_combination d-e
  subst a; simp only [zero_mul,zero_add] at d l; subst b; exact ⟨rfl,rfl,by simpa using l⟩

/-- **Three reliability levels identify the common gain despite arbitrary row floors.**
All named reliabilities are strictly between zero and one. Three distinct levels
in the reference bank suffice to identify all reliabilities, the common positive
gain, and every additive row offset. Two levels need not suffice: the displayed
two different interior banks have identical full two-by-two tables after a change
of gain and row offsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority repetition, pp. 22–23. Vadhan uses independent votes for amplification. The
inverse uses only repeated-row triples rather than a full three-way design, and permits a
separate floor in each row. -/
theorem identify {I : Type*} (p q f F : I → ℝ) (g G : ℝ) (a b c : I)
    (pos : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ q i ∈ Set.Ioo (0 : ℝ) 1)
    (gain : 0 < g ∧ 0 < G) (sep : p a ≠ p b ∧ p a ≠ p c ∧ p b ≠ p c) :
    ((∀ i j,meter (p i) (p j) g (f i)=meter (q i) (q j) G (F i)) ↔ p=q ∧ g=G ∧ f=F) ∧
      (let u := fun i : Bool ↦ if i then (3/4:ℝ) else 1/4
       let v := fun i : Bool ↦ if i then (2/3:ℝ) else 1/3
       let fee := fun i ↦ meter (u i) (1/4) 1 0-meter (v i) (1/3) (81/64) 0
       ∀ i j,meter (u i) (u j) 1 0=meter (v i) (v j) (81/64) (fee i)) := by
  constructor
  · constructor
    · intro obs; let h := fun i ↦ g*p i*(1-p i); let H := fun i ↦ G*q i*(1-q i)
      have ph : 0<h a := mul_pos (mul_pos gain.1 (pos a).1.1) (sub_pos.mpr (pos a).1.2)
      have pH : 0<H a := mul_pos (mul_pos gain.2 (pos a).2.1) (sub_pos.mpr (pos a).2.2)
      have dif i j k : h i*(p j-p k)=H i*(q j-q k) := by
        have l := obs i j; have m := obs i k; dsimp only [meter] at l m
        dsimp only [h,H]; linear_combination (l-m)/2
      let t := h a/H a; let s := q a-t*p a; have pt : 0<t := div_pos ph pH
      have affine i : q i=t*p i+s := by
        dsimp only [s,t]; field_simp [pH.ne']; linear_combination -(dif a i a)
      have slope i : h i=t*H i := by
        have e := dif i a b; rw [affine a,affine b] at e
        apply mul_right_cancel₀ (sub_ne_zero.mpr sep.1); linear_combination e
      have pol i : (G*t^3-g)*(p i)^2+(g-G*t^2*(1-2*s))*p i-G*t*s*(1-s)=0 := by
        have z := slope i; dsimp only [h,H] at z; rw [affine] at z; linear_combination z
      obtain ⟨lead,mid,base⟩ := quad (p a) (p b) (p c) (G*t^3-g)
        (g-G*t^2*(1-2*s)) (-G*t*s*(1-s)) sep.1 sep.2.1 sep.2.2
        (by linear_combination pol a) (by linear_combination pol b) (by linear_combination pol c)
      have gt : G*t^2≠0 := mul_ne_zero gain.2.ne' (pow_ne_zero _ pt.ne')
      have relation : t=1-2*s := by apply mul_left_cancel₀ gt; linear_combination lead+mid
      have zero : s=0 := by
        have h : s*(1-s)=0 := by
          apply mul_left_cancel₀ (mul_ne_zero gain.2.ne' pt.ne')
          linear_combination -base
        rcases mul_eq_zero.mp h with z|z
        · exact z
        · linarith only [z,relation,pt]
      have one : t=1 := by linarith only [zero,relation]
      have word : p=q := funext fun i ↦ by simpa [one,zero] using (affine i).symm
      have gg : g=G := by rw [one] at lead; linarith only [lead]
      subst q; subst G; exact ⟨rfl,rfl,funext fun i ↦ add_right_cancel (obs i a)⟩
    · rintro ⟨rfl,rfl,rfl⟩ _ _; rfl
  · intro u v fee i j; cases i <;> cases j <;> norm_num [u,v,fee,meter]

end MathlibExt.Probability.DuplicateVoterRowFloorRigidity
