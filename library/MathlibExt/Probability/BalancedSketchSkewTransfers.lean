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
# Balanced interventions in a biased sign sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76. Vadhan estimates a frequency moment with a signed streaming counter.
This inverse uses only balanced transfers and two cumulant contrasts.
-/

@[expose] public section
namespace MathlibExt.Probability.BalancedSketchSkewTransfers

/-- **Cumulant changes when one ticket moves from the second key to the first.**
A sign of mean $b$ has variance $1-b^2$ and third cumulant $-2b(1-b^2)$.
Independent keyed signs add cumulants, and a multiplicative detector gain $g$
scales order $d$ by $g^d$. Unchanged coordinates cancel when comparing the two
sketches. The background is independent of the keyed signs and has the same second and
third cumulants before and after the transfer, so its contributions cancel too, leaving
just the changed keys. The algebra allows arbitrary real counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76. Vadhan estimates a frequency moment with a signed sketch.
Ticket-conserving variance and skew interventions are defined here. -/
def change (b g x y : ℝ) :=
  (g^2*(1-b^2)*((x+1)^2+(y-1)^2-x^2-y^2),
   (-2*b*g^3*(1-b^2))*((x+1)^3+(y-1)^3-x^3-y^3))

/-- **Balanced transfers recover sketch gain and sign bias, including the fair boundary.**
Both gains are positive, both biases lie strictly between $-1$ and $1$, and the
reference counts differ at two named keys with a third key available. Transfer
readings for every ordered pair of distinct keys identify gain and bias. With biased signs they fix
every count; with fair signs exactly an arbitrary common translation of counts is
invisible. The total count and the unperturbed cumulants are not given.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76. Vadhan studies a signed frequency counter. The recovery of absolute
counts and calibration from balanced interventions alone, with the fair-sign exception, is
derived here. -/
theorem recover {I : Type*} (x X : I → ℝ) (b B g G : ℝ) (i j k : I)
    (sep : x i ≠ x j ∧ k ≠ i ∧ k ≠ j) (gain : 0 < g ∧ 0 < G)
    (bias : b ∈ Set.Ioo (-1 : ℝ) 1 ∧ B ∈ Set.Ioo (-1 : ℝ) 1) :
    (∀ u v,u≠v → change b g (x u) (x v)=change B G (X u) (X v)) ↔
      b=B ∧ g=G ∧ (x=X ∨ b=0 ∧ ∃ t : ℝ,∀ u,X u=x u+t) := by
  constructor
  · intro obs; let a := g^2*(1-b^2); let A := G^2*(1-B^2)
    let c := -2*b*g*a; let C := -2*B*G*A
    have pa : 0<a := mul_pos (sq_pos_of_pos gain.1) (by
      nlinarith only [mul_pos (sub_pos.mpr bias.1.2) (show 0<1+b by linarith [bias.1.1])])
    have v u v (h : u≠v) : a*(x u-x v+1)=A*(X u-X v+1) := by
      have e := congrArg Prod.fst (obs u v h); dsimp only [change] at e
      dsimp only [a,A]; linear_combination e/2
    have m u v (h : u≠v) : c*(x u+x v)=C*(X u+X v) := by
      have e := congrArg Prod.snd (obs u v h); have f := congrArg Prod.snd (obs v u (Ne.symm h))
      dsimp only [change] at e f; dsimp only [c,C,a,A]; linear_combination (e+f)/6
    have aa : a=A := by linear_combination (v k i sep.2.1+v i k (Ne.symm sep.2.1))/2
    have diff u (h : u≠k) : X u-X k=x u-x k := by
      have eq := v u k h; rw [←aa] at eq
      linarith only [mul_left_cancel₀ pa.ne' eq]
    let t := X k-x k
    have shift u : X u=x u+t := by
      by_cases h : u=k
      · rw [h]; dsimp [t]; ring
      · dsimp only [t]; linarith only [diff u h]
    have l := m k i sep.2.1; have r := m k j sep.2.2
    rw [shift k,shift i] at l
    rw [shift k,shift j] at r
    have cc : c=C := by apply mul_right_cancel₀ (sub_ne_zero.mpr sep.1); linear_combination l-r
    have bg : b*g=B*G := by
      change -2*b*g*a= -2*B*G*A at cc; rw [←aa] at cc
      apply mul_right_cancel₀ pa.ne'; linear_combination -cc/2
    have gg : g=G := (pow_left_inj₀ gain.1.le gain.2.le (by decide : 2≠0)).mp (by
      dsimp only [a,A] at aa; linear_combination aa+(b*g+B*G)*bg)
    have bb : b=B := by rw [←gg] at bg; exact mul_right_cancel₀ gain.1.ne' bg
    refine ⟨bb,gg,?_⟩; by_cases zero : b=0
    · exact .inr ⟨zero,t,shift⟩
    · left; rw [←cc] at l
      have nc : c≠0 := by
        dsimp only [c]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) zero) gain.1.ne') pa.ne'
      have tt : t=0 := by linarith only [mul_left_cancel₀ nc l]
      exact funext fun u ↦ by simpa [tt] using (shift u).symm
  · rintro ⟨rfl,rfl,rfl|⟨rfl,t,h⟩⟩ u v _
    · rfl
    · rw [h u,h v]; apply Prod.ext <;> dsimp [change] <;> ring

end MathlibExt.Probability.BalancedSketchSkewTransfers
