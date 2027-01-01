/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.RingTheory.PowerSeries.RankinGeneratingFunction

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Five horizon bins for a single move with private calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan gives the transition probabilities of a
finite walk. The five-bin recovery with an unknown instrument baseline and gain is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FiveHorizonSingleMoveCalibration

/-- **Scaled one-move weight after a specified number of holding ticks.** The holds
preceding the move have rate $a$ and those following it rate $b$. Sum over the possible
locations of the move. The unmarked edge transition probability can be absorbed in the
positive gain of a recording instrument.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan describes finite walk transitions. The
edge-specific sequence for paths with exactly one move is defined here. -/
abbrev weight (a b : ℝ) (n : ℕ) : ℝ := PowerSeries.completeHomogeneousTwo n a b

attribute [local simp] PowerSeries.completeHomogeneousTwo_zero
  PowerSeries.completeHomogeneousTwo_succ

/-- **Five one-move readings determine both clocks, the gain and the additive floor.**
Assume both reference hold rates lie strictly between zero and one and the reference
gain is nonzero. A comparison with real parameters matches the five readings for zero
through four holds exactly when the gain and floor agree and the unordered pair of
holding rates agrees. No separation between the two hold probabilities is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan composes one-step transitions. The five-bin
identification with unknown affine calibration is proved here. -/
theorem identify (a b g h A B G H : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hg : g ≠ 0) :
    (∀ n : ℕ,n ≤ 4 → H+G*weight A B n=h+g*weight a b n) ↔
      G=g ∧ H=h ∧ ((A=a ∧ B=b) ∨ (A=b ∧ B=a)) := by
  let d := fun n ↦ g*(weight a b (n+1)-weight a b n)
  let e := fun n ↦ G*(weight A B (n+1)-weight A B n)
  have rule (x y z : ℝ) (k : ℕ) (hk : k ≤ 1) :
      z*(weight x y (k+3)-weight x y (k+2))=
        (x+y)*(z*(weight x y (k+2)-weight x y (k+1)))-x*y*(z*(weight x y (k+1)-weight x y k)) := by
    interval_cases k <;> norm_num [weight] <;> ring
  have det : d 0*d 2-(d 1)^2≠0 := by
    have id : d 0*d 2-(d 1)^2= -(g^2*a*b*(1-a)*(1-b)) := by norm_num [d,weight]; ring
    rw [id]; apply neg_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
                                          (mul_ne_zero (pow_ne_zero 2 hg) ha.1.ne') hb.1.ne')
                                            (sub_ne_zero.mpr ha.2.ne')) (sub_ne_zero.mpr hb.2.ne')
  constructor
  · intro obs; have diff n (hn : n ≤ 3) : e n=d n := by
      dsimp [e,d]; linear_combination obs (n+1) (by omega)-obs n (by omega)
    have recur k (hk : k ≤ 1) : (A+B-(a+b))*d (k+1)=(A*B-a*b)*d k := by
      have u := rule A B G k hk; have v := rule a b g k hk
      change e (k+2)=(A+B)*e (k+1)-A*B*e k at u
      rw [diff _ (by omega),diff _ (by omega),diff _ (by omega)] at u
      change d (k+2)=(a+b)*d (k+1)-a*b*d k at v; linear_combination v-u
    have l := recur 0 (by decide); have r := recur 1 (by decide)
    have s : A+B=a+b := by apply mul_right_cancel₀ det; linear_combination d 0*r-d 1*l
    have p : A*B=a*b := by apply mul_right_cancel₀ det; linear_combination d 1*r-d 2*l
    have root : (A-a)*(A-b)=0 := by linear_combination A*s-p
    have pair : (A=a ∧ B=b) ∨ (A=b ∧ B=a) := by
      rcases mul_eq_zero.mp root with v|v
      · exact Or.inl ⟨sub_eq_zero.mp v,by linarith only [v,s]⟩
      · exact Or.inr ⟨sub_eq_zero.mp v,by linarith only [v,s]⟩
    have symmetry (n : ℕ) (hn : n ≤ 4) : weight A B n=weight a b n := by
      rcases pair with ⟨x,y⟩|⟨x,y⟩
      · rw [x,y]
      · rw [x,y]; interval_cases n <;> norm_num [weight] <;> ring
    have zero := obs 0 (by decide); rw [symmetry 0 (by decide)] at zero
    have eq : G=g := by
      by_contra ne
      have flat n (hn : n ≤ 4) : weight a b n=weight a b 0 := by
        have v := obs n hn; rw [symmetry n hn] at v
        apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination v-zero
      apply det; dsimp only [d]; rw [flat 1 (by decide),flat 2 (by decide)]; ring
    exact ⟨eq,by rw [eq] at zero; linarith only [zero],pair⟩
  · rintro ⟨rfl,rfl,pair⟩ n hn; rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · congr 2; interval_cases n <;> norm_num [weight] <;> ring

end MathlibExt.Probability.FiveHorizonSingleMoveCalibration
