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
# Recovering orientation in a periodic repetition schedule

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided independent repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan uses
repeated tests to reduce error. The cyclic three-rate readout and its orientation-identifying
probe are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CyclicThreePhaseMissOrientation

/-- **Contiguous and gapped triple readings on a three-phase repetition clock.**
Miss chances are $a,b,c$ in cyclic order. Conditional on the uniform hidden starting
phase, all trials are independent. The first two entries are three times the
one- and two-miss probabilities, respectively. The third is the three-miss probability
itself. The last is three times the probability of misses at offsets zero, one and three.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided independent repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan
reduces error by repeating trials. The uniform-phase and repeated-phase measurements are defined
here. -/
def readings (a b c : ℝ) := (a+b+c,a*b+b*c+c*a,a*b*c,a^2*b+b^2*c+c^2*a)

/-- **One gapped probe recovers the cyclic order.**
Two triples of rates yield the same four observations precisely when they differ by a
cyclic rotation. No distinctness or interiority is required. With all trials independent
conditional on the uniform starting phase, the miss probability at every contiguous
horizon is a full-lap product power times the residual zero-, one- or two-slot mean,
so even all those horizons fail to distinguish a cycle from its reversal. The algebra
also applies to real inputs that are not probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided independent repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan uses
repeated independent trials. Identification of an oriented three-phase rate cycle with an extra
nonconsecutive reading is proved here. -/
theorem fibers (a b c A B C : ℝ) :
    (readings a b c=readings A B C ↔ (a=A ∧ b=B ∧ c=C) ∨
      (a=B ∧ b=C ∧ c=A) ∨ (a=C ∧ b=A ∧ c=B)) ∧
    (let window := fun (x y z : ℝ) (n : ℕ) ↦ (x*y*z)^(n/3)*
      (if n%3=0 then 1 else if n%3=1 then (x+y+z)/3 else (x*y+y*z+z*x)/3)
     ∀ n,window a b c n=window c b a n) := by
  have anchor (u v w x y z : ℝ) (one : u+v+w=x+y+z) (two : u*v+v*w+w*u=x*y+y*z+z*x)
      (four : u^2*v+v^2*w+w^2*u=x^2*y+y^2*z+z^2*x) (eq : u=x) :
      (u=x ∧ v=y ∧ w=z) ∨ (u=y ∧ v=z ∧ w=x) ∨ (u=z ∧ v=x ∧ w=y) := by
    subst x; have pair : (v-y)*(v-z)=0 := by linear_combination (u+v)*one-two
    rcases mul_eq_zero.mp pair with h|h
    · left; exact ⟨rfl,sub_eq_zero.mp h,by linarith only [one,h]⟩
    · have V := sub_eq_zero.mp h; subst z
      have W : w=y := by linarith only [one]
      subst y
      have zero : (u-v)*(v-w)*(w-u)=0 := by linear_combination -four
      rcases mul_eq_zero.mp zero with k|k
      · rcases mul_eq_zero.mp k with k|k
        · right; right; have := sub_eq_zero.mp k; grind
        · left; have := sub_eq_zero.mp k; grind
      · right; left; have := sub_eq_zero.mp k; grind
  constructor
  · simp only [readings,Prod.mk.injEq]; constructor
    · rintro ⟨s,t,p,q⟩; have root : (a-A)*(a-B)*(a-C)=0 := by
        linear_combination a^2*s-a*t+p
      rcases mul_eq_zero.mp root with e|e
      · rcases mul_eq_zero.mp e with e|e
        · exact anchor _ _ _ _ _ _ s t q (sub_eq_zero.mp e)
        · have v := anchor a b c B C A (by linarith only [s]) (by linear_combination t)
            (by linear_combination q) (sub_eq_zero.mp e)
          tauto
      · have v := anchor a b c C A B (by linarith only [s]) (by linear_combination t)
          (by linear_combination q) (sub_eq_zero.mp e)
        tauto
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
      simp [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm]
  · intro window n; dsimp only [window]; rw [show a*b*c=c*b*a by ring]; split_ifs <;> ring

end MathlibExt.Probability.CyclicThreePhaseMissOrientation
