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
# Calibration of two- and three-sign parity panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, independent repetitions, pp. 68–69; §3.6, signed counters, p. 76. Vadhan analyzes limited
independence and signed counters. The joint parity readout with arity-specific gains and offsets
is modeled and inverted here.
-/

@[expose] public section
namespace MathlibExt.Probability.MixedArityParityCalibration

/-- **Offset parity readout for a pair or a triple of distinct independent signs.**
The parity sign is the product of its inputs. Use the supplied offset and gain for its
arity and their product of means as its expected value before calibration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, independent repetitions, pp. 68–69; §3.6, signed counters, p. 76. Vadhan uses independent
repetitions and random signs. The arity-specific affine readouts are defined here. -/
def readPair (a b x y : ℝ) := a+b*x*y

/-- **A three-site parity reading with its own gain and offset.** This response need not
have the same affine calibration as the two-site response, even with identical input signs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, independent repetitions, pp. 68–69; §3.6, signed counters, p. 76. Vadhan considers random
signs. The independently calibrated three-site response is defined here. -/
def readTriple (c d x y z : ℝ) := c+d*x*y*z

/-- **The complete scale ambiguity of mixed-arity parity measurements.** On a nonempty
site set, each site has
two pairs of other distinct sites with different reference mean products. Both models have
positive gains at each arity and real offsets. Equality of all distinct-site readings is
equivalent to multiplying every mean by one positive scale, dividing the gains by its
square and cube respectively, and preserving the two offsets. A scaled vector is a vector
of sign means precisely when each scaled absolute mean is at most one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, independent repetitions, pp. 68–69; §3.6, signed counters, p. 76. Vadhan uses repetition
and signed tests. The recovery up to an arity-dependent power of one scale is proved here. -/
theorem fibers {I : Type*} [Nonempty I] (p q : I → ℝ) (a b c d A B C D : ℝ)
    (gains : 0 < b ∧ 0 < d ∧ 0 < B ∧ 0 < D)
    (rich : ∀ i, ∃ j k l m : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ i ≠ m ∧ l ≠ m ∧
      p j * p k ≠ p l * p m) :
    ((∀ j k,j≠k → readPair A B (q j) (q k)=readPair a b (p j) (p k)) ∧
        (∀ i j k,i≠j → i≠k → j≠k →
          readTriple C D (q i) (q j) (q k)=readTriple c d (p i) (p j) (p k)) ↔
      ∃ t : ℝ,0 < t ∧ (∀ i,q i=t*p i) ∧ B*t^2=b ∧ D*t^3=d ∧ A=a ∧ C=c) ∧
      ∀ t : ℝ,0 < t → ((∀ i,|t*p i| ≤ 1) ↔ ∀ i,p i≠0 → t ≤ 1/|p i|) := by
  refine ⟨?_,?_⟩
  · constructor
    · rintro ⟨two,three⟩; obtain ⟨pb,pd,pB,pD⟩ := gains
      let t := d*B/(b*D); have pt : 0 < t := div_pos (mul_pos pd pB) (mul_pos pb pD)
      have scale i : q i=t*p i := by
        obtain ⟨j,k,l,m,ij,ik,jk,il,im,lm,ne⟩ := rich i
        have h := two j k jk; have v := two l m lm
        have w := three i j k ij ik jk; have u := three i l m il im lm
        dsimp only [readPair] at h v; dsimp only [readTriple] at w u
        dsimp only [t]; rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero pb.ne' pD.ne')]
        apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
        linear_combination B*(w-u)-D*q i*(h-v)
      let i : I := Classical.arbitrary I
      obtain ⟨j,k,l,m,ij,ik,jk,_,_,lm,ne⟩ := rich i
      have h := two j k jk; have v := two l m lm; have w := three i j k ij ik jk
      simp only [readPair,readTriple,scale] at h v w
      have g : B*t^2=b := by apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination h-v
      have rel : t*(b*D)=d*B := div_mul_cancel₀ _ (mul_ne_zero pb.ne' pD.ne')
      have g' : D*t^3=d := by apply mul_right_cancel₀ pB.ne'; linear_combination rel+D*t*g
      exact ⟨t,pt,scale,g,g',by linear_combination h-p j*p k*g,
        by linear_combination w-p i*p j*p k*g'⟩
    · rintro ⟨t,_,scale,g,h,rfl,rfl⟩; constructor
      · intro i j _; dsimp [readPair]; rw [scale,scale]; linear_combination p i*p j*g
      · intro i j k _ _ _; dsimp [readTriple]; simp only [scale]; linear_combination p i*p j*p k*h
  · intro t pt; simp only [abs_mul,abs_of_pos pt]; constructor
    · intro h i ne; exact (le_div_iff₀ (abs_pos.mpr ne)).mpr (h i)
    · intro h i; by_cases ne : p i=0
      · simp [ne]
      · exact (le_div_iff₀ (abs_pos.mpr ne)).mp (h i ne)

end MathlibExt.Probability.MixedArityParityCalibration
