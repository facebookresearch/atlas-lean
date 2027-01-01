/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Four-read reversal current of stationary binary observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random walks, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan discusses finite
walks and statistical difference. The short binary reversal signature is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BinaryFourReadReversalCurrent
open Finset

/-- **Orientation of a four-bit word.** This signed lookup is positive on four
words, negative on their reverses, and zero elsewhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random walks, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan discusses finite
walk laws. The orientation function for their stationary binary observations is defined here. -/
def direction : Bool → Bool → Bool → Bool → ℤ
  | false,false,true,false | false,true,false,true
  | true,false,true,true | true,true,false,false => 1
  | false,true,false,false | true,false,true,false
  | true,true,false,true | false,false,true,true => -1
  | _,_,_,_ => 0

/-- **One current controls every four-read reversal gap.** Suppose the leading and
trailing triple marginals of a binary four-read table agree, as in a stationary process.
The common leading/trailing triple marginal is invariant under reversal. Every four-word
gap is its signed orientation times the gap for 0010. The sum of absolute gaps is eight
times the absolute current, so the variation distance of normalized forward and reverse
laws is four times that absolute value. Neither a Markov assumption nor positivity is
needed for the identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random walks, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan describes finite
walks and statistical distance. The binary short-word constraints and the four-read current are
proved here. -/
theorem signature (T : Bool → Bool → Bool → Bool → ℝ)
    (bal : ∀ a b c, T a b c false + T a b c true = T false a b c + T true a b c) :
    let tri := fun a b c ↦ T a b c false+T a b c true
    let J := T false false true false-T false true false false
    (∀ a b c,tri a b c=tri c b a) ∧
      (∀ a b c d,T a b c d-T d c b a=direction a b c d*J) ∧
      (∑ a,∑ b,∑ c,∑ d,|T a b c d-T d c b a|)=8*|J| := by
  intro tri J
  have h0 := bal false false false; have h1 := bal false false true
  have h2 := bal false true false; have h3 := bal false true true
  have h4 := bal true false false; have h5 := bal true false true
  have h6 := bal true true false; have h7 := bal true true true
  have triple a b c : tri a b c=tri c b a := by
    cases a <;> cases b <;> cases c <;> dsimp [tri] <;> linarith
  have gap a b c d : T a b c d-T d c b a=direction a b c d*J := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [direction,J] <;> linarith
  refine ⟨triple,gap,?_⟩; simp_rw [gap]; simp [direction,abs_mul]; ring

/-- **Four reads can distinguish time direction.** There exists a normalized
nonnegative stationary four-bit table whose mass on 0010 exceeds that on 0100 by one
sixth. In particular the preceding triple invariance does not extend to four reads.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random walks, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan discusses finite
random walks. The example is the successive bit readout of the six-cycle 001011 at a uniform
phase. -/
theorem witness : ∃ T : Bool → Bool → Bool → Bool → ℝ,
    (∀ a b c d,0≤T a b c d) ∧ (∑ a,∑ b,∑ c,∑ d,T a b c d)=1 ∧
    (∀ a b c,T a b c false+T a b c true=T false a b c+T true a b c) ∧
    T false false true false-T false true false false=1/6 := by
  let T : Bool → Bool → Bool → Bool → ℝ
    | false,false,true,false | false,true,false,true | true,false,true,true
    | false,true,true,false | true,true,false,false | true,false,false,true => 1/6
    | _,_,_,_ => 0
  refine ⟨T,?_,?_,?_,?_⟩
  · intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [T]
  · norm_num [Fintype.sum_bool,T]
  · intro a b c; cases a <;> cases b <;> cases c <;> norm_num [T]
  · norm_num [T]

end MathlibExt.Probability.BinaryFourReadReversalCurrent
