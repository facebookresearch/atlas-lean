/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

/-!
# Realizing stochastic-order spectra of uniform noise widths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Foundations and Trends in Theoretical Computer Science 7(1–3),
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares probabilities of events under finite
laws. The construction prescribing all passing noise widths is local.
-/

@[expose] public section

namespace MathlibExt.Probability.UniformNoiseOrderWidths
open Finset

/-- **Cumulative order after adding a common uniform integer noise law of a given width.**
The functions $P,Q$ are cumulative ticket counts on the integer line. Each positive
width $w$ averages the cumulative counts at $w$ consecutive cutoffs. Multiplication
by $w$ and by the common total number of tickets does not change their order. Width zero
is included as a vacuous test. The same noise law is applied to both populations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Foundations and Trends in Theoretical Computer Science 7(1–3),
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan uses event probabilities to compare finite
laws. The width-indexed order test is defined here. -/
def passes (P Q : ℤ → ℤ) (w : ℕ) := ∀ t : ℤ,(∑ i∈range w,P (t+i))≤∑ i∈range w,Q (t+i)

/-- **Cofinite additive width spectra are realizable with a common full support.**
Prescribe an eventual set of passing uniform-noise widths: every integer from some
cutoff on is included. It can be the exact spectrum for stochastic order between two
finite ticket laws exactly when it contains zero and is closed under addition. Both
laws can have positive mass at every site from zero to a common upper endpoint and no
mass elsewhere. Their cumulative counts below the support vanish, and above it they
are equal constants. In particular, smaller isolated passing widths need not produce
any monotone threshold before the eventual range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Foundations and Trends in Theoretical Computer Science 7(1–3),
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite distributions through
events. The realization of a prescribed family of convolution widths is proved here. -/
theorem realize (A : Set ℕ) (eventual : ∃ C, ∀ n : ℕ, C ≤ n → n ∈ A) :
    (0∈A ∧ ∀ u∈A,∀ v∈A,u+v∈A) ↔
    ∃ (K : ℕ) (N : ℤ) (P Q : ℤ → ℤ),0<N ∧ (∀ t : ℤ, t < 0 → P t=0 ∧ Q t=0) ∧
      (∀ t : ℤ,(K:ℤ)≤t → P t=N ∧ Q t=N) ∧
      (∀ t : ℤ, 0 ≤ t → t≤K → P (t-1)<P t ∧ Q (t-1)<Q t) ∧ ∀ w,w∈A ↔ passes P Q w := by
  classical
  constructor
  · rintro ⟨zero,add⟩; obtain ⟨C,large⟩ := eventual
    let h := fun t : ℤ ↦ if 1≤t ∧ (t-1).toNat∈A then (1:ℤ) else 0
    let delta := fun t : ℤ ↦ h (t+1)-h t; let K := C+2
    let P := fun t : ℤ ↦ 3*min (max (t+1) 0) ((K:ℤ)+1); let Q := fun t ↦ P t+delta t
    have rangeh (t) : 0≤h t ∧ h t≤1 := by dsimp [h]; split_ifs <;> omega
    have bounds (t) : -1≤delta t ∧ delta t≤1 := by
      dsimp [delta]
      have a := rangeh (t+1)
      have b := rangeh t
      omega
    have hi (t : ℤ) (ht : (K:ℤ)≤t) : h t=1 := by
      have c : (C:ℤ)+2≤t := by simpa [K] using ht
      have m := large (t-1).toNat (by omega)
      have yes : 1≤t ∧ (t-1).toNat∈A := ⟨by omega,m⟩
      simp only [h,yes,and_self,ite_true]
    have hk : 0≤(K:ℤ) := by positivity
    refine ⟨K,3*((K:ℤ)+1),P,Q,by omega,?_,?_,?_,?_⟩
    · intro t ht; have a : h t=0 := by simp [h,show ¬1≤t by omega]
      have b : h (t+1)=0 := by simp [h,show ¬1≤t+1 by omega]
      have v : P t=0 := by dsimp [P]; omega
      simp [Q,delta,a,b,v]
    · intro t ht; have v : P t=3*((K:ℤ)+1) := by dsimp [P]; omega
      simp [Q,delta,hi t ht,hi (t+1) (by omega),v]
    · intro t ht top; have a := bounds t; have b := bounds (t-1)
      have v : P t-P (t-1)=3 := by dsimp [P]; omega
      dsimp only [Q]; omega
    · intro w
      have test : passes P Q w ↔ ∀ t : ℤ,h t≤h (t+(w:ℤ)) := by
        have telescopes (t : ℤ) : ∑ i∈range w,delta (t+i)=h (t+(w:ℤ))-h t := by
          simpa [delta,Int.natCast_succ,add_assoc] using sum_range_sub (fun j : ℕ ↦ h (t+(j:ℤ))) w
        simp only [passes,Q,sum_add_distrib,telescopes,le_add_iff_nonneg_right,sub_nonneg]
      rw [test]; constructor
      · intro good t; by_cases y : 1≤t ∧ (t-1).toNat∈A
        · have caste : (t+(w:ℤ)-1).toNat=(t-1).toNat+w := by omega
          have z := add _ y.2 _ good
          have yes : 1≤t+(w:ℤ) ∧ (t+(w:ℤ)-1).toNat∈A := ⟨by omega,caste ▸ z⟩
          simp only [h,y,yes,and_self,ite_true,le_refl]
        · change (if _ then 1 else 0)≤h _; simp only [y,ite_false]; exact (rangeh _).1
      · intro order; have val := order 1; have first : h 1=1 := by simp [h,zero]
        rw [first] at val; by_contra outside
        have key : (1+(w:ℤ)-1).toNat=w := by omega
        have no : ¬(1≤1+(w:ℤ) ∧ (1+(w:ℤ)-1).toNat∈A) := fun yes ↦ outside (key ▸ yes.2)
        simp only [h,no,ite_false] at val; omega
  · rintro ⟨K,N,P,Q,_,_,_,_,fit⟩; constructor
    · exact (fit _).2 (by simp [passes])
    · intro u hu v hv; apply (fit _).2; intro t
      have a := (fit _).1 hu t; have b := (fit _).1 hv (t+u)
      simp only [sum_range_add]; simpa [Nat.cast_add,add_assoc] using add_le_add a b

end MathlibExt.Probability.UniformNoiseOrderWidths
