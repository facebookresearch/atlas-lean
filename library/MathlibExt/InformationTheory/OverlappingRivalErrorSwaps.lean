/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two rival thresholds under heterogeneous bit errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3, list and unique decoding with random errors, p. 160. Vadhan asks about decoding
over a random binary channel. The exchange of two error rates and its separate effects on the two
list events are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OverlappingRivalErrorSwaps
open Finset

/-- **Weighted risk of a two-site Bernoulli error experiment.** The rest of the
errors are summarized by an arbitrary finite law. The two named coordinates flip independently
of one another and of the rest. A real score may depend on both flips and the remaining errors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3, list and unique decoding with random errors, p. 160. Vadhan asks about
decoding after random substitutions. The weighted two-site risk is defined here. -/
def risk {I : Type*} [Fintype I] (w : I → ℝ) (p q : ℝ) (s : I → Bool → Bool → ℝ) :=
  ∑ i,w i*((1-p)*(1-q)*s i false false+p*(1-q)*s i true false+
    (1-p)*q*s i false true+p*q*s i true true)

/-- **The two pivotal masses split the effect of swapping unequal error probabilities.**
In a binary comparison, an error on a disagreement site contributes one toward the rival's
threshold. One site opposes both rivals while another opposes only the first. For any finite
nonnegative law of the other errors, fix the two adverse count thresholds. Move the larger
of two independent error probabilities onto the shared site. The increase in the chance of
at least one adverse rival and the increase for both rivals come from disjoint parts of the
same pivotal mass for the second rival. With a strict probability difference, either risk
is unchanged exactly when its own pivotal configurations have zero weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3, list and unique decoding with random errors, p. 160. Vadhan studies random
binary substitutions and rival decoding. The two pivotal risks and their equality conditions are
proved here. -/
theorem exchange {I : Type*} [Fintype I] (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (a b : I → ℕ)
    (h k : ℕ) (p q : ℝ) (order : q < p) :
    let A := fun i (x y : Bool) ↦ h ≤ a i+x.toNat+y.toNat
    let B := fun i (x : Bool) ↦ k ≤ b i+x.toNat
    let U := fun i x y ↦ if A i x y ∨ B i x then (1:ℝ) else 0
    let V := fun i x y ↦ if A i x y ∧ B i x then (1:ℝ) else 0
    let piv := fun i ↦ b i+1=k
    let left := fun i ↦ piv i ∧ a i+1<h; let right := fun i ↦ piv i ∧ h ≤ a i+1
    let mass := fun (f : I → Prop) [DecidablePred f] ↦ ∑ i,if f i then w i else 0
    let du := risk w p q U-risk w q p U; let dv := risk w p q V-risk w q p V
    du=(p-q)*mass left ∧ dv=(p-q)*mass right ∧ du+dv=(p-q)*mass piv ∧
      (du=0 ↔ ∀ i,left i → w i=0) ∧ (dv=0 ↔ ∀ i,right i → w i=0) := by
  classical
  intro A B U V piv left right mass du dv
  have delta (s : I → Bool → Bool → ℝ) : risk w p q s-risk w q p s=
      (p-q)*∑ i,w i*(s i true false-s i false true) := by
    dsimp [risk]; rw [← sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro i _; ring
  have bin (i) : U i true false-U i false true=(if left i then (1:ℝ) else 0) ∧
      V i true false-V i false true=(if right i then (1:ℝ) else 0) := by
    dsimp [U,V,A,B,left,right,piv]; split_ifs <;> norm_num at * <;> omega
  have u : du=(p-q)*mass left := by
    dsimp only [du]; rw [delta]; congr 1; apply sum_congr rfl; intro i _
    rw [(bin i).1]; by_cases h : left i <;> simp [h]
  have v : dv=(p-q)*mass right := by
    dsimp only [dv]; rw [delta]; congr 1; apply sum_congr rfl; intro i _
    rw [(bin i).2]; by_cases h : right i <;> simp [h]
  have split : mass left+mass right=mass piv := by
    dsimp only [mass]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases b : piv i <;> by_cases c : h ≤ a i+1 <;> simp [left,right,b,c]
  have zero (f : I → Prop) [DecidablePred f] : (p-q)*mass f=0 ↔ ∀ i,f i → w i=0 := by
    rw [mul_eq_zero]; simp only [sub_ne_zero.mpr order.ne',false_or]; dsimp only [mass]
    rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ by split_ifs <;> simp [nn])]; simp
  exact ⟨u,v,by rw [u,v,← mul_add,split],u ▸ zero left,v ▸ zero right⟩

end MathlibExt.InformationTheory.OverlappingRivalErrorSwaps
