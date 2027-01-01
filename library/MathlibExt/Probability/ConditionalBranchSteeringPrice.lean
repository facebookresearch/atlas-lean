/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Cost of steering a conditional-expectation path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1, conditional expectations along prefixes, pp. 59–60. Vadhan follows a maximizing child in a
tree of conditional payoffs. The two-report perturbation cost and exact path identity are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.ConditionalBranchSteeringPrice
open Finset

/-- **Total downward change of conditional value on a chosen path.** If the next path
value is below its parent, charge their difference; an increasing step is free. Only the
first $n$ edges of the supplied value sequence enter the sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1, conditional expectations along prefixes, pp. 59–60. Vadhan chooses a child with high
conditional payoff. The steering price for a specified path is defined here. -/
noncomputable def price (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n,max (x i-x (i+1)) 0

/-- **The least perturbation bill equals downward path variation.** At each fair fork
the prescribed child has conditional value $x_{i+1}$, so its sibling has value
$2x_i-x_{i+1}$. Permit additive errors on both reports and allow either branch in a tie.
The sum of the larger absolute errors at each fork is at least the steering price, which
is attained. Equality forces both reports to stay accurate on a nondecreasing step and
to meet at the true parent value on a descending step. Twice the price is the total path
variation minus the net change from root to leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1, conditional expectations along prefixes, pp. 59–60. Vadhan averages the two child values
at each fair prefix. The exact minimum steering bill and attaining reports are proved here. -/
theorem leastBill (x : ℕ → ℝ) (n : ℕ) :
    let d := fun i ↦ x i-x (i+1)
    let ok := fun a b : ℕ → ℝ ↦ ∀ i<n,2*x i-x (i+1)+b i ≤ x (i+1)+a i
    let bill := fun a b : ℕ → ℝ ↦ ∑ i ∈ range n,max |a i| |b i|
    (2*price x n=(∑ i ∈ range n,|d i|)-(x n-x 0)) ∧
      (∃ a b,ok a b ∧ bill a b=price x n) ∧ ∀ a b,ok a b → price x n ≤ bill a b ∧
        (bill a b=price x n ↔ ∀ i<n,a i=max (d i) 0 ∧ b i= -max (d i) 0) := by
  intro d ok bill
  let m := fun i ↦ max (d i) 0
  have mm i : 0 ≤ m i := le_max_right ..
  have cost : price x n=∑ i ∈ range n,m i := rfl
  refine ⟨?_,⟨m,fun i ↦ -m i,?_,?_⟩,?_⟩
  · rw [cost,mul_sum,← sum_range_sub x n,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    dsimp only [m,d]; rw [abs_eq_max_neg]; simp only [max_def]; split_ifs <;> linarith
  · intro i _; have h : d i ≤ m i := le_max_left ..; dsimp only [d] at h; linarith
  · dsimp only [bill]; rw [cost]; apply sum_congr rfl; intro i _; simp [abs_of_nonneg (mm i)]
  · intro a b fit; let z := fun i ↦ max |a i| |b i|
    have hi i : a i ≤ z i := (le_abs_self _).trans (le_max_left ..)
    have lo i : -(z i) ≤ b i := by
      have t := (neg_le_abs (b i)).trans (le_max_right |a i| |b i|); linarith
    have single i (h : i<n) : m i ≤ z i := by
      apply max_le; · have e := fit i h; dsimp only [d]; linarith only [e,hi i,lo i]
      exact (abs_nonneg _).trans (le_max_left ..)
    have le : price x n ≤ bill a b := sum_le_sum (fun i h ↦ single i (mem_range.mp h))
    refine ⟨le,?_⟩; constructor
    · intro equal
      have gap : (∑ i ∈ range n,(z i-m i))=0 := by
        rw [sum_sub_distrib]; exact sub_eq_zero.mpr equal
      have all :=
        (sum_eq_zero_iff_of_nonneg (fun i h ↦ sub_nonneg.mpr (single i (mem_range.mp h)))).mp gap
      intro i h; have eq := sub_eq_zero.mp (all i (mem_range.mpr h))
      by_cases neg : d i ≤ 0
      · have zero : z i=0 := eq.trans (max_eq_right neg)
        have va : |a i| ≤ 0 := (le_max_left ..).trans_eq zero
        have vb : |b i| ≤ 0 := (le_max_right ..).trans_eq zero
        rw [max_eq_right neg,abs_nonpos_iff.mp va,abs_nonpos_iff.mp vb,neg_zero]; exact ⟨rfl,rfl⟩
      · have h' := fit i h; have ha := hi i; have hb := lo i
        have trueM : m i=d i := max_eq_left (le_of_not_ge neg); rw [eq,trueM] at ha hb
        rw [max_eq_left (le_of_not_ge neg)]; dsimp only [d] at *; constructor <;> linarith
    · intro all; dsimp only [bill]; rw [cost]; apply sum_congr rfl; intro i h
      obtain ⟨p,q⟩ := all i (mem_range.mp h); change a i=m i at p; change b i= -m i at q
      rw [p,q,abs_neg,abs_of_nonneg (mm i),max_self]

end MathlibExt.Probability.ConditionalBranchSteeringPrice
