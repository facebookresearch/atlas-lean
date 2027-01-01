/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Squared acceptance steps along product hybrids

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, product hybrid distributions, pp. 225–226; §2.3.1, independent trials, pp. 24–25. Vadhan
telescopes acceptance differences over hybrids. The optimal order for squared steps of a
conjunction is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ConjunctionHybridStepEnergy

/-- **Squared acceptance-step bill for a conjunction hybrid.** Normalize the initial
acceptance probability to one. Each listed number is the fraction of current acceptance
lost when replacing that coordinate. The later bill is scaled by the square of the
fraction that survives this step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, product hybrid distributions, pp. 225–226; §2.3.1, independent trials, pp. 24–25. Vadhan
telescopes acceptance changes across product hybrids. This quadratic objective for a prescribed
replacement order is defined here. -/
def energy : List ℝ → ℝ
  | [] => 0
  | x::L => x^2+(1-x)^2*energy L

/-- **Smaller fractional losses first minimize squared hybrid steps.** For independent
coordinates with fractional losses in the unit interval, the normalized acceptance loss
after all replacements is order-independent. The quadratic bill of adjacent orders differs
by twice the product of their losses, the difference of their losses and the square of the
survival through the common prefix. A list arranged in nondecreasing order has the smallest
bill among all permutations, even when there are ties or unit losses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, product hybrid distributions, pp. 225–226; §2.3.1, independent trials, pp. 24–25. Vadhan
studies successive replacements under a fixed test. The prefix-weighted exchange price and least
squared bill for a conjunction are proved here. -/
theorem optimal :
    let survival := fun L : List ℝ ↦ (L.map (fun x ↦ 1-x)).prod
    (∀ (A B : List ℝ) x y,energy (A++x::y::B)-energy (A++y::x::B)=
      (survival A)^2*2*x*y*(x-y)) ∧
      ∀ X Y : List ℝ,(∀ i∈X,0 ≤ i ∧ i ≤ 1) → X.Pairwise (· ≤ ·) → X.Perm Y →
        1-survival Y=1-survival X ∧ energy X ≤ energy Y := by
  intro survival
  have swap (A B : List ℝ) x y : energy (A++x::y::B)-energy (A++y::x::B)=
      (survival A)^2*2*x*y*(x-y) := by
    induction A with
    | nil => simp [energy,survival]; ring
    | cons a A ih =>
      simp only [List.cons_append,energy,sq] at *
      change _=((1-a)*survival A)*((1-a)*survival A)*2*x*y*(x-y)
      linear_combination (1-a)^2*ih
  have front x (A B : List ℝ) (px : 0 ≤ x) (bound : ∀ i∈A,x ≤ i) :
      energy (x::(A++B)) ≤ energy (A++x::B) := by
    induction A with
    | nil => exact le_rfl
    | cons j A ih =>
      have xj := bound j (List.mem_cons_self ..)
      have sw := swap [] (A++B) x j; simp only [List.nil_append] at sw
      have n : 2*x*j*(x-j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) px) (px.trans xj)) (sub_nonpos.mpr xj)
      calc energy (x::((j::A)++B)) ≤ energy (j::x::(A++B)) := by
             change energy (x::j::(A++B)) ≤ _
             have e : energy (x::j::(A++B))-energy (j::x::(A++B))=2*x*j*(x-j) := by
               simpa [survival] using sw
             exact sub_nonpos.mp (e.trans_le n)
           _ ≤ energy ((j::A)++x::B) := by
             apply add_le_add_right; exact mul_le_mul_of_nonneg_left
               (ih (fun i hi ↦ bound i (List.mem_cons_of_mem _ hi))) (sq_nonneg _)
  refine ⟨swap,?_⟩; intro X; induction X with
  | nil => intro Y _ _ h; obtain rfl : Y=[] := (List.Perm.nil_eq h).symm; exact ⟨rfl,le_rfl⟩
  | cons x X ih =>
    intro Y valid sorted perm
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨A,B,hy⟩ := List.append_of_mem (perm.mem_iff.mp (List.mem_cons_self ..)); subst Y
    have tail := (perm.trans List.perm_middle).cons_inv
    have h := (ih _ (fun i hi ↦ valid i (List.mem_cons_of_mem _ hi)) rest tail).2
    refine ⟨by rw [show survival (A++x::B)=survival (x::X) from (perm.map _).prod_eq.symm],?_⟩
    calc energy (x::X) ≤ energy (x::(A++B)) := by
           apply add_le_add_right; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
         _ ≤ _ := front _ _ _ (valid x (List.mem_cons_self ..)).1
           (fun j hj ↦ first j (tail.mem_iff.mpr (List.mem_append_left _ hj)))

end MathlibExt.Probability.ConjunctionHybridStepEnergy
