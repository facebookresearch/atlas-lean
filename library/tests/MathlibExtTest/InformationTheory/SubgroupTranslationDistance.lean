/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.SubgroupTranslationDistance
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Distinct joint, mean-shift and worst-shift distances

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.4, Problem 6.10, pp. 207–208, gives the uniform binary pad example.
The numerical and proper-subgroup examples below test the finite coset analysis instead.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace SubgroupTranslationDistanceTest

open Finset MathlibExt.InformationTheory.SubgroupTranslationDistance
open MathlibExt.Probability.MarkovMixing

private lemma three (f : ZMod 3 → ℝ) : (∑ x, f x) = f 0 + (f 1 + f 2) := by
  have h : (univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [h]; simp [sum_insert, show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide]

open scoped Classical in
/-- **Sharp factor two, with a strict gap between mean shift and joint error.** Use the
normalized law $(2/3,1/3,0)$ on the cyclic group of order three and allow all messages. Its
TV from the flat law, which `joint` identifies with the joint error, is $1/3$, the mean shift
TV is $4/9$, and the shift by $1$ attains TV $2/3$. Thus replacing the joint error by the mean
shift changes its value, and the factor two in the worst-shift bound cannot be reduced.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.10, p. 208, defines pairwise security. The separating
nonuniform ternary example and these sharp distances are supplied here. -/
theorem sharp :
    let H : AddSubgroup (ZMod 3) := ⊤
    let p := fun x : ZMod 3 ↦ if x = 0 then (2/3 : ℝ) else if x = 1 then 1/3 else 0
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ tvDist p (flat H p) = 1/3 ∧
      (∑ h : ZMod 3, tvDist p (shift p h))/3 = 4/9 ∧ tvDist p (shift p 1) = 2/3 := by
  intro H p
  have h0 : ∀ x, 0 ≤ p x := by intro x; dsimp [p]; split_ifs <;> norm_num
  have hneq : (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide
  have hs : (∑ x, p x) = 1 := by norm_num [three, p,hneq]
  have he (x : ZMod 3) : flat H p x = 1/3 := by
    have hc : Fintype.card H = 3 := (Fintype.card_congr AddSubgroup.topEquiv.toEquiv).trans
      (ZMod.card 3)
    rw [(coset_mass H p hs h0).2.2, hc]; simp [H,hs]
  have n1 : -(1 : ZMod 3) ≠ 1 := by decide
  refine ⟨h0,hs,?_,?_,?_⟩ <;> norm_num [tvDist_eq_sum_abs_sub_div_two,three,he,shift,p,hneq,n1]
  split_ifs with hh <;> norm_num; exact hh (by decide)

open scoped Classical in
/-- **A nonuniform key can be perfectly secret on a proper subgroup.** In the product of two
binary cyclic groups, only the first message coordinate varies. The key is uniform in the
first coordinate and concentrated at zero in the second. It is normalized and nonuniform on
the ambient group, yet every pair of allowed messages gives TV zero.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.10, p. 208, cites the uniform full-group pad. Here the
proper subgroup permits unequal coset masses, including a zero-mass coset. -/
theorem proper :
    let H := (⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 2))
    let p := fun x : ZMod 2 × ZMod 2 ↦ if x.2 = 0 then (1/2 : ℝ) else 0
    H ≠ ⊤ ∧ (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ p (0,0) ≠ p (0,1) ∧
      ∀ a b : H, tvDist (shift p a) (shift p b) = 0 := by
  intro H p
  have hH (x : ZMod 2 × ZMod 2) : x ∈ H ↔ x.2 = 0 := by simp [H,AddSubgroup.mem_prod]
  refine ⟨?_,fun x ↦ by dsimp [p]; split_ifs <;> norm_num, ?_, by norm_num [p], ?_⟩
  · intro h; have he := (hH (0,1)).mp (h ▸ AddSubgroup.mem_top _); exact one_ne_zero he
  · rw [Fintype.sum_prod_type]; simp [p, ZMod.card]
  · apply (perfect H p).1.mpr; intro x y hxy
    have he : x.2 - y.2 = 0 := (hH _).mp hxy
    simp [p,sub_eq_zero.mp he]

end SubgroupTranslationDistanceTest
