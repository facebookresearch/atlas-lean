/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.WeakSeedInnerProduct
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Two weak sources whose hidden bit is fair but public bit is deterministic

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Definition 6.16, pp. 178–179, retains the uniform seed. This finite
two-source example checks the distinction between revealing and hiding a *weak* seed. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace WeakSeedInnerProductTest

open MathlibExt.InformationTheory.WeakSeedInnerProduct
open MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing Finset

private lemma four (f : (Fin 2 → ZMod 2) → ℝ) :
    (∑ x, f x) = f ![0,0] + f ![0,1] + (f ![1,0] + f ![1,1]) := by
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp f, Fintype.sum_prod_type]
  have H (g : ZMod 2 → ℝ) : ∑ x, g x = g 0 + g 1 := Fin.sum_univ_two g
  simp_rw [H]; rfl

/-- **Hidden cancellation can be complete.** Independently sample a uniform word with first
coordinate one and a uniform seed with second coordinate zero. Both laws have just two atoms
among four words. The bit is fair if the seed is hidden; if the seed is public its TV error is
one half. The signs at the two seeds cancel, but their magnitudes are both one. This also
attains the collision-product upper bound with both collision probabilities one half.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.2.1, Definition 6.16, pp. 178–179, distinguishes a joint from an
output-only law. This nonuniform-seed example and sharp distances are calculated here. -/
theorem cancellation :
    let p := fun x : (Fin 2 → ZMod 2) ↦ if x 0 = 1 then (1/2 : ℝ) else 0
    let q := fun y : (Fin 2 → ZMod 2) ↦ if y 1 = 0 then (1/2 : ℝ) else 0
    (∑ x, p x ^ 2) = 1/2 ∧ (∑ y, q y ^ 2) = 1/2 ∧
      tvDist (sharedMass q (bitLaw p)) (sharedMass q (fun _ _ ↦ 1/2)) = 1/2 ∧
      tvDist (mixtureMass q (bitLaw p)) (fun _ ↦ 1/2) = 0 := by
  intro p q
  have hp : ∑ x, p x = 1 := by norm_num [four,p]
  have hq : ∑ x, q x = 1 := by norm_num [four,q]
  obtain ⟨hs,hw,_⟩ := profiles p q hp hq (fun y ↦ by dsimp [q]; split_ifs <;> norm_num)
  rw [hs,hw]; norm_num [four, p, q, bias, phase, dotProduct, Fin.sum_univ_two]

end WeakSeedInnerProductTest
