/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MixedAuditSignAmbiguity
import Mathlib.Tactic

/-! # Near-disjoint positive laws under mixed mass and log audits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using events. The joint sign condition and amplification for simultaneous mass and log observations are local. -/

namespace MixedAuditSignAmbiguityTest
open Finset Real MathlibExt.Probability.MixedAuditSignAmbiguity

private abbrev cell (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
private noncomputable def massMeter := cell 1 + (3:ℝ) • cell 2
private noncomputable def logMeter := (cell 0 + cell 1).prod ((3:ℝ) • cell 0 - cell 2)

-- The compatible directions (2,-3,1) and (1,-1,3) are not proportional.
-- The actual probability laws can nevertheless overlap by less than one percent.
example : ∃ p q : Fin 3 → ℝ, (∀ i, 0 < p i ∧ 0 < q i) ∧
    massMeter p = massMeter q ∧ logMeter (fun i ↦ log (p i)) = logMeter (fun i ↦ log (q i)) ∧
    (∑ i, min (p i) (q i)) < 1/100 := by
  have joint := (criterion massMeter logMeter).2
  have compatible : ∃ h z : Fin 3 → ℝ, h ≠ 0 ∧ (∑ i,h i) = 0 ∧ massMeter h = 0 ∧
      logMeter z = 0 ∧ ∀ i, (h i=0 ∧ z i=0) ∨ (0<h i ∧ 0<z i) ∨ (h i<0 ∧ z i<0) := by
    refine ⟨![2,-3,1],![1,-1,3],?_,?_,?_,?_,?_⟩
    · intro e; have u := congrFun e 0; norm_num at u
    · norm_num [Fin.sum_univ_succ]
    · norm_num [massMeter,cell]
    · ext <;> norm_num [logMeter,cell]
    · intro i; fin_cases i <;> norm_num
  obtain ⟨p,q,⟨pos,_,_,ma,lg⟩,_,small⟩ := joint compatible (1/100) (by norm_num)
  exact ⟨p,q,pos,ma,lg,small⟩

end MixedAuditSignAmbiguityTest
