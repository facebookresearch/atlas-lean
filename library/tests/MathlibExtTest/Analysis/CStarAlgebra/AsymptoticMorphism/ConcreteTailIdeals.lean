/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.TailIdeals
import MathlibExtTest.Analysis.CStarAlgebra.AsymptoticMorphism.ConcreteQuotient
import Mathlib.Tactic.Linarith

/-!
The function exp(-t) vanishes at infinity but belongs to no tail ideal. The concrete
function max(3-t,0) has values 2 and 1 at times 1 and 2 and vanishes on [3,∞).
Its nonzero class in the full-ray quotient is killed by the transition to the time-3
quotient. Restriction of exp(-t) through the time-3 quotient still evaluates to exp(-3).
-/

set_option autoImplicit false

open Filter AsymptoticAlgebra ConcreteAsymptoticQuotient
open scoped BoundedContinuousFunction

noncomputable section

namespace ConcreteAsymptoticTailIdeals

attribute [local instance] AsymptoticAlgebra.cStarAlgebra

local instance : NonUnitalCStarAlgebra (tailIdeal 1 ℂ).Quotient :=
  (tailIdeal 1 ℂ).quotientCStarAlgebra

local instance : NonUnitalCStarAlgebra (tailIdeal 3 ℂ).Quotient :=
  (tailIdeal 3 ℂ).quotientCStarAlgebra

example : decay ∈ BoundedContinuousFunction.vanishingIdeal AsymptoticTime ℂ :=
  (mem_vanishingIdeal_iff decay).2 decay_tendsto

example (n : ℕ) : decay ∉ tailIdeal n ℂ := by
  intro h
  let t : AsymptoticTime := ⟨max (n : ℝ) 1, le_max_right _ _⟩
  have ht : (n : ℝ) ≤ (t : ℝ) := le_max_left _ _
  exact decay_ne_zero t ((mem_tailIdeal_iff n decay).1 h t ht)

private def cutoff : AsymptoticTime →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => ((max (3 - (t : ℝ)) 0 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_subtype_val).max continuous_const))
    2 (fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
      apply max_le
      · have ht : (1 : ℝ) ≤ (t : ℝ) := t.property
        linarith [ht]
      · norm_num)

private theorem cutoff_one : cutoff ⟨1, le_rfl⟩ = 2 := by
  change ((max (3 - (1 : ℝ)) 0 : ℝ) : ℂ) = 2
  norm_num

private theorem cutoff_mem : cutoff ∈ tailIdeal 3 ℂ := by
  apply (mem_tailIdeal_iff 3 cutoff).2
  intro t ht
  change ((max (3 - (t : ℝ)) 0 : ℝ) : ℂ) = 0
  have hm : max (3 - (t : ℝ)) 0 = (0 : ℝ) :=
    max_eq_right (sub_nonpos.mpr ht)
  exact congrArg (fun r : ℝ => (r : ℂ)) hm

example : ‖cutoff ⟨1, le_rfl⟩‖ = 2 := by
  rw [cutoff_one]
  norm_num

example : cutoff ⟨2, by norm_num⟩ = 1 := by
  change ((max (3 - (2 : ℝ)) 0 : ℝ) : ℂ) = 1
  norm_num

example : cutoff ∈ tailIdeal 3 ℂ := cutoff_mem

example : (tailIdeal 1 ℂ).quotientMap cutoff ≠ 0 := by
  intro h
  have hmem := (ClosedStarIdeal.quotientMap_eq_zero_iff (tailIdeal 1 ℂ) cutoff).1 h
  have hvalue := (mem_tailIdeal_iff 1 cutoff).1 hmem ⟨1, le_rfl⟩ (by norm_num)
  rw [cutoff_one] at hvalue
  norm_num at hvalue

example : tailTransition (show 1 ≤ 3 by norm_num) ℂ
    ((tailIdeal 1 ℂ).quotientMap cutoff) = 0 := by
  rw [tailTransition_quotientMap]
  exact (ClosedStarIdeal.quotientMap_eq_zero_iff (tailIdeal 3 ℂ) cutoff).2 cutoff_mem

example : tailQuotientEquiv 3 ℂ ((tailIdeal 3 ℂ).quotientMap decay)
    (⟨⟨3, by norm_num⟩, le_rfl⟩ : TailTime 3) = (Real.exp (-3) : ℂ) := by
  rw [tailQuotientEquiv_quotientMap, tailRestriction_apply]
  rfl

example : tailToAsymptotic 3 ℂ ((tailIdeal 3 ℂ).quotientMap decay) = 0 := by
  rw [tailToAsymptotic_quotientMap]
  exact (quotientMap_eq_zero_iff decay).2 decay_tendsto

end ConcreteAsymptoticTailIdeals
