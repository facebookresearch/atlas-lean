/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.OctagonStrongClosure
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Languages.StaticAnalysis.OctagonStrongClosureTests

open Cslib.StaticAnalysis

/-! ### A bounded variable -/

/-- The bounds `2x ≤ 2` and `-2x ≤ 2`, that is `-1 ≤ x ≤ 1`, with zero diagonal. -/
private def box : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop ℚ) := fun i j =>
  if i = j then 0 else ((2 : ℚ) : WithTop ℚ)

private theorem box_isCoherent : IsCoherent box := by
  rw [isCoherent_def]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [box]

example : IsStronglyClosed box :=
  ⟨box_isCoherent, fun i => by simp [box], fun i j k => by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [box], fun i j => by
    fin_cases i <;> fin_cases j <;> simp [box]⟩

private theorem octagonDomain_box : octagonDomain box = {s | -1 ≤ s 0 ∧ s 0 ≤ 1} := by
  ext s
  have e : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  rw [mem_octagonDomain_iff]
  constructor
  · rintro ⟨-, h1, h2, -⟩
    have h1 := h1 0 0
    have h2 := h2 0 0
    simp only [box, Prod.mk.injEq, and_false, Bool.true_eq_false, Bool.false_eq_true, ite_false,
      WithTop.coe_le_coe] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> rw [e i, e j] <;>
      simp only [box, Prod.mk.injEq, and_false, Bool.true_eq_false, Bool.false_eq_true, ite_true,
        ite_false, sub_self, WithTop.coe_zero, le_refl, WithTop.coe_le_coe] <;> linarith

/-- The strong closure of `box` is coherent and describes the same interval. -/
example : IsCoherent (strongClosure box) ∧
    octagonDomain (strongClosure box) = {s | -1 ≤ s 0 ∧ s 0 ≤ 1} := by
  refine ⟨box_isCoherent.strongClosure, ?_⟩
  rw [octagonDomain_strongClosure, octagonDomain_box]
  rw [octagonDomain_box]
  exact ⟨0, by norm_num⟩

/-- One round over one variable computes `2 * (2 * 1) ^ 2 = 8` entries. -/
example : (strongClosureTimed box).ret = strongClosure box ∧ (strongClosureTimed box).time = 8 := by
  refine ⟨(strongClosureTimed_ret_time box).1, ?_⟩
  rw [(strongClosureTimed_ret_time box).2]
  norm_num

/-! ### An empty octagon -/

/-- The bounds `2x ≤ -2` and `-2x ≤ -2`, that is `x ≤ -1` and `x ≥ 1`. -/
private def clash : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop ℚ) := fun i j =>
  if i = j then 0 else ((-2 : ℚ) : WithTop ℚ)

example : octagonDomain clash = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  have h1 := (mem_octagonDomain_iff.mp hs).2.1 0 0
  have h2 := (mem_octagonDomain_iff.mp hs).2.2.1 0 0
  simp only [clash, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false,
    ite_false, WithTop.coe_le_coe] at h1 h2
  linarith

/-! ### Two variables -/

/-- Over `ℚ`, the strong closure of the bounds `2x ≤ 2` and `2y ≤ 4` of Miné's Figure 9 has the
bound `3` on `x + y`. -/
example : strongClosure (fun i j : Fin 2 × Bool =>
      if i = j then (0 : WithTop ℚ) else if i = (0, true) ∧ j = (0, false) then 2
      else if i = (1, true) ∧ j = (1, false) then 4 else ⊤) (1, true) (0, false) = 3 :=
  (strongClosure_derives_sum_bound (R := ℚ)).2.2.2.2.1

end CSLibExtTest.Languages.StaticAnalysis.OctagonStrongClosureTests
