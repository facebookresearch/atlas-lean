/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLcmMemLucasPeriodSet

/-!
# Tests for closure of the Lucas period set

The parameters `(1, -5)` give distinct inputs, lcm and product, and a least period-set
member strictly above the prescribed divisor. The parameters `(3, 2)` exercise the
coprimality condition for `P = Q + 1`.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLcmMemLucasPeriodSet

open MetaMathlibExt

private def params : LucasSequenceParams := ⟨1, -5, by decide⟩

private theorem twelve_mem : 12 ∈ lucasPeriodSet params := by
  refine ⟨by decide, ⟨-2, -5, rfl⟩, (lucasUPeriod_dvd_iff params 12 12).mpr ?_⟩
  exact ⟨⟨4048, rfl⟩, ⟨11390, rfl⟩⟩

private theorem eighteen_mem : 18 ∈ lucasPeriodSet params := by
  refine ⟨by decide, ⟨2, 7, rfl⟩, (lucasUPeriod_dvd_iff params 18 18).mpr ?_⟩
  exact ⟨⟨1282192, rfl⟩, ⟨3580970, rfl⟩⟩

example :
    36 ∈ lucasPeriodSet params ∧ 216 ∈ lucasPeriodSet params ∧
      ∀ x ∈ ({12, 18, 36, 216} : Finset ℕ),
        x ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params x := by
  obtain ⟨hl, hp, havg⟩ := (lcm_mem_lucasPeriodSet params).1 12 18 twelve_mem eighteen_mem
  exact ⟨hl, hp, havg (Or.inl ⟨by decide, ⟨-43, 1, rfl⟩⟩)⟩

private theorem twelve_isLeast : IsLeast {x | 4 ∣ x ∧ x ∈ lucasPeriodSet params} 12 := by
  refine ⟨⟨by decide, twelve_mem⟩, ?_⟩
  intro x hx
  rcases hx with ⟨hd, hx⟩
  by_contra! hlt
  have hpos := hx.1
  have hret := ((lucasUPeriod_dvd_iff params x x).mp hx.2.2).1
  have h : x = 4 ∨ x = 8 := by omega
  rcases h with rfl | rfl
  · exact (by decide : ¬ (4 : ℤ) ∣ 11) hret
  · exact (by decide : ¬ (8 : ℤ) ∣ 781) hret

example :
    IsLeast {x | 4 ∣ x ∧ x ∈ lucasAverageSet params} 12 ∧
      lucasAllAveragesIntegral params 12 :=
  (lcm_mem_lucasPeriodSet params).2 4 12 (by decide) twelve_isLeast
    (Or.inl ⟨by decide, ⟨5, -2, rfl⟩⟩)

private def paramsRootOne : LucasSequenceParams := ⟨3, 2, by decide⟩

private theorem one_mem : 1 ∈ lucasPeriodSet paramsRootOne :=
  ⟨Nat.one_pos, isCoprime_one_left,
    (lucasUPeriod_dvd_iff paramsRootOne 1 1).mpr ⟨one_dvd _, one_dvd _⟩⟩

example : 1 ∈ lucasAverageSet paramsRootOne ∧ lucasAllAveragesIntegral paramsRootOne 1 :=
  (lcm_mem_lucasPeriodSet paramsRootOne).1 1 1 one_mem one_mem |>.2.2
    (Or.inr ⟨rfl, isCoprime_one_left⟩) 1 (by simp)

example :
    IsLeast {x | 1 ∣ x ∧ x ∈ lucasAverageSet paramsRootOne} 1 ∧
      lucasAllAveragesIntegral paramsRootOne 1 :=
  (lcm_mem_lucasPeriodSet paramsRootOne).2 1 1 Nat.one_pos
    ⟨⟨dvd_rfl, one_mem⟩, fun _ hx => hx.2.1⟩ (Or.inr ⟨rfl, isCoprime_one_left⟩)

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLcmMemLucasPeriodSet
