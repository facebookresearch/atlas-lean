/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessHardness
import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests of the reduction to total tardiness with a single server -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

open BitstringEncoding Partition

-- The two halves of NP-completeness are about the same decision problem.
example : Cslib.Complexity.NPComplete twoMachineSingleServerUnitTotalTardinessDec :=
  .mk twoMachineSingleServerUnitTotalTardiness_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_twoMachineSingleServerUnitTotalTardiness)

-- No entry: the extra job alone, which is on time.
example : instanceOf [] = ([(12, 13)], 0) := by decide

example : instanceOf [1] = ([(36, 75), (36, 75), (40, 73)], 39) := by decide

example : instanceOf [1, 1] =
    ([(108, 365), (108, 365), (112, 363), (144, 347), (148, 341)], 388) := by decide

-- An order that splits `[1, 1]` meets the bound exactly; one that does not exceeds it.
example : tardiness 0 [(112, 363), (144, 347), (108, 365), (108, 365), (148, 341)] = 388 := by
  decide

example : tardiness 0 [(112, 363), (148, 341), (108, 365), (108, 365), (144, 347)] = 390 := by
  decide

example : twoMachineSingleServerUnitTotalTardinessDec (bitEncode (instanceOf [1, 1])) = true := by
  simp only [twoMachineSingleServerUnitTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq,
    feasible_instanceOf_iff]
  exact ⟨[1], by simp, rfl⟩

-- An even sum without a balanced sublist.
example : twoMachineSingleServerUnitTotalTardinessDec (bitEncode (instanceOf [1, 3])) = false := by
  simp only [twoMachineSingleServerUnitTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not, feasible_instanceOf_iff]
  rintro ⟨s, hs, h⟩
  have : ∀ s ∈ [1, 3].sublists, s.sum * 2 ≠ [1, 3].sum := by decide
  exact this s (List.mem_sublists.mpr hs) h

-- `feasible_iff` needs positive setup times: `tardiness` looks at the server only, but three jobs
-- without setup cannot all finish at time `1` on two machines.
example : tardiness 0 [(0, 1), (0, 1), (0, 1)] = 0 := by decide

example : ¬ TwoMachineSingleServerUnitTotalTardinessFeasible ([(0, 1), (0, 1), (0, 1)], 0) := by
  rintro ⟨μ, t, ⟨-, h⟩, hK⟩
  change ∑ j : Fin 3, (t j + ([(0, 1), (0, 1), (0, 1)].get j).1 + 1 -
    ([(0, 1), (0, 1), (0, 1)].get j).2) ≤ 0 at hK
  have h0 (j : Fin 3) : t j = 0 := by
    have := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hK)) j (Finset.mem_univ j)
    fin_cases j <;> simpa using this
  obtain ⟨j, k, hne, hm⟩ := Fintype.exists_ne_map_eq_of_card_lt μ (by decide)
  exact Finset.disjoint_left.mp (h j k hne hm) (Finset.mem_Ico.mpr ⟨(h0 j).le, by simp⟩)
    (Finset.mem_Ico.mpr ⟨(h0 k).le, by simp⟩)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
