/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Numerical3DMDefs

namespace MetaMathlibExt.Complexity.NPComplete.Numerical3DM

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : Numerical3DMInstance) :
    numerical3DMDec (bitEncode i) = true ↔ WellFormed i ∧ Numerical3DMFeasible i := by
  simp [numerical3DMDec, bitDecode_bitEncode]

/-- `A = B = C = (1)` and the target `t`. -/
private abbrev ones (t : ℕ) : Numerical3DMInstance := ([1], [1], [1], t)

/-- `1 + 1 + 1 = 3`. -/
private theorem ones_three_feasible : Numerical3DMFeasible (ones 3) :=
  ⟨[0], List.Perm.refl _, [0], List.Perm.refl _, by decide⟩

/-- The only permutations of one index give `1 + 1 + 1 = 3 ≠ 4`. -/
private theorem ones_four_infeasible : ¬ Numerical3DMFeasible (ones 4) := by
  rintro ⟨p, hp, q, hq, h⟩
  rw [List.perm_singleton.mp hp, List.perm_singleton.mp hq] at h
  exact absurd (h 0 (by decide)) (by decide)

/-- The decision problem accepts the encoding of `ones 3`. -/
example : numerical3DMDec (bitEncode (ones 3)) = true := by
  have hw : WellFormed (ones 3) := by unfold WellFormed; decide
  simp [numerical3DMDec, bitDecode_bitEncode, hw, ones_three_feasible]

/-- It rejects the encoding of the well-formed instance `ones 4`. -/
example : WellFormed (ones 4) ∧ numerical3DMDec (bitEncode (ones 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [numerical3DMDec, bitDecode_bitEncode, ones_four_infeasible]

/-- Two triples, matched across: `1 + 2 + 3 = 2 + 1 + 3 = 6` uses `p = (1, 0)`. -/
example : Numerical3DMFeasible ([1, 2], [1, 2], [3, 3], 6) :=
  ⟨[1, 0], List.Perm.swap _ _ _, [0, 1], List.Perm.refl _, by decide⟩

/-- Malformed: `B` is empty. Its missing entry reads as `0` (`getD`), so the feasibility predicate
alone accepts `1 + 0 + 2 = 3`. -/
example : Numerical3DMFeasible ([1], [], [2], 3) ∧
    ¬ WellFormed (([1], [], [2], 3) : Numerical3DMInstance) ∧
    numerical3DMDec (bitEncode (([1], [], [2], 3) : Numerical3DMInstance)) = false := by
  have hw : ¬ WellFormed (([1], [], [2], 3) : Numerical3DMInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[0], List.Perm.refl _, [0], List.Perm.refl _, by decide⟩, hw,
    by simp [numerical3DMDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : numerical3DMDec [true] = false := by
  have h : bitDecode (α := Numerical3DMInstance) [true] = none := rfl
  simp [numerical3DMDec, h]

end MetaMathlibExt.Complexity.NPComplete.Numerical3DM
