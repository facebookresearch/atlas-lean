/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos

/-! # Tests for composite terms of Lucas sequences with positive discriminant -/

@[expose] public section

namespace MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos

public theorem fib_nine_U_composite :
    1 < (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ 9).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ 9).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).1 (by decide)

public theorem fib_nine_U_value : MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ 9 = 34 := by
  decide

public theorem fib_nine_quot_composite :
    1 < (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ (2 * 9) / 1).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ (2 * 9) / 1).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).2

public theorem fib_nine_quot_value :
    MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ (2 * 9) / 1 = 2584 := by
  decide

public theorem fib_five_quot_composite :
    1 < (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ (2 * 5) / 1).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ (2 * 5) / 1).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).2

public theorem fib_five_quot_value :
    MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ (2 * 5) / 1 = 55 := by
  decide

public theorem fib_fifteen_U_composite :
    1 < (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ 15).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ 15).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).1 (by decide)

public theorem fib_fifteen_U_value : MetaMathlibExt.lucasU ⟨1, -1, by decide⟩ 15 = 610 := by
  decide

public theorem three_two_nine_U_composite :
    1 < (MetaMathlibExt.lucasU ⟨3, 2, by decide⟩ 9).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨3, 2, by decide⟩ 9).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).1 (by decide)

public theorem three_two_nine_U_value : MetaMathlibExt.lucasU ⟨3, 2, by decide⟩ 9 = 511 := by
  decide

public theorem three_two_nine_quot_composite :
    1 < (MetaMathlibExt.lucasU ⟨3, 2, by decide⟩ (2 * 9) / 3).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨3, 2, by decide⟩ (2 * 9) / 3).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).2

public theorem three_two_nine_quot_value :
    MetaMathlibExt.lucasU ⟨3, 2, by decide⟩ (2 * 9) / 3 = 87381 := by
  decide

public theorem neg_nine_U_composite :
    1 < (MetaMathlibExt.lucasU ⟨-1, -1, by decide⟩ 9).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨-1, -1, by decide⟩ 9).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).1 (by decide)

public theorem neg_nine_U_value : MetaMathlibExt.lucasU ⟨-1, -1, by decide⟩ 9 = 34 := by
  decide

public theorem neg_nine_quot_composite :
    1 < (MetaMathlibExt.lucasU ⟨-1, -1, by decide⟩ (2 * 9) / -1).natAbs ∧
      ¬ (MetaMathlibExt.lucasU ⟨-1, -1, by decide⟩ (2 * 9) / -1).natAbs.Prime :=
  (MetaMathlibExt.lucasU_composite_of_discr_pos _ (by decide) (by decide) (by decide) _
    (by decide) (by decide)).2

public theorem neg_nine_quot_value :
    MetaMathlibExt.lucasU ⟨-1, -1, by decide⟩ (2 * 9) / -1 = 2584 := by
  decide

end MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos
