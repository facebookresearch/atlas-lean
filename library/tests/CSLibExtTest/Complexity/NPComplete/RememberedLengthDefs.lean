/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RememberedLengthDefs

namespace MetaMathlibExt.Complexity.NPComplete.RememberedLength

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RememberedLengthInstance) :
    rememberedLengthDec (bitEncode i) = true ↔ WellFormed i ∧ RememberedLengthFeasible i := by
  simp [rememberedLengthDec, bitDecode_bitEncode]

/-- `number` defaults to `0` for a region without a number. -/
example : number ([3], [[(0, false)]]) 0 = 3 ∧ number ([3], [[(0, false)]]) 1 = 0 := by decide

/-- A single unshaded cell. -/
private abbrev one : RememberedLengthInstance := ([0], [[(0, false)]])

/-- A single cell forms one connected region, but no cycle can visit it, since a cycle needs at
least three cells. -/
example : WellFormed one ∧ rememberedLengthDec (bitEncode one) = false := by
  have hs : Subsingleton (Fin (rows one) × Fin (cols one)) :=
    inferInstanceAs (Subsingleton (Fin 1 × Fin 1))
  have hw : WellFormed one := by
    refine ⟨by decide, by decide, by simp [cols], by simp, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have : Nonempty {x : Fin (rows one) × Fin (cols one) | (cell one x).1 = 0} :=
      ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩⟩
    exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩
  have hf : ¬ RememberedLengthFeasible one := by
    rintro ⟨u, c, hc, -⟩
    have h3 := hc.three_le_length
    have hle := hc.support_nodup.length_le_card
    simp only [List.length_tail, SimpleGraph.Walk.length_support, Fintype.card_prod,
      Fintype.card_fin] at hle
    have : rows one * cols one = 1 := by decide
    omega
  exact ⟨hw, by simp [rememberedLengthDec, bitDecode_bitEncode, hf]⟩

/-- A cell in a region without an entry in the number list is malformed. -/
example : rememberedLengthDec (bitEncode (([], [[(0, false)]]) : RememberedLengthInstance)) =
    false := by
  have hw : ¬ WellFormed (([], [[(0, false)]]) : RememberedLengthInstance) := fun h =>
    absurd (h.2.2.2.1 _ (List.mem_singleton_self _) _ (List.mem_singleton_self _)) (by decide)
  simp [rememberedLengthDec, bitDecode_bitEncode, hw]

/-- Rows of different lengths are malformed. -/
example : ¬ WellFormed (([0], [[(0, false), (0, false)], [(0, false)]]) :
    RememberedLengthInstance) := fun h =>
  absurd (h.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : rememberedLengthDec [true] = false := by
  have h : bitDecode (α := RememberedLengthInstance) [true] = none := rfl
  simp [rememberedLengthDec, h]

end MetaMathlibExt.Complexity.NPComplete.RememberedLength
