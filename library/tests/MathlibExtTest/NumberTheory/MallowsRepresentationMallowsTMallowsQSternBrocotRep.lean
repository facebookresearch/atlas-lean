/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationMallowsTMallowsQSternBrocotRep

/-! # A Mallows prefix containing all three letters -/

namespace MathlibExtTest.NumberTheory.MallowsRepresentationMallowsTMallowsQSternBrocotRep

open MetaMathlibExt

example : let α : ℝ := 5 + (-3) * Real.sqrt 2
    mallowsT (mallowsQ (sternBrocotRep α)) 0 = .R ∧
      mallowsT (mallowsQ (sternBrocotRep α)) 1 = .M ∧
      mallowsT (mallowsQ (sternBrocotRep α)) 2 = .L := by
  intro α
  have hlo : (55 / 39 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 17 / 12 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hl : 3 / 4 < α := by dsimp [α]; linarith
  have hu : α < 10 / 13 := by dsimp [α]; linarith
  have hα : α ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hi : Irrational α := by
    simpa [α] using (irrational_sqrt_two.intCast_mul (m := -3) (by decide)).intCast_add 5
  rw [mallowsT_mallowsQ_sternBrocotRep α hα hi]
  have hhalf : ¬ α < 1 / 2 := by linarith
  have htwoThirds : ¬ α < 2 / 3 := by linarith
  have hthreeQuarters : ¬ α < 3 / 4 := by linarith
  have hfourFifths : α < 4 / 5 := by linarith
  norm_num [mallowsRep, mallowsInterval, mallowsChoose, mallowsChild, mallowsInsert,
    natPairToReal, hhalf, htwoThirds, hthreeQuarters, hfourFifths, hu]

end MathlibExtTest.NumberTheory.MallowsRepresentationMallowsTMallowsQSternBrocotRep
