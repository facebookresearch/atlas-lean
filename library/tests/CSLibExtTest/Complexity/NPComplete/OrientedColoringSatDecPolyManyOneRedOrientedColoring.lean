/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientedColoringSatDecPolyManyOneRedOrientedColoring
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.OrientedColoringSatDecPolyManyOneRedOrientedColoring

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.OrientedColoring

private theorem sampleInputs (k : ℕ) (hk : 4 ≤ k) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      orientedColoringDec k (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      orientedColoringDec k (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      orientedColoringDec k (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_orientedColoring k hk
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun i => i == 0, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have hp := ha [(0, true)] (by simp)
    have hn := ha [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hp hn
    obtain ⟨_, _, ⟨rfl, rfl⟩, hp⟩ := hp
    obtain ⟨_, _, ⟨rfl, rfl⟩, hn⟩ := hn
    simp_all
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

example := sampleInputs 4 le_rfl

example := sampleInputs 7 (by decide)

end CSLibExtTest.Complexity.NPComplete.OrientedColoringSatDecPolyManyOneRedOrientedColoring
