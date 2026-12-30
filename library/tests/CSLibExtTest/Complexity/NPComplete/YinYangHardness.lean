/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.YinYangHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT-to-YIN-YANG reduction

The same polynomial-time map handles a satisfiable formula, contradictory units, and an
undecodable SAT input.
-/

namespace CSLibExtTest.Complexity.NPComplete.YinYangHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.YinYang

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    yinYangDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    yinYangDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    yinYangDec (f []) = false := by
  obtain ⟨f, hf, preserves⟩ := satDec_polyManyOneRed_yinYang
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← preserves, satDec_encodeCNF]
    exact ⟨fun i => decide (i = 0), by simp⟩
  · rw [← preserves, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(0, true)] (by simp)
    have hn := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hp hn
    obtain ⟨_, _, ⟨rfl, rfl⟩, hp⟩ := hp
    obtain ⟨_, _, ⟨rfl, rfl⟩, hn⟩ := hn
    exact Bool.noConfusion (hp.symm.trans hn)
  · rw [← preserves]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.YinYangHardness
