/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ConfigGraph.Routines

/-!
# Tests for window configurations and their codes

Concrete values of the ruler and of the binary counter, round trips and injectivity of the codes
of window configurations, the steps of halted window configurations, and the reduction of
membership to reachability of acceptance.
-/

namespace Cslib.Complexity.ConfigGraph.Tests

open _root_.Turing Cslib.Complexity.Classes Cslib.Complexity.ConfigGraph

-- The ruler of radius 2 marks the middle one of five cells.
example : ruler 2 = [false, false, true, false, false] := by decide

example : (ruler 5).length = 11 := length_ruler 5

-- The counter enumerates three-bit numerals, least significant bit first, and overflows after 7.
example : cnt 3 6 = [false, true, true] := by decide

example : nextB (cnt 3 6) = (cnt 3 7, false) := by decide

example : nextB (cnt 3 7) = (cnt 3 0, true) := by decide

example : nextB (cnt 4 9) = (cnt 4 10, false) := by
  rw [nextB_cnt (by norm_num)]
  simp

example (l : List Bool) : ∃ i < 2 ^ l.length, cnt l.length i = l := exists_cnt l

-- A window of radius 1 has room for the input head positions of inputs of length at most 6.
example : PosFits 6 1 := by norm_num [PosFits]

example : ¬ PosFits 7 1 := by norm_num [PosFits]

-- Codes have the stated width, decode back and are injective.
example (c : WinCfg 1 Bool 6 1) : (code c).length = width 1 Bool 1 := length_code c

example (c : WinCfg 1 Bool 6 1) : Valid 1 Bool 6 1 (code c) := ⟨c, rfl⟩

example (c : WinCfg 1 Bool 6 1) : decode (code c) = some c := decode_code (by norm_num [PosFits]) c

example (c c' : WinCfg 2 Unit 5 3) (h : code c = code c') : c = c' :=
  code_injective (by norm_num [PosFits]) h

example : Fintype.card (WinCfg 2 Unit 5 3) ≤ 2 ^ width 2 Unit 3 :=
  card_wcfg_le_two_pow (by norm_num [PosFits])

-- A halted window configuration steps to itself and to nothing else.
example {M : MultiTapeNTM 1 Bool Unit} {x : List Bool} (u v : WinCfg 1 Unit x.length 2)
    (h : u.state = none) : WStep M x u v ↔ v = u :=
  wstep_none h

-- Membership is reachability of an accepting window configuration in a large enough window.
example {M : MultiTapeNTM 1 Bool Unit} {L : Set (List Bool)}
    (hM : NTMDecidesInSpace M (fun _ => 3) L) (x : List Bool) :
    x ∈ L ↔ ∃ v, Relation.ReflTransGen (WStep M x) (winInit M x.length 4) v ∧ winAccepts v :=
  mem_iff_reach hM (by norm_num)

end Cslib.Complexity.ConfigGraph.Tests
