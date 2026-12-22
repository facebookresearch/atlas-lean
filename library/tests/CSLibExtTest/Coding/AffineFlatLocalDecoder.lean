/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.AffineFlatLocalDecoder
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # Checks on the uniform direction space, including rank-deficient choices -/

open Finset Cslib.CodingTheory.ReedMuller

namespace AffineFlatLocalDecoderTest

private abbrev Bit := ZMod 2
private abbrev V := Fin 3 → Bit
private def errorAtZero (u : V) : Bit := if u = 0 then 1 else 0
private def target : V := 0
private abbrev matrices := Fin 1 → V
private def good := univ.filter fun A : matrices ↦ flatDecode errorAtZero target A = 0

-- The target itself is corrupted. Among all eight directions exactly the zero direction fails.
example : hammingDist errorAtZero (0 : V → Bit) = 1 ∧ good.card = 7 ∧ (0 : matrices) ∉ good := by
  decide +kernel

-- The general theorem applies with one error on eight points and two parameter values.
example : (2:ℝ)/3 ≤ (good.card : ℝ) / 8 := by
  have h := flatDecode_success (c := (0 : V → Bit)) (code Bit (Fin 3) 0).zero_mem
    errorAtZero target (s := 1) (by norm_num [ZMod.card])
  have he : hammingDist errorAtZero (0 : V → Bit) = 1 := by decide +kernel
  have hs := h.2 (by norm_num [ZMod.card, he])
  simpa only [good, Pi.zero_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.reducePow, Nat.cast_ofNat, pow_one] using hs

-- Over F₃ the rank-zero map repeats the same query twice. With no errors it still recovers
-- the coordinate function at 1; dropping duplicate queries would give a different symbol.
example : flatDecode (fun y : Fin 1 → ZMod 3 ↦ y 0) (fun _ ↦ 1)
      (0 : Fin 1 → Fin 1 → ZMod 3) = 1 := by
  decide +kernel

end AffineFlatLocalDecoderTest
