/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BinetCompatibility

/-! Boundary cases for binet compatibility and its two decision problems. -/

namespace DomainsTest.Biology.Phylogenetics.BinetCompatibility

open Domains.Biology.Phylogenetics.Binets
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode)

-- A singleton side of a split contributes no binets.
example : Compatible LevelOneOn {1} (restrict {(0, 1, true)} {1}) := by
  simp [Compatible, restrict, pair]

-- Multiple presentations of the same leaf pair violate thinness, even across different shapes.
example : thinBC (bitEncode ([[(2, 0), (2, 1)], [(2, 3), (2, 4), (3, 0), (3, 4), (4, 1)]] :
    List (List (ℕ × ℕ)))) = false := by
  simp only [thinBC, decide_eq_false_iff_not]
  rintro ⟨L, h, _, hthin, _⟩
  have he := congrArg (bitDecode (α := List (List (ℕ × ℕ)))) h
  simp only [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, Option.some.injEq] at he
  subst L
  exact (by decide : ¬ _) hthin

-- The empty collection has score zero, including under the dense-input convention.
example : mbc true (bitEncode (([] : List Binet), (-1 : ℤ))) = true := by
  simp only [mbc, decide_eq_true_eq]
  refine ⟨[], -1, rfl, by simp, by simp [Valid], ?_, ∅, by simp, by simp, ?_⟩
  · simp [Domains.Biology.Phylogenetics.Binets.Dense, Thin, leafSet]
  · simp [Compatible, leafSet]

example : ¬ Meets BinaryOn {(0, 1, true)} 2 := by
  rintro ⟨S, hS, hk, _⟩
  have hc := Finset.card_le_card hS
  rw [Finset.card_singleton] at hc
  omega

end DomainsTest.Biology.Phylogenetics.BinetCompatibility
