/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderedRandomGraphRootDeficit
import Mathlib.Tactic.NormNum

/-! # Five-label census of increasing paths and last sources -/

open Finset MathlibExt.Probability.OrderedRandomGraphRootDeficit
namespace MathlibExtTest.OrderedRandomGraphRootDeficit

private abbrev V := Fin 5
private abbrev W := Edge 5 → Bool

private def edgeAt (w : W) (u v : V) := if h : u.val < v.val then w ⟨v, ⟨u.val, h⟩⟩ else false

-- Four simultaneous rounds from the root cover all paths on five increasing labels.
-- This does not use the production scan, which reveals one new column at a time.
private def expand (w : W) (s : Finset V) := s ∪ univ.filter (fun v ↦ ∃ u ∈ s, edgeAt w u v)
private def paths (w : W) := (expand w)^[4] {0}
private def sourceMax (w : W) :=
  univ.sup (fun v : V ↦ if ∀ u, edgeAt w u v = false then v.val else 0)

example : ∀ w : W, paths w = reached 4 w ∧ sourceMax w = lastSource 4 w := by decide +kernel

-- Digits in base 2048 exceed the total sample size, so no cell can carry into another.
private def tally (w : W) :=
  let d := 5 - (paths w).card
  let m := sourceMax w
  2048 ^ d + 2048 ^ (5 + m) + (if d = m then 2048 ^ 10 else 0) +
    (if 4 ∉ paths w then 2048 ^ (11 + deficit 3 (previous w)) else 0)

private def pack (xs : List ℕ) := xs.foldr (fun a b ↦ a + 2048 * b) 0

example : Fintype.card W = 1024 := by decide +kernel
example : (∑ w : W, tally w) = pack [315, 315, 210, 120, 64, 315, 315, 210, 120, 64,
    582, 21, 42, 56, 64] := by decide +kernel

-- An independent numerical evaluation from the general law, not from the census.
private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

example : probability half (fun w ↦ deficit 4 w ≤ 1) = 315 / 512 := by
  rw [(finite_law 4 1 half).1]; norm_num [half, prod_range_succ]

example : probability half (fun w ↦ deficit 3 (previous w) = 2 ∧ missed 3 w) = 7 / 128 := by
  rw [(last_column (by decide : 2 ≤ 3) half).2, (finite_law 3 2 half).1]
  norm_num [half, prod_range_succ]

end MathlibExtTest.OrderedRandomGraphRootDeficit
