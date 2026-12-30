/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingAbsorbingBasins
import Mathlib.Tactic.NormNum

/-! # Two absorbing labels among five -/

open Finset Function
open MathlibExt.Probability.RandomMappingAbsorbingBasins
namespace MathlibExtTest.RandomMappingAbsorbingBasins

private abbrev V := Fin 5
private abbrev F := V → V
private def roots : Finset V := {0, 1}
private def outside (f : F) := univ.filter (fun x ↦ ¬ ∃ i : Fin 5, f^[i.val] x ∈ roots)

private lemma correct (f : F) : outside f = (basin roots f)ᶜ := by
  ext x; simp only [outside, mem_filter, mem_univ, true_and, mem_compl, mem_basin_iff]
  rfl

private def countSize (q : ℕ) := (univ.filter (fun f : F ↦ (outside f).card = q)).card
private def residual (a b : V) :=
  (univ.filter (fun f : F ↦ outside f = {3, 4} ∧ f 3 = a ∧ f 4 = b)).card

-- This enumeration inspects first-hit orbits in actual maps, including time zero, rather
-- than evaluating the closed formula at four arguments.
example : Fintype.card F = 3125 := by rw [Fintype.card_fun]; decide
example : (countSize 0, countSize 1, countSize 2, countSize 3) = (1250, 600, 600, 675) := by
  decide +kernel
example : (residual 3 3, residual 3 4, residual 4 3, residual 4 4) = (50, 50, 50, 50) := by
  decide +kernel

-- The exact mean counts all missed vertices, including tails leading to unmarked cycles.
example : meanMissed roots = 3825 / 3125 := by
  rw [mean_exact (by decide)]; norm_num [roots, Nat.descFactorial, sum_range_succ]

example : uniform (fun f : F ↦ (basin roots f).card = 3) = 600 / 3125 := by
  rw [size_law roots (by decide) (by decide)]; norm_num [roots, Nat.choose]

-- Edges leaving a target do not undo capture. In this constant map both targets are
-- captured even though both immediately jump to a missed fixed point.
example : missed roots (fun _ ↦ (4 : V)) = 3 := by
  have e := correct (fun _ ↦ (4 : V)); have h : (outside (fun _ ↦ (4 : V))).card = 3 := by decide
  rw [e, card_compl] at h; exact h

-- Under the identity map the missed label `4` never reaches the targets: no first entry exists.
example : ¬ ∃ z, MathlibExt.Probability.RandomMappingLeavesAndCore.FirstHit roots id (4 : V) z := by
  rw [← mem_basin_iff_exists_firstHit]
  simp [basin, roots]

-- The uniform probability that a label of `Fin 5` is a target is two fifths.
example : uniform (fun v : V ↦ v ∈ roots) = 2 / 5 := by
  rw [uniform_eq_sum_ite_div_card, Fin.sum_univ_five]
  norm_num [roots]

end MathlibExtTest.RandomMappingAbsorbingBasins
