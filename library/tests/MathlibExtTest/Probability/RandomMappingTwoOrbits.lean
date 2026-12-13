/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingTwoOrbits
import Mathlib.Tactic.NormNum

/-! # Census of the two orbits on four labels -/

open Finset
open MathlibExt.Probability.RandomMappingTwoOrbits
namespace MathlibExtTest.RandomMappingTwoOrbits
private abbrev F := Fin 4 → Fin 4

private theorem inter_iff_meet (f : F) (x y : Fin 4) :
    (orbit f x ∩ orbit f y).Nonempty ↔ meet f x y := by
  unfold meet Function.GrandOrbitRel
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨a, b⟩ := mem_inter.mp h
    obtain ⟨i, hi⟩ := (mem_orbit ..).mp a
    obtain ⟨j, hj⟩ := (mem_orbit ..).mp b
    exact ⟨i, j, hi.trans hj.symm⟩
  · rintro ⟨i, j, h⟩
    exact ⟨_, mem_inter.mpr ⟨(mem_orbit ..).mpr ⟨i, h⟩, (mem_orbit ..).mpr ⟨j, rfl⟩⟩⟩

private instance decision (f : F) : Decidable (meet f 0 1) :=
  decidable_of_iff _ (inter_iff_meet f 0 1)

-- Read the orbits by iteration of the same function on every step.
private def tally (k : ℕ) (hit : Bool) := (univ.filter fun f : F ↦
  span f 0 1 = k ∧ decide (meet f 0 1) = hit).card

example : Fintype.card F = 256 := by rw [Fintype.card_fun, Fintype.card_fin]; decide
example : tally 2 false = 16 ∧ tally 2 true = 48 ∧ tally 3 false = 32 ∧
    tally 3 true = 88 ∧ tally 4 false = 20 ∧ tally 4 true = 52 := by decide +kernel
example : (univ.filter fun f : F ↦ meet f 0 1).card = 188 ∧
    (univ.filter fun f : F ↦ ¬ meet f 0 1).card = 68 := by decide +kernel

example : probability (fun f : F ↦ meet f 0 1) = 47/64 := by
  rw [meeting_probability (by decide) (by decide)]
  norm_num [sum_range_succ, Nat.descFactorial]
example : probability (fun f : F ↦ span f 0 1 = 3) = 15/32 := by
  rw [span_atom (by decide) (by decide) (by decide)]; norm_num [Nat.descFactorial]
example : probability (fun f : F ↦ span f 0 1 = 3 ∧ meet f 0 1) /
    probability (fun f : F ↦ span f 0 1 = 3) = 11/15 := by
  rw [conditional_meet (by decide) (by decide) (by decide)]; norm_num
example : probability (fun f : F ↦ 4 ≤ span f 0 1) = 9/32 ∧
    probability (fun f : F ↦ 5 ≤ span f 0 1) = 0 := by
  constructor <;> rw [span_tail (by decide) (by decide) (by decide) (by decide)] <;>
    norm_num [Nat.descFactorial]

-- The transposition's two seeds lie on one cycle, but are never equal at the same time.
private def swapMap : F := Equiv.swap (0 : Fin 4) 1
example : meet swapMap 0 1 ∧ ∀ j : ℕ, swapMap^[j] 0 ≠ swapMap^[j] 1 := by
  refine ⟨by decide +kernel, fun j ↦ ?_⟩
  exact (Equiv.swap (0 : Fin 4) 1).injective.iterate j |>.ne (by decide)
example : span (id : F) 0 1 = 2 ∧ ¬ meet (id : F) 0 1 := by decide +kernel

-- At span two the equal-seed event is nonempty, but its meeting probability is
-- one, not the three quarters given by the distinct-seed formula.
private instance equalSeedDecision (f : F) : Decidable (meet f 0 0) :=
  decidable_of_iff _ (inter_iff_meet f 0 0)
example : (univ.filter fun f : F ↦ span f 0 0 = 2).card = 96 ∧
    (univ.filter fun f : F ↦ span f 0 0 = 2 ∧ meet f 0 0).card = 96 := by decide +kernel

end MathlibExtTest.RandomMappingTwoOrbits
