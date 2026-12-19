/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TranslateCoverProbabilities
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Two equal-density footprints with different cover laws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §3.3, Theorem 3.14, pp. 56–58, uses uniform XOR shifts. These cyclic-group calculations compare the exact distributions, not the source's union bound. -/

open Finset MathlibExt.Probability.TranslateCoverProbabilities
namespace TranslateCoverProbabilitiesTest

private abbrev K := ZMod 4
private def evens : Finset K := {0,2}
private def interval : Finset K := {0,1}

-- Of the 16 ordered two-shift words, 8 hit both parity classes, whereas only 4 cover
-- the cycle with two translated adjacent pairs. Both footprints have cardinality two.
example : covered (fun _ : K ↦ (4:ℝ)⁻¹) evens univ 2 = 1/2 ∧
    covered (fun _ : K ↦ (4:ℝ)⁻¹) interval univ 2 = 1/4 := by
  have e : #{s : Fin 2 → K | missed evens univ s = ∅} = 8 := by decide +kernel
  have a : #{s : Fin 2 → K | missed interval univ s = ∅} = 4 := by decide +kernel
  have c : Fintype.card K = 4 := ZMod.card 4
  have h₁ := uniform evens univ 2; have h₂ := uniform interval univ 2
  rw [c,e] at h₁; rw [c,a] at h₂; norm_num at h₁ h₂ ⊢; exact ⟨h₁,h₂⟩

-- When the offset is always zero, odd targets cannot be reached from the even footprint.
example (n : ℕ) : covered (fun g : K ↦ if g = 0 then 1 else 0) evens {1} n = 0 := by
  apply blocked _ (fun g ↦ by split_ifs <;> norm_num) _ _ (mem_singleton_self 1)
  intro g h; by_cases e : g = 0
  · subst g; decide +kernel
  · simp [e] at h

-- A target at a single point is hit with probability 1/2 on every independent draw.
example : HasSum (fun n : ℕ ↦ 1-covered (fun _ : K ↦ (4:ℝ)⁻¹) evens {0} n) 2 := by
  have c : Fintype.card K = 4 := ZMod.card 4
  have prob : ∑ _g : K, (4:ℝ)⁻¹ = 1 := by norm_num [c]
  have h := mean (fun _ : K ↦ (4:ℝ)⁻¹) (fun _ ↦ by norm_num) prob evens {0}
    (fun x hx ↦ ⟨x,by norm_num,by simp [evens]⟩)
  have k : #{g : K | ∀ x ∈ ({0} : Finset K), x-g ∉ evens} = 2 := by decide +kernel
  have a : avoid (fun _ : K ↦ (4:ℝ)⁻¹) evens {0} = 1/2 := by
    unfold avoid; rw [← sum_filter,sum_const,k]; norm_num
  have one : (({0} : Finset K).powerset.erase ∅) = {{0}} := by decide +kernel
  rw [one, sum_singleton, a] at h
  norm_num at h; simpa only [one_div] using h

end TranslateCoverProbabilitiesTest
