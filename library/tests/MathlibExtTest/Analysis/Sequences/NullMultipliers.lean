/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.NullMultipliers
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Testing the boundedness criterion and its two sharpness examples -/

open Filter Set Topology Bornology Real

namespace NullMultipliersTest

private lemma nat_unbounded : ¬ IsBounded (range (Nat.cast : ℕ → ℝ)) := by
  intro hb
  obtain ⟨M, hM⟩ := hb.bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt M
  exact hk.not_ge (hM (mem_range_self k))

-- Part (b) with the actual sequence 0,1,2,…: no finite product limit exists.
example : ∃ b : ℕ → ℝ, Antitone b ∧ (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
    ¬ ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * b n) atTop (𝓝 c) := by
  obtain ⟨b, hmono, hpos, hb, hprod⟩ := exists_antitone_null_multiplier_of_unbounded nat_unbounded
  exact ⟨b, hmono, hpos, hb, fun ⟨_, hc⟩ ↦ hprod (Metric.isBounded_range_of_tendsto _ hc)⟩

private def osc (n : ℕ) : ℝ := if Even n then -3 else 2
private lemma osc_bdd : IsBounded (range osc) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨3, ?_⟩
  rintro _ ⟨n, rfl⟩; unfold osc; split <;> norm_num

example : ∃ c : ℝ, Tendsto (fun n : ℕ ↦ osc n * (1 / ((n : ℝ) + 1))) atTop (𝓝 c) := by
  apply (bounded_range_iff_convergent_products_antitone_null osc).mp osc_bdd
  · intro i j hij; dsimp; gcongr
  · intro n; positivity
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

-- Part (a) at the zero sequence: every test product is identically zero.
example : IsBounded (range fun _ : ℕ ↦ (0 : ℝ)) := by
  apply (bounded_range_iff_convergent_products_antitone_null _).mpr
  intro b _ _ _
  exact ⟨0, by simp⟩

-- Part (c) with the constant negative limit -2.
example : ∃ a : ℕ → ℝ, IsBounded (range a) ∧
    ¬ ∃ c : ℝ, Tendsto (fun n ↦ a n * (-2)) atTop (𝓝 c) :=
  exists_bounded_multiplier_of_nonzero_limit (b := fun _ ↦ (-2 : ℝ)) tendsto_const_nhds (by norm_num)

-- Removing either hypothesis does not even guarantee an unspecified finite product limit.
example : ¬ ∀ a b : ℕ → ℝ, Tendsto b atTop (𝓝 0) →
    ∃ c : ℝ, Tendsto (fun n ↦ a n * b n) atTop (𝓝 c) := by
  intro h
  obtain ⟨a, b, _, hb, hf⟩ := exists_unbounded_mul_null_not_convergent
  exact hf (h a b hb)

example : ¬ ∀ (a b : ℕ → ℝ) (L : ℝ), IsBounded (range a) → L ≠ 0 → Tendsto b atTop (𝓝 L) →
    ∃ c : ℝ, Tendsto (fun n ↦ a n * b n) atTop (𝓝 c) := by
  intro h
  obtain ⟨a, b, L, ha, hL, hb, hf⟩ := exists_bounded_mul_nonzero_limit_not_convergent
  exact hf (h a b L ha hL hb)

end NullMultipliersTest
