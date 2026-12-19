/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardOverlapLabelingLtOfFinite
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for the scarcity of short overlap labelings

Over a four-symbol alphabet, eventually more than half of all digraph relations have no
injective overlap labeling below a positive linear threshold.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardOverlapLabelingLtOfFinite

open Filter Topology MathlibExt.Combinatorics.Digraph.OverlapReadability

/-- Eventually a majority of relations cannot be labeled by short words over four symbols. -/
theorem eventually_majority_without_short_labeling :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (n ^ 2) / 2 <
        (Nat.card {G : Fin n → Fin n → Prop // ¬ ∃ (ℓ : Fin n → List (Fin 4)) (r : ℕ),
          (r : ℝ) < c * n ∧ Function.Injective ℓ ∧
            IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r} : ℝ) := by
  classical
  obtain ⟨c, hc, h⟩ := tendsto_card_overlapLabeling_lt_of_finite (Fin 4)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  let P : (Fin n → Fin n → Prop) → Prop := fun G =>
    ∃ (ℓ : Fin n → List (Fin 4)) (r : ℕ), (r : ℝ) < c * n ∧ Function.Injective ℓ ∧
      IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r
  have htotal : Nat.card (Fin n → Fin n → Prop) = 2 ^ (n ^ 2) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_prop, ← pow_mul, pow_two]
  have hcompl : Nat.card {G // ¬ P G} = 2 ^ (n ^ 2) - Nat.card {G // P G} := by
    rw [← htotal]
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_compl P
  have hle : Nat.card {G // P G} ≤ 2 ^ (n ^ 2) := by
    rw [← htotal]
    exact Finite.card_subtype_le P
  change (Nat.card {G // P G} : ℝ) / 2 ^ (n ^ 2) < 1 / 2 at hn
  have hshort := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n ^ 2))).mp hn
  change (2 : ℝ) ^ (n ^ 2) / 2 < (Nat.card {G // ¬ P G} : ℝ)
  rw [hcompl, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  linarith

end MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardOverlapLabelingLtOfFinite
