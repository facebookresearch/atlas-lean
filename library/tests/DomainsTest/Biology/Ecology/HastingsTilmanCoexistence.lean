/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HastingsTilmanCoexistence
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for coexistence in the Hastings–Tilman model: a single species persists exactly when it
colonizes faster than it goes extinct; two species with equal mortality coexist above the
threshold and not at it; and the threshold says nothing when the stronger species cannot persist
alone. -/

namespace DomainsTest.Biology.Ecology.HastingsTilmanCoexistence

open Domains.Biology.Ecology.HastingsTilman WantedExt.Biology.HastingsTilmanWanted

/-- A single species has a positive equilibrium exactly when `m < c`: there is no invasion
inequality to check. -/
example (c m : Fin 1 → ℝ) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i) :
    (∃ p : Occupancy 1, (∀ k, 0 < p.val k) ∧ (hastingsTilman 1 le_rfl c m hc hm).val p = 0) ↔
      m 0 < c 0 := by
  obtain ⟨-, q, -, he, hpos, hsum⟩ := hierarchical_coexistence.1 1 le_rfl c m hc hm
  constructor
  · rintro ⟨p, hp, h⟩
    exact (hpos.1 ((he p hp).1 h ▸ hp)).1
  · intro h
    have hq : ∀ k, 0 < q k := hpos.2 ⟨h, fun k hk => absurd hk (by simp [Fin.lt_def])⟩
    have hs := hsum hq
    refine ⟨⟨q, fun k => ⟨(hq k).le, ?_⟩, hs.le⟩, hq, (he _ hq).2 rfl⟩
    rw [Fin.eq_zero k]
    simpa using hs.le

/-- With `c₁ = 1` and mortality `1 / 2` for both species the threshold is `2`. At `c₂ = 5` the two
species coexist at a unique positive equilibrium, where the second occupies `3 / 10` of the
patches. -/
example (hc : ∀ i, 0 < (![1, 5] : Fin 2 → ℝ) i) (hm : ∀ i, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) :
    (∃! p : Occupancy 2, (∀ k, 0 < p.val k) ∧
      (hastingsTilman 2 one_le_two ![1, 5] ![1 / 2, 1 / 2] hc hm).val p = 0) ∧
    ∀ p : Occupancy 2, (∀ k, 0 < p.val k) →
      (hastingsTilman 2 one_le_two ![1, 5] ![1 / 2, 1 / 2] hc hm).val p = 0 →
      p.val 1 = 3 / 10 := by
  obtain ⟨-, hex, heq, hm'⟩ := hierarchical_coexistence.2 _ _ hc hm (by norm_num)
  refine ⟨hex.2 (by norm_num), fun p hp h => ((heq p hp h).2.trans (hm' (by simp)).2.1).trans ?_⟩
  norm_num

/-- At the threshold `c₂ = 2` itself they do not coexist. -/
example (hc : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i) (hm : ∀ i, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) :
    ¬ ∃! p : Occupancy 2, (∀ k, 0 < p.val k) ∧
      (hastingsTilman 2 one_le_two ![1, 2] ![1 / 2, 1 / 2] hc hm).val p = 0 := fun h =>
  absurd ((hierarchical_coexistence.2 _ _ hc hm (by norm_num)).2.1.1 h) (by norm_num)

/-- The assumption `m₁ < c₁` is needed: with `c₁ = m₁ = m₂ = 1` and `c₂ = 3` the threshold `1` is
exceeded, but no equilibrium has both species. -/
example (hc : ∀ i, 0 < (![1, 3] : Fin 2 → ℝ) i) (hm : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i) :
    ¬ ∃ p : Occupancy 2, (∀ k, 0 < p.val k) ∧
      (hastingsTilman 2 one_le_two ![1, 3] ![1, 1] hc hm).val p = 0 := by
  obtain ⟨-, q, -, he, hpos, -⟩ := hierarchical_coexistence.1 2 one_le_two _ _ hc hm
  rintro ⟨p, hp, h⟩
  exact absurd (hpos.1 ((he p hp).1 h ▸ hp)).1 (by simp)

/-- The rates of the examples above are positive. -/
example : (∀ i, 0 < (![1, 5] : Fin 2 → ℝ) i) ∧ (∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i) ∧
    (∀ i, 0 < (![1, 3] : Fin 2 → ℝ) i) ∧ (∀ i, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) ∧
    ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> simp

end DomainsTest.Biology.Ecology.HastingsTilmanCoexistence
