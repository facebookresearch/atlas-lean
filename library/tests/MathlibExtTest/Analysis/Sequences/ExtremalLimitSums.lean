/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.ExtremalLimitSums

/-! # Synchronized oscillations and simultaneous failure of additivity -/

open Set Filter Topology Bornology

namespace ExtremalLimitSumsTest

private def u (n : ℕ) : ℝ := if Even n then 0 else 1
private lemma lo : BddBelow (range u) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; unfold u; split <;> norm_num⟩
private lemma hi : BddAbove (range u) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; unfold u; split <;> norm_num⟩
private lemma bdd : IsBounded (range u) := isBounded_iff_bddBelow_bddAbove.mpr ⟨lo, hi⟩

-- Same-phase oscillation: neither sequence converges, but both bounds are equalities.
private lemma upper_eq : limsup (u + u) atTop = limsup u atTop + limsup u atTop := by
  obtain ⟨i, hm, h⟩ := (MapClusterPt.limsup lo.isBoundedUnder_of_range.isCoboundedUnder_le
    hi.isBoundedUnder_of_range).tendsto_subseq
  exact (Real.limsup_add_eq_iff_common_subsequence bdd bdd).mpr ⟨i, hm, h, h⟩

private lemma lower_eq : liminf (u + u) atTop = liminf u atTop + liminf u atTop := by
  obtain ⟨i, hm, h⟩ := (MapClusterPt.liminf hi.isBoundedUnder_of_range.isCoboundedUnder_ge
    lo.isBoundedUnder_of_range).tendsto_subseq
  exact (Real.liminf_add_eq_iff_common_subsequence bdd bdd).mpr ⟨i, hm, h, h⟩

example : ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (u ∘ i) atTop (𝓝 (limsup u atTop)) := by
  obtain ⟨i, hi', ha, _⟩ := (Real.limsup_add_eq_iff_common_subsequence bdd bdd).mp upper_eq
  exact ⟨i, hi', ha⟩

example : ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (u ∘ i) atTop (𝓝 (liminf u atTop)) := by
  obtain ⟨i, hi', ha, _⟩ := (Real.liminf_add_eq_iff_common_subsequence bdd bdd).mp lower_eq
  exact ⟨i, hi', ha⟩

-- The strict example excludes both synchronous selectors for the same pair.
example : ∃ x y : ℕ → ℝ, (¬ ∃ i : ℕ → ℕ, StrictMono i ∧
    Tendsto (x ∘ i) atTop (𝓝 (limsup x atTop)) ∧ Tendsto (y ∘ i) atTop (𝓝 (limsup y atTop))) ∧
    ¬ ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (x ∘ i) atTop (𝓝 (liminf x atTop)) ∧
      Tendsto (y ∘ i) atTop (𝓝 (liminf y atTop)) := by
  obtain ⟨x, y, hx, hy, hlow, hupp⟩ := Real.exists_strict_liminf_and_limsup_add
  exact ⟨x, y, fun hs ↦ hupp.ne ((Real.limsup_add_eq_iff_common_subsequence hx hy).mpr hs),
    fun hs ↦ hlow.ne ((Real.liminf_add_eq_iff_common_subsequence hx hy).mpr hs).symm⟩

end ExtremalLimitSumsTest
