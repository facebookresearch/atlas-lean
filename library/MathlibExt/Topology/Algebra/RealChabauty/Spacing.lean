/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Observations
import Mathlib.Tactic

/-!
# Spacing as a marked parameter
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

@[expose]
def grid (s : ℝ≥0∞) : C := if s = 0 then line else lattice s.toReal

lemma at_zero : grid 0 = line := by simp [grid]
lemma at_infty : grid ∞ = origin := by
  simp only [grid, ENNReal.top_ne_zero, ite_false, ENNReal.toReal_top]
  exact ext' AddSubgroup.zmultiples_zero_eq_bot
lemma at_spacing {a : ℝ} (h : 0 < a) : grid (ENNReal.ofReal a) = lattice a := by
  simp [grid, h.le, ENNReal.ofReal_ne_zero_iff.mpr h]

lemma grid_bijective : Bijective grid := by
  have zero_ne : line ≠ origin := by
    intro h; have mem : (1 : ℝ) ∈ carrier line := trivial
    exact one_ne_zero (show (1 : ℝ) ∈ carrier origin from h ▸ mem)
  have eq_zero (s : ℝ≥0∞) : grid s = line ↔ s = 0 := by
    by_cases h : s = 0
    · simp [h, at_zero]
    · simp [grid, h, lattice_ne_line]
  have eq_top (s : ℝ≥0∞) : grid s = origin ↔ s = ∞ := by
    by_cases h : s = ∞
    · simp [h, at_infty]
    by_cases z : s = 0
    · simp [z, at_zero, zero_ne]
    simp [grid, z, h, lattice_ne_origin (ENNReal.toReal_pos z h)]
  constructor
  · intro s t e
    by_cases z : s = 0
    · exact z.trans ((eq_zero t).mp (e.symm.trans ((eq_zero s).mpr z))).symm
    by_cases h : s = ∞
    · exact h.trans ((eq_top t).mp (e.symm.trans ((eq_top s).mpr h))).symm
    have zt : t ≠ 0 := fun ht => z ((eq_zero s).mp (e.trans ((eq_zero t).mpr ht)))
    have tt : t ≠ ∞ := fun ht => h ((eq_top s).mp (e.trans ((eq_top t).mpr ht)))
    apply (ENNReal.toReal_eq_toReal_iff' h tt).mp
    apply spacing_unique (ENNReal.toReal_pos z h) (ENNReal.toReal_pos zt tt)
    simpa [grid, z, zt] using e
  · intro H; by_cases a : H = line
    · exact ⟨0, at_zero.trans a.symm⟩
    by_cases b : H = origin
    · exact ⟨∞, at_infty.trans b.symm⟩
    obtain ⟨r, ⟨pos, eq⟩, _⟩ := positive_spacing H a b
    exact ⟨ENNReal.ofReal r, (at_spacing pos).trans eq.symm⟩

/-- **The real spacing parameter records every closed subgroup exactly once.**
Spacing zero marks the entire real line, infinite spacing marks the zero subgroup, and a
finite positive spacing marks its integer multiples. This correspondence is bijective.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
The spacing description is classical and is not stated in those exercises. -/
theorem spacing_marks : Bijective grid ∧ grid 0 = line ∧ grid ∞ = origin ∧
    ∀ a : ℝ, 0 < a → grid (ENNReal.ofReal a) = lattice a :=
  ⟨grid_bijective, at_zero, at_infty, fun _ => at_spacing⟩

end Topology.RealChabauty
