/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AmbidextrousSofa
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower
import MathlibExt.Geometry.AmbidextrousSofaHammersleyUpper

open Real MovingSofa MovingSofa.Romik MeasureTheory

-- The bound has the same units and supremum as the upper bound.
example : ENNReal.ofReal ((164495521 : ℝ) / 100000000) ≤ ambidextrousOptimalArea ∧
    ambidextrousOptimalArea ≤ ENNReal.ofReal (2 * √2) :=
  ⟨AmbidextrousSofaWanted.romik_lower, AmbidextrousSofaWanted.hammersley_upper⟩

-- In fact a single admissible shape clears the exact endpoint strictly.
example : ∃ K, IsAmbidextrousSofa K ∧
    ENNReal.ofReal ((164495521 : ℝ) / 100000000) < volume K := by
  obtain ⟨p, hp⟩ := exists_parameters
  obtain ⟨h, hh⟩ := p.exists_profile
  exact ⟨p.shape h, p.ambidextrous hh,
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr hp).trans_le (p.area_lower hh)⟩

-- The tip has zero height, so its closed fiber contains just its center.
example (p : Parameters) {h : ℝ → ℝ} (hh : p.Profile h) (y : ℝ) :
    (⟨p.a, y⟩ : ℂ) ∈ p.shape h ↔ y = 0 := by
  have hb : p.β ≤ π / 2 := by linarith [p.β_lt, pi_pos]
  have ht := hh.outer _ (Set.left_mem_Icc.mpr hb)
  rw [p.join.1, p.join.2.1] at ht
  simp [Parameters.shape, abs_of_pos p.a_pos, ht]

-- At the join with the central arc, both parametrizations give the same height.
example (p : Parameters) : p.Q p.β = p.V p.β := by
  obtain ⟨h, hh⟩ := p.exists_profile
  have hb : p.β ≤ π / 2 := by linarith [p.β_lt, pi_pos]
  rw [← hh.corner _ (Set.left_mem_Icc.mpr p.β_lt.le), p.join.2.2.1,
    hh.inner _ (Set.left_mem_Icc.mpr hb)]

-- The very same shape admits both passages, including a single motion through the Z.
example (p : Parameters) : ∃ h, CanPass (p.shape h) ∧
    ∃ D : ℝ, ∀ d ≥ D, CanPassZAt (p.shape h) d := by
  obtain ⟨h, hh⟩ := p.exists_profile
  obtain ⟨hs, hz⟩ := p.ambidextrous hh
  exact ⟨h, hs.2.2, hz⟩

-- The ordinary passage suffices for a compact set symmetric about the origin.
example (K : Set ℂ) (hc : IsCompact K) (hn : ∀ z ∈ K, -z ∈ K) (hk : IsSofa K) :
    IsAmbidextrousSofa K :=
  ⟨hk, GibbsCertificate.canPassZ_of_symmetry hc hn hk.2.2⟩
