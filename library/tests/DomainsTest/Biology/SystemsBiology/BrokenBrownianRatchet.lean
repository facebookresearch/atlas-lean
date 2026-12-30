/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.BrokenBrownianRatchet
import Mathlib.Tactic.NormNum

/-! # Path and event tests for the two broken Brownian ratchets -/

open Biology.BrokenBrownianRatchet MeasureTheory Set
open scoped NNReal

-- Reflection keeps the position above the current boundary, including the start of a segment.
example {x₀ : ℝ} {X R : ℝ≥0 → ℝ} {B : ℕ → ℝ≥0 → ℝ} {T : ℕ → ℝ≥0}
    (h : ReflectedSegments x₀ X R B T) {n : ℕ} {t : ℝ≥0} (ht : t ∈ Ico (T n) (T (n + 1))) :
    R t ≤ X t := by
  obtain ⟨-, -, -, -, -, -, hseg⟩ := reflectedSegments_iff.mp h
  rw [(hseg n).2.1 t ht, (hseg n).2.2 t ⟨ht.1, ht.2.le⟩]
  exact le_add_of_nonneg_right (abs_nonneg _)

-- At the exact death time of the initial blocker a previously bound lower site takes over.
example : IsGreatest (boundSites 1 2 (Measure.dirac (1, -1, 5)) (fun _ ↦ 0) 2) (-1) := by
  constructor
  · rw [mem_boundSites_iff]
    right
    refine ⟨1, 5, ?_⟩
    norm_num [Measure.dirac_apply]
  · intro y hy
    rcases mem_boundSites_iff.mp hy with ⟨-, h⟩ | ⟨s, z, h, _⟩
    · norm_num at h
    · by_contra hgt
      have hne : (1, -1, 5) ≠ ((s : ℝ), y, z) := fun he ↦
        hgt (congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) he).symm.le
      simp [hne] at h

variable {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω} [_hP : IsProbabilityMeasure P]
    {γ x₀ : ℝ} {X R : ℝ≥0 → Ω → ℝ}

-- With zero dissociation the initial site remains bound and keeps the boundary nonnegative.
example (h : IsModelI γ 0 x₀ X R P) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ R t ω := by
  obtain ⟨-, -, -, N, Z, B, -, -, -, -, -, -, paths⟩ := h
  filter_upwards [paths] with ω hω
  exact fun t ↦ (hω.2 t).2 (mem_boundSites_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))

-- With zero dissociation Model II can change its boundary only by an upward jump.
example (h : IsModelII γ 0 x₀ X R P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ → ℝ≥0, StrictMono T ∧ StrictMono (fun n ↦ R (T n) ω) := by
  obtain ⟨-, -, -, N, H, B, -, -, -, -, -, -, -, paths⟩ := h
  filter_upwards [paths] with ω hω
  obtain ⟨T, seg, jumps⟩ := hω
  obtain ⟨-, -, -, -, hT, -, -⟩ := reflectedSegments_iff.mp seg
  refine ⟨T, hT, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  rcases (equilibriumJump_iff.mp (jumps n)).2 with ⟨-, hv, -⟩ | ⟨hδ, -⟩
  · exact hv.1
  · exact (lt_irrefl _ hδ).elim

-- A pending dissociation cannot bypass an earlier binding in the open gap.
example : ¬ EquilibriumJump 1 2 1 (Measure.dirac (1, 1)) (fun _ ↦ 2)
    (fun t ↦ if t < 2 then 0 else -1) 0 2 := by
  intro h
  have hmiss := (equilibriumJump_iff.mp h).1 1 (by norm_num) 1 (by norm_num)
  norm_num at hmiss

-- A drop needs no previously bound site in Model II, and may take the boundary below zero.
example : EquilibriumJump 1 1 2 0 (fun _ ↦ 1) (fun t ↦ if t < 1 then 0 else -2) 0 1 := by
  rw [equilibriumJump_iff]
  constructor
  · intros; rfl
  · right; norm_num
