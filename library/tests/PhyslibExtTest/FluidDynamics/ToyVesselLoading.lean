/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.ToyVesselLoading
import Mathlib.Tactic.NormNum

/-! # Tests for `loading_record_prefix_invariant` -/

open WantedExt.Physics

private def samplePayloads : List (ℝ × ℝ) := [(1, 3), (2, -1)]
private def swappedPayloads : List (ℝ × ℝ) := [(2, -1), (1, 3)]
private def mismatchedHeights : List (ℝ × ℝ) := [(1, -1), (2, 3)]
private def zeroMassPayloads : List (ℝ × ℝ) := [(0, 100), (3, -2)]

private theorem samplePayloads_nonneg : ∀ p ∈ samplePayloads, 0 ≤ p.1 := by
  intro p hp
  simp only [samplePayloads, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private theorem swappedPayloads_nonneg : ∀ p ∈ swappedPayloads, 0 ≤ p.1 := by
  intro p hp
  simp only [swappedPayloads, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private theorem mismatchedHeights_nonneg : ∀ p ∈ mismatchedHeights, 0 ≤ p.1 := by
  intro p hp
  simp only [mismatchedHeights, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private theorem zeroMassPayloads_nonneg : ∀ p ∈ zeroMassPayloads, 0 ≤ p.1 := by
  intro p hp
  simp only [zeroMassPayloads, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

-- Empty payload list (boundary case k = 0) and negative hull height.
example :
    let acc := (loading_record_mass_and_moment 2 (-5) (by norm_num) [] (by simp)).val.1 0
    acc = (2, -10) ∧ (2 : ℝ) ≤ acc.1 ∧ 0 < acc.1 := by
  obtain ⟨heq, hle, hpos⟩ :=
    loading_record_prefix_invariant 2 (-5) (by norm_num) [] (by simp) 0
  refine ⟨?_, hle, hpos⟩
  rw [heq]
  norm_num

-- Prefix k = 0 on the sample list returns just the hull pair (2, 0).
example :
    (loading_record_mass_and_moment 2 0 (by norm_num)
      samplePayloads samplePayloads_nonneg).val.1 0 = (2, 0) := by
  have h := (loading_record_prefix_invariant 2 0 (by norm_num)
    samplePayloads samplePayloads_nonneg 0).1
  rw [h]
  norm_num [samplePayloads]

-- Prefix k = 1 on the sample list gives (3, 3).
example :
    (loading_record_mass_and_moment 2 0 (by norm_num)
      samplePayloads samplePayloads_nonneg).val.1 1 = (3, 3) := by
  have h := (loading_record_prefix_invariant 2 0 (by norm_num)
    samplePayloads samplePayloads_nonneg 1).1
  rw [h]
  norm_num [samplePayloads]

-- Full prefix k = 2 gives (5, 1) and satisfies mass lower bound and positivity.
example :
    let acc := (loading_record_mass_and_moment 2 0 (by norm_num)
      samplePayloads samplePayloads_nonneg).val.1 2
    acc = (5, 1) ∧ (2 : ℝ) ≤ acc.1 ∧ 0 < acc.1 := by
  obtain ⟨heq, hle, hpos⟩ :=
    loading_record_prefix_invariant 2 0 (by norm_num) samplePayloads samplePayloads_nonneg 2
  refine ⟨?_, hle, hpos⟩
  rw [heq]
  norm_num [samplePayloads]

-- Permuting whole entries preserves the final pair; swapping heights alone does not.
example :
    (loading_record_mass_and_moment 2 0 (by norm_num)
      swappedPayloads swappedPayloads_nonneg).val.1 2 = (5, 1) ∧
    (loading_record_mass_and_moment 2 0 (by norm_num)
      mismatchedHeights mismatchedHeights_nonneg).val.1 2 = (5, 5) := by
  constructor
  · have h := (loading_record_prefix_invariant 2 0 (by norm_num)
      swappedPayloads swappedPayloads_nonneg 2).1
    rw [h]
    norm_num [swappedPayloads]
  · have h := (loading_record_prefix_invariant 2 0 (by norm_num)
      mismatchedHeights mismatchedHeights_nonneg 2).1
    rw [h]
    norm_num [mismatchedHeights]

-- Zero-mass payload with arbitrary height leaves mass and moment unchanged.
example :
    (loading_record_mass_and_moment 4 (-1) (by norm_num)
      zeroMassPayloads zeroMassPayloads_nonneg).val.1 1 = (4, -4) ∧
    (loading_record_mass_and_moment 4 (-1) (by norm_num)
      zeroMassPayloads zeroMassPayloads_nonneg).val.1 2 = (7, -10) := by
  constructor
  · have h := (loading_record_prefix_invariant 4 (-1) (by norm_num)
      zeroMassPayloads zeroMassPayloads_nonneg 1).1
    rw [h]
    norm_num [zeroMassPayloads]
  · have h := (loading_record_prefix_invariant 4 (-1) (by norm_num)
      zeroMassPayloads zeroMassPayloads_nonneg 2).1
    rw [h]
    norm_num [zeroMassPayloads]
