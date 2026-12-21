/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.LocallyBoundedFamily

/-!
# Tests for locally bounded families of functions

* The empty family is locally bounded on every open set.
* A family bounded by one constant on all of an open set `U` is locally bounded on `U`.
* On the whole plane, the constant functions `n` for `n ∈ ℕ` do not form a locally bounded family.
* The restrictions of the constant sequence `1` to the whole plane form a locally bounded family,
  through the relation with locally uniformly bounded sequences.
-/

open MathlibExt.Analysis.Complex.NormalFamilies Metric

example (U : TopologicalSpace.Opens ℂ) : IsLocallyBoundedFamily U ∅ := by
  intro p hp
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp U.isOpen p hp
  exact ⟨r, hr, hrU, 0, by simp⟩

example (U : TopologicalSpace.Opens ℂ) (𝓕 : Set (U → ℂ)) (M : ℝ)
    (h : ∀ f ∈ 𝓕, ∀ z, ‖f z‖ ≤ M) : IsLocallyBoundedFamily U 𝓕 := by
  intro p hp
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp U.isOpen p hp
  exact ⟨r, hr, hrU, M, fun f hf z _ => h f hf z⟩

example : ¬ IsLocallyBoundedFamily ⊤
    (Set.range fun n : ℕ => fun _ : (⊤ : TopologicalSpace.Opens ℂ) => (n : ℂ)) := by
  intro h
  obtain ⟨r, hr, -, M, hM⟩ := h 0 (by simp)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle := hM _ ⟨n, rfl⟩ ⟨0, by simp⟩ (mem_ball_self hr)
  simp only [Complex.norm_natCast] at hle
  linarith

example : IsLocallyBoundedFamily ⊤
    (Set.range fun _ : ℕ =>
      ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ).domRestrict fun _ => (1 : ℂ)) :=
  (isLocallyUniformlyBoundedOn_iff_isLocallyBoundedFamily ⊤ fun _ _ => 1).mp
    (isLocallyUniformlyBoundedOn_of_forall_norm_le (TopologicalSpace.Opens.isOpen ⊤) zero_le_one
      (by simp))
