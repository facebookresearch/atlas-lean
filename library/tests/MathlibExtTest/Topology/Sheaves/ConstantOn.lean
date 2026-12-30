/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sheaves.ConstantOn
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for the constant sheaf on a subset, extended by zero

On the real line, the indicator function of a closed interval is a section of the constant sheaf
on the interval extended by zero, while that of an open interval is not a section of the constant
sheaf on the open interval extended by zero.
-/

@[expose] public section

namespace MathlibExtTest.Topology.Sheaves.ConstantOn

open MathlibExt.Topology.Sheaves Set TopologicalSpace
open scoped _root_.Topology

example : IsConstOn (Y := TopCat.of ℝ) (U := ⊤) (Icc (0 : ℝ) 1)
    (fun x => indicator (Icc (0 : ℝ) 1) (fun _ => 1) x.1) :=
  isConstOn_indicator_const (fun _ _ hx => isClosed_Icc.isOpen_compl.mem_nhds hx) 1

example : ¬ IsConstOn (Y := TopCat.of ℝ) (U := ⊤) (Ioo (0 : ℝ) 1)
    (fun x => indicator (Ioo (0 : ℝ) 1) (fun _ => 1) x.1) := by
  intro h
  have h₀ : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ _ : y ∈ (⊤ : Opens (TopCat.of ℝ)), y ∈ Ioo (0 : ℝ) 1 →
      indicator (Ioo (0 : ℝ) 1) (fun _ => (1 : ℚ)) y =
        indicator (Ioo (0 : ℝ) 1) (fun _ => (1 : ℚ)) 0 := h.2 ⟨(0 : ℝ), trivial⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h₀
  have hy : min (ε / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have h₁ := hball (y := min (ε / 2) (1 / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact (min_le_left _ _).trans_lt (by linarith)) trivial hy
  rw [indicator_of_mem hy, indicator_of_notMem (by simp)] at h₁
  exact one_ne_zero h₁

/-- Extension by zero from the open unit interval to the real line. -/
example : Compat (Y := TopCat.of ℝ) (Ioo (0 : ℝ) 1) univ :=
  .of_subset_isOpen isOpen_Ioo (subset_univ _)

/-- Restriction from the closed unit interval to an endpoint. -/
example : Compat (Y := TopCat.of ℝ) (Icc (0 : ℝ) 1) {0} :=
  .of_subset_isClosed isClosed_singleton (by simp)

end MathlibExtTest.Topology.Sheaves.ConstantOn
