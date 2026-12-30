/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293
import Mathlib.Topology.Instances.CantorSet

/-!
# Tests for sticky Cantor sets

These tests take the sticky Cantor sets in `ℝ^4` and `ℝ^7`, apply stickiness to the isotopies by
translations, and check that a single point of `ℝ^4` is not sticky.

## References

* Open Problem Garden, Sticky Cantor sets (node 37293; posted by porton)
* V. Krushkal, Sticky Cantor sets in ℝ^d, J. Topol. Anal. 10 (2018), 477-482; arXiv:1602.01035,
  Theorem 1.
-/

open Set MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted

namespace MathlibExtTest.Topology.StickyCantorSetOpenGardenProblem37293

/-- The isotopy which moves all points along `v`. -/
private noncomputable def slide {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (t : unitInterval) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  Homeomorph.addRight ((t : ℝ) • v)

private theorem slide_apply {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) (t : unitInterval) :
    slide v t x = x + (t : ℝ) • v := rfl

/-- A sticky set meets all its translates by short vectors. -/
private theorem exists_add_mem {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsSticky C) :
    ∃ ε > (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < ε → ∃ x ∈ C, x + v ∈ C := by
  obtain ⟨ε, hε, h⟩ := hC
  refine ⟨ε, hε, fun v hv => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := h (slide v)
    (by simp only [slide_apply]; fun_prop) (by ext x; simp [slide_apply]) (fun t x => by
      rw [slide_apply, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) t.2.2).trans_lt hv)
  exact ⟨x, hx, by simpa [slide_apply] using hx'⟩

/-- In `ℝ^4` there is a compact uncountable sticky set homeomorphic to the ternary Cantor set. -/
example : ∃ C : Set (EuclideanSpace ℝ (Fin 4)), IsCompact C ∧ ¬ C.Countable ∧
    Nonempty (C ≃ₜ cantorSet) ∧ IsSticky C := by
  obtain ⟨C, ⟨e⟩, hC⟩ := existsStickyCantorSet_holds 4 le_rfl
  have hcs : CompactSpace C := e.symm.compactSpace
  refine ⟨C, isCompact_iff_compactSpace.2 hcs, fun h => ?_,
    ⟨e.trans cantorSetHomeomorphNatToBool.symm⟩, hC⟩
  have hcount : Countable C := h.to_subtype
  have h' : Countable (ℕ → Bool) := e.symm.injective.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k => !f k k
  simpa using congrFun hn n

/-- In `ℝ^7` the difference set of some Cantor set contains a ball around the origin. -/
example : ∃ C : Set (EuclideanSpace ℝ (Fin 7)), Nonempty (C ≃ₜ (ℕ → Bool)) ∧
    ∃ ε > (0 : ℝ), Metric.ball 0 ε ⊆ {v | ∃ x ∈ C, ∃ y ∈ C, v = y - x} := by
  obtain ⟨C, e, hC⟩ := existsStickyCantorSet_holds 7 (by norm_num)
  obtain ⟨ε, hε, h⟩ := exists_add_mem hC
  refine ⟨C, e, ε, hε, fun v hv => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h v (by simpa using hv)
  exact ⟨x, hx, x + v, hx', by simp⟩

/-- A point of `ℝ^4` is not sticky, so stickiness restricts the set. -/
example (p : EuclideanSpace ℝ (Fin 4)) : ¬ IsSticky {p} := by
  intro h
  obtain ⟨ε, hε, h⟩ := exists_add_mem h
  obtain ⟨x, hx, hx'⟩ := h (EuclideanSpace.single 0 (ε / 2)) (by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  rw [mem_singleton_iff] at hx hx'
  rw [hx, add_eq_left] at hx'
  have := congrArg norm hx'
  rw [PiLp.norm_single, norm_zero, norm_eq_zero] at this
  exact (half_pos hε).ne' this

end MathlibExtTest.Topology.StickyCantorSetOpenGardenProblem37293
