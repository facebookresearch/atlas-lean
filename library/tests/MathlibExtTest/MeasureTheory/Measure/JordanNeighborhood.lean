/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.JordanNeighborhood

open JordanNeighborhood Set Metric MeasureTheory

-- The boundary must avoid a prescribed atom even when the atom lies in the open set.
example : ∃ S : Set ℝ, IsCompact S ∧ 0 ∈ interior S ∧ S ⊆ Ioo (-2) 2 ∧
    (1 : ℝ) ∉ frontier S := by
  obtain ⟨S, hS, hi, hu, hn, -⟩ := exists_compact_null_frontier (Measure.dirac (1 : ℝ))
    (K := {0}) (U := Ioo (-2 : ℝ) 2) isCompact_singleton isOpen_Ioo (by norm_num)
  refine ⟨S, hS, hi (mem_singleton 0), hu, ?_⟩
  intro h
  simp [Measure.dirac_apply' _ isClosed_frontier.measurableSet, h] at hn

-- The open unit interval with its inherited metric is locally compact, but is not proper.
example (p : Ioo (0 : ℝ) 1) : ∃ S : Set (Ioo (0 : ℝ) 1), IsCompact S ∧ p ∈ interior S ∧
    closure (interior S) = S := by
  let := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).locallyCompactSpace
  obtain ⟨S, hS, hi, -, -, hreg⟩ := exists_compact_null_frontier (Measure.dirac p)
    (K := {p}) isCompact_singleton isOpen_univ (subset_univ _)
  exact ⟨S, hS, hi (mem_singleton p), hreg⟩

private abbrev Line := Fin 1 → ℝ
private noncomputable def mid : Line := fun _ => 1 / 2

-- The same compact set witnesses both Jordan conditions and contains the point in its interior.
example : ∃ S : Set Line, IsCompact S ∧ mid ∈ interior S ∧
    (∀ p ∈ S, 0 < p 0 ∧ p 0 < 1) ∧ Bornology.IsBounded S ∧ volume (frontier S) = 0 := by
  let U : Set Line := (fun p : Line => p 0) ⁻¹' Ioo (0 : ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.preimage (continuous_apply 0)
  have hm : mid ∈ U := by change 0 < 1/2 ∧ (1 : ℝ)/2 < 1; norm_num
  obtain ⟨S, hS, hi, hSU, ⟨hb, hn⟩⟩ := exists_compact_jordan_neighborhood (K := {mid})
    isCompact_singleton ho (singleton_subset_iff.mpr hm)
  exact ⟨S, hS, hi (mem_singleton mid), fun _ hp => hSU hp, hb, hn⟩

-- Two points on opposite sides of the deleted origin eventually occur in a single compact stage.
example : ∃ S : Set Line, IsCompact S ∧ volume (frontier S) = 0 ∧
    (-1 : Line) ∈ S ∧ (1 : Line) ∈ S ∧ (0 : Line) ∉ S := by
  obtain ⟨S, hS, hstep, -, hcov⟩ := exists_nested_jordan_exhaustion (U := ({0} : Set Line)ᶜ)
    isClosed_singleton.isOpen_compl
  have hm : Monotone S := monotone_nat_of_le_succ (fun k => (hstep k).trans interior_subset)
  have hne : (1 : Line) ≠ 0 := by intro h; have := congrFun h 0; norm_num at this
  have hne' : (-1 : Line) ≠ 0 := neg_ne_zero.mpr hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ (show (-1 : Line) ∈ ({0} : Set Line)ᶜ from hne'))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov.symm ▸ (show (1 : Line) ∈ ({0} : Set Line)ᶜ from hne))
  exact ⟨S (max i j), (hS _).1, (hS _).2.1.2, hm (le_max_left ..) hi, hm (le_max_right ..) hj,
    fun hz => (hS _).2.2 hz rfl⟩
