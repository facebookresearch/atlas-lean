/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AnchoredRectanglePacking

/-!
# Clients of the anchored rectangle packing bound
-/

open MeasureTheory Set

set_option maxHeartbeats 50000 in
private theorem center_excludes_full_origin_rectangle :
    let s : Fin 2 → ℝ × ℝ := ![(0, 0), (1 / 2, 1 / 2)]
    (∃ t : Fin 2 → ℝ × ℝ, ((t 0).1 ≤ 1 / 2 ∨ (t 0).2 ≤ 1 / 2) ∧
      (0.09121 : ℝ) ≤ volume.real (⋃ i, Icc (s i).1 (t i).1 ×ˢ Icc (s i).2 (t i).2)) ∧
    (let t : Fin 2 → ℝ × ℝ := ![(1, 1), (1 / 2, 1 / 2)]
     (∀ i, t i ∈ Icc (s i).1 1 ×ˢ Icc (s i).2 1) ∧
     Pairwise (Function.onFun Disjoint fun i => Ioo (s i).1 (t i).1 ×ˢ Ioo (s i).2 (t i).2) ∧
     (0.09121 : ℝ) ≤ volume.real (⋃ i, Icc (s i).1 (t i).1 ×ˢ Icc (s i).2 (t i).2) ∧
     ¬ (∀ i j, s j ∉ Ioo (s i).1 (t i).1 ×ˢ Ioo (s i).2 (t i).2)) := by
  dsimp only
  let s : Fin 2 → ℝ × ℝ := ![(0, 0), (1 / 2, 1 / 2)]
  have hs (i : Fin 2) : s i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [s]
  obtain ⟨t, -, -, hfree, harea⟩ :=
    AnchoredRectanglePacking.exists_unitSquare_packing_area_ge s hs ⟨0, rfl⟩
  constructor
  · refine ⟨t, ?_, harea⟩
    by_contra! h
    apply hfree 0 1
    change (1 / 2, 1 / 2) ∈ Ioo 0 (t 0).1 ×ˢ Ioo 0 (t 0).2
    exact ⟨⟨by norm_num, h.1⟩, ⟨by norm_num, h.2⟩⟩
  · let t₀ : Fin 2 → ℝ × ℝ := ![(1, 1), (1 / 2, 1 / 2)]
    change (∀ i, t₀ i ∈ Icc (s i).1 1 ×ˢ Icc (s i).2 1) ∧
      Pairwise (Function.onFun Disjoint fun i => Ioo (s i).1 (t₀ i).1 ×ˢ Ioo (s i).2 (t₀ i).2) ∧
      (0.09121 : ℝ) ≤ volume.real (⋃ i, Icc (s i).1 (t₀ i).1 ×ˢ Icc (s i).2 (t₀ i).2) ∧
      ¬ (∀ i j, s j ∉ Ioo (s i).1 (t₀ i).1 ×ˢ Ioo (s i).2 (t₀ i).2)
    have hUnit : (⋃ i, Icc (s i).1 (t₀ i).1 ×ˢ Icc (s i).2 (t₀ i).2) =
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      refine subset_antisymm (iUnion_subset ?_) (fun _ hp => mem_iUnion.mpr ⟨0, hp⟩)
      intro i
      fin_cases i
      · exact Subset.rfl
      · exact prod_mono (Icc_subset_Icc (by norm_num [s]) (by norm_num [t₀]))
          (Icc_subset_Icc (by norm_num [s]) (by norm_num [t₀]))
    have hOne : volume.real (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.volume_eq_prod, measureReal_prod_prod]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [s, t₀]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, s, t₀]
    · rw [hUnit, hOne]
      norm_num
    · intro hfree
      exact hfree 0 1 (by norm_num [s, t₀])

set_option maxHeartbeats 50000 in
private theorem repeated_origin_and_boundary_anchor :
    let s : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (0, 0)]
    ∃ t : Fin 3 → ℝ × ℝ, t 1 = (1, 1) ∧
      Disjoint (Ioo 0 (t 0).1 ×ˢ Ioo 0 (t 0).2) (Ioo 0 (t 2).1 ×ˢ Ioo 0 (t 2).2) ∧
      (0.09121 : ℝ) ≤ volume.real (⋃ i, Icc (s i).1 (t i).1 ×ˢ Icc (s i).2 (t i).2) := by
  dsimp only
  let s : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (0, 0)]
  have hs (i : Fin 3) : s i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [s]
  obtain ⟨t, hc, hdis, -, harea⟩ :=
    AnchoredRectanglePacking.exists_unitSquare_packing_area_ge s hs ⟨0, rfl⟩
  have h := hc 1
  have h01 : (0 : Fin 3) ≠ 2 := by decide
  exact ⟨t, Prod.ext (le_antisymm h.1.2 h.1.1) (le_antisymm h.2.2 h.2.1), hdis h01, harea⟩
