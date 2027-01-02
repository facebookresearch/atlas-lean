/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.MomentCurveIntervals

open Set MathlibExt.Analysis

noncomputable section

namespace MathlibExtTest.Analysis.MomentCurveIntervals

private def grid (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) (1 / 4)) : MomentCurveGrid where
  n := 2
  two_le := le_rfl
  K := 4
  two_mul_factorial_le := by decide
  slot := ![0, 2]
  separated := by decide
  δ := d
  q := 1
  scale := ⟨hd.1, hd.2.trans (by norm_num)⟩
  fits := by simpa using hd.2

private def halves := grid (1 / 8) (by norm_num)

private theorem subdivision :
    halves.IsSubdivision 2 (fun i => halves.piece i '' Iio 2) :=
  ⟨by decide, by norm_num [halves, grid, MomentCurveGrid.length], fun _ => rfl⟩

example : halves.piece (0 : Fin 2) 0 ∩ halves.piece (0 : Fin 2) 1 = {(1 / 8 : ℝ)} := by
  rw [halves.piece_inter_succ (0 : Fin 2) 0]
  have h : (halves.slot (0 : Fin 2)).val = 0 := rfl
  norm_num [MomentCurveGrid.endpoint, MomentCurveGrid.length, h, halves, grid]

example : ⋃₀ (halves.piece (1 : Fin 2) '' Iio 2) = Icc (1 / 2 : ℝ) (3 / 4) := by
  rw [subdivision.sUnion_eq (1 : Fin 2)]
  have h : (halves.slot (1 : Fin 2)).val = 2 := rfl
  norm_num [MomentCurveGrid.interval, h, halves, grid]

example : (halves.piece (1 : Fin 2) '' Iio 2).ncard = 2 :=
  subdivision.ncard (1 : Fin 2)

example : 0 ∈ halves.arc (0 : Fin 2) := by
  refine ⟨0, ?_, ?_⟩
  · have h : (halves.slot (0 : Fin 2)).val = 0 := rfl
    norm_num [MomentCurveGrid.interval, h, halves, grid]
  · ext i
    simp

private def overlap := grid (1 / 6) (by norm_num)

example : 1 / (overlap.K * overlap.length) = (3 / 2 : ℝ) := by
  norm_num [MomentCurveGrid.length, overlap, grid]

-- The second interval starts strictly inside the first, which is half-open.
private def cover (i : Fin overlap.n.factorial) : Set (Set ℝ) :=
  let a := (overlap.slot i).val / (4 : ℝ)
  {Ico a (a + 1 / 6), Icc (a + 1 / 12) (a + 1 / 4)}

example : MomentCurveIntervalFamily := by
  refine ⟨overlap, cover, Or.inr ⟨2, ?_⟩⟩
  intro i
  let a := (overlap.slot i).val / (4 : ℝ)
  have hI : overlap.interval i = Icc a (a + 1 / 4) := by
    unfold MomentCurveGrid.interval
    change Icc a (((overlap.slot i).val + 1 : ℝ) / 4) = _
    rw [add_div]
  have hL : overlap.length = 1 / 6 := by norm_num [MomentCurveGrid.length, overlap, grid]
  rw [hI]
  constructor
  · intro U hU
    rcases (show U = Ico a (a + 1 / 6) ∨ U = Icc (a + 1 / 12) (a + 1 / 4) by
      simpa [cover, a] using hU) with rfl | rfl
    · refine ⟨Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)), inferInstance, ?_⟩
      rw [Real.diam_Ico (by linarith), hL]
      ring
    · refine ⟨Icc_subset_Icc (by linarith) le_rfl, inferInstance, ?_⟩
      rw [Real.diam_Icc (by linarith), hL]
      ring
  · intro x hx
    constructor
    · rcases lt_or_ge x (a + 1 / 6) with h | h
      · exact ⟨_, mem_insert _ _, hx.1, h⟩
      · exact ⟨_, mem_insert_of_mem _ (mem_singleton _), show a + 1 / 12 ≤ x by linarith, hx.2⟩
    · refine (encard_mono (sep_subset _ _)).trans ?_
      unfold cover
      exact (encard_insert_le _ _).trans (by norm_num)

end MathlibExtTest.Analysis.MomentCurveIntervals
