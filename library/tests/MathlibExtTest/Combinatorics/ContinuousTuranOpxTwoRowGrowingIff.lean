/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxTwoRowGrowingIff

/-!
# Tests for two-row patterns of growing width
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxTwoRowGrowingIff

open Filter MetaMathlibExt Set

private def rows (w : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 w ×ˢ ({0, 1} : Set ℝ)

private theorem fst_image_rows (w : ℝ) : Prod.fst '' rows w = Icc 0 w := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    exact ⟨(x, 0), ⟨hx, by simp⟩, rfl⟩

private theorem rows_iff (w : ℝ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, n ^ (2 - ε) ≤ opx n (rows (w n))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, n ^ (1 - ε) ≤ w n := by
  refine opx_two_row_growing_iff w (fun n => rows (w n)) (fun n => ?_) (fun n => ?_) ?_
  · rw [fst_image_rows]
    exact ⟨⟨le_rfl, hw n⟩, fun _ hx => hx.1⟩
  · rw [fst_image_rows]
    exact ⟨⟨hw n, le_rfl⟩, fun _ hx => hx.2⟩
  · intro n p hp
    simpa using (hp.2 : p.2 ∈ ({0, 1} : Set ℝ))

-- The width grows linearly and both rows span the full width.
example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, n ^ (2 - ε) ≤ opx n (rows (max 0 n)) := by
  refine ((rows_iff (fun n => max 0 n) (fun _ => le_max_left _ _)).mpr ?_) ε hε
  intro δ hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
  calc
    n ^ (1 - δ) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    _ ≤ max 0 n := by simpa only [Real.rpow_one] using le_max_right (0 : ℝ) n

-- Two rows of constant positive width cannot have near-quadratic avoidance area.
example : ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, n ^ (2 - ε) ≤ opx n (rows 1)) := by
  intro h
  have hwidth := (rows_iff (fun _ => 1) (fun _ => zero_le_one)).mp h (1 / 2) (by norm_num)
  have hbad : ∀ᶠ n : ℝ in atTop, False := by
    filter_upwards [hwidth, eventually_ge_atTop (2 : ℝ)] with n hpow hn
    have hlt : (1 : ℝ) < n ^ (1 - 1 / 2 : ℝ) := by
      calc
        (1 : ℝ) = 1 ^ (1 - 1 / 2 : ℝ) := (Real.one_rpow _).symm
        _ < n ^ (1 - 1 / 2 : ℝ) :=
          Real.rpow_lt_rpow zero_le_one (by linarith) (by norm_num)
    exact hlt.not_ge hpow
  exact hbad.exists.choose_spec

end MathlibExtTest.Combinatorics.ContinuousTuranOpxTwoRowGrowingIff
