/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.RoundCake
import MathlibExtTest.GameTheory.FairDivision.CutAndChoose
import Mathlib.Tactic

/-! # Tests of rotating thirds, a nontrivial first stop, and an angular valuation with a gap -/

open Set
open MathlibExt.GameTheory.FairDivision.RoundCake
open MathlibExtTest.GameTheory.FairDivision.CutAndChoose (rightHalf rightHalf_eval_zero_half)

namespace MathlibExtTest.RoundCake

private def uniformValue : Value := ⟨id, continuous_id, monotone_id, rfl, fun _ => rfl⟩

-- Initially the lengths are (1/6, 1/3, 1/2). The knives move at different speeds,
-- completing their prescribed cyclic shift together at time one.
private noncomputable def angles : Fin 3 → ℝ → ℝ :=
  ![fun t => t / 6, fun t => 1/6 + t/3, fun t => 1/2 + t/2]

private noncomputable def turn : Motion where
  angle := angles
  cont j := by fin_cases j <;> simp [angles] <;> fun_prop
  mono j := by intro x y h; fin_cases j <;> norm_num [angles] <;> linarith
  order t ht := by
    norm_num [angles]
    exact ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.2]⟩
  end0 := by norm_num [angles]
  end1 := by norm_num [angles]
  end2 := by norm_num [angles]
  together t _ i j h := by
    have eq : t = 1 := by fin_cases i <;> norm_num [angles] at h <;> linarith
    rw [eq]

-- The earliest safe stop is 1/3 rather than the initial or final position. Pieces 1 and 2
-- tie for the top then, not just any two pieces.
example : IsLeast {t ∈ Icc (0 : ℝ) 1 | SafeSecond (values uniformValue turn t)} (1 / 3) := by
  have safe : SafeSecond (values uniformValue turn (1/3)) := by
    intro c
    by_cases e : c = 1
    · refine ⟨2, by rw [e]; decide, ?_⟩
      intro j; fin_cases j <;> norm_num [values, uniformValue, turn, angles]
    · refine ⟨1, Ne.symm e, ?_⟩
      intro j; fin_cases j <;> norm_num [values, uniformValue, turn, angles]
  obtain ⟨s, hs, _⟩ := exists_first_safe_stop uniformValue turn
  have mem : (1/3 : ℝ) ∈ {t ∈ Icc (0 : ℝ) 1 | SafeSecond (values uniformValue turn t)} :=
    ⟨by constructor <;> norm_num, safe⟩
  have lb : 1/3 ≤ s := by
    obtain ⟨b, hb, good⟩ := hs.1.2 2
    have h := good 2
    fin_cases b <;> norm_num [values, uniformValue, turn, angles] at h hb <;> linarith
  exact (lb.antisymm (hs.2 mem)) ▸ hs

-- The lifted cut-open measure has a genuine flat half-turn; nevertheless the cutter can
-- keep all three slice values exactly equal throughout the rotation, not just at its ends.
example : (Value.ofCutInterval rightHalf).cum (1/2) = 0 ∧
    ∃ m : Motion, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, values (Value.ofCutInterval rightHalf) m t j = 1/3 := by
  refine ⟨?_, exists_equal_motion _⟩
  change (⌊(1/2 : ℝ)⌋ : ℝ) + rightHalf.eval 0 (Int.fract (1/2 : ℝ)) = 0
  norm_num [Int.fract, rightHalf_eval_zero_half]

end MathlibExtTest.RoundCake
