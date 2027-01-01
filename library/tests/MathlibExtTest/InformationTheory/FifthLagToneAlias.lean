/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FifthLagToneAlias
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open InformationTheory Set

-- Two concrete interior tones admit fixed calibrations matching lag seventeen and differing
-- at lag twenty.
example : let x := (Real.sqrt 5-1)/4; let y := -(Real.sqrt 5+1)/4
    let C := fun z : ℝ => fun n : ℕ => ((fun v : ℝ × ℝ => (v.2,2*z*v.2-v.1))^[n] (1,z)).1
    ∃ a b A B : ℝ,b+a*C x 17=B+A*C y 17 ∧ b+a*C x 20≠B+A*C y 20 := by
  intro x y C; have sq:=Real.sq_sqrt (show 0≤(5:ℝ) by norm_num)
  have sp:=Real.sqrt_pos.mpr (show (0:ℝ)<5 by norm_num)
  have cap : Real.sqrt 5<3 := by nlinarith only [sq,sq_nonneg (Real.sqrt 5-3)]
  have h := fifth_lag_tone_alias x y (by constructor <;> dsimp [x] <;> linarith)
    (by constructor <;> dsimp [y] <;> linarith) (by dsimp [x,y]; linarith)
  obtain ⟨a,b,A,B,fit⟩ := h.1.mpr (by dsimp [x,y]; constructor <;> nlinarith only [sq])
  exact ⟨a,b,A,B,(h.2 a b A B fit 17).mpr (by decide),
    fun e => (h.2 a b A B fit 20).mp e (by decide)⟩
