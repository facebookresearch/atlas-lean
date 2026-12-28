/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoSpinProductPhase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real Set

example (J : ℝ) (pos : 1<J) : ∃ m∈Ioo (0:ℝ) 1,
    binEntropy (1/2)+binEntropy (1/2)<
      binEntropy ((1+m)/2)+binEntropy ((1+m)/2)+J*m*m := by
  obtain ⟨_,super⟩ := two_spin_product_phase J (zero_lt_one.trans pos)
  obtain ⟨m,hm,_,_,best⟩ := super pos
  have win := (best m m).mpr ⟨rfl,abs_of_pos hm.1⟩
  have le := win.2.2 0 (by norm_num) 0 (by norm_num)
  simp only [add_zero,mul_zero] at le
  refine ⟨m,hm,lt_of_le_of_ne le ?_⟩; intro eq
  have zero := (best 0 0).mp ⟨by norm_num,by norm_num,fun x hx y hy => by
    have h := win.2.2 x hx y hy; simpa [eq] using h.trans_eq eq.symm⟩
  simpa using (hm.1.ne' (by simpa using zero.2.symm))
