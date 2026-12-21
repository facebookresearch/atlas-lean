/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ClockMiddleSpanReversal
import Mathlib.Tactic

open InformationTheory Set

-- At one common observed span, the races with m=4 and m=5 rank the two marks oppositely.
example : let M:=fun (m : ℕ) (u : ℝ)=>3*(1-(u^m)^2)*(u^(2*m-1)+(u^m)^3)
    let F:=fun (m : ℕ) (u : ℝ)=>2*(1-(u^m)^3)*(u^(2*m-1)+(u^m)^2)
    ∃ u∈Ioo (0:ℝ) 1,F 4 u<M 4 u ∧ M 5 u<F 5 u := by
  intro M F; obtain ⟨c,anti,ranks⟩:=clock_middle_span_reversal
  let u:=(c 1+c 0)/2; have h:=anti (by decide : 0<1)
  have lo : c 1<u := by dsimp [u]; linarith
  have hi : u<c 0 := by dsimp [u]; linarith
  have hu : u∈Ioo (0:ℝ) 1 := ⟨by linarith [(ranks 1).1.1],hi.trans (ranks 0).1.2⟩
  exact ⟨u,hu,((ranks 0).2 u hu).2.2.mpr hi,((ranks 1).2 u hu).2.1.mpr lo⟩
