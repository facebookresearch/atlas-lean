/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StaggeredDecayBankTwin
import Mathlib.Tactic

open InformationTheory Set

-- A pulse with retention 3/4 and offsets -1 and 4 has a physical rival until tick two is read.
example : ∃ t∈Ioo (0:ℝ) 1,∃ G>0,∃ A B : ℝ,
    -1+2=A+G ∧ -1+2*(3/4:ℝ)^6=A+G*t^6 ∧ 4+2*(3/4:ℝ)=B+G*t ∧
    4+2*(3/4:ℝ)^3=B+G*t^3 ∧ -1+2*(3/4:ℝ)^2≠A+G*t^2 := by
  have h:=staggered_decay_bank_twin (3/4) 2 (-1) 4 (by constructor <;> norm_num) (by norm_num)
  obtain ⟨t,ti,ne,G,gp,A,B,fit⟩:=h.1.mpr (by norm_num)
  refine ⟨t,ti,G,gp,A,B,fit.1,fit.2.1,fit.2.2.1,fit.2.2.2,?_⟩
  exact fun extra => ne ((h.2.2 t ti G gp A B fit).mp extra)
