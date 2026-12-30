/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Registers

open Cslib.Decidability Cslib.GroupInterpretation.Machine

variable {G : Type} [Group G]

example (g : Param [] → G) (z : G) (n : ℕ) : Avoid g z n z :=
  avoid_of_halt g (counterEval_dom_iff.mpr ⟨0, Nat.zero_le _⟩) z

example (g : Param [.jz 0 7] → G) (z : G) : Avoid g z 0 z :=
  avoid_of_halt g (counterEval_dom_iff.mpr ⟨1, by decide⟩) z

open Cslib.GroupInterpretation
open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

example (c : Coeff G) : ∃ (H : Type) (_ : Group H), SatisfiesLaws ∅ H ∧
    ∃ (g : Param [.jz 0 0] → H) (z : H), ¬ Avoid g z 0 z := by
  apply countermodel (by simp [SatisfiesLaws]) c
  rintro h
  obtain ⟨t, ht⟩ := counterEval_dom_iff.mp h
  have e : counterExecN [.jz 0 0] t (counterInit [0]) = counterInit [0] := by
    clear ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [counterExecN, Function.iterate_succ_apply', ← counterExecN, ih]
      rfl
  rw [e] at ht
  exact Nat.not_succ_le_zero _ ht
