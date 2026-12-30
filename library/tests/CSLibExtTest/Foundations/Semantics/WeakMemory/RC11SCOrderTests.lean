/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.WeakMemory.RC11SCOrder

namespace Cslib.Semantics.WeakMemory.RC11

open Relation

-- After initialization, the only thread writes twice in SC mode, in modification order.
private abbrev writes : Execution (Fin 1) Bool false 3 where
  lab e := if e = 0 then .write .na 0 false else .write .sc 0 true
  legal := by decide
  init _ := 0
  init_lab := by decide
  sb := (· < ·)
  sb_irrefl := by decide
  sb_trans := by decide
  init_sb := by decide
  rmw _ _ := False
  rmw_spec := fun _ _ h => h.elim
  rf _ _ := False
  rf_spec := fun _ _ h => h.elim
  rf_unique := fun _ _ _ h => h.elim
  mo := (· < ·)
  mo_spec := by unfold Label.SameLoc; decide
  mo_irrefl := by decide
  mo_trans := by decide
  mo_total := fun _ _ _ _ _ h => lt_or_gt_of_ne h

example : Acyclic writes.psc := by
  have noFence : ∀ a b, ¬writes.scFences a b := by
    unfold Execution.scFences Execution.guardRel
    decide
  have hb : writes.hb ≤ (· < ·) := by
    apply transGen_minimal
    rintro a b (sb | ⟨_, _, _, _, _, _, _, rf, _⟩)
    · exact sb
    · exact rf.elim
  apply writes.acyclic_psc_iff_exists_scOrder.mpr
  refine ⟨(· < ·), inferInstance, ?_⟩
  rintro a b (⟨i, hi, j, mid, hj⟩ | ⟨_, h, _⟩)
  · rcases hi with ⟨rfl, _⟩ | ⟨_, h, _⟩
    · rcases hj with ⟨rfl, _⟩ | ⟨_, _, h⟩
      · rcases mid with (((s | ⟨_, l, _, p, r⟩) | ⟨p, _⟩) | m) | ⟨_, rf, _⟩
        · exact s
        · exact show a.val < b.val from lt_trans l.1 (lt_trans (hb _ _ p) r.1)
        · exact hb _ _ p
        · exact m
        · exact rf.elim
      · exact (noFence _ _ h).elim
    · exact (noFence _ _ h).elim
  · exact (noFence _ _ h).elim

-- The execution with just one SC event passes the composite test but has no extension.
example : ∃ H : Execution (Fin 1) Bool false 4,
    (∃ S, IsStrictTotalOrder H.SCEvent S ∧ Std.Irrefl (Comp S H.pscOnSC)) ∧
    ¬ ∃ S, IsStrictTotalOrder H.SCEvent S ∧ H.pscOnSC ≤ S := by
  obtain ⟨H, _, _, _, _, _, _, _, _, _, h, total, comp⟩ :=
    Execution.exists_pscF_loop_with_irrefl_comp
  exact ⟨H, ⟨_, total, comp⟩, mt H.acyclic_psc_iff_exists_scOrder.mpr h⟩

end Cslib.Semantics.WeakMemory.RC11
