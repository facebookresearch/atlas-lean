/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.SessionTypes.Multiparty.LabelledLocalTypes

/-!
# Tests for labelled multiparty local types

Scope and guarding in payloads and continuations, including an infinite choice.
-/

set_option autoImplicit false

namespace Cslib.SessionTypes.LabelledLocalTypesTests

open LabelledLocalType

private abbrev T := LabelledLocalType ℕ Bool ℕ

/-- A variable alone is open. An immediate binder closes it but does not guard it. -/
example : ¬ (var 0 : T).ClosedAt 0 ∧ (mu (var 0) : T).ClosedAt 0 ∧
    ¬ (mu (var 0) : T).GuardedAt 0 := by
  simp [ClosedAt, GuardedAt]

/-- Every natural number can label a send. A session payload can refer to the binder
surrounding the choice, as can the continuation under one further binder. -/
example : WellFormed (P := ℕ) (B := Bool) (L := ℕ)
    (.mu (.choice true 2 Set.univ Set.univ_nonempty
      (fun _ => .session (.var 0)) (fun _ => .mu (.var 1)))) := by
  simp [WellFormed, ClosedAt, GuardedAt, Payload.ClosedAt, Payload.GuardedAt]

/-- Receiving also guards both a recursive payload and a recursive continuation. -/
example : WellFormed (P := ℕ) (B := Bool) (L := ℕ)
    (.mu (.choice false 1 {3} (Set.singleton_nonempty 3)
      (fun _ => .session (.var 0)) (fun _ => .var 0))) := by
  simp [WellFormed, ClosedAt, GuardedAt, Payload.ClosedAt, Payload.GuardedAt]

/-- A new binder in the continuation shadows the guarded one. -/
example : ¬ WellFormed (P := ℕ) (B := Bool) (L := ℕ)
    (.mu (.choice false 1 {3} (Set.singleton_nonempty 3)
      (fun _ => .basic true) (fun _ => .mu (.var 0)))) := by
  simp [WellFormed, ClosedAt, GuardedAt, Payload.ClosedAt, Payload.GuardedAt]

/-- A free variable confined to a session payload still prevents closedness. -/
example : ¬ ClosedAt (P := ℕ) (B := Bool) (L := ℕ) 0
    (.choice true 2 {4} (Set.singleton_nonempty 4)
      (fun _ => .session (.var 0)) (fun _ => .end)) := by
  simp [ClosedAt, Payload.ClosedAt]

/-- A binder inside the payload needs a choice of its own. -/
example : ¬ GuardedAt (P := ℕ) (B := Bool) (L := ℕ) 0
    (.choice false 2 {4} (Set.singleton_nonempty 4)
      (fun _ => .session (.mu (.var 0))) (fun _ => .end)) := by
  simp [GuardedAt, Payload.GuardedAt]

/-- A loop sending a basic payload passes the checks in both representations. -/
example : WellFormed (P := ℕ) (B := Bool) (L := ℕ)
    (ofActions (.mu (.act (true, 2, 7, false) (.var 0)))) := by
  rw [wellFormed_ofActions_iff]
  decide

end Cslib.SessionTypes.LabelledLocalTypesTests
