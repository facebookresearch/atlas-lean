/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.WeakMemory.RC11Outcomes
import Mathlib.Data.Fintype.Fin

/-! # RC11 outcomes on prefixes with and without a race -/

namespace Cslib.Semantics.WeakMemory.RC11.OutcomesTests

open Relation

-- After initialization, events 1 and 2 store false and true. Modification order is fixed,
-- but sequencing orders these two writes only in the linear trace.
private abbrev writes (linear : Bool) : Execution (Fin 1) Bool false 3 where
  lab e := .write .na 0 (decide (e = 2))
  legal := by decide
  init _ := 0
  init_lab := by decide
  sb a b := a < b ∧ (linear = true ∨ a = 0)
  sb_irrefl a h := lt_irrefl a h.1
  sb_trans _ _ _ h k := ⟨h.1.trans k.1, h.2⟩
  init_sb := by cases linear <;> decide
  rmw _ _ := False
  rmw_spec _ _ h := h.elim
  rf _ _ := False
  rf_spec _ _ h := h.elim
  rf_unique _ _ _ h := h.elim
  mo := (· < ·)
  mo_spec _ _ _ := ⟨rfl, rfl, 0, rfl, rfl⟩
  mo_irrefl := lt_irrefl
  mo_trans _ _ _ := lt_trans
  mo_total _ _ _ _ _ := lt_or_gt_of_ne

private theorem sequenced {l : Bool} {a b : Fin 3} (h : (writes l).hb a b) :
    (writes l).sb a b := by
  have step {i j} (e : ((writes l).sb ⊔ (writes l).sw) i j) : (writes l).sb i j :=
    e.elim id fun hw => False.elim (Bool.false_ne_true ((writes l).sw_source hw))
  induction h with
  | single e => exact step e
  | tail _ e ih => exact (writes l).sb_trans _ _ _ ih (step e)

private theorem consistent (l : Bool) : (writes l).Consistent where
  complete _ h := (Bool.false_ne_true h).elim
  coherence := by
    have step {i j} (h : ((writes l).rf ⊔ (writes l).mo ⊔ (writes l).rb) i j) : i < j := by
      rcases h with (h | h) | ⟨_, h, _⟩
      · exact h.elim
      · exact h
      · exact h.elim
    have forward {i j} (h : (writes l).eco i j) : i < j := by
      induction h with
      | single e => exact step e
      | tail _ e ih => exact ih.trans (step e)
    constructor
    rintro i ⟨j, h, back⟩
    have hij : i < j := (sequenced h).1
    cases back with
    | refl => exact lt_irrefl _ hij
    | single e => exact (not_lt_of_ge hij.le) (forward e)
  atomicity _ _ h := h.elim
  sc := by
    constructor
    intro i h
    cases h with
    | single e | tail _ e => cases (writes l).psc_source e
  noThinAir := by
    constructor
    intro i h
    apply (writes l).sb_irrefl i
    apply sequenced
    exact TransGen.mono (fun _ _ e => e.elim Or.inl False.elim) _ _ h

-- No trace is full. In the linear case only totally sequenced traces are generated.
private def prefixes (linear : Bool) : ProgramTraces (Fin 1) Bool false where
  generated t := linear = true → ∀ a b, a ≠ b → t.sb a b ∨ t.sb b a
  full _ := False
  full_generated _ h := h.elim
  prefix_closed := by
    rintro _ _ _ _ ⟨f, inj, _, _, sb, _⟩ gen hl a b ne
    exact (gen hl _ _ (inj.ne ne)).imp (sb a b).mpr (sb b a).mpr
  full_rename _ h := h.elim

private theorem lastWrite (l : Bool) : (writes l).IsOutcome (fun _ => true) := by
  intro x
  exact ⟨2, .na, by rw [Subsingleton.elim x 0]; rfl, by decide +revert⟩

-- The race permits even the constant false outcome, despite the last write of true.
example (O : Fin 1 → Bool) : (prefixes false).IsOutcome O := by
  apply (prefixes false).isOutcome_of_racy (fun h => (Bool.false_ne_true h).elim)
    (consistent false)
  refine ⟨1, 2, ⟨⟨by decide, ⟨0, rfl, rfl⟩, Or.inl rfl⟩, ?_, ?_⟩, Or.inl rfl⟩
  · exact fun h => (by decide : ¬(writes false).sb 1 2) (sequenced h)
  · exact fun h => (by decide : ¬(writes false).sb 2 1) (sequenced h)

private theorem linearGenerated : (prefixes true).generated (writes true).toTrace := by
  intro _ a b ne
  exact (lt_or_gt_of_ne ne).imp (fun h => ⟨h, .inl rfl⟩) (fun h => ⟨h, .inl rfl⟩)

-- The consistent linear trace has an execution outcome even without any full trace.
example : (prefixes true).generated (writes true).toTrace ∧ (writes true).Consistent ∧
    (writes true).IsOutcome (fun _ => true) :=
  ⟨linearGenerated, consistent true, lastWrite true⟩

example (O : Fin 1 → Bool) : ¬(prefixes true).IsOutcome O := by
  rintro (⟨_, _, _, full, _⟩ | ⟨_, _, gen, _, a, b, ⟨⟨ne, _⟩, ab, ba⟩, _⟩)
  · exact full
  · rcases gen rfl a b ne with h | h
    · exact ab (.single (.inl h))
    · exact ba (.single (.inl h))

-- Admitting these same linear traces as full makes the last write a program outcome.
private def completeTraces : ProgramTraces (Fin 1) Bool false where
  generated := (prefixes true).generated
  prefix_closed := (prefixes true).prefix_closed
  full := (prefixes true).generated
  full_generated _ h := h
  full_rename h ht := (prefixes true).prefix_closed _ _ h.symm.isPrefix ht

example : completeTraces.IsOutcome (fun _ => true) :=
  .inl ⟨3, writes true, linearGenerated, linearGenerated, consistent true, lastWrite true⟩

end Cslib.Semantics.WeakMemory.RC11.OutcomesTests
