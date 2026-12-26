/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.IC3FrameInvariants
import Mathlib.Data.Fintype.Basic

/-!
# Tests for frame invariants of IC3

These finite-state examples apply `Cslib.LTS.ic3_frameInvariants_preservation_convergence`
to both counterexample checks, strengthening and propagation that remove states, adding a frame,
and convergence with a reachable noninitial state. The frame and rule hypotheses are proved
from the unfolding lemmas `Cslib.LTS.ic3FramesInv_iff`, `Cslib.LTS.ic3Strengthen_iff`,
`Cslib.LTS.ic3Propagate_iff`, and `Cslib.LTS.ic3NewFrame_iff`.

## Main results

`CSLibExtTest.ComputerScience.IC3FrameInvariants.initial_counterexample` checks the
length-zero branch, the next example checks the length-one branch, and the remaining examples
derive rule and convergence corollaries.

Source: A. R. Bradley, *SAT-based model checking without unrolling*, VMCAI 2011, LNCS 6538,
Springer, 2011, §4 and §6 (Listing 1.1, assertion A), for finite propositional transition
systems whose rules add clauses and which test clause-set equality of adjacent frames; the
statement here allows any set of states `c` and equality of frames as sets.
-/

public section

namespace CSLibExtTest.ComputerScience.IC3FrameInvariants

private abbrev system : Cslib.LTS (Fin 4) Unit where
  Tr s _ t := (s.val = 0 ∧ t.val = 1) ∨ (s.val = 1 ∧ t.val = 1) ∨
    (s.val = 2 ∧ t.val = 3)

private instance (s : Fin 4) (a : Unit) (t : Fin 4) : Decidable (system.Tr s a t) := by
  change Decidable ((s.val = 0 ∧ t.val = 1) ∨ (s.val = 1 ∧ t.val = 1) ∨
    (s.val = 2 ∧ t.val = 3))
  infer_instance

private abbrev initial : Set (Fin 4) := {s | s.val = 0}

private abbrev safe : Set (Fin 4) := {s | s.val ≤ 2}

private abbrev core : Set (Fin 4) := {s | s.val ≤ 1}

private abbrev frames (j : ℕ) : Set (Fin 4) :=
  if j = 0 then initial else if j < 3 then core else safe

private abbrev strengthened (j : ℕ) : Set (Fin 4) :=
  if j = 0 then initial else if j ≤ 3 then core else safe

private abbrev wide (j : ℕ) : Set (Fin 4) :=
  if j = 0 then initial else if j = 1 then safe else Set.univ

private abbrev propagated (j : ℕ) : Set (Fin 4) :=
  if j = 1 then core else wide j

private abbrev extended (j : ℕ) : Set (Fin 4) :=
  if j = 3 then safe else frames j

private theorem rules (k : ℕ) (F : ℕ → Set (Fin 4))
    (hF : system.ic3FramesInv initial safe k F) :
    (∀ F', system.ic3Strengthen initial safe k F F' →
      system.ic3FramesInv initial safe k F') ∧
    (∀ F', system.ic3Propagate k F F' → system.ic3FramesInv initial safe k F') ∧
    (∀ F', system.ic3NewFrame safe k F F' → system.ic3FramesInv initial safe (k + 1) F') ∧
    (∀ i, i < k → F i = F (i + 1) →
      system.InductiveFrom initial (F i) ∧ F i ⊆ safe ∧ system.reachableFrom initial ⊆ safe) := by
  have h := system.ic3_frameInvariants_preservation_convergence initial safe k F
  have hchecks := (h.resolve_left (by decide)).resolve_left (by decide)
  exact hchecks.2.2 hF

/-- `CSLibExtTest.ComputerScience.IC3FrameInvariants.initial_counterexample` exercises
the length-zero branch with a terminal unsafe initial state. -/
public theorem initial_counterexample : ∃ s : Fin 4, s.val = 3 ∧ ¬s.val ≤ 2 := by
  have h := system.ic3_frameInvariants_preservation_convergence
    {s | s.val = 3} safe 3 frames
  rcases h with h | h | h
  · exact h
  · exact False.elim ((by decide : ¬ ∃ s a t,
      s ∈ ({s : Fin 4 | s.val = 3} : Set (Fin 4)) ∧ system.Tr s a t ∧ t ∉ safe) h)
  · exact False.elim ((by
      change ¬ ∀ s : Fin 4, s.val = 3 → s.val ≤ 2
      decide : ¬ ({s : Fin 4 | s.val = 3} : Set (Fin 4)) ⊆ safe) h.1)

example : ∃ s a t, s ∈ ({s : Fin 4 | s.val = 2} : Set (Fin 4)) ∧
    system.Tr s a t ∧ t ∉ safe := by
  have h := system.ic3_frameInvariants_preservation_convergence
    {s | s.val = 2} safe 3 frames
  rcases h with h | h | h
  · exact False.elim ((by decide : ¬ ∃ s,
      s ∈ ({s : Fin 4 | s.val = 2} : Set (Fin 4)) ∧ s ∉ safe) h)
  · exact h
  · exact False.elim ((by decide : ¬ ∀ s a t,
      s ∈ ({s : Fin 4 | s.val = 2} : Set (Fin 4)) → system.Tr s a t → t ∈ safe) h.2.1)

private theorem core_subset_safe : core ⊆ safe := by
  intro s hs
  simp [core, safe] at hs ⊢
  omega

private theorem init_subset_core : initial ⊆ core := by
  intro s hs
  simp [initial, core] at hs ⊢
  omega

private theorem frames_inv_3 : system.ic3FramesInv initial safe 3 frames := by
  rw [Cslib.LTS.ic3FramesInv_iff]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · intro s hs
      simp [frames, initial, core] at hs ⊢
      omega
    · intro s hs
      simpa [frames] using hs
    · intro s hs
      simp [frames, core, safe] at hs ⊢
      omega
  · intro i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · intro s hs
      simp [frames, initial, safe] at hs ⊢
      omega
    · intro s hs
      simp [frames, core, safe] at hs ⊢
      omega
    · intro s hs
      simp [frames, core, safe] at hs ⊢
      omega
  · intro i hi s a t hs hst
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · simp [frames, initial, core] at hs ⊢
      rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · simp [frames, core] at hs ⊢
      rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · simp [frames, core, safe] at hs ⊢
      rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem frames_inv_2 : system.ic3FramesInv initial safe 2 frames := by
  rw [Cslib.LTS.ic3FramesInv_iff]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · intro s hs
      simp [frames, initial, core] at hs ⊢
      omega
    · intro s hs
      simpa [frames] using hs
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · intro s hs
      simp [frames, initial, safe] at hs ⊢
      omega
    · intro s hs
      simp [frames, core, safe] at hs ⊢
      omega
  · intro i hi s a t hs hst
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · simp [frames, initial, core] at hs ⊢
      rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · simp [frames, core] at hs ⊢
      rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem wide_inv_2 : system.ic3FramesInv initial safe 2 wide := by
  rw [Cslib.LTS.ic3FramesInv_iff]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · intro s hs
      simp [wide, initial, safe] at hs ⊢
      omega
    · intro s hs
      simp [wide] at hs ⊢
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · intro s hs
      simp [wide, initial, safe] at hs ⊢
      omega
    · intro s hs
      simpa [wide] using hs
  · intro i hi s a t hs hst
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · simp [wide, initial, safe] at hs ⊢
      rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · simp [wide] at hs ⊢

private theorem strengthen_holds :
    system.ic3Strengthen initial safe 3 frames strengthened := by
  rw [Cslib.LTS.ic3Strengthen_iff]
  refine ⟨3, core, by decide, by decide, ?_, init_subset_core, ?_, ?_, ?_⟩
  · exact ⟨2, (), 3, by simp [frames, safe], by decide, by decide, by decide⟩
  · intro s a t hs hst
    simp [frames, core] at hs ⊢
    rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · intro j hj1 hj2
    have hj3 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj3 with rfl | rfl | rfl
    · simp [strengthened, frames]
    · simp [strengthened, frames]
    · have h : safe ∩ core = core := Set.inter_eq_right.mpr core_subset_safe
      simp [strengthened, frames, h]
  · intro j hj
    by_cases h0 : j = 0
    · subst h0
      simp [strengthened, frames]
    · have hj3 : 3 < j := by omega
      simp [strengthened, frames, h0, Nat.not_lt.mpr (by omega : 3 ≤ j),
        Nat.not_le.mpr hj3]

private theorem propagate_holds : system.ic3Propagate 2 wide propagated := by
  rw [Cslib.LTS.ic3Propagate_iff]
  refine ⟨0, core, by decide, init_subset_core, ?_, ?_, ?_⟩
  · intro s a t hs hst
    simp [wide, initial, core] at hs ⊢
    rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have h : safe ∩ core = core := Set.inter_eq_right.mpr core_subset_safe
    simp [propagated, wide, h]
  · intro j hj
    have hj1 : j ≠ 1 := hj
    simp [propagated, hj1]

private theorem newFrame_holds : system.ic3NewFrame safe 2 frames extended := by
  rw [Cslib.LTS.ic3NewFrame_iff]
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro s hs
    simp [frames, core, safe] at hs ⊢
    omega
  · intro s a t hs hst
    simp [frames, core, safe] at hs ⊢
    rcases hst with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · intro j hj
    have hj3 : j ≠ 3 := by omega
    simp [extended, hj3]

example :
    system.ic3FramesInv initial safe 3 strengthened ∧
    (2 : Fin 4) ∈ frames 3 ∧ (2 : Fin 4) ∉ strengthened 3 ∧
    system.reachableFrom initial ⊆ safe := by
  have hnew := (rules 3 frames frames_inv_3).1 strengthened strengthen_holds
  have hconverged := (rules 3 strengthened hnew).2.2.2 1 (by decide) rfl
  exact ⟨hnew, by simp [frames, safe], by simp [strengthened, core], hconverged.2.2⟩

example :
    system.ic3FramesInv initial safe 2 propagated ∧
    (2 : Fin 4) ∈ wide 1 ∧ (2 : Fin 4) ∉ propagated 1 ∧
    (3 : Fin 4) ∈ propagated 2 := by
  exact ⟨(rules 2 wide wide_inv_2).2.1 propagated propagate_holds,
    by simp [wide, safe], by simp [propagated, core], by simp [propagated, wide]⟩

example :
    system.ic3FramesInv initial safe 3 extended ∧
    (2 : Fin 4) ∉ frames 2 ∧ (2 : Fin 4) ∈ extended 3 ∧
    system.InductiveFrom initial (extended 1) ∧ system.reachableFrom initial ⊆ safe := by
  have hnew := (rules 2 frames frames_inv_2).2.2.1 extended newFrame_holds
  have hconverged := (rules 3 extended hnew).2.2.2 1 (by decide) rfl
  exact ⟨hnew, by simp [frames, core], by simp [extended, safe],
    hconverged.1, hconverged.2.2⟩

example :
    system.InductiveFrom initial (frames 1) ∧ frames 1 ⊆ safe ∧
    system.reachableFrom initial ⊆ safe ∧
    (1 : Fin 4) ∈ system.reachableFrom initial ∧ (1 : Fin 4) ∉ initial := by
  have h := (rules 3 frames frames_inv_3).2.2.2 1 (by decide) rfl
  refine ⟨h.1, h.2.1, h.2.2, ?_, by decide⟩
  exact ⟨0, by decide, [()], Cslib.LTS.MTr.single system (by decide)⟩

end CSLibExtTest.ComputerScience.IC3FrameInvariants
