/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.LockSharing
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Insert

namespace Cslib.Games.LockSharing

/-! ## Acquisition and release -/

private inductive St | s0 | s1 | s2
  deriving DecidableEq

private inductive Ac | a | b
  deriving DecidableEq

-- `a` acquires the only lock in `s0`, `b` releases it in `s1`.
private def acqRel : Process St Ac Unit where
  uses := Set.univ
  delta
    | .s0, .a => some (.acq (), .s1)
    | .s1, .b => some (.rel (), .s2)
    | _, _ => none
  init := .s0
  delta_mem := fun _ _ _ _ _ _ _ => Set.mem_univ _

private def holding : LocalConfig acqRel := ⟨.s1, {()}, Set.subset_univ _⟩

private def released : LocalConfig acqRel := ⟨.s2, ∅, Set.empty_subset _⟩

-- Acquiring a free lock adds it to the owned locks.
example : LocalStep acqRel (initLocalConfig acqRel) holding .a (.acq ()) := by
  refine ⟨.s1, rfl, rfl, ?_⟩
  simp [acqRel, initLocalConfig, holding]

-- Releasing an owned lock removes it.
example : LocalStep acqRel holding released .b (.rel ()) := by
  refine ⟨.s2, rfl, rfl, ?_⟩
  simp [acqRel, holding, released]

-- A process that already owns the lock cannot acquire it again: it blocks.
example (c' : LocalConfig acqRel) :
    ¬ LocalStep acqRel ⟨.s0, {()}, Set.subset_univ _⟩ c' .a (.acq ()) := by
  rintro ⟨_, _, _, _, hnot, _⟩
  exact hnot rfl

-- Nor can it release a lock it does not own.
example (c' : LocalConfig acqRel) :
    ¬ LocalStep acqRel ⟨.s1, ∅, Set.empty_subset _⟩ c' .b (.rel ()) := by
  rintro ⟨_, _, _, _, hmem, _⟩
  exact hmem

/-! ## A lock owned by one process blocks another's acquisition -/

private def twoProcs : LockSharingSystem Bool Unit (fun _ => St) (fun _ => Ac) where
  proc := fun _ => acqRel
  control := fun _ _ => True
  locks_cover := fun _ => ⟨true, Set.mem_univ _⟩

-- Process `true` holds the lock; process `false` is in its initial configuration.
private def trueHolds : GlobalConfig twoProcs where
  configs
    | true => holding
    | false => initLocalConfig acqRel
  disjoint := by
    intro p q hpq
    cases p <;> cases q <;> simp_all [holding, initLocalConfig]

example (G' : GlobalConfig twoProcs) : ¬ GlobalStep twoProcs trueHolds G' false .a (.acq ()) := by
  rintro ⟨⟨_, _, _, _, _, hheld⟩, hother⟩
  have hd := G'.disjoint false true (by decide)
  rw [hother true (by decide)] at hd
  have hmem : () ∈ (G'.configs false).held := by
    rw [hheld]
    exact Set.mem_insert _ _
  exact Set.disjoint_left.mp hd hmem (by simp [trueHolds, holding])

-- Process `false` may still acquire the lock once process `true` has released it.
example : GlobalStep twoProcs
    { configs := fun p => match p with
        | true => released
        | false => initLocalConfig acqRel
      disjoint := by
        intro p q hpq
        cases p <;> cases q <;> simp_all [released, initLocalConfig] }
    { configs := fun p => match p with
        | true => released
        | false => holding
      disjoint := by
        intro p q hpq
        cases p <;> cases q <;> simp_all [released, holding] }
    false .a (.acq ()) := by
  refine ⟨⟨.s1, rfl, rfl, ?_⟩, ?_⟩
  · simp [twoProcs, acqRel, initLocalConfig, holding]
  · intro q hq
    cases q
    · exact absurd rfl hq
    · rfl

/-! ## A permitted next action after a run that does not respect the strategy -/

private inductive Ab | a | b
  deriving DecidableEq

-- One process with two controllable no-op self-loops and no locks.
private def loops : Process Unit Ab Empty where
  uses := ∅
  delta := fun _ _ => some (.nop, ())
  init := ()
  delta_mem := fun _ _ _ _ _ t _ => t.elim

private def oneProc : LockSharingSystem Unit Empty (fun _ => Unit) (fun _ => Ab) where
  proc := fun _ => loops
  control := fun _ _ => True
  locks_cover := fun t => t.elim

private theorem possible (c : LocalConfig loops) (x : Ab) : PossibleAfter loops c x :=
  ⟨.nop, c, (), rfl, rfl, rfl⟩

-- The strategy allows only `b`, after every local run.
private def onlyB : ControlStrategy oneProc := fun _ =>
  { act := fun _ => {Ab.b}
    mem_possible := fun x y _ => possible x.1 y
    uncont_mem := fun _ _ h _ => absurd trivial h }

private theorem stay (x : Ab) :
    GlobalStep oneProc (initGlobalConfig oneProc) (initGlobalConfig oneProc) () x .nop :=
  ⟨⟨(), rfl, rfl, rfl⟩, fun q hq => absurd (Subsingleton.elim q ()) hq⟩

-- The run that plays `a` once.
private def playA : GlobalRun oneProc (initGlobalConfig oneProc) :=
  .cons .nil () .a .nop (stay .a)

-- After `playA`, the action `b` is enabled and permitted, so the run does not lead to a deadlock,
example : ¬ LeadsToDeadlock oneProc onlyB playA :=
  fun h => h ⟨(), .b, .nop, initGlobalConfig oneProc, stay .b, rfl⟩

-- although no extension of `playA` respects the strategy: its first action was forbidden.
example : ¬ Respects oneProc onlyB _ playA := by
  intro h
  cases h with
  | cons _ hmem => exact absurd hmem (by simp [onlyB])

end Cslib.Games.LockSharing
