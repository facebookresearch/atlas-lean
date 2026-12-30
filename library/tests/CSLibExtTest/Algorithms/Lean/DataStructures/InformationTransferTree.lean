/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.InformationTransferTree

/-! Tests of probe order, adjacent intervals and the tree for a three-operation run. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

private noncomputable def exchange : DynamicPrograms Unit Unit (BitVec 1) 1 1 :=
  (PMF.pure (fun _ ↦ 0 : Memory 1 1),
    fun _ ↦ PMF.pure (.write 0 1 (.pure ())),
    fun _ ↦ PMF.pure (.read 0 fun word ↦ .write 0 0 (.pure word)))

private def ops : List (Unit ⊕ Unit) := [.inl (), .inr ()]

private def update : List (Probe 1) := [.write 0]
private def query : List (Probe 1) := [.read 0, .write 0]

-- The query observes the update before overwriting the cell.
example : runWithHistory exchange ops =
    PMF.pure (Function.update (Function.update (fun _ ↦ 0 : Memory 1 1) 0 1) 0 0,
      [update, query], some (1 : BitVec 1)) := by
  simp [runWithHistory, exchange, ops, Program.run, Program.probeTrace,
    PMF.pure_map, update, query]

example : runOperations exchange ops =
    PMF.pure (Function.update (Function.update (fun _ ↦ 0 : Memory 1 1) 0 1) 0 0,
      3, some (1 : BitVec 1)) := by
  rw [← runWithHistory_map]
  simp [runWithHistory, exchange, ops, Program.run, Program.probeTrace, PMF.pure_map]

example : 0 ∈ informationTransfer [update] [query] :=
  ⟨by simp [update], [], [.write 0], rfl, by simp⟩

-- The same two accesses in the opposite order invalidate the left write.
example : 0 ∉ informationTransfer [update] [[.write 0, .read 0]] := by
  rintro ⟨_, _ | ⟨p, ps⟩, s, h, hn⟩
  · cases h
  · have hp : Probe.write 0 = p := (List.cons.inj h).1
    exact hn (List.mem_cons.mpr (.inl hp))

-- Only the last write before the read matters, even if a different cell was written later.
example : (0 : Fin 2) ∈ informationTransfer [[.write 0, .write 0]] [[.write 1, .read 0]] :=
  (mem_informationTransfer_iff _ _ _).2
    ⟨[.write 0], [], [.write 1], [], rfl, rfl, by simp⟩

example : 0 ∈ informationTransferAt [[], update, query] 2 2 3 :=
  ⟨by decide, by decide, by decide, by decide, by simp [update], [], [.write 0], rfl, by simp⟩

-- The write before time 2 and the read after time 3 are outside both intervals.
example : 0 ∉ informationTransferAt [update, [], [], query] 2 2 3 := by
  simp [informationTransferAt, informationTransfer, update, query]

example : IsInformationTransferTree [update, [], query]
    (.node (informationTransfer [update, []] [query])
      (.node (informationTransfer [update] [[]]) .nil .nil) .nil) :=
  .fork (.fork (.leaf update) (.leaf []) (by decide) (by decide)) (.leaf query)
    (by decide) (by decide)

example : ¬ ∃ t, IsInformationTransferTree ([] : ProbeHistory 1) t := by
  simp [exists_informationTransferTree_iff]

end Cslib.Algorithms.Lean.CellProbe
