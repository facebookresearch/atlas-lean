/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.HeapGraph
public import Mathlib.Data.Set.Card

/-!
# Reference counting and cyclic garbage

Between program updates, start with all cells of a finite heap and repeatedly remove a cell of
count zero. Counts are computed from the current set of remaining cells, rather than stored
separately. Removing a cell thus decrements each successor's count by one. The order of removals
is arbitrary: safety and the persistence of garbage cycles hold at every intermediate state.
-/

@[expose] public section

namespace Cslib.GarbageCollection

open Cslib.IMP Relation

variable {Addr : Type*} (H : HeapGraph Addr)

local notation "Cell" => {a // a ∈ H.cells}

open scoped Classical in
/-- **Reference count.** Count one external reference if `v` is a root of `H`, and one pointer
for each cell in the remaining set `s` that points to `v`, including `v` itself for a self-loop. -/
noncomputable def referenceCount (s : Set Cell) (v : Cell) : ℕ :=
  (if v ∈ H.roots then 1 else 0) + {u ∈ s | H.graph.Adj u v}.ncard

/-- **One reference-counting step.** Reclaim any remaining cell of count zero and retain all
other cells. Its outgoing pointers no longer contribute to the counts. -/
def ReferenceStep (s t : Set Cell) : Prop :=
  ∃ u ∈ s, referenceCount H s u = 0 ∧ t = s \ {u}

/-- A positive count means exactly that `v` is a root or has a remaining predecessor. -/
theorem referenceCount_pos_iff (s : Set Cell) (v : Cell) :
    0 < referenceCount H s v ↔ v ∈ H.roots ∨ ∃ u ∈ s, H.graph.Adj u v := by
  by_cases hr : v ∈ H.roots
  · simp [referenceCount, hr]
  · rw [referenceCount, ite_eq_right hr, zero_add, Set.ncard_pos (Set.toFinite _), or_iff_right hr]
    rfl

/-- Removing a remaining cell `u` decreases the count of each successor `v` by one. -/
theorem referenceCount_remove_of_adj {s : Set Cell} {u v : Cell} (hu : u ∈ s)
    (huv : H.graph.Adj u v) : referenceCount H (s \ {u}) v + 1 = referenceCount H s v := by
  have heq : {w ∈ s \ {u} | H.graph.Adj w v} = {w ∈ s | H.graph.Adj w v} \ {u} := by
    ext w
    exact and_right_comm
  unfold referenceCount
  rw [heq, Nat.add_assoc, Set.ncard_sdiff_singleton_add_one (show u ∈ {w ∈ s | H.graph.Adj w v}
    from ⟨hu, huv⟩)]

-- A set supported by its own incoming edges and the roots cannot lose a first member.
private theorem persists {s : Set Cell} (run : ReflTransGen (ReferenceStep H) Set.univ s)
    (P : Cell → Prop) (support : ∀ v, P v → v ∈ H.roots ∨ ∃ u, P u ∧ H.graph.Adj u v) :
    ∀ v, P v → v ∈ s ∧ 0 < referenceCount H s v := by
  have pos (t : Set Cell) (incl : ∀ u, P u → u ∈ t) (v : Cell) (hv : P v) :
      0 < referenceCount H t v := by
    rw [referenceCount_pos_iff]
    rcases support v hv with hr | ⟨u, hu, huv⟩
    · exact Or.inl hr
    · exact Or.inr ⟨u, incl u hu, huv⟩
  have saved : ∀ v, P v → v ∈ s := by
    induction run with
    | refl => exact fun v _ => Set.mem_univ v
    | tail _ step ih =>
      obtain ⟨u, _, hz, rfl⟩ := step
      intro v hv
      refine ⟨ih v hv, ?_⟩
      rintro (rfl : v = u)
      exact (pos _ ih v hv).ne' hz
  exact fun v hv => ⟨saved v hv, pos s saved v hv⟩

/-- **Reference counting does not reclaim cyclic garbage.** After any finite sequence of
zero-count removals starting with every cell of a fixed finite heap, every reachable cell remains
and has positive count. So does every unreachable cell on a nonempty directed closed walk,
including a self-loop.

Source: [A. C. Myers, *Memory Management and Garbage Collection*
(Reference counting)][myers2022gc] (not read; unverified).

Source: [P. R. Wilson, *Uniprocessor garbage collection techniques*
(extended version, §§2.1 and 2.1.1)][wilson1992gc] (not read; unverified). -/
theorem reference_counting {s : Set Cell} (run : ReflTransGen (ReferenceStep H) Set.univ s) :
    (∀ v, H.Reachable v → v ∈ s ∧ 0 < referenceCount H s v) ∧
    (∀ v, ¬ H.Reachable v ∧ TransGen H.graph.Adj v v → v ∈ s ∧ 0 < referenceCount H s v) := by
  constructor
  · apply persists H run H.Reachable
    intro v hv
    obtain ⟨r, hr, path⟩ := HeapGraph.reachable_iff.mp hv
    rcases path.cases_tail with rfl | ⟨u, hru, huv⟩
    · exact Or.inl hr
    · exact Or.inr ⟨u, HeapGraph.reachable_iff.mpr ⟨r, hr, hru⟩, huv⟩
  · apply persists H run (fun v => ¬ H.Reachable v ∧ TransGen H.graph.Adj v v)
    rintro v ⟨hv, cycle⟩
    obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp cycle
    refine Or.inr ⟨u, ⟨?_, TransGen.head' huv hvu⟩, huv⟩
    intro hu
    obtain ⟨r, hr, path⟩ := HeapGraph.reachable_iff.mp hu
    exact hv (HeapGraph.reachable_iff.mpr ⟨r, hr, path.tail huv⟩)

end Cslib.GarbageCollection
