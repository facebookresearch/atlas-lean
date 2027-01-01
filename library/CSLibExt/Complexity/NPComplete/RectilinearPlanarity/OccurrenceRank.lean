/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ExactTwo
import Mathlib.Data.List.Count

/-!
# Columns for variable occurrences

Rank each name by the number of strictly smaller occurrences.
Repeated names always use one column, and gaps in the ranks
just leave unused columns. No range up to an input name is needed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- The four variable names of a gate, in slot order. -/
def names (g : Gate) := [g.1.1, g.2.1.1, g.2.2.1.1, g.2.2.2.1]

/-- Column of a name in a list of occurrences, counting repetitions
of strictly smaller names. -/
def column (l : List ℕ) (x : ℕ) := (l.filter fun t => decide (t < x)).length

/-- Change each name to its column in the given occurrence list. -/
def indexed (l : List ℕ) (g : Gate) : Gate :=
  ((column l g.1.1, g.1.2), (column l g.2.1.1, g.2.1.2),
    (column l g.2.2.1.1, g.2.2.1.2), (column l g.2.2.2.1, g.2.2.2.2))

/-- Assign columns using all the occurrences in the gate list. -/
def packGates (gs : List Gate) := gs.map (indexed (gs.flatMap names))

/-- Every gate uses only names strictly below the column count. -/
def Bounded (c : ℕ) (gs : List Gate) := ∀ g ∈ gs, ∀ j ∈ names g, j < c

/-- Each occurring name has a column strictly below the list length,
by `List.countP_lt_length_iff`. -/
theorem column_lt {l : List ℕ} {x : ℕ} (hx : x ∈ l) : column l x < l.length := by
  rw [column, ← List.countP_eq_length_filter, List.countP_lt_length_iff]
  exact ⟨x,hx,by simp⟩

/-- The column index is strictly increasing on occurring names. -/
theorem column_strict (l : List ℕ) : StrictMonoOn (column l) {x | x ∈ l} := by
  intro x hx y _ h
  let s := l.filter fun t => decide (t < y)
  have e : column l x = s.countP (fun t => decide (t < x)) := by
    rw [column, List.countP_eq_length_filter]
    unfold s
    rw [List.filter_filter]
    congr 2
    funext t
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [e]
  exact List.countP_lt_length_iff.mpr ⟨x, List.mem_filter.mpr ⟨hx,decide_eq_true h⟩, by simp⟩

/-- The total number of occurrences bounds all names after packing. -/
theorem packGates_bounded (gs : List Gate) :
    Bounded (gs.flatMap names).length (packGates gs) := by
  intro g hg j hj
  obtain ⟨g,hmem,rfl⟩ := List.mem_map.mp hg
  have ht : names (indexed (gs.flatMap names) g) =
      (names g).map (column (gs.flatMap names)) := rfl
  rw [ht] at hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
  exact column_lt (List.mem_flatMap.mpr ⟨_, hmem, hx⟩)

/-- Changing names to their occurrence ranks preserves and reflects
existence of a common gate assignment. -/
theorem packGates_iff (gs : List Gate) : Soluble (packGates gs) ↔ Soluble gs := by
  let l := gs.flatMap names
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a ∘ column l, fun g hg => ha (indexed l g) (List.mem_map_of_mem hg)⟩
  · rintro ⟨a,ha⟩
    have aux (j : ℕ) : ∃ b, ∀ x ∈ l, column l x = j → b = a x := by
      by_cases h : ∃ x ∈ l, column l x = j
      · obtain ⟨x,hx,rfl⟩ := h
        exact ⟨a x, fun y hy e => congrArg a ((column_strict l).injOn hx hy e.symm)⟩
      · exact ⟨false, fun x hx he => (h ⟨x,hx,he⟩).elim⟩
    choose b hb using aux
    refine ⟨b, ?_⟩
    intro g hg
    obtain ⟨g,hmem,rfl⟩ := List.mem_map.mp hg
    have hv (x) (hx : x ∈ names g) : b (column l x) = a x :=
      hb _ x (List.mem_flatMap.mpr ⟨_,hmem,hx⟩) rfl
    change Gate.holds (indexed l g) b
    simp only [Gate.holds, indexed, signal, hv _ (show g.1.1 ∈ names g by simp [names]),
      hv _ (show g.2.1.1 ∈ names g by simp [names]),
      hv _ (show g.2.2.1.1 ∈ names g by simp [names]),
      hv _ (show g.2.2.2.1 ∈ names g by simp [names])]
    exact ha g hmem

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
