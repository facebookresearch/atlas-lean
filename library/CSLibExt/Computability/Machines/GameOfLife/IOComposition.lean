/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.IO

/-!
# Composition of arbitrarily many Game of Life interfaces

Pairwise disjoint component areas prevent both interference during ordinary evolution
and accidental deletion or checking of another component's cells.

## References

* [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
  `io_step_compose_bigunion` and
  `run_compose_bigunion`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife

/-- Union all fields of an indexed family of interfaces. The index type may be infinite. -/
def Modifier.iUnion {ι : Type*} (m : ι → Modifier) : Modifier where
  area := ⋃ i, (m i).area
  deletions := ⋃ i, (m i).deletions
  insertions := ⋃ i, (m i).insertions
  assertArea := ⋃ i, (m i).assertArea
  assertContent := ⋃ i, (m i).assertContent

/-- Well-formedness is preserved by unions of interfaces. -/
theorem Modifier.wellFormed_iUnion {ι : Type*} {m : ι → Modifier}
    (h : ∀ i, (m i).WellFormed) : (Modifier.iUnion m).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · exact Set.iUnion_mono fun i => (h i).1
  · exact Set.iUnion_mono fun i => (h i).2.1
  · exact Set.iUnion_mono fun i => (h i).2.2

/-- One simultaneous update of any family of independent checked interfaces.

Source: [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
`io_step_compose_bigunion`][myreenCarneiro2025GolFormalization]. -/
theorem ioStep_iUnion {ι : Type*} {m : ι → Modifier} {s t : ι → State}
    (hd : ∀ i j, i ≠ j → Disjoint (m i).area (m j).area)
    (hw : ∀ i, (m i).WellFormed) (hr : ∀ i, ioStep (m i) (s i) (t i)) :
    ioStep (Modifier.iUnion m) (⋃ i, s i) (⋃ i, t i) := by
  have harea : ∀ i, step (s i) ⊆ (m i).area :=
    fun i => (step_subset_influence (s i)).trans (hr i).1
  have hcross : ∀ i j, i ≠ j → Disjoint (step (s i)) (m j).area := by
    intro i j hij
    exact (hd i j hij).mono (harea i) (Set.Subset.refl _)
  have hs : step (⋃ i, s i) = ⋃ i, step (s i) := by
    apply step_iUnion_of_pairwise_disjoint_influence
    intro i j hij
    exact (hd i j hij).mono (hr i).1 (hr j).1
  refine ⟨?_, ?_, ?_⟩
  · rw [influence_iUnion]
    exact Set.iUnion_mono fun i => (hr i).1
  · change step (⋃ i, s i) ∩ (⋃ i, (m i).assertArea) = ⋃ i, (m i).assertContent
    rw [hs]
    ext p
    constructor
    · rintro ⟨hp, ha⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      have he : i = j := by
        by_contra hij
        exact Set.disjoint_left.mp (hcross i j hij) hi ((hw j).2.1 hj)
      subst j
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [← (hr i).2.1]
      exact ⟨hi, hj⟩
    · intro hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      rw [← (hr i).2.1] at hi
      exact ⟨Set.mem_iUnion.mpr ⟨i, hi.1⟩, Set.mem_iUnion.mpr ⟨i, hi.2⟩⟩
  · change (⋃ i, t i) = (⋃ i, (m i).insertions) ∪
      (step (⋃ i, s i) \ ⋃ i, (m i).deletions)
    rw [hs]
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      rw [(hr i).2.2] at hi
      rcases hi with hi | ⟨hi, hdel⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
      · refine Or.inr ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, ?_⟩
        intro hpdel
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpdel
        by_cases he : i = j
        · subst j
          exact hdel hj
        · exact Set.disjoint_left.mp (hcross i j he) hi ((hw j).1 hj)
    · rintro (hp | ⟨hp, hdel⟩)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        apply Set.mem_iUnion.mpr
        refine ⟨i, ?_⟩
        rw [(hr i).2.2]
        exact Or.inl hi
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        apply Set.mem_iUnion.mpr
        refine ⟨i, ?_⟩
        rw [(hr i).2.2]
        exact Or.inr ⟨hi, fun h => hdel (Set.mem_iUnion.mpr ⟨i, h⟩)⟩

/-- Independent finite executions compose, with no finiteness assumption on the family. -/
theorem ioSteps_iUnion {ι : Type*} {c : ι → Modifiers}
    (hd : ∀ n i j, i ≠ j → Disjoint (c i n).area (c j n).area)
    (hw : ∀ n i, (c i n).WellFormed) (k : ℕ) {n : ℕ} {s t : ι → State}
    (hr : ∀ i, ioSteps k (c i) n (s i) (t i)) :
    ioSteps k (fun n => Modifier.iUnion (fun i => c i n)) n (⋃ i, s i) (⋃ i, t i) := by
  classical
  induction k generalizing n s with
  | zero =>
    exact congrArg (fun s : ι → State => ⋃ i, s i) (funext hr)
  | succ k ih =>
    choose u hu hut using hr
    exact ⟨⋃ i, u i, ioStep_iUnion (hd n) (hw n) hu, ih hut⟩

/-- Infinitely many independent interfaces compose into a run on their union.

Source: [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
`run_compose_bigunion`][myreenCarneiro2025GolFormalization]. -/
theorem Run.iUnion {ι : Type*} {c : ι → Modifiers} {s : ι → State}
    (hd : ∀ n i j, i ≠ j → Disjoint (c i n).area (c j n).area)
    (hw : ∀ n i, (c i n).WellFormed) (hr : ∀ i, Run (c i) (s i)) :
    Run (fun n => Modifier.iUnion (fun i => c i n)) (⋃ i, s i) := by
  classical
  intro k
  choose t ht using fun i => hr i k
  exact ⟨⋃ i, t i, ioSteps_iUnion hd hw k ht⟩

end Cslib.Computability.GameOfLife
