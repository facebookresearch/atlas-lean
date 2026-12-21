/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.Basic
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Tauto

/-!
# Areas of influence and independent Game of Life components

An influence area consists of the sites whose next values can read a live site. Disjoint
influence areas let one evolve components separately for one step and then take their union.
The indexed
version allows infinitely many components, as required for tiling the integer plane.

## References

* [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*
  (`gol_lemmasScript.sml`, `infl_def`, `infl_compose`,
  `infl_compose_bigunion`)][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife

/-- Sites at which the central site or a Moore neighbour is live.

Source: [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*
(`gol_lemmasScript.sml`, `infl_def`)][myreenCarneiro2025GolFormalization]. -/
def influence (s : State) : State := {p | p ∈ s ∨ ∃ i : Fin 8, p + neighborOffsets i ∈ s}

@[simp] theorem mem_influence {s : State} {p : Point} :
    p ∈ influence s ↔ p ∈ s ∨ ∃ i : Fin 8, p + neighborOffsets i ∈ s := Iff.rfl

theorem not_mem_influence {s : State} {p : Point} :
    p ∉ influence s ↔ p ∉ s ∧ ∀ i : Fin 8, p + neighborOffsets i ∉ s := by
  simp

theorem subset_influence (s : State) : s ⊆ influence s := fun _ h => Or.inl h

/-- Influence is monotone in the set of live sites. -/
theorem influence_mono {s t : State} (h : s ⊆ t) : influence s ⊆ influence t := by
  intro p hp
  rcases hp with hp | ⟨i, hi⟩
  · exact Or.inl (h hp)
  · exact Or.inr ⟨i, h hi⟩

/-- Outside the influence area, a site has no live neighbours. -/
theorem liveNeighbors_eq_zero_of_not_mem_influence {s : State} {p : Point}
    (h : p ∉ influence s) : liveNeighbors s p = 0 := by
  classical
  have hn := (not_mem_influence.mp h).2
  simp [liveNeighbors, hn]

/-- Every site that is live after an update lies in the previous influence area. -/
theorem step_subset_influence (s : State) : step s ⊆ influence s := by
  intro p hp
  by_contra h
  have hc := liveNeighbors_eq_zero_of_not_mem_influence h
  have hs := (not_mem_influence.mp h).1
  simp [hc, hs] at hp

/-- A site outside the influence area remains dead for the next step. -/
theorem not_mem_step_of_not_mem_influence {s : State} {p : Point}
    (h : p ∉ influence s) : p ∉ step s := fun hp => h (step_subset_influence s hp)

/-- Influence distributes over a union of two configurations. -/
theorem influence_union (s t : State) : influence (s ∪ t) = influence s ∪ influence t := by
  ext p
  simp only [mem_influence, Set.mem_union, exists_or]
  tauto

/-- Influence distributes over arbitrary indexed unions, including infinite ones. -/
theorem influence_iUnion {ι : Type*} (s : ι → State) :
    influence (⋃ i, s i) = ⋃ i, influence (s i) := by
  ext p
  simp only [mem_influence, Set.mem_iUnion]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, i, hi⟩)
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr ⟨j, hi⟩⟩
  · rintro ⟨i, hi | ⟨j, hi⟩⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨j, i, hi⟩

/-- Adding a component outside a site's influence leaves its neighbour count unchanged. -/
theorem liveNeighbors_union_of_not_mem_influence {s t : State} {p : Point}
    (h : p ∉ influence s) : liveNeighbors (s ∪ t) p = liveNeighbors t p := by
  apply liveNeighbors_congr
  intro i
  simp [(not_mem_influence.mp h).2 i]

theorem mem_step_union_of_not_mem_influence {s t : State} {p : Point}
    (h : p ∉ influence s) : p ∈ step (s ∪ t) ↔ p ∈ step t := by
  simp only [mem_step, liveNeighbors_union_of_not_mem_influence h, Set.mem_union,
    (not_mem_influence.mp h).1, false_or]

/-- Two components with disjoint influence areas evolve independently for one step.

Source: [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*
(`gol_lemmasScript.sml`, `infl_compose`)][myreenCarneiro2025GolFormalization]. -/
theorem step_union_of_disjoint_influence {s t : State}
    (h : Disjoint (influence s) (influence t)) : step (s ∪ t) = step s ∪ step t := by
  ext p
  by_cases hs : p ∈ influence s
  · have ht : p ∉ influence t := fun ht => Set.disjoint_left.mp h hs ht
    have he : p ∈ step (s ∪ t) ↔ p ∈ step s := by
      rw [Set.union_comm]
      exact mem_step_union_of_not_mem_influence ht
    simp only [Set.mem_union, he, not_mem_step_of_not_mem_influence ht, or_false]
  · simp only [Set.mem_union, mem_step_union_of_not_mem_influence hs,
      not_mem_step_of_not_mem_influence hs, false_or]

/-- At a site influenced by at most one indexed component, unioning the other components
does not change its next value. -/
theorem mem_step_iUnion_of_not_mem_other_influence {ι : Type*} {s : ι → State}
    {i : ι} {p : Point} (h : ∀ j, j ≠ i → p ∉ influence (s j)) :
    p ∈ step (⋃ j, s j) ↔ p ∈ step (s i) := by
  apply mem_step_congr
  · simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      by_cases he : j = i
      · simpa [he] using hj
      · exact False.elim (h j he (subset_influence (s j) hj))
    · exact fun hi => ⟨i, hi⟩
  · intro k
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      by_cases he : j = i
      · simpa [he] using hj
      · exact False.elim (h j he (Or.inr ⟨k, hj⟩))
    · exact fun hi => ⟨i, hi⟩

/-- Arbitrarily many components with pairwise disjoint influence areas evolve independently
for one step.
The index type need not be finite.

Source: [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*
(`gol_lemmasScript.sml`, `infl_compose_bigunion`)][myreenCarneiro2025GolFormalization]. -/
theorem step_iUnion_of_pairwise_disjoint_influence {ι : Type*} (s : ι → State)
    (h : ∀ i j, i ≠ j → Disjoint (influence (s i)) (influence (s j))) :
    step (⋃ i, s i) = ⋃ i, step (s i) := by
  ext p
  by_cases hex : ∃ i, p ∈ influence (s i)
  · obtain ⟨i, hi⟩ := hex
    have hothers : ∀ j, j ≠ i → p ∉ influence (s j) := by
      intro j hji hj
      exact Set.disjoint_left.mp (h j i hji) hj hi
    rw [mem_step_iUnion_of_not_mem_other_influence hothers]
    constructor
    · exact fun hp => Set.mem_iUnion.mpr ⟨i, hp⟩
    · intro hp
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
      by_cases he : j = i
      · simpa [he] using hj
      · exact False.elim (hothers j he (step_subset_influence (s j) hj))
  · have hout : p ∉ influence (⋃ i, s i) := by
      rw [influence_iUnion]
      simpa only [Set.mem_iUnion] using hex
    exact iff_of_false (not_mem_step_of_not_mem_influence hout) (by
      intro hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact hex ⟨i, step_subset_influence (s i) hi⟩)

end Cslib.Computability.GameOfLife
