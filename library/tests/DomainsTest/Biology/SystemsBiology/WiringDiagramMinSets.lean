/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.WiringDiagramMinSets
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for min-sets of discrete data and cylindrical connectivity

Small cases of the definitions: cylinders, feasible sets and a min-set for data on two inputs
that differ in one variable, a unate function and its signed support, a signed feasible set,
a set of two points that is not connected, an input set that is not cylindrically connected,
diagonal points (including one whose other points are all farther than its length, and none in
a one-point set), and the bounds on the numbers of min-sets and signed min-sets that two
diagonal points give, one of them with six states.
-/

open Domains.Biology.SystemsBiology.WiringDiagramMinSets

namespace WiringDiagramMinSetsTest

/-! ## Cylinders -/

-- Fixing no coordinate gives the whole space.
example : IsCylinder (Set.univ : Set (Fin 3 → Fin 2)) :=
  ⟨∅, fun _ => 0, by simp⟩

-- The points of `{0, 1, 2}²` whose first coordinate is `1`.
example : IsCylinder {s : Fin 2 → Fin 3 | s 0 = 1} :=
  ⟨{0}, fun _ => 1, by ext s; simp⟩

/-! ## Feasible sets and min-sets

Two inputs that differ only in the first variable, with the first coordinate as output. -/

/-- The input set `{(0, 0), (1, 0)}` of the tests. -/
abbrev twoInputs : Set (Fin 2 → Fin 2) := {![0, 0], ![1, 0]}

/-- The output assignment reading the first coordinate. -/
abbrev firstCoordinate : twoInputs → Fin 2 := fun s => s.1 0

-- No constant function fits the data.
example : ¬IsFeasible twoInputs firstCoordinate ∅ := by
  rintro ⟨f, hf, hfit⟩
  have h0 := hfit ⟨![0, 0], by simp⟩
  have h1 := hfit ⟨![1, 0], by simp⟩
  have hc : f ![0, 0] = f ![1, 0] := hf (by simp)
  simp only [firstCoordinate] at h0 h1
  rw [h0, h1] at hc
  exact absurd hc (by decide)

-- The first variable alone is a min-set.
example : Minimal (IsFeasible twoInputs firstCoordinate) {0} := by
  refine ⟨⟨fun x => x 0, fun x y h => h 0 rfl, fun s => rfl⟩, fun W hW hWle => ?_⟩
  rcases Set.subset_singleton_iff_eq.mp hWle with rfl | rfl
  · obtain ⟨f, hf, hfit⟩ := hW
    have h0 := hfit ⟨![0, 0], by simp⟩
    have h1 := hfit ⟨![1, 0], by simp⟩
    have hc : f ![0, 0] = f ![1, 0] := hf (by simp)
    simp only [firstCoordinate] at h0 h1
    rw [h0, h1] at hc
    exact absurd hc (by decide)
  · exact le_rfl

/-! ## Unate functions and signed supports -/

/-- The Boolean function `x ↦ x₀` of two variables. -/
abbrev projFirst : (Fin 2 → Fin 2) → Fin 2 := fun x => x 0

example : IsUnate projFirst := by
  intro i
  left
  intro x a b hab
  by_cases hi : i = 0
  · subst hi
    simpa using hab
  · simp [Function.update_of_ne (Ne.symm hi)]

-- `x₀` is an activator of `x ↦ x₀`.
example : ((0 : Fin 2), true) ∈ signedSupport projFirst := by
  refine ⟨fun h => ?_, fun x a b hab => by simpa using hab⟩
  have := @h ![0, 0] ![1, 0] (by
    intro i hi
    have : i = 1 := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hi
      omega
    subst this
    rfl)
  exact absurd this (by decide)

-- `x ↦ x₀` does not depend on `x₁`.
example : ((1 : Fin 2), true) ∉ signedSupport projFirst := by
  rintro ⟨h, -⟩
  exact h fun x y hxy => hxy 0 (by simp)

-- The variable set `{x₀}` is signed feasible for the data above.
example : IsSignedFeasible twoInputs firstCoordinate {((0 : Fin 2), true)} := by
  refine ⟨projFirst, ?_, fun s => rfl, ?_⟩
  · intro i
    left
    intro x a b hab
    by_cases hi : i = 0
    · subst hi
      simpa using hab
    · simp [Function.update_of_ne (Ne.symm hi)]
  · rintro ⟨i, b⟩ ⟨hdep, hmon⟩
    have hi : i = 0 := by
      by_contra hi
      exact hdep fun x y hxy => hxy 0 (by simpa [eq_comm] using hi)
    subst hi
    cases b
    · -- `x ↦ x₀` is not antitone in `x₀`.
      have := @hmon ![0, 0] 0 1 (by decide)
      exact absurd this (by decide)
    · rfl

/-! ## Hamming connectivity -/

/-- Two points of `{0, 1}²` at Hamming distance `2`. -/
abbrev antipodes : Set (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}

-- No two points of `antipodes` are at Hamming distance `1`, and the two points differ, so no
-- path joins them.
example : ¬IsHammingConnected antipodes := by
  intro h
  obtain ⟨w⟩ := h ⟨![0, 0], by simp⟩ ⟨![1, 1], by simp⟩
  by_cases hl : w.length = 0
  · exact absurd (congrArg Subtype.val (w.eq_of_length_eq_zero hl)) (by decide)
  · have hadj := w.adj_getVert_succ (Nat.pos_of_ne_zero hl)
    revert hadj
    generalize w.getVert 0 = a
    generalize w.getVert (0 + 1) = b
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
      SimpleGraph.fromRel_adj]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

-- An input set that is not cylindrically connected: the whole space is a cylinder, and its
-- intersection with `antipodes` is not connected.
example : ¬IsCylindricallyConnected antipodes := by
  intro h
  have hc := h Set.univ ⟨∅, fun _ => 0, by simp⟩
  rw [Set.univ_inter] at hc
  obtain ⟨w⟩ := hc ⟨![0, 0], by simp⟩ ⟨![1, 1], by simp⟩
  by_cases hl : w.length = 0
  · exact absurd (congrArg Subtype.val (w.eq_of_length_eq_zero hl)) (by decide)
  · have hadj := w.adj_getVert_succ (Nat.pos_of_ne_zero hl)
    revert hadj
    generalize w.getVert 0 = a
    generalize w.getVert (0 + 1) = b
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
      SimpleGraph.fromRel_adj]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-! ## Diagonals -/

/-- Three points of `{0, 1}³`, each pair at Hamming distance `2`. -/
abbrev evenTriple : Set (Fin 3 → Fin 2) := {![0, 0, 0], ![1, 1, 0], ![0, 1, 1]}

-- The origin is a diagonal point of length at least `2`.
theorem isDiagonal_evenTriple : IsDiagonal evenTriple ![0, 0, 0] 2 := by
  refine ⟨by simp, le_rfl, ⟨![1, 1, 0], by simp, by decide⟩, fun q hq hne => ?_⟩
  rcases hq with rfl | rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide

-- `(0, 0, 0)` is a diagonal point of length at least `2` of `{(0, 0, 0), (1, 1, 1)}`, although
-- the other point is at distance `3`.
example : IsDiagonal ({![0, 0, 0], ![1, 1, 1]} : Set (Fin 3 → Fin 2)) ![0, 0, 0] 2 := by
  refine ⟨by simp, le_rfl, ⟨![1, 1, 1], by simp, by decide⟩, fun q hq hne => ?_⟩
  rcases hq with rfl | rfl
  · exact absurd rfl hne
  · decide

-- A one-point subset of `{0, 1}³` has no diagonal point.
example (c : Fin 3 → Fin 2) (l : ℕ) : ¬IsDiagonal {c} c l := by
  rintro ⟨-, -, ⟨q, hq, hqc⟩, -⟩
  exact hqc hq

-- The origin of `evenTriple` gives an output assignment with at least two min-sets and at
-- least two signed min-sets (Boolean data).
example : ∃ T : evenTriple → Fin 2, 2 ≤ {W | Minimal (IsFeasible evenTriple T) W}.ncard ∧
    2 ≤ {W | Minimal (IsSignedFeasible evenTriple T) W}.ncard :=
  (exists_le_ncard_minSets_of_isDiagonal isDiagonal_evenTriple).imp fun _ h =>
    ⟨h.1, h.2 (Or.inl rfl)⟩

/-- Two points of `{0, …, 5}²` that differ in both coordinates. -/
abbrev sixStatePair : Set (Fin 2 → Fin 6) := {![0, 0], ![5, 5]}

-- With six states, the corner `(0, 0)` gives an output assignment with at least two min-sets
-- and at least two signed min-sets.
example : ∃ T : sixStatePair → Fin 6, 2 ≤ {W | Minimal (IsFeasible sixStatePair T) W}.ncard ∧
    2 ≤ {W | Minimal (IsSignedFeasible sixStatePair T) W}.ncard := by
  have hdiag : IsDiagonal sixStatePair ![0, 0] 2 := by
    refine ⟨by simp, le_rfl, ⟨![5, 5], by simp, by decide⟩, fun q hq hne => ?_⟩
    rcases hq with rfl | rfl
    · exact absurd rfl hne
    · decide
  have hzero : ∀ i, (![0, 0] : Fin 2 → Fin 6) i = 0 := by decide
  have hcorner : ∀ i, IsBot ((![0, 0] : Fin 2 → Fin 6) i) ∨ IsTop ((![0, 0] : Fin 2 → Fin 6) i) :=
    fun i => Or.inl fun b => (hzero i).symm ▸ Fin.zero_le b
  exact (exists_le_ncard_minSets_of_isDiagonal hdiag).imp fun _ h => ⟨h.1, h.2 (Or.inr hcorner)⟩

end WiringDiagramMinSetsTest
