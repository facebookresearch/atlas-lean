/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris
public import MathlibExt.Probability.Percolation.SurfaceReassembly

/-! # Selecting one successful test in a finite family of cylinder events -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory

private noncomputable def pick {I : Type*} (s : Finset I) : Option I :=
  if h : s.Nonempty then some h.choose else none

private theorem pick_some {I : Type*} {s : Finset I} {i : I} (h : pick s = some i) : i ∈ s := by
  unfold pick at h
  split at h
  · rename_i hs
    exact (Option.some.inj h) ▸ hs.choose_spec
  · contradiction

/-- **Finite cylinder partition by a chosen success.** Given finitely many events depending on
the same finite coordinate window $F$, their union partitions into disjoint subevents, each
contained in its corresponding event and still determined by that coordinate window.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem disjoint_cylinder_selection {E I : Type*} (T : Finset I) (P : I → Set (ConfigSpace E))
    (F : Finset E) (hP : ∀ i ∈ T, StatMech.DependsOn (P i) (F : Set E)) :
    ∃ C : I → Set (ConfigSpace E), (∀ i, C i ⊆ P i) ∧ ((T : Set I).PairwiseDisjoint C) ∧
      (∀ i, StatMech.DependsOn (C i) (F : Set E)) ∧ (⋃ i ∈ T, C i) = ⋃ i ∈ T, P i := by
  classical
  let hits (ω : ConfigSpace E) := T.filter (fun i => ω ∈ P i)
  let sel (ω : ConfigSpace E) := pick (hits ω)
  let C (i : I) := sel ⁻¹' {some i}
  refine ⟨C, fun i ω hω => (Finset.mem_filter.mp (pick_some hω)).2, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (Option.some.inj (hi.symm.trans hj))
  · intro i ω η hag
    have hEq : hits ω = hits η := by
      ext j
      simp only [hits, Finset.mem_filter]
      exact and_congr_right fun hj => hP j hj ω η hag
    change pick (hits ω) = some i ↔ pick (hits η) = some i
    rw [hEq]
  · ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, (Finset.mem_filter.mp (pick_some h)).2⟩
    · rintro ⟨i, hi, h⟩
      have hn : (hits ω).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
      refine ⟨hn.choose, (Finset.mem_filter.mp hn.choose_spec).1, ?_⟩
      exact dite_eq_left hn

end MathlibExt.Probability.PercolationLocality
