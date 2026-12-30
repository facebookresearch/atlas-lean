/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.NormNum.NatLog
import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57
import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.ResilientSubgraph
import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.SmallBoundary

/-!
# Tests for the reciprocals of odd cycle lengths

The theorem is applied to an infinite complete graph, and the sum converges for a graph without
edges. Some definitions of the modules below the theorem are tested on small graphs, and the lemmas
that lead to richly linked sets are applied to the complete graph on the natural numbers.
-/

open SimpleGraph MathlibExt.GraphTheory.OddCycleLengths

namespace MathlibExtTest.GraphTheory.OddCycleLengthsErdosProblem57

-- The complete graph on the natural numbers has no finite colouring.
example : ¬ Summable (fun a : (⊤ : SimpleGraph ℕ).oddCycleLengths ↦ 1 / (a : ℝ)) :=
  MathlibExt.GraphTheory.ErdosProblem57Wanted.conjecture_holds _
    (chromaticNumber_top_eq_top_of_infinite ℕ)

private theorem oddCycleLengths_bot (V : Type*) : (⊥ : SimpleGraph V).oddCycleLengths = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun n hn ↦ ?_
  obtain ⟨a, w, hw, -⟩ := hn.1
  cases w with
  | nil => exact hw.ne_nil rfl
  | cons h _ => exact h

-- The hypothesis on the chromatic number cannot be dropped.
example : Summable (fun a : (⊥ : SimpleGraph ℕ).oddCycleLengths ↦ 1 / (a : ℝ)) := by
  have : IsEmpty (⊥ : SimpleGraph ℕ).oddCycleLengths :=
    Set.isEmpty_coe_sort.mpr (oddCycleLengths_bot ℕ)
  exact summable_empty

-- A graph without edges is sparse with threshold 1, but no graph is with threshold 0.
example (V : Type*) : SparseOddCycles (⊥ : SimpleGraph V) 1 := by
  intro s hs hk
  rw [oddCycleLengths_bot, Set.subset_empty_iff, Finset.coe_eq_empty] at hs
  simp [hs] at hk

example {V : Type*} (G : SimpleGraph V) : ¬ SparseOddCycles G 0 := fun h ↦ by
  simpa using h ∅ (by simp) le_rfl

-- One vertex is richly linked; the ends of a single edge are not, since they have one path length.
example {V : Type*} (G : SimpleGraph V) (k : ℕ) (x : V) : RichlyLinked G k {x} :=
  ⟨fun _ ↦ 0, by simp⟩

example (k : ℕ) : ¬ RichlyLinked (⊤ : SimpleGraph (Fin 2)) k Set.univ := by
  rintro ⟨f, hf⟩
  obtain ⟨t, ht, -, H⟩ := hf 0 (Set.mem_univ _) 1 (Set.mem_univ _) (by decide)
  have hsub : t ⊆ {0, 1} := fun a ha ↦ by
    obtain ⟨-, -, w, hw, rfl, -⟩ := H a ha
    have := hw.length_lt
    simp only [Fintype.card_fin] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 : t ⊆ {1} := fun a ha ↦ by
    have h := hsub ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | h
    · obtain ⟨-, -, w, -, hw, -⟩ := H 0 ha
      exact absurd (w.eq_of_length_eq_zero hw) (by decide)
    · exact h
  obtain ⟨a, ha⟩ := ht
  have h2 := Finset.card_le_card h1
  have h3 := (H a ha).1
  simp only [Finset.card_singleton] at h2
  omega

-- The positions on a path are a parity colouring.
example (n : ℕ) : IsParityColoring (pathGraph n) (fun i ↦ i.val) := by
  intro x y h
  change (x.val + y.val) % 2 = 1
  rcases pathGraph_adj.mp h with h | h <;> omega

example : logScale 0 = 4 ∧ logScale 1 = 4 ∧ logScale 3 = 7 := by
  norm_num [logScale]

-- Two adjacent vertices form a biclique with one vertex on each side.
example {V : Type*} : NoBiclique (⊥ : SimpleGraph V) Set.univ 1 := by
  intro A _ B _ hA hB h
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hA
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp hB
  exact h rfl rfl

example : ¬ NoBiclique (⊤ : SimpleGraph (Fin 2)) Set.univ 1 := fun h ↦
  h {0} (Set.subset_univ _) {1} (Set.subset_univ _) (Set.ncard_singleton _)
    (Set.ncard_singleton _) (by simp [IsCompleteBetween])

-- The two vertices of an edge are minimal almost dense: one vertex alone has no pairs.
example : MinimalAlmostDense (⊤ : SimpleGraph (Fin 2)) Set.univ 1 := by
  refine ⟨Set.finite_univ, Set.univ_nonempty, one_pos, ?_, fun t ht hne h ↦ ?_⟩
  · have hp : adjPairs (⊤ : SimpleGraph (Fin 2)) Set.univ = {(0, 1), (1, 0)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [adjPairs]
    rw [AlmostDense, hp, Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_fin]
    omega
  · have h1 : t.ncard = 1 := by
      have := Set.ncard_lt_ncard ht
      have := (Set.ncard_pos t.toFinite).mpr hne
      simp only [Set.ncard_univ, Nat.card_fin] at *
      omega
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp h1
    have hp : adjPairs (⊤ : SimpleGraph (Fin 2)) {a} = ∅ := by
      ext ⟨x, y⟩
      simp only [adjPairs, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨rfl, rfl, e⟩
      exact e.ne rfl
    have := two_le_logScale ({a} : Set (Fin 2)).ncard
    simp only [AlmostDense, hp, Set.ncard_singleton, Set.ncard_empty] at h this
    omega

-- In a graph without edges no boundary is large.
example (n : ℕ) : ¬ BoundaryExpands (⊥ : SimpleGraph (Fin 3)) Set.univ 3 n := fun h ↦ by
  simpa [externalNeighborSet] using h {0} (Set.subset_univ _) (by simp)

example : ¬ IsLargeSize 0 ∧ ¬ IsLargeSize 1 := by
  norm_num [IsLargeSize, boundaryCap, logScale]

-- Resiliently expanding sets, accessible triples and path triangles exist for every parameter.
example (k : ℕ) : ∃ (H : SimpleGraph ℕ) (u : Set ℕ), u.Nontrivial ∧ RichlyLinked H k u := by
  obtain ⟨n, hn⟩ := exists_resilientlyExpanding (⊤ : SimpleGraph ℕ) k
  obtain ⟨H, -, f, m, p, t, ht, hf, hp, hk, big, hg, hr⟩ :=
    hn (Set.Iio (n + 1)) (Set.finite_Iio _) (by
      rintro ⟨c⟩
      have hc : Function.Injective c := fun x y h ↦ by
        by_contra hne
        exact c.valid (show (⊤ : SimpleGraph ℕ).Adj x y from fun e ↦ hne (Subtype.ext e)) h
      have := Nat.card_le_card_of_injective c hc
      simp at this)
  have hs := (Set.finite_Iio (n + 1)).subset ht
  obtain ⟨u, -, hu, h⟩ := ((hr.accessibleTriple hs hp big hg).pathTriangle hf hs
    (by unfold routeScale; omega) hk).exists_richlyLinked hf
  exact ⟨H, u, hu, h⟩

end MathlibExtTest.GraphTheory.OddCycleLengthsErdosProblem57
