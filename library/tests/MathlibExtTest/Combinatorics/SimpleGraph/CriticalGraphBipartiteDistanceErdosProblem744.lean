/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.SimpleGraph.CriticalGraphBipartiteDistanceErdosProblem744

open SimpleGraph
open MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

-- For a single edge both vertices are essential, and the set of bad pairs can be empty.
example : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n ∧ IsCritical G 2 ∧
    ∃ c, monochromaticPairs G c ≤ 0 := by
  exact exists_critical_of_host (⊤ : SimpleGraph Bool) 1 Finset.univ Finset.univ_nonempty
    (fun r _ ↦ ⟨fun _ ↦ 0, by cases r <;> decide⟩) (by simp [colorable_one_iff]) id ∅ (by decide)

-- The diamond is on 0, 1, 2, 3; the smallest cycle is the triangle on 4, 5, 6.
private def edges : List (Fin 7 × Fin 7) :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (1, 5), (0, 6), (4, 5), (5, 6), (4, 6)]

private def sample : SimpleGraph (Fin 7) := fromRel fun u v ↦ (u, v) ∈ edges

private instance : DecidableRel sample.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

private def part : Fin 7 → Bool := ![true, false, false, true, false, true, false]

-- The two diamond edges and the closing edge of the triangle account for all six pairs.
example : (Finset.univ.offDiag.filter fun p : Fin 7 × Fin 7 ↦
    sample.Adj p.1 p.2 ∧ part p.1 = part p.2).card = 6 := by decide

example : sample.chromaticNumber = 4 := by
  apply (chromaticNumber_eq_iff_colorable_not_colorable (n := 3)).mpr
  constructor
  · let c : Fin 7 → Fin 4 := ![0, 0, 1, 2, 1, 2, 3]
    have valid : ∀ i j, sample.Adj i j → c i ≠ c j := by decide +revert
    exact ⟨Coloring.mk c (fun {i j} ↦ valid i j)⟩
  · rintro ⟨c⟩
    have tips : ∀ a b p q : Fin 3,
        a ≠ p → a ≠ q → b ≠ p → b ≠ q → p ≠ q → a = b := by decide
    have h : c 0 = c 1 := tips (c 0) (c 1) (c 2) (c 3)
      (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))
      (c.valid (by decide))
    have h05 : c 0 ≠ c 5 := by
      rw [h]
      exact c.valid (by decide)
    have triangle : ∀ a x y z : Fin 3,
        a ≠ x → a ≠ y → a ≠ z → x ≠ y → y ≠ z → x ≠ z → False := by
      intro a x y z hax hay haz hxy hyz hxz
      simp only [ne_eq, Fin.ext_iff] at hax hay haz hxy hyz hxz
      omega
    exact triangle (c 0) (c 4) (c 5) (c 6) (c.valid (by decide)) h05
      (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))

-- Each row supplies a colouring after removal of the indicated edge, in either orientation.
private def edgeCutColors : List ((Fin 7 × Fin 7) × (Fin 7 → Fin 3)) :=
  [((0, 2), ![0, 1, 0, 2, 1, 0, 2]), ((0, 3), ![0, 1, 2, 0, 1, 0, 2]),
   ((1, 2), ![0, 1, 1, 2, 1, 0, 2]), ((1, 3), ![0, 1, 2, 1, 1, 0, 2]),
   ((2, 3), ![0, 1, 2, 2, 1, 0, 2]), ((0, 4), ![0, 0, 1, 2, 0, 1, 2]),
   ((1, 5), ![0, 0, 1, 2, 1, 0, 2]), ((0, 6), ![0, 0, 1, 2, 1, 2, 0]),
   ((4, 5), ![0, 0, 1, 2, 1, 1, 2]), ((5, 6), ![0, 0, 1, 2, 1, 2, 2]),
   ((4, 6), ![0, 0, 1, 2, 1, 2, 1])]

private def edgeCutColor (u v : Fin 7) : Fin 7 → Fin 3 :=
  ((edgeCutColors.find? (fun row ↦ row.1 == (min u v, max u v))).map Prod.snd).getD (fun _ ↦ 0)

-- Since the graph has no isolated vertices, every proper subgraph is missing an edge.
example (H : sample.Subgraph) (hH : H ≠ ⊤) : H.coe.Colorable 3 := by
  have hmissing : ∃ u v, sample.Adj u v ∧ ¬ H.Adj u v := by
    by_contra! h
    apply hH
    apply Subgraph.ext
    · change H.verts = Set.univ
      refine Set.eq_univ_of_forall fun u ↦ ?_
      obtain ⟨v, hv⟩ := (by decide : ∀ u, ∃ v, sample.Adj u v) u
      exact H.edge_vert (h u v hv)
    · funext u v
      exact propext ⟨H.adj_sub, h u v⟩
  obtain ⟨u, v, huv, hcut⟩ := hmissing
  have hcolors : ∀ u v i j, sample.Adj u v → sample.Adj i j →
      (i, j) ≠ (u, v) → (i, j) ≠ (v, u) → edgeCutColor u v i ≠ edgeCutColor u v j := by
    decide
  refine ⟨Coloring.mk (fun i ↦ edgeCutColor u v i.val) fun {i j} hij ↦
    hcolors u v i.val j.val huv (H.adj_sub hij) ?_ ?_⟩
  · rintro ⟨⟩
    exact hcut hij
  · rintro ⟨⟩
    exact hcut hij.symm

example (h : fourCriticalBipartiteDistanceLogLower) : False :=
  fourCriticalBipartiteDistanceLogLower_refuted h
