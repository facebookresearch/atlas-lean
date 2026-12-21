/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DefectiveListColoring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph Finset

-- The center has two colors with different defects. A red leaf and two blue leaves have
-- singleton lists. The local condition holds although a leaf's capacity is below the maximum
-- degree. The center must choose blue, using both of its allowed blue neighbors.
private def lists (v : Fin 4) : Finset Bool :=
  if v = 0 then univ else if v = 1 then {false} else {true}

private def budget (v : Fin 4) (a : Bool) : ℕ :=
  if v = 0 then (if a then 2 else 0) else 1

example : (∑ a ∈ lists 1, (budget 1 a + 1)) < (starGraph (0 : Fin 4)).degree 0 ∧
    ∃ c, (starGraph (0 : Fin 4)).IsDefectiveListColoring lists budget c ∧
      c 0 = true ∧ c 1 = false ∧ c 2 = true ∧ c 3 = true := by
  refine ⟨by decide +kernel, ?_⟩
  obtain ⟨c, hc⟩ := (starGraph (0 : Fin 4)).exists_defectiveListColoring lists budget
    (by decide +kernel)
  have one : c 1 = false := by simpa [lists] using hc.1 1
  have two : c 2 = true := by simpa [lists] using hc.1 2
  have three : c 3 = true := by simpa [lists] using hc.1 3
  refine ⟨c, hc, ?_, one, two, three⟩
  cases h : c 0 with
  | true => rfl
  | false =>
    have he := hc.2 0
    simp only [h, budget, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, nonpos_iff_eq_zero,
      Set.encard_eq_zero] at he
    have mem : (1 : Fin 4) ∈ {w | (starGraph (0 : Fin 4)).Adj 0 w ∧ c w = false} :=
      ⟨starGraph_center_adj (by decide), one⟩
    exact (he ▸ mem : (1 : Fin 4) ∈ (∅ : Set (Fin 4))).elim

-- Red has capacity one and blue has capacity two. The same list works on K₃ but not K₄.
example : let d := fun a : Bool => if a then 1 else 0
    (∃ c, (⊤ : SimpleGraph (Fin 3)).IsDefectiveListColoring (fun _ => univ) (fun _ => d) c) ∧
    ¬∃ c, (⊤ : SimpleGraph (Fin 4)).IsDefectiveListColoring (fun _ => univ) (fun _ => d) c := by
  intro d
  rw [exists_defectiveListColoring_top_iff, exists_defectiveListColoring_top_iff]; decide

-- At zero defect the witness really is a proper Mathlib coloring that respects the lists.
example {V C : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (h : ∀ v, G.degree v < (L v).card) :
    ∃ c : G.Coloring C, ∀ v, c v ∈ L v := by
  obtain ⟨c, hL, hzero⟩ := G.exists_defectiveListColoring L (fun _ _ => 0) (by simpa using h)
  refine ⟨Coloring.mk c (fun {v w} hvw eq => ?_), hL⟩
  have he : {u | G.Adj v u ∧ c u = c v} = ∅ := by simpa using hzero v
  exact (he ▸ (show w ∈ {u | G.Adj v u ∧ c u = c v} from ⟨hvw, eq.symm⟩) : w ∈ (∅ : Set V)).elim
