/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BiggsResistance
import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.Biggs Finset

private abbrev Cube := Fin 3 → Bool
private abbrev Q := hypercubeGraph 3
private def hamming (u v : Cube) := (univ.filter fun i => u i ≠ v i).card
private instance : DecidableRel Q.Adj := fun u v => decidable_of_iff (hamming u v = 1) (by
  rw [hypercubeGraph_adj]; unfold hamming; rw [card_eq_one]; constructor
  · rintro ⟨i, eq⟩; have iff (j) := Finset.ext_iff.mp eq j
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at iff
    exact ⟨i, (iff i).mpr rfl, fun j h => (iff j).mp h⟩
  · rintro ⟨i, m, unique⟩; refine ⟨i, ?_⟩; ext j; simp only [mem_filter, mem_univ, true_and,
      mem_singleton]; exact ⟨unique j, fun eq => eq.symm ▸ m⟩)
private def b (i : ℕ) := 3 - i
private def c (i : ℕ) := i
private def root : Cube := ![false, false, false]
private def near : Cube := ![true, false, false]
private def middle : Cube := ![true, true, false]
private def farthest : Cube := ![true, true, true]

-- The input distance table and intersection array are checked on every ordered pair.
private theorem cube_ok : check Q hamming b c = true := by decide +kernel
example : potential 8 b c 0 = 7 ∧ potential 8 b c 1 = 2 ∧ potential 8 b c 2 = 1 := by decide +kernel
example : resistance Q root near = 7 / 12 ∧ resistance Q root middle = 3 / 4 ∧
    resistance Q root farthest = 5 / 6 := by
  have pair (v : Cube) := check_value Q cube_ok (by decide : 0 < b 0) root v
  refine ⟨(pair near).trans ?_, (pair middle).trans ?_, (pair farthest).trans ?_⟩
  · rw [show value (Fintype.card Cube) b c (hamming root near) = 7 / 12 by decide +kernel]
    norm_num
  · rw [show value (Fintype.card Cube) b c (hamming root middle) = 3 / 4 by decide +kernel]
    norm_num
  · rw [show value (Fintype.card Cube) b c (hamming root farthest) = 5 / 6 by decide +kernel]
    norm_num

-- Reject a false metric even though it has zero on the diagonal, and a false backward
-- count at the terminal shell even though the array's earlier entries are unchanged.
example : metricCheck Q (fun _ _ => 0) = false := by decide +kernel
example : check Q hamming b (fun i => if i = 3 then 2 else i) = false := by decide +kernel

-- The graph-only procedure computes the distances and extracts both counts for K₃.
private abbrev triangle := completeGraph (Fin 3)
example : evaluate triangle 0 1 = some (2 / 3) := by decide +kernel
example : resistance triangle 0 1 = ((2 / 3 : ℚ) : ℝ) := evaluate_sound triangle (by decide +kernel)
example : evaluate (completeGraph (Fin 1)) 0 0 = none := by decide +kernel
example : evaluate (⊥ : SimpleGraph (Fin 2)) 0 1 = none := by decide +kernel

-- Regularity alone is insufficient. The triangular prism has nine edges and valency
-- three, but an edge within a triangle has one outward neighbor while a vertical edge
-- has two. These two distance-one pairs cannot share an intersection number b₁.
private abbrev PrismV := Fin 3 × Bool
private def prism : SimpleGraph PrismV where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ x.1 ≠ y.1)
  symm := ⟨fun _ _ h => h.elim (fun ⟨e, n⟩ => Or.inl ⟨e.symm, n.symm⟩)
                                (fun ⟨e, n⟩ => Or.inr ⟨e.symm, n.symm⟩)⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_,ne⟩ | ⟨_,ne⟩ <;> exact ne rfl⟩
private instance : DecidableRel prism.Adj := fun x y => inferInstanceAs
  (Decidable ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ x.1 ≠ y.1)))
private def pd (x y : PrismV) : ℕ := (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1)
private def upCount (x : PrismV) := ((prism.neighborFinset x).filter fun y =>
  pd (0, false) y = pd (0, false) x + 1).card
example : (∀ v, prism.degree v = 3) ∧ upCount (1, false) = 1 ∧ upCount (0, true) = 2 := by
  decide +kernel
private theorem prism_no_array : ¬∃ out inn, HasArray prism out inn := by
  rintro ⟨out, inn, reg⟩
  have correct := (metric_sound prism (d := pd) (by decide +kernel)).2
  have eq (x : PrismV) : upCount x = out (pd (0, false) x) := by
    simpa only [upCount, correct] using (reg (0, false) x).1
  have h := eq (1, false); have j := eq (0, true)
  change upCount (1, false) = out 1 at h; change upCount (0, true) = out 1 at j
  rw [show upCount (1, false) = 1 by decide +kernel] at h
  rw [show upCount (0, true) = 2 by decide +kernel] at j; omega

example : evaluate prism (0, false) (0, true) = none := by
  unfold evaluate; dsimp only; split_ifs with ok
  · exact (prism_no_array ((recognize_iff prism).mp ok.1).2).elim
  · rfl
