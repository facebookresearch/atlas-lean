/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.L21LabelingSatDecPolyManyOneRedL21Labeling
import all CSLibExt.Complexity.NPComplete.SeparationHardness
import CSLibExt.Complexity.NPComplete.SeparationMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the reduction to SEPARATION -/

namespace CSLibExtTest.Complexity.NPComplete.SeparationHardness

open Cslib.Complexity
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible)
open L21Labeling (validatedComplement_spec)
open Separation

-- Together with membership in NP, the reduction gives NP-completeness.
example : NPComplete separationDec :=
  ⟨separation_mem_NP, .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_separation⟩

-- The specification of the complement: the output lists the pairs of its vertices that are not
-- joined, and a single edge allows at most three vertices, however large the given count.
example (g : HamiltonianPathUndirectedInstance) (u v : ℕ) : (u, v) ∈ (reduce g).2.1 ↔
    u < v ∧ v < (reduce g).1 ∧ (u, v) ∉ g.2 ∧ (v, u) ∉ g.2 :=
  (validatedComplement_spec g).2.2.1 u v

example : (reduce (2 ^ 30, [(0, 1)])).1 ≤ 3 := (validatedComplement_spec _).1

private theorem accepts_iff (g : HamiltonianPathUndirectedInstance) :
    separationDec (bitEncode (reduce g)) = true ↔
      HamiltonianPathUndirected.WellFormed g ∧ HamiltonianPathUndirectedFeasible g := by
  simp only [separationDec, bitDecode_bitEncode, decide_eq_true_eq, reduce_correct]

-- The path 1 – 0 – 2 and a single vertex are accepted.
example : separationDec (bitEncode (reduce (3, [(1, 0), (0, 2)]))) = true := by
  refine (accepts_iff _).mpr ⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
    [1, 0, 2], by decide, rfl, by decide, fun j hj => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega
  all_goals exact ⟨by decide +revert, by decide +revert⟩

example : separationDec (bitEncode (reduce (1, []))) = true :=
  (accepts_iff _).mpr ⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
    [0], by decide, rfl, by decide, fun j hj => by simp at hj⟩

-- On more than three vertices a Hamiltonian path has two edges without a common end.
private theorem no_path {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 < n) (h : ∀ e ∈ es, e.1 = 0) :
    ¬ HamiltonianPathUndirectedFeasible (n, es) := by
  rintro ⟨p, hd, hl, -, ha⟩
  replace hl : p.length = n := hl
  have ne {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i ≠ j) :
      p[i].val ≠ p[j].val := fun he => hij (hd.getElem_inj_iff.mp (Fin.ext he))
  have h₁ := (ha 0 (by omega)).2.imp (h _) (h _)
  have h₂ := (ha 2 (by omega)).2.imp (h _) (h _)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    exact ne (by omega) (by omega) (by decide) (h₁.trans h₂.symm)

private theorem rejects {g : HamiltonianPathUndirectedInstance}
    (h : ¬(HamiltonianPathUndirected.WellFormed g ∧ HamiltonianPathUndirectedFeasible g)) :
    separationDec (bitEncode (reduce g)) = false :=
  Bool.eq_false_iff.mpr (mt (accepts_iff g).mp h)

-- No vertex, an edge listed in both directions, the star with three leaves, and a large vertex
-- count with a single edge are rejected.
example : separationDec (bitEncode (reduce (0, []))) = false := rejects fun h => h.1.1.false

example : separationDec (bitEncode (reduce (2, [(0, 1), (1, 0)]))) = false :=
  rejects fun h => (h.1.2.2 (0, 1) (by simp)).2.2.2 (by simp)

example : separationDec (bitEncode (reduce (4, [(0, 1), (0, 2), (0, 3)]))) = false :=
  rejects fun h => no_path (by decide) (by decide) h.2

example : separationDec (bitEncode (reduce (2 ^ 30, [(0, 1)]))) = false :=
  rejects fun h => no_path (by decide) (by decide) h.2

-- An output without vertices needs the bound 0: with the bound 1 it is a yes-instance.
example (g : HamiltonianPathUndirectedInstance) (h : (reduce g).1 = 0) : (reduce g).2.2 = 0 := by
  simpa [reduce] using h

example : separationDec (bitEncode (0, ([] : List (ℕ × ℕ)), 1)) = true := by
  simp only [separationDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨⟨List.nodup_nil, by simp⟩, one_pos⟩, [], .refl _, by simp⟩

-- The complement of the star is a triangle and an isolated vertex: four places are too few to
-- keep the triangle apart, five are enough.
example : ¬ SeparationFeasible (4, [(1, 2), (1, 3), (2, 3)], 1) := by
  rw [layout_iff (by decide)]
  rintro ⟨r, hr, hs⟩
  have h₁ := hs 1 2 (by decide)
  have h₂ := hs 1 3 (by decide)
  have h₃ := hs 2 3 (by decide)
  have d₁ := Fin.val_ne_of_ne (hr.ne (show (1 : Fin 4) ≠ 2 by decide))
  have d₂ := Fin.val_ne_of_ne (hr.ne (show (1 : Fin 4) ≠ 3 by decide))
  have d₃ := Fin.val_ne_of_ne (hr.ne (show (2 : Fin 4) ≠ 3 by decide))
  omega

example : SeparationFeasible (5, [(1, 2), (1, 3), (2, 3)], 1) :=
  ⟨[1, 0, 2, 4, 3], by decide, by decide⟩

end CSLibExtTest.Complexity.NPComplete.SeparationHardness
