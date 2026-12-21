/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for Mykkeltveit's minimum decycling set

Concrete words of lengths 2, 3 and 4 over binary, ternary and DNA alphabets exercise the arcs and
closed walks of the de Bruijn graph, the Mykkeltveit embedding, the rotation, Mykkeltveit's set,
the least-rotation scan and Algorithm 1 with its operation count.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.MykkeltveitDecyclingSet

open Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet MetaMathlibExt

variable {σ : ℕ}

/- For words of length 4 the imaginary part is `x₁ - x₃`. -/
theorem im_four (x : Fin 4 → Fin σ) :
    embeddingIm x = ((x 1 : ℕ) : ℝ) - ((x 3 : ℕ) : ℝ) := by
  have s0 : Real.sin (2 * Real.pi * (((0 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 0 := by simp
  have s1 : Real.sin (2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by
      norm_num; ring]
    exact Real.sin_pi_div_two
  have s2 : Real.sin (2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi by
      norm_num; ring]
    exact Real.sin_pi
  have s3 : Real.sin (2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
      norm_num; ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [embeddingIm, Fin.sum_univ_four, s0, s1, s2, s3]
  ring

/- For words of length 4 the real part is `x₀ - x₂`. -/
theorem re_four (x : Fin 4 → Fin σ) :
    embeddingRe x = ((x 0 : ℕ) : ℝ) - ((x 2 : ℕ) : ℝ) := by
  have c0 : Real.cos (2 * Real.pi * (((0 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 := by simp
  have c1 : Real.cos (2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by
      norm_num; ring]
    exact Real.cos_pi_div_two
  have c2 : Real.cos (2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi by
      norm_num; ring]
    exact Real.cos_pi
  have c3 : Real.cos (2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
      norm_num; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  rw [embeddingRe, Fin.sum_univ_four, c0, c1, c2, c3]
  ring

/- For words of length 2 the imaginary part vanishes. -/
theorem im_two (x : Fin 2 → Fin σ) : embeddingIm x = 0 := by
  have s1 : Real.sin (2 * Real.pi * (((1 : Fin 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (((1 : Fin 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi by
      norm_num]
    exact Real.sin_pi
  rw [embeddingIm, Fin.sum_univ_two, s1]
  simp

/-! ### Arcs and closed walks -/

/-- The arc `011 → 110` exists. -/
example : DeBruijnAdj (![0, 1, 1] : Fin 3 → Fin 2) ![1, 1, 0] := by
  unfold DeBruijnAdj
  decide

/-- There is no arc `011 → 010`: the second word does not start with `11`. -/
example : ¬ DeBruijnAdj (![0, 1, 1] : Fin 3 → Fin 2) ![0, 1, 0] := by
  unfold DeBruijnAdj
  decide

/- The loop at `00` is a closed walk of length 1. -/
theorem walk00 : IsClosedWalk 1 (fun _ => (![0, 0] : Fin 2 → Fin 2)) :=
  ⟨Nat.one_pos, fun _ => (by unfold DeBruijnAdj; decide :
    DeBruijnAdj (![0, 0] : Fin 2 → Fin 2) ![0, 0]), fun _ => rfl⟩

/-- A closed walk has positive length. -/
example : ¬ IsClosedWalk 0 (fun _ => (![0, 0] : Fin 2 → Fin 2)) :=
  fun h => lt_irrefl 0 h.1

/-- The constant sequence at `01` is no closed walk: `01 → 01` is not an arc. -/
example : ¬ IsClosedWalk 1 (fun _ => (![0, 1] : Fin 2 → Fin 2)) := by
  rintro ⟨-, h, -⟩
  exact absurd (h 0 0 (by norm_num)) (by decide)

/-! ### Decycling sets -/

/-- All words form a decycling set. -/
example : IsDecyclingSet (Set.univ : Set (Fin 2 → Fin 2)) :=
  fun _ _ hc => ⟨0, hc.1, trivial⟩

/-- The empty set is not decycling: it misses the loop at `00`. -/
example : ¬ IsDecyclingSet (∅ : Set (Fin 2 → Fin 2)) := fun h => by
  obtain ⟨j, -, hj⟩ := h 1 _ walk00
  exact hj

/-- The constant words `00`, `11` do not form a decycling set: they miss the pure cycle `01, 10`. -/
example : ¬ IsDecyclingSet {x : Fin 2 → Fin 2 | x 0 = x 1} := fun h => by
  obtain ⟨j, hj, hmem⟩ := h 2 _ (isClosedWalk_rotations (![0, 1] : Fin 2 → Fin 2))
  interval_cases j <;> revert hmem <;> decide

/-! ### The Mykkeltveit embedding and the rotation -/

/-- The DNA word `ACGT = 0123` has embedding `(-2, -2)`. -/
example : embedding (![0, 1, 2, 3] : Fin 4 → Fin 4) = (-2, -2) := by
  rw [embedding, re_four, im_four]
  norm_num

/-- The real part of `ACGT`. -/
example : embeddingRe (![0, 1, 2, 3] : Fin 4 → Fin 4) = -2 := by
  rw [re_four]
  norm_num

/-- The word `0100` is positive: its imaginary part is `1`. -/
example : embeddingIm (![0, 1, 0, 0] : Fin 4 → Fin 2) = 1 := by
  rw [im_four]
  norm_num

/-- The clockwise rotation of `0123` is `3012`. -/
example : rotateRight (![0, 1, 2, 3] : Fin 4 → Fin 4) = ![3, 0, 1, 2] := by
  decide

/-- The rotation of `0100` has imaginary part `0`. -/
example : embeddingIm (rotateRight (![0, 1, 0, 0] : Fin 4 → Fin 2)) = 0 := by
  rw [show rotateRight (![0, 1, 0, 0] : Fin 4 → Fin 2) = ![0, 0, 1, 0] by decide, im_four]
  norm_num

/-! ### The least-rotation scan -/

/-- A smaller letter ends the scan with `false`. -/
example : scanStep (![1, 0, 1, 0] : Fin 4 → Fin 2) 1 0 = Sum.inl false := by decide

/-- A larger letter before position `k - 1` resets the counter. -/
example : scanStep (![0, 1, 0, 1] : Fin 4 → Fin 2) 1 0 = Sum.inr 0 := by decide

/-- An equal letter increments the counter. -/
example : scanStep (![0, 1, 0, 1] : Fin 4 → Fin 2) 3 1 = Sum.inr 2 := by decide

/-- A larger letter at position `k - 1` ends the scan with `true`. -/
example : scanStep (![0, 1, 0, 2] : Fin 4 → Fin 3) 3 1 = Sum.inl true := by decide

/-- Without iterations the loop answers `false`. -/
example : scanLoop (![0, 1, 0, 1] : Fin 4 → Fin 2) 0 5 2 = (false, 0) := by decide

/-- After three iterations the loop on `0101` is not finished and answers `false`. -/
example : scanLoop (![0, 1, 0, 1] : Fin 4 → Fin 2) 3 1 0 = (false, 3) := by decide

/-- The full loop on `0101` answers `true` after five iterations. -/
example : scanLoop (![0, 1, 0, 1] : Fin 4 → Fin 2) 7 1 0 = (true, 5) := by decide

/-- `0101` is a smallest rotation that equals another rotation. -/
example : lexScan (![0, 1, 0, 1] : Fin 4 → Fin 2) = (true, 5) := by decide

/-- `1010` is not a smallest rotation. -/
example : lexScan (![1, 0, 1, 0] : Fin 4 → Fin 2) = (false, 1) := by decide

/-- `0102` is smaller than all its other rotations. -/
example : lexScan (![0, 1, 0, 2] : Fin 4 → Fin 3) = (true, 3) := by decide

/-- `0010` is not a smallest rotation. -/
example : lexScan (![0, 0, 1, 0] : Fin 4 → Fin 2) = (false, 5) := by decide

/-- The constant word `0000` is a smallest rotation. -/
example : lexScan (![0, 0, 0, 0] : Fin 4 → Fin 2) = (true, 4) := by decide

/-- The scan agrees with the lexicographic order on the rotations of `0101`. -/
example : ∀ y ∈ tupleRotationOrbit (![0, 1, 0, 1] : Fin 4 → Fin 2), toLex ![0, 1, 0, 1] ≤ toLex y :=
  (lexScan_fst_eq_true_iff _).1 (by decide)

/-! ### Mykkeltveit's set and Algorithm 1 -/

/-- `0100` is positive and its rotation `0010` is not: it lies in `D₄`. -/
example : (![0, 1, 0, 0] : Fin 4 → Fin 2) ∈ mykkeltveitSet 2 4 := by
  refine Or.inl ⟨?_, ?_⟩
  · rw [im_four]
    norm_num
  · rw [show rotateRight (![0, 1, 0, 0] : Fin 4 → Fin 2) = ![0, 0, 1, 0] by decide, im_four]
    norm_num

/-- `0101` has a zero class and is its smallest rotation: it lies in `D₄`. -/
example : (![0, 1, 0, 1] : Fin 4 → Fin 2) ∈ mykkeltveitSet 2 4 := by
  have h1 : embeddingIm (![0, 1, 0, 1] : Fin 4 → Fin 2) = 0 := by
    rw [im_four]
    norm_num
  have h2 : embeddingIm (rotateRight (![0, 1, 0, 1] : Fin 4 → Fin 2)) = 0 := by
    rw [show rotateRight (![0, 1, 0, 1] : Fin 4 → Fin 2) = ![1, 0, 1, 0] by decide, im_four]
    norm_num
  exact Or.inr ⟨forall_embeddingIm_eq_zero_of_rotateRight h1 h2,
    (lexScan_fst_eq_true_iff _).1 (by decide)⟩

/-- Algorithm 1 accepts `0100`. -/
example : mdsMembership (![0, 1, 0, 0] : Fin 4 → Fin 2) = true := by
  unfold mdsMembership
  rw [show rotateRight (![0, 1, 0, 0] : Fin 4 → Fin 2) = ![0, 0, 1, 0] by decide, im_four,
    im_four]
  norm_num

/-- Algorithm 1 rejects `1100`: the rotation `0110` is positive too. -/
example : mdsMembership (![1, 1, 0, 0] : Fin 4 → Fin 2) = false := by
  unfold mdsMembership
  rw [show rotateRight (![1, 1, 0, 0] : Fin 4 → Fin 2) = ![0, 1, 1, 0] by decide, im_four,
    im_four]
  norm_num

/-- Algorithm 1 rejects the negative word `0001`. -/
example : mdsMembership (![0, 0, 0, 1] : Fin 4 → Fin 2) = false := by
  unfold mdsMembership
  rw [show rotateRight (![0, 0, 0, 1] : Fin 4 → Fin 2) = ![1, 0, 0, 0] by decide, im_four,
    im_four]
  norm_num

/-- Algorithm 1 accepts `0101` through the scan. -/
example : mdsMembership (![0, 1, 0, 1] : Fin 4 → Fin 2) = true := by
  have h : (lexScan (![0, 1, 0, 1] : Fin 4 → Fin 2)).1 = true := by decide
  unfold mdsMembership
  rw [show rotateRight (![0, 1, 0, 1] : Fin 4 → Fin 2) = ![1, 0, 1, 0] by decide, im_four,
    im_four]
  norm_num [h]

/- Algorithm 1 rejects `10`. -/
theorem mds_10 : mdsMembership (![1, 0] : Fin 2 → Fin 2) = false := by
  have h : (lexScan (![1, 0] : Fin 2 → Fin 2)).1 = false := by decide
  unfold mdsMembership
  rw [im_two, im_two]
  simp [h]

/-- `1010` is not in `D₄`: Algorithm 1 rejects it. -/
example : (![1, 0, 1, 0] : Fin 4 → Fin 2) ∉ mykkeltveitSet 2 4 := by
  rw [← mdsMembership_eq_true_iff]
  have h : (lexScan (![1, 0, 1, 0] : Fin 4 → Fin 2)).1 = false := by decide
  unfold mdsMembership
  rw [show rotateRight (![1, 0, 1, 0] : Fin 4 → Fin 2) = ![0, 1, 0, 1] by decide, im_four,
    im_four]
  norm_num [h]

/-- Algorithm 1 on `0100` costs `4k = 16`: no scan runs. -/
example : mdsMembershipCost (![0, 1, 0, 0] : Fin 4 → Fin 2) = 16 := by
  unfold mdsMembershipCost
  rw [show rotateRight (![0, 1, 0, 0] : Fin 4 → Fin 2) = ![0, 0, 1, 0] by decide, im_four,
    im_four]
  norm_num

/-- Algorithm 1 on `0101` costs `16 + 5`: the scan runs five iterations. -/
example : mdsMembershipCost (![0, 1, 0, 1] : Fin 4 → Fin 2) = 21 := by
  have h : (lexScan (![0, 1, 0, 1] : Fin 4 → Fin 2)).2 = 5 := by decide
  unfold mdsMembershipCost
  rw [show rotateRight (![0, 1, 0, 1] : Fin 4 → Fin 2) = ![1, 0, 1, 0] by decide, im_four,
    im_four]
  norm_num [h]

/-! ### Minimum decycling sets -/

/-- Mykkeltveit's set of binary words of length 3 is a minimum decycling set. -/
example : IsMinimumDecyclingSet (mykkeltveitSet 2 3) := mykkeltveitSet_isMinimumDecyclingSet

/-- All binary words of length 2 form a decycling set that is not minimum. -/
example : ¬ IsMinimumDecyclingSet (Set.univ : Set (Fin 2 → Fin 2)) := by
  rintro ⟨-, h⟩
  have hD := h _ (mykkeltveitSet_isDecyclingSet (σ := 2) (k := 2))
  have hnot : (![1, 0] : Fin 2 → Fin 2) ∉ mykkeltveitSet 2 2 := by
    rw [← mdsMembership_eq_true_iff, mds_10]
    decide
  have hsub : mykkeltveitSet 2 2 ⊂ Set.univ :=
    Set.ssubset_univ_iff.2 fun he => hnot (by rw [he]; trivial)
  exact absurd hD (not_le.2 (Set.ncard_lt_ncard hsub))

/-- The pure cycle of `0100` has exactly one node in `D₄`, and some rotation of it is not zero. -/
example : ∃! y, y ∈ tupleRotationOrbit (![0, 1, 0, 0] : Fin 4 → Fin 2) ∧
    y ∈ mykkeltveitSet 2 4 :=
  existsUnique_mem_orbit_mykkeltveitSet _

end DomainsTest.Biology.ComputationalBiology.MykkeltveitDecyclingSet
