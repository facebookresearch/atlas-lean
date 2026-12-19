/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1026LowerBoundSqrtTwoHolds

/-! # Tests for the lower bound in Erdős Problem 1026 -/

open Filter MathlibExt.Combinatorics.ErdosProblem1026Wanted

private noncomputable def increasingWeights {n : ℕ} (i : Fin n) : ℝ :=
  (i.val : ℝ) + 1

private noncomputable def decreasingWeights {n : ℕ} (i : Fin n) : ℝ :=
  (n : ℝ) - i.val

example :
    ∀ᶠ n : ℕ in atTop, ∃ I : Finset (Fin n),
      StrictMonoOn (increasingWeights (n := n)) ↑I ∧
      (1 / Real.sqrt 2 - 1 / 4) / Real.sqrt (n : ℝ) * (∑ i : Fin n, increasingWeights i) ≤
        ∑ i ∈ I, increasingWeights i := by
  have h := lowerBoundSqrtTwo_holds
  change (1 / Real.sqrt 2 : ℝ) ∈ admissibleConstants at h
  filter_upwards [h (1 / 4) (by norm_num)] with n hn
  have hmono : StrictMono (increasingWeights (n := n)) := by
    intro i j hij
    have hval : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast (show i.val < j.val from hij)
    exact add_lt_add_left hval 1
  obtain ⟨S, ⟨I, hI, rfl⟩, hsum⟩ := hn increasingWeights hmono.injective
    (fun i => add_pos_of_nonneg_of_pos (Nat.cast_nonneg i.val) zero_lt_one)
  refine ⟨I, ?_, hsum⟩
  intro i hi j hj hij
  rcases hI with hInc | hDec
  · exact (hInc hi hj hij.le).lt_of_ne (hmono.injective.ne hij.ne)
  · exact ((hmono hij).not_ge (hDec hi hj hij.le)).elim

example :
    ∀ᶠ n : ℕ in atTop, ∃ I : Finset (Fin n),
      StrictAntiOn (decreasingWeights (n := n)) ↑I ∧
      (1 / Real.sqrt 2 - 1 / 4) / Real.sqrt (n : ℝ) * (∑ i : Fin n, decreasingWeights i) ≤
        ∑ i ∈ I, decreasingWeights i := by
  have h := lowerBoundSqrtTwo_holds
  change (1 / Real.sqrt 2 : ℝ) ∈ admissibleConstants at h
  filter_upwards [h (1 / 4) (by norm_num)] with n hn
  have hanti : StrictAnti (decreasingWeights (n := n)) := by
    intro i j hij
    exact sub_lt_sub_left (by exact_mod_cast (show i.val < j.val from hij)) _
  obtain ⟨S, ⟨I, hI, rfl⟩, hsum⟩ := hn decreasingWeights hanti.injective
    (fun i => sub_pos.mpr (by exact_mod_cast i.isLt))
  refine ⟨I, ?_, hsum⟩
  intro i hi j hj hij
  rcases hI with hInc | hDec
  · exact ((hanti hij).not_ge (hInc hi hj hij.le)).elim
  · exact (hDec hi hj hij.le).lt_of_ne (hanti.injective.ne hij.ne.symm)
