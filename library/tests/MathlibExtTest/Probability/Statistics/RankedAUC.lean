/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.RankedAUC
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.NormNum

/-!
# Examples of expected ROC area

All computations use exact rational constants in `ℝ`.
-/

open Finset ProbabilityTheory.RankedAUC Convexity

namespace MathlibExtTest.RankedAUC

private def first : Sample 4 := ⟨{0}, by decide⟩
private def lastTwo : Sample 4 := ⟨{2, 3}, by decide⟩
private def sets (b : Bool) : Sample 4 := if b then first else lastTwo

private noncomputable def law (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    StdSimplex ℝ Bool := .duple true false ha hb hab

private noncomputable def half := law (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

-- Two of the three positive-negative pairs are correct when the single positive ranks second.
example : area (Equiv.refl _) (⟨{1}, by decide⟩ : Sample 4) = 2 / 3 := by
  rw [area_eq_pair_fraction]
  norm_num [Finset.compl_eq_univ_sdiff]
  exact_mod_cast (show ((univ \ {1}).filter (fun x : Fin 4 => 1 < x)).card = 2 by decide)

-- Both endpoints at the smallest admissible population size.
example : area (Equiv.refl _) (⟨{0}, by decide⟩ : Sample 2) = 1 ∧
    area (Equiv.swap 0 1) (⟨{0}, by decide⟩ : Sample 2) = 0 := by
  constructor <;> rw [area_eq_rank_sum] <;> norm_num [Fin.sum_univ_two, Equiv.swap_apply_def]

-- The sole negative is vertex 0. In the non-involutive ranking [1, 2, 0], both positives
-- precede it. Using the ranking instead of its inverse to locate vertices gives a different area.
example : area ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
    (⟨{1, 2}, by decide⟩ : Sample 3) = 1 := by
  rw [area_eq_pair_fraction]
  have hc : (univ \ {0, 1} : Finset (Fin 3)) = {2} := by decide
  norm_num [Equiv.swap_apply_def, Finset.compl_eq_univ_sdiff, hc, Finset.filter_singleton,
    show (0 : Fin 3) < 2 by decide, show (1 : Fin 3) < 2 by decide]

-- No legal ROC problem exists at n = 0 or n = 1; the empty and full sets are not samples.
example (s : Sample 1) : False := by have := s.property; omega
example (s : Sample 0) : False := by have := s.property; omega
example (s : Sample 4) : s.val ≠ ∅ ∧ s.val ≠ univ := by
  obtain ⟨ha, hb⟩ := s.property
  constructor <;> intro h <;> simp [h] at *

private theorem half_area : expected half sets (Equiv.refl _) = 1 / 2 := by
  simp only [expected, Fintype.sum_bool, area_eq_rank_sum]
  norm_num [half, law, StdSimplex.duple, Finsupp.single_apply, sets, first, lastTwo,
    Fin.sum_univ_four]

-- At sizes 1 and 2 the positive-negative pair counts are respectively 3 and 4. Zero-mass
-- size 3 has a well-defined zero conditional contribution.
example : weightedMembership half sets 0 = 1 / 6 ∧ weightedMembership half sets 2 = 1 / 8 ∧
    sizeMass half sets 3 = 0 ∧ membershipGivenSize half sets 3 0 = 0 := by
  have hzero : sizeMass half sets 3 = 0 := by
    unfold sizeMass
    rw [sum_filter]
    norm_num [Fintype.sum_bool, sets, first, lastTwo]
  simp [hzero, membershipGivenSize]
  norm_num [weightedMembership, Fintype.sum_bool, half, law, StdSimplex.duple,
    Finsupp.single_apply, sets, first, lastTwo]

-- Substitute the paper's p'_i = E[D] q_i, D = m(n-m), into its printed expression.
-- The q-weighted rank term cancels E[D], but the printed constant is E[m(m+1)]/(2 E[D]).
example :
    let m (ω : Bool) : ℝ := (sets ω).val.card
    let printed := 1 - (∑ i : Fin 4, ((i.val : ℝ) + 1) * weightedMembership half sets i) +
      (∑ ω, half.weights ω * (m ω * (m ω + 1))) /
        (2 * ∑ ω, half.weights ω * (m ω * (4 - m ω)))
    expected half sets (Equiv.refl _) = 1 / 2 ∧ printed = 89 / 168 ∧
      expected half sets (Equiv.refl _) ≠ printed := by
  dsimp only
  rw [half_area]
  norm_num [weightedMembership, Fintype.sum_bool, Fin.sum_univ_four, half, law,
    StdSimplex.duple, Finsupp.single_apply, sets, first, lastTwo]

-- Random size can even reverse a pair's optimal order: vertex 2 is more likely than 0,
-- yet putting 2 in position 0 and 0 in position 2 strictly reduces expected area.
example :
    let μ := law (9 / 20) (11 / 20) (by norm_num) (by norm_num) (by norm_num)
    membership μ sets 0 < membership μ sets 2 ∧
      weightedMembership μ sets 2 < weightedMembership μ sets 0 ∧
      expected μ sets (Equiv.swap 0 2) < expected μ sets (Equiv.refl _) := by
  dsimp only
  simp only [expected, Fintype.sum_bool, area_eq_rank_sum]
  norm_num [membership, weightedMembership, Fintype.sum_bool, Fin.sum_univ_four, law,
    StdSimplex.duple, Finsupp.single_apply, sets, first, lastTwo, Equiv.swap_apply_def]

-- Fixed size on the support only: the other outcome, of size two, has zero posterior mass.
example (r : Equiv.Perm (Fin 4)) :
    let μ := StdSimplex.single (R := ℝ) true
    expected μ sets r = 1 - ((∑ i, ((i.val : ℝ) + 1) * membership μ sets (r i)) - 1) / 3 := by
  dsimp only
  have h (ω : Bool) (hw : (StdSimplex.single (R := ℝ) true).weights ω ≠ 0) :
      (sets ω).val.card = 1 := by
    cases ω <;> simp_all [sets, first, StdSimplex.single]
  rw [expected_eq_rank_sum_of_fixed_size _ _ _ h]
  norm_num

-- At fixed size one, sorting the posterior marginals 3/4 and 1/4 yields expected area 3/4;
-- reversing them yields 1/4. At equal probabilities both tie-breaks give 1/2.
private def singletons (b : Bool) : Sample 2 :=
  if b then ⟨{0}, by decide⟩ else ⟨{1}, by decide⟩

example :
    let μ := law (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    expected μ singletons (Equiv.refl _) = 3 / 4 ∧ expected μ singletons (Equiv.swap 0 1) = 1 / 4 ∧
      expected half singletons (Equiv.refl _) = expected half singletons (Equiv.swap 0 1) := by
  dsimp only
  simp only [expected, Fintype.sum_bool, area_eq_rank_sum]
  norm_num [singletons, half, law, StdSimplex.duple, Finsupp.single_apply, Fin.sum_univ_two,
    Equiv.swap_apply_def]

-- A positive-mass size stratum need not identify the set. Conditioning size-one draws
-- preserves the 3/4 membership probability; conditioning on an absent size gives zero.
example :
    let μ := law (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    sizeMass μ singletons 1 = 1 ∧ membershipGivenSize μ singletons 1 0 = 3 / 4 := by
  dsimp only
  unfold membershipGivenSize sizeMass
  simp_rw [sum_filter]
  norm_num [Fintype.sum_bool, singletons, law, StdSimplex.duple, Finsupp.single_apply]

-- Any tie-breaking obeying the weak order works; in particular the stable descending sort
-- is a genuine permutation attaining the bound for every ranking.
example {Ω : Type*} [Fintype Ω] {n : ℕ} (μ : StdSimplex ℝ Ω) (S : Ω → Sample n)
    (r : Equiv.Perm (Fin n)) : expected μ S r ≤ expected μ S (Tuple.sortDesc
      (weightedMembership μ S)) := expected_le_of_weighted_sorted _ _ (Tuple.antitone_sortDesc _) r

end MathlibExtTest.RankedAUC
