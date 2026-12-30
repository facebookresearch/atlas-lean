/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.KingmanFiniteShape
import Mathlib.Tactic.NormNum

/-! # Tests of the finite Kingman and extended white-noise shape law -/

open MeasureTheory Finset
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Combinatorics.Horton
open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.KingmanFiniteShape

-- Among four leaves, two cherries characterize the balanced shape. There are six choices
-- of the first merging pair, and only its complementary pair produces two cherries.
private abbrev balanced (s : Shape) := branchCount (some s) 2 = 2

private lemma six_histories :
    (univ.filter fun h : RankedHistory 4 => balanced (kingmanShape h)).card = 6 := by decide

private lemma balanced_mass : randomJoining 4 {h | balanced (kingmanShape h)} = (1 / 3 : ℝ≥0∞) := by
  let S := univ.filter fun h : RankedHistory 4 => balanced (kingmanShape h)
  have eq : {h | balanced (kingmanShape h)} = (S : Set (RankedHistory 4)) := by ext; simp [S]
  rw [eq, ← sum_measure_singleton]
  simp_rw [randomJoining_singleton]
  rw [sum_const, show S.card = 6 from six_histories]
  rw [nsmul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num [Nat.factorial]; finiteness)
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, Nat.factorial]

example (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    (Measure.pi fun _ : Fin 3 => μ) {w | balanced (extendedShape (List.ofFn w))} = 1 / 3 := by
  exact ((kingman_whiteNoise_shape_law μ 3) {s | balanced s}).symm.trans balanced_mass

-- Zero valleys give one leaf on both sides, with probability one.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    randomJoining 1 {h | kingmanShape h = leaf} = 1 := by
  have h := (kingman_whiteNoise_shape_law μ 0) {s | s = leaf}
  simpa [List.ofFn_zero, show extendedShape ([] : List ℝ) = leaf from rfl] using h

-- Direct shape checks distinguish a central valley from an end valley. The magnitudes
-- of the entries need not be equally spaced.
example : extendedShape ([7, 1, 12] : List ℕ) = fork (fork leaf leaf) (fork leaf leaf) := rfl

example : extendedShape ([1, 7, 12] : List ℕ) = fork leaf (fork leaf (fork leaf leaf)) := rfl

-- Once-pruned Kingman shapes have the ordinary (not extended) noise law for the same sample.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) (A : Set (Option Shape)) :
    randomJoining (n + 1) {h | prune (some (kingmanShape h)) ∈ A} =
      (Measure.pi fun _ : Fin n => μ) {w | noiseShape (List.ofFn w) ∈ A} :=
  pruned_law_of_sameShapeLaw (kingman_whiteNoise_shape_law μ n) A

end DomainsTest.Biology.PopulationGenetics.Coalescent.KingmanFiniteShape
