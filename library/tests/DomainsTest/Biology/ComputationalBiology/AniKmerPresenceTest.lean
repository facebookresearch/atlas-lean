/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.AniKmerPresenceTest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the binomial `k`-mer test for microbial presence above an ANI threshold

The examples use `k = 2`, so that the survival probability `a ^ k` differs from the ANI `a`, and
asymmetric probabilities (`a = 2 / 3`, `A = 4 / 5`), so that a model that ignores `k` or swaps
survival and mutation gives different values.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.AniKmerPresenceTest

open MeasureTheory ProbabilityTheory Set unitInterval
open MathlibExt.Probability.Statistics.ExactTests
open Domains.Biology.ComputationalBiology.AniKmerPresenceTest

/-- The ANI `1 / 2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The ANI `2 / 3`. -/
noncomputable def twoThirds : I := ⟨2 / 3, by norm_num, by norm_num⟩

/-- The binomial upper tail `P(Bin(2, p) ≥ 1) = 1 - (1 - p) ^ 2`. -/
theorem binomTail_two_one (p : ℝ) : binomTail 2 1 p = 1 - (1 - p) ^ 2 := by
  rw [binomTail, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  norm_num
  ring

/-- The binomial upper tail `P(Bin(2, p) ≥ 2) = p ^ 2`. -/
theorem binomTail_two_two (p : ℝ) : binomTail 2 2 p = p ^ 2 := by
  simp [binomTail]

/-! ### `mutatedSketch` -/

/-- With `k = 2` and ANI `2 / 3`, the sketch `{0, 1}` mutates to `{0}` with probability
`(4 / 9) (5 / 9) = 20 / 81`. -/
theorem mutatedSketch_singleton :
    (mutatedSketch ({0, 1} : Finset (Fin 3)) 2 twoThirds).real
      {(({0} : Finset (Fin 3)) : Set (Fin 3))} = 20 / 81 := by
  simp only [mutatedSketch]
  rw [setBernoulli_real_singleton _ (by intro x hx; simp_all) (Finset.finite_toSet _),
    ← Finset.coe_sdiff, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.Icc.coe_pow]
  norm_num [show (({0, 1} : Finset (Fin 3)) \ {0}).card = 1 by decide, twoThirds]

/-- The value `20 / 81` is not the `k = 1` value `(2 / 3) (1 / 3) = 2 / 9`. -/
example : (mutatedSketch ({0, 1} : Finset (Fin 3)) 2 twoThirds).real
    {(({0} : Finset (Fin 3)) : Set (Fin 3))} ≠ 2 / 9 := by
  rw [mutatedSketch_singleton]
  norm_num

/-- Both sketched `k`-mers survive with probability `(4 / 9) ^ 2 = 16 / 81`. -/
example : (mutatedSketch ({0, 1} : Finset (Fin 3)) 2 twoThirds).real
    {(({0, 1} : Finset (Fin 3)) : Set (Fin 3))} = 16 / 81 := by
  simp only [mutatedSketch]
  rw [setBernoulli_real_singleton _ subset_rfl (Finset.finite_toSet _), ← Finset.coe_sdiff,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Set.Icc.coe_pow]
  norm_num [show (({0, 1} : Finset (Fin 3)) \ {0, 1}).card = 0 by decide, twoThirds]

/-- Mutation never creates a `k`-mer outside the sketch: `{2}` has probability `0`. -/
example : (mutatedSketch ({0, 1} : Finset (Fin 3)) 2 twoThirds).real
    {(({2} : Finset (Fin 3)) : Set (Fin 3))} = 0 := by
  simp only [mutatedSketch]
  rw [measureReal_def, setBernoulli_singleton_of_not_subset _ (by simp), ENNReal.toReal_zero]

/-! ### `exclusiveKmers` -/

/-- Three sketches `{0, 1}`, `{1, 2}`, `{2, 3}` of `Fin 4`. -/
def chain : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

/-- The exclusive `k`-mers of the first sketch are `{0}`. -/
example : exclusiveKmers chain 0 = {0} := by
  ext x
  fin_cases x <;> simp [exclusiveKmers, chain, Fin.exists_fin_succ]

/-- The middle sketch has no exclusive `k`-mers. -/
example : exclusiveKmers chain 1 = ∅ := by
  ext x
  fin_cases x <;> simp [exclusiveKmers, chain, Fin.exists_fin_succ]

/-- The exclusive `k`-mers of the last sketch are `{3}`. -/
example : exclusiveKmers chain 2 = {3} := by
  ext x
  fin_cases x <;> simp [exclusiveKmers, chain, Fin.exists_fin_succ]

/-- The exclusive `k`-mers of the first sketch are not the whole sketch `{0, 1}`. -/
example : exclusiveKmers chain 0 ≠ ((chain 0 : Finset (Fin 4)) : Set (Fin 4)) := by
  intro h
  have h1 : (1 : Fin 4) ∈ exclusiveKmers chain 0 := by
    rw [h]
    simp [chain]
  simp [exclusiveKmers, chain, Fin.exists_fin_succ] at h1

/-! ### `hypothesisBoundary` -/

/-- With `n = 2`, `k = 2`, `A = 4 / 5` and `α = 3 / 5`, the boundary is `1`: the tails at
`A ^ 2 = 16 / 25` are `544 / 625 ≥ 3 / 5` and `256 / 625 < 3 / 5`. -/
example : hypothesisBoundary 2 2 (4 / 5) (3 / 5) = 1 := by
  classical
  unfold hypothesisBoundary binomQuantileCut
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by rw [binomTail_two_one]; norm_num, fun q hq hq2 => ?_⟩
  interval_cases q
  rw [binomTail_two_two]
  norm_num

/-- With `k = 1` instead, the boundary is `2`, since `P(Bin(2, 4 / 5) ≥ 2) = 16 / 25 ≥ 3 / 5`. -/
example : hypothesisBoundary 2 1 (4 / 5) (3 / 5) = 2 := by
  classical
  unfold hypothesisBoundary binomQuantileCut
  rw [Nat.findGreatest_eq_iff]
  refine ⟨le_rfl, fun _ => by rw [binomTail_two_two]; norm_num, fun q hq hq2 => ?_⟩
  omega

/-- At the lower level `2 / 5` the boundary for `k = 2` is `2`, since `256 / 625 ≥ 2 / 5`. -/
example : hypothesisBoundary 2 2 (4 / 5) (2 / 5) = 2 :=
  binomQuantileCut_eq_of_le_of_lt (by norm_num) ⟨by norm_num, by norm_num⟩
    (by rw [binomTail_two_two]; norm_num) (by rw [binomTail_of_lt (by norm_num)]; norm_num)

/-! ### `altSignificanceANI` -/

/-- With `n = 2`, `k = 2`, `A = 4 / 5` and `α = 9 / 16`, the boundary is `1`. -/
theorem boundary_nine_sixteenths : hypothesisBoundary 2 2 (4 / 5) (9 / 16) = 1 := by
  classical
  unfold hypothesisBoundary binomQuantileCut
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by rw [binomTail_two_one]; norm_num, fun q hq hq2 => ?_⟩
  interval_cases q
  rw [binomTail_two_two]
  norm_num

/-- The alternative significance ANI is `1 / 2`: the Clopper–Pearson lower endpoint at cut `1` and
level `7 / 8` is `1 / 4`, which solves `1 - (1 - p) ^ 2 = 7 / 16`, and `(1 / 4) ^ (1 / 2) = 1 / 2`.
-/
theorem altSignificanceANI_value : altSignificanceANI 2 2 (4 / 5) (9 / 16) = 1 / 2 := by
  have hL : binomAltLevel 2 ((4 / 5) ^ 2) (9 / 16) = (1 / 2) ^ 2 := by
    unfold binomAltLevel
    rw [show binomQuantileCut 2 ((4 / 5) ^ 2) (9 / 16) = 1 from boundary_nine_sixteenths]
    exact clopperPearsonLower_eq_of_binomTail_eq le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩
      (by rw [binomTail_two_one]; norm_num)
  unfold altSignificanceANI
  rw [hL, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]

/-- The alternative significance ANI is not the alternative level `1 / 4` itself. -/
example : altSignificanceANI 2 2 (4 / 5) (9 / 16) ≠ 1 / 4 := by
  rw [altSignificanceANI_value]
  norm_num

/-- The alternative significance ANI `1 / 2` is at most the threshold `4 / 5`. -/
example : altSignificanceANI 2 2 (4 / 5) (9 / 16) ≤ 4 / 5 :=
  (altSignificanceANI_spec (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    boundary_nine_sixteenths.ge).2.2.2.1

/-! ### `sampleSketch` -/

/-- Two one-`k`-mer sketches `{0}` and `{1}` of `Fin 2`. -/
def pair : Fin 2 → Finset (Fin 2) := ![{0}, {1}]

/-- The ANIs `1 / 2` and `2 / 3` of the two references. -/
noncomputable def pairANI : Fin 2 → I := ![half, twoThirds]

/-- With `k = 2`, the sample is empty with probability `(1 - 1 / 4) (1 - 4 / 9) = 5 / 12`. -/
theorem sampleSketch_empty : (sampleSketch pair 2 pairANI).real {∅} = 5 / 12 := by
  have hU : Measurable fun T : Fin 2 → Set (Fin 2) => ⋃ j, T j :=
    Measurable.of_mem fun x => by
      simp only [Set.mem_iUnion]
      exact Measurable.exists fun j => (measurable_pi_apply j).mem
  have hpre : (fun T : Fin 2 → Set (Fin 2) => ⋃ j, T j) ⁻¹' {∅} =
      Set.univ.pi fun _ => {∅} := by
    ext T
    simp [Set.iUnion_eq_empty, Set.mem_pi]
  rw [sampleSketch, map_measureReal_apply hU (measurableSet_singleton _), hpre, measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  simp only [mutatedSketch, ← measureReal_def]
  rw [setBernoulli_real_singleton _ (Set.empty_subset _) (Finset.finite_toSet _),
    setBernoulli_real_singleton _ (Set.empty_subset _) (Finset.finite_toSet _)]
  norm_num [pair, pairANI, half, twoThirds, Set.Icc.coe_pow]

/-- The value `5 / 12` is not the `k = 1` value `(1 / 2) (1 / 3) = 1 / 6`. -/
example : (sampleSketch pair 2 pairANI).real {∅} ≠ 1 / 6 := by
  rw [sampleSketch_empty]
  norm_num

/-- The exclusive count of the first reference is `Bin(1, 1 / 4)`: it is at least `1` with
probability `1 / 4`. -/
example : (sampleSketch pair 2 pairANI).real {S | 1 ≤ (S ∩ exclusiveKmers pair 0).ncard} =
    1 / 4 := by
  have hex : exclusiveKmers pair 0 = {0} := by
    ext x
    fin_cases x <;> simp [exclusiveKmers, pair, Fin.exists_fin_succ]
  rw [sampleSketch_real_le_ncard_inter_exclusiveKmers, hex, Set.ncard_singleton]
  norm_num [binomTail, pairANI, half]

end DomainsTest.Biology.ComputationalBiology.AniKmerPresenceTest
