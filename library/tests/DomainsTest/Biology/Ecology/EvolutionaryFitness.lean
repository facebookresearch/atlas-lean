/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EvolutionaryFitness
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Tests for the density criterion for evolutionary strategies

A model of three strategies on `Fin 3` with the discrete metric, counting reference measure, and
densities `1`, `1`, `exp (-t)`: the density criterion applies with `A = {0, 1}` and `B = {2}`, so
`0` is better than `2`; the support clause holds, the strongly-better witnesses are better, and
the singleton `{0}` exercises the subset clause.

Source: O. Kuzenkov and A. Morozov, "Towards the construction of a mathematically rigorous
framework for the modelling of evolutionary fitness", Bulletin of Mathematical Biology 81
(2019), 4675–4700, Definitions 2–4, Theorem 1 (p. 4683), and Appendix A (pp. 4695–4696),
https://doi.org/10.1007/s11538-019-00602-3.
-/

namespace DomainsTest.Biology.EvolutionaryFitness

open WantedExt.Biology.EvolutionaryFitnessWanted MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

/-- Discrete distance on `Fin 3`: `0` on the diagonal, `1` elsewhere. -/
private def discDist : Fin 3 → Fin 3 → ℝ := fun x y => if x = y then 0 else 1

private lemma discDist_self (x : Fin 3) : discDist x x = 0 := by simp [discDist]

private lemma discDist_comm (x y : Fin 3) : discDist x y = discDist y x := by
  by_cases h : x = y
  · subst h
    rfl
  · have h' : y ≠ x := Ne.symm h
    simp [discDist, h, h']

private lemma discDist_nonneg (x y : Fin 3) : 0 ≤ discDist x y := by
  unfold discDist
  split_ifs with h <;> norm_num

private lemma discDist_le_one (x y : Fin 3) : discDist x y ≤ 1 := by
  unfold discDist
  split_ifs with h <;> norm_num

private lemma discDist_triangle (x y z : Fin 3) :
    discDist x z ≤ discDist x y + discDist y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [discDist_self]
    exact add_nonneg (discDist_nonneg _ _) (discDist_nonneg _ _)
  · by_cases hxy : x = y
    · subst hxy
      simp [discDist_self]
    · have h1 : discDist x y = 1 := by simp [discDist, hxy]
      calc discDist x z ≤ 1 := discDist_le_one _ _
        _ = discDist x y := h1.symm
        _ ≤ discDist x y + discDist y z := le_add_of_nonneg_right (discDist_nonneg _ _)

private lemma discDist_eq_zero {x y : Fin 3} (h : discDist x y = 0) : x = y := by
  by_contra hne
  simp [discDist, hne] at h

private lemma discDist_lt_one {x y : Fin 3} (h : discDist x y < 1) : x = y := by
  by_contra hne
  simp [discDist, hne] at h

private instance : MetricSpace (Fin 3) :=
  MetricSpace.ofDistTopology discDist discDist_self discDist_comm discDist_triangle
    (fun s => ⟨fun _ _x hx => ⟨1, one_pos, fun _y hy => (discDist_lt_one hy) ▸ hx⟩,
      fun _ => isOpen_discrete s⟩)
    (fun _ _ h => discDist_eq_zero h)

/-- Densities against the counting measure on `Fin 3`: `0` and `1` keep density `1`, and `2` has
density `exp (-t)` at time `t`. -/
private noncomputable def testDensity : Fin 3 → ℝ → ℝ≥0 :=
  fun x t => if x = 2 then ⟨Real.exp (-t), le_of_lt (Real.exp_pos _)⟩ else 1

private lemma testDensity_zero (t : ℝ) : testDensity 0 t = 1 := by
  simp [testDensity, show (0 : Fin 3) ≠ 2 by decide]

private lemma testDensity_one (t : ℝ) : testDensity 1 t = 1 := by
  simp [testDensity, show (1 : Fin 3) ≠ 2 by decide]

private lemma testDensity_two_coe (t : ℝ) : ((testDensity 2 t : ℝ≥0) : ℝ) = Real.exp (-t) :=
  rfl

/-- The presences of the three-strategy model. -/
private noncomputable def testPresence : ℝ → Measure (Fin 3) :=
  fun t => Measure.count.withDensity (fun x => (testDensity x t : ℝ≥0∞))

private lemma testPresence_singleton (t : ℝ) (x : Fin 3) :
    testPresence t {x} = (testDensity x t : ℝ≥0∞) := by
  rw [testPresence, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma disjoint_singleton_of_ne {x y : Fin 3} (h : x ≠ y) :
    Disjoint ({x} : Set (Fin 3)) {y} := by
  rw [Set.disjoint_left]
  intro a ha1 ha2
  simp only [Set.mem_singleton_iff] at ha1 ha2
  exact h (ha1.symm.trans ha2)

open scoped Classical in
private lemma testPresence_eq_sum (t : ℝ) (A : Set (Fin 3)) :
    testPresence t A = ∑ x ∈ A.toFinset, (testDensity x t : ℝ≥0∞) := by
  have hdisj : (↑A.toFinset : Set (Fin 3)).PairwiseDisjoint (fun x => ({x} : Set (Fin 3))) := by
    intro x _ y _ hne
    exact disjoint_singleton_of_ne hne
  have hU : (⋃ x ∈ A.toFinset, ({x} : Set (Fin 3))) = A := by
    ext y
    simp [Set.mem_toFinset]
  have hmeas : ∀ b ∈ A.toFinset, MeasurableSet (({b} : Set (Fin 3))) :=
    fun b _ => measurableSet_singleton b
  have hsum : testPresence t (⋃ x ∈ A.toFinset, ({x} : Set (Fin 3))) =
      ∑ x ∈ A.toFinset, testPresence t {x} :=
    measure_biUnion_finset hdisj hmeas
  rw [hU] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro x _
  exact testPresence_singleton t x

open scoped Classical in
private lemma testPresence_real_eq_sum (t : ℝ) (A : Set (Fin 3)) :
    (testPresence t).real A = ∑ x ∈ A.toFinset, ((testDensity x t : ℝ≥0) : ℝ) := by
  have h1 : (testPresence t).real A = (testPresence t A).toReal := rfl
  rw [h1, testPresence_eq_sum t A, ENNReal.toReal_sum (fun a _ => ENNReal.coe_ne_top)]
  apply Finset.sum_congr rfl
  intro x _
  exact ENNReal.coe_toReal _

open scoped Classical in
private lemma testSmooth : ∀ A : Set (Fin 3), MeasurableSet A →
    ContDiffOn ℝ ∞ (fun t => (testPresence t).real A) (Set.Ici 0) := by
  intro A _
  have hfun : (fun t => (testPresence t).real A) =
      (fun t => ∑ x ∈ A.toFinset, ((testDensity x t : ℝ≥0) : ℝ)) := by
    funext t
    exact testPresence_real_eq_sum t A
  rw [hfun]
  apply ContDiffOn.sum
  intro x _
  by_cases hx : x = 2
  · have h2 : (fun t => ((testDensity x t : ℝ≥0) : ℝ)) = (fun t => Real.exp (-t)) := by
      funext t
      subst hx
      exact testDensity_two_coe t
    rw [h2]
    fun_prop
  · have h1 : (fun t => ((testDensity x t : ℝ≥0) : ℝ)) = (fun _ => (1 : ℝ)) := by
      funext t
      simp [testDensity, hx]
    rw [h1]
    exact contDiff_const.contDiffOn

private lemma testUniv_eq : (Set.univ : Set (Fin 3)) = {0} ∪ {1} ∪ {2} := by
  ext x
  fin_cases x <;> simp

private lemma testPresence_univ_eq (t : ℝ) :
    testPresence t Set.univ =
      ((1 : ℝ≥0) : ℝ≥0∞) + ((1 : ℝ≥0) : ℝ≥0∞) + ((testDensity 2 t : ℝ≥0) : ℝ≥0∞) := by
  have h01 : Disjoint ({0} : Set (Fin 3)) {1} := disjoint_singleton_of_ne (by decide)
  have h012 : Disjoint ((({0} : Set (Fin 3)) ∪ {1})) {2} := by
    rw [Set.disjoint_union_left]
    exact ⟨disjoint_singleton_of_ne (by decide), disjoint_singleton_of_ne (by decide)⟩
  rw [testUniv_eq, measure_union h012 (measurableSet_singleton 2),
    measure_union h01 (measurableSet_singleton 1), testPresence_singleton,
    testPresence_singleton, testPresence_singleton, testDensity_zero, testDensity_one]

private lemma testFinite : ∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (testPresence t) := by
  intro t _
  rw [isFiniteMeasure_iff, testPresence_univ_eq]
  apply lt_top_iff_ne_top.mpr
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩, ENNReal.coe_ne_top⟩

private lemma testDensity_two_le_one (t : ℝ) (ht : 0 ≤ t) : testDensity 2 t ≤ 1 := by
  have hexp : Real.exp (-t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr ht
  have hcoe : ((testDensity 2 t : ℝ≥0) : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [testDensity_two_coe]
    simpa using hexp
  exact NNReal.coe_le_coe.mp hcoe

private lemma testBounded :
    ∃ c : ℝ≥0, ∀ t : ℝ, 0 ≤ t → testPresence t Set.univ ≤ (c : ℝ≥0∞) := by
  refine ⟨3, fun t ht => ?_⟩
  rw [testPresence_univ_eq]
  have hle : (1 : ℝ≥0) + 1 + testDensity 2 t ≤ 3 :=
    calc (1 : ℝ≥0) + 1 + testDensity 2 t ≤ 1 + 1 + 1 := add_le_add le_rfl
            (testDensity_two_le_one t ht)
      _ = 3 := by norm_num
  calc ((1 : ℝ≥0) : ℝ≥0∞) + ((1 : ℝ≥0) : ℝ≥0∞) + ((testDensity 2 t : ℝ≥0) : ℝ≥0∞)
      = ((((1 : ℝ≥0) + 1 + testDensity 2 t : ℝ≥0)) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_add]
    _ ≤ ((3 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hle

private lemma testMeas (t : ℝ) : Measurable (fun x => testDensity x t) :=
  continuous_of_discreteTopology.measurable

private lemma testSupportZero : ∀ t : ℝ, 0 ≤ t → (0 : Fin 3) ∈ (testPresence t).support := by
  intro t _
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have h0U : (0 : Fin 3) ∈ U := mem_nhds_discrete.mp hU
  have hsub : ({0} : Set (Fin 3)) ⊆ U := Set.singleton_subset_iff.mpr h0U
  have hle : testPresence t {0} ≤ testPresence t U := measure_mono hsub
  have hpos : 0 < testPresence t {0} := by
    rw [testPresence_singleton, testDensity_zero, ENNReal.coe_pos]
    exact one_pos
  exact lt_of_lt_of_le hpos hle

private lemma testSupportTwo : ∀ t : ℝ, 0 ≤ t → (2 : Fin 3) ∈ (testPresence t).support := by
  intro t _
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have h2U : (2 : Fin 3) ∈ U := mem_nhds_discrete.mp hU
  have hsub : ({2} : Set (Fin 3)) ⊆ U := Set.singleton_subset_iff.mpr h2U
  have hle : testPresence t {2} ≤ testPresence t U := measure_mono hsub
  have hpos : 0 < testPresence t {2} := by
    rw [testPresence_singleton, ENNReal.coe_pos, ← NNReal.coe_pos, testDensity_two_coe]
    exact Real.exp_pos _
  exact lt_of_lt_of_le hpos hle

private lemma testLocal :
    ∃ N : Set (Fin 3), N ∈ 𝓝 2 ∧ Measure.count N < (⊤ : ℝ≥0∞) := by
  refine ⟨{2}, mem_nhds_discrete.mpr rfl, ?_⟩
  rw [Measure.count_singleton]
  exact ENNReal.one_lt_top

private lemma testMemA : ({0, 1} : Set (Fin 3)) ∈ 𝓝 0 := mem_nhds_discrete.mpr (by simp)

private lemma testMemB : ({2} : Set (Fin 3)) ∈ 𝓝 2 := mem_nhds_discrete.mpr rfl

private lemma testMeasA : MeasurableSet ({0, 1} : Set (Fin 3)) :=
  (measurableSet_singleton 1).insert 0

private lemma testMeasB : MeasurableSet ({2} : Set (Fin 3)) := measurableSet_singleton 2

private lemma testRatio : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ (t : ℝ) in atTop,
    ∀ v' ∈ ({0, 1} : Set (Fin 3)), ∀ w' ∈ ({2} : Set (Fin 3)),
      (testDensity w' t : ℝ≥0∞) / (testDensity v' t : ℝ≥0∞) < ε := by
  intro ε hε
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hIio : Set.Iio ((ε : ℝ)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hεR
  have hev : ∀ᶠ (t : ℝ) in atTop, Real.exp (-t) < (ε : ℝ) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually hIio
  filter_upwards [hev] with t ht v' hv' w' hw'
  simp only [Set.mem_singleton_iff] at hw'
  subst hw'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
  have hlt : (testDensity 2 t : ℝ≥0) < ε := by
    rw [← NNReal.coe_lt_coe, testDensity_two_coe]
    exact ht
  have hENC : ((testDensity 2 t : ℝ≥0) : ℝ≥0∞) < (ε : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hlt
  rcases hv' with rfl | rfl
  · rw [testDensity_zero]
    simpa using hENC
  · rw [testDensity_one]
    simpa using hENC

private theorem test_betterStrategy : BetterStrategy testPresence 0 2 :=
  betterStrategy_of_uniform_densityRatio testPresence Measure.count testDensity testFinite
    testSmooth testBounded (fun t _ => testMeas t) (fun _ _ => rfl) 0 2 testSupportZero
    testSupportTwo testLocal {0, 1} {2} testMemA testMemB testMeasA testMeasB testRatio

example : ∀ t : ℝ, 0 ≤ t → (0 : Fin 3) ∈ (testPresence t).support ∧
    (2 : Fin 3) ∈ (testPresence t).support :=
  test_betterStrategy.1

example : ∃ A' B' : Set (Fin 3), A' ∈ 𝓝 (0 : Fin 3) ∧ B' ∈ 𝓝 (2 : Fin 3) ∧
    BetterSet testPresence A' B' := by
  obtain ⟨_, A', B', hA', hB', hSB⟩ := test_betterStrategy
  exact ⟨A', B', hA', hB', hSB.1⟩

example : ∃ B' : Set (Fin 3), B' ∈ 𝓝 (2 : Fin 3) ∧ BetterSet testPresence {0} B' := by
  obtain ⟨_, A', B', hA', hB', hSB⟩ := test_betterStrategy
  have h0mem : (0 : Fin 3) ∈ A' := mem_nhds_discrete.mp hA'
  have hsub : ({0} : Set (Fin 3)) ⊆ A' := Set.singleton_subset_iff.mpr h0mem
  have hpos : ∃ t : ℝ, 0 ≤ t ∧ 0 < testPresence t {0} := by
    refine ⟨0, le_rfl, ?_⟩
    rw [testPresence_singleton, testDensity_zero, ENNReal.coe_pos]
    exact one_pos
  exact ⟨B', hB', hSB.2 {0} hsub (measurableSet_singleton 0) hpos⟩

end DomainsTest.Biology.EvolutionaryFitness
