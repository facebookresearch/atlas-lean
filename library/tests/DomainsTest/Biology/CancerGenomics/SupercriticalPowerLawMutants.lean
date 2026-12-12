/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Tests for the walk combinatorics of branching populations under power-law mutation rates

Concrete checks of the definitions of
`Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants` on a four-trait diamond graph
`0 → 1 → 3`, `0 → 2 → 3` with unit labels, a neutral trait `1` and deleterious traits `2` and
`3`, with positive and negative cases.
-/

open MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants
open MathlibExt.Probability.Process MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.SupercriticalPowerLawMutants

/-- The edges of the diamond graph. -/
def dEdges : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 3), (2, 3)}

/-- The diamond landscape: unit labels, `α = (3, 3, 2, 1)`, `β = 1`, so `λ = (2, 2, 1, 0)`,
and coefficients `1 / 4`. -/
noncomputable def D : Landscape (Fin 4) where
  wt := 0
  adj a b := (a, b) ∈ dEdges
  label _ _ := 1
  birth := ![3, 3, 2, 1]
  death _ := 1
  mutCoeff _ _ := 1 / 4

instance (a b : Fin 4) : Decidable (D.adj a b) := inferInstanceAs (Decidable ((a, b) ∈ dEdges))

theorem growth_one : D.growth 1 = 2 := by norm_num [Landscape.growth, D]
theorem growth_two_ne : D.growth 2 ≠ D.growth D.wt := by norm_num [Landscape.growth, D]

theorem mem_walksTo_013 : [0, 1, 3] ∈ D.walksTo 3 := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  decide

theorem mem_walksTo_023 : [0, 2, 3] ∈ D.walksTo 3 := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  decide

theorem not_mem_walksTo_03 : [0, 3] ∉ D.walksTo 3 := by
  rintro ⟨-, -, h⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at h
  revert h
  decide

theorem not_mem_walksTo_13 : [1, 3] ∉ D.walksTo 3 := by
  rintro ⟨h, -, -⟩
  simp [D] at h

/-- The only walks from `0` to `3` in the diamond are `[0, 1, 3]` and `[0, 2, 3]`. -/
theorem walksTo_three {γ : List (Fin 4)} (h : γ ∈ D.walksTo 3) :
    γ = [0, 1, 3] ∨ γ = [0, 2, 3] := by
  obtain ⟨hhead, hlast, hchain⟩ := h
  rcases γ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
    exact absurd (hhead.symm.trans hlast) (by decide)
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hhead hlast
    subst hhead hlast
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
    revert hchain
    decide
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hhead hlast
    subst hhead hlast
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
    obtain ⟨h1, h2⟩ := hchain
    fin_cases b <;> revert h1 h2 <;> decide
  · exfalso
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.isChain_cons_cons] at hchain
    obtain ⟨h1, h2, h3, -⟩ := hchain
    fin_cases b <;> fin_cases c <;> fin_cases d <;> revert h1 h2 h3 <;> decide

theorem walkLength_013 : D.walkLength [0, 1, 3] = 2 := by
  norm_num [Landscape.walkLength, D]

theorem walkLength_023 : D.walkLength [0, 2, 3] = 2 := by
  norm_num [Landscape.walkLength, D]

theorem walkLength_013_ne : D.walkLength [0, 1, 3] ≠ 3 := by
  rw [walkLength_013]; norm_num

theorem walkLength_singleton : D.walkLength [0] = 0 := rfl

theorem neutralCount_013 : D.neutralCount [0, 1, 3] = 1 := by
  norm_num [Landscape.neutralCount, Landscape.growth, D]

theorem neutralCount_023 : D.neutralCount [0, 2, 3] = 0 := by
  norm_num [Landscape.neutralCount, Landscape.growth, D]

theorem neutralWeight_013 : D.neutralWeight [0, 1, 3] = 3 / 4 := by
  norm_num [Landscape.neutralWeight, Landscape.growth, D]

theorem neutralWeight_023 : D.neutralWeight [0, 2, 3] = 1 := by
  norm_num [Landscape.neutralWeight, Landscape.growth, D]

theorem deleteriousWeight_013 : D.deleteriousWeight [0, 1, 3] = 3 / 4 := by
  norm_num [Landscape.deleteriousWeight, Landscape.growth, D]

theorem deleteriousWeight_023 : D.deleteriousWeight [0, 2, 3] = 3 / 4 := by
  norm_num [Landscape.deleteriousWeight, Landscape.growth, D]

theorem deleteriousWeight_013_ne : D.deleteriousWeight [0, 1, 3] ≠ 1 := by
  rw [deleteriousWeight_013]; norm_num

theorem neutralTimes_013 : D.neutralTimes 0 [0, 1, 3] = [1] := by
  norm_num [Landscape.neutralTimes, Landscape.growth, D]

theorem neutralTimes_023 : D.neutralTimes 0 [0, 2, 3] = [] := by
  norm_num [Landscape.neutralTimes, Landscape.growth, D]

theorem iteratedIntegral_nil (t : ℝ) : iteratedIntegral [] t = 1 := rfl

theorem iteratedIntegral_one_four : iteratedIntegral [1] 4 = 3 := by
  norm_num [iteratedIntegral]

/-- The integral `∫_3^t ∫_1^u ds du = t² / 2 - t - 3 / 2` at `t = 5`. -/
theorem iteratedIntegral_three_one_five : iteratedIntegral [3, 1] 5 = 6 := by
  have h : ∫ u in (3 : ℝ)..5, iteratedIntegral [1] u = ∫ u in (3 : ℝ)..5, (u - 1) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    simp only [iteratedIntegral, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [max_eq_left (by linarith [hu.1])]
  have h5 : max (5 : ℝ) 3 = 5 := by norm_num
  have hs := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) (1 : ℝ) (a := 3) (b := 5)
  rw [iteratedIntegral, h5, h, hs, integral_id]
  norm_num

theorem iteratedIntegral_three_one_ne : iteratedIntegral [3, 1] 5 ≠ 4 := by
  rw [iteratedIntegral_three_one_five]; norm_num

theorem iteratedIntegral_three_one_two : iteratedIntegral [3, 1] 2 = 0 := by
  rw [iteratedIntegral, max_eq_right (by norm_num), intervalIntegral.integral_same]

theorem timeFactor_013 : D.timeFactor [0, 1, 3] 4 = 3 := by
  rw [Landscape.timeFactor, neutralTimes_013, List.reverse_singleton, iteratedIntegral_one_four]

theorem timeFactor_023 (t : ℝ) : D.timeFactor [0, 2, 3] t = 1 := by
  rw [Landscape.timeFactor, neutralTimes_023, List.reverse_nil, iteratedIntegral_nil]

theorem walkWeight_013 : D.walkWeight [0, 1, 3] 4 = 27 / 16 := by
  rw [Landscape.walkWeight, deleteriousWeight_013, neutralWeight_013, timeFactor_013]
  norm_num

theorem walkWeight_023 : D.walkWeight [0, 2, 3] 4 = 3 / 4 := by
  rw [Landscape.walkWeight, deleteriousWeight_023, neutralWeight_023, timeFactor_023]
  norm_num

theorem walkWeight_023_ne : D.walkWeight [0, 2, 3] 4 ≠ D.walkWeight [0, 1, 3] 4 := by
  rw [walkWeight_023, walkWeight_013]; norm_num

theorem walkLength_image_three : D.walkLength '' D.walksTo 3 = {2} := by
  ext x
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rcases walksTo_three hγ with rfl | rfl
    · exact walkLength_013
    · exact walkLength_023
  · rintro rfl
    exact ⟨_, mem_walksTo_013, walkLength_013⟩

theorem minLength_three : D.minLength 3 = 2 := by
  rw [Landscape.minLength, walkLength_image_three, csInf_singleton]

theorem minLength_three_ne : D.minLength 3 ≠ 1 := by
  rw [minLength_three]; norm_num

theorem maxNeutral_three : D.maxNeutral 3 = 1 := by
  have h : D.neutralCount '' {γ | γ ∈ D.walksTo 3 ∧ D.walkLength γ = D.minLength 3} =
      {1, 0} := by
    ext k
    constructor
    · rintro ⟨γ, ⟨hγ, -⟩, rfl⟩
      rcases walksTo_three hγ with rfl | rfl
      · simp [neutralCount_013]
      · simp [neutralCount_023]
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨mem_walksTo_013, by rw [walkLength_013, minLength_three]⟩, neutralCount_013⟩
      · exact ⟨_, ⟨mem_walksTo_023, by rw [walkLength_023, minLength_three]⟩, neutralCount_023⟩
  rw [Landscape.maxNeutral, h, csSup_pair]
  rfl

theorem maxNeutral_three_ne : D.maxNeutral 3 ≠ 0 := by
  rw [maxNeutral_three]; norm_num

theorem admissibleWalks_three : D.admissibleWalks 3 = {[0, 1, 3]} := by
  ext γ
  constructor
  · rintro ⟨hγ, -, hθ⟩
    rcases walksTo_three hγ with rfl | rfl
    · rfl
    · rw [neutralCount_023, maxNeutral_three] at hθ
      exact absurd hθ (by norm_num)
  · rintro rfl
    exact ⟨mem_walksTo_013, by rw [walkLength_013, minLength_three], by
      rw [neutralCount_013, maxNeutral_three]⟩

theorem not_mem_admissibleWalks_023 : [0, 2, 3] ∉ D.admissibleWalks 3 := by
  rw [admissibleWalks_three]; simp

theorem admissibleWeight_three : D.admissibleWeight 3 4 = 27 / 16 := by
  rw [Landscape.admissibleWeight, admissibleWalks_three, finsum_mem_singleton, walkWeight_013]

theorem admissibleWeight_three_ne : D.admissibleWeight 3 4 ≠ 3 / 4 := by
  rw [admissibleWeight_three]; norm_num

theorem exponentLimit_three_five : D.exponentLimit 3 5 = 6 := by
  rw [Landscape.exponentLimit, minLength_three]
  norm_num [Landscape.growth, D]

theorem exponentLimit_three_one : D.exponentLimit 3 1 = 0 := by
  rw [Landscape.exponentLimit, minLength_three]
  norm_num

theorem sizeScale_three (n : ℕ) : D.sizeScale 3 n 2 0 = Real.log n := by
  simp [Landscape.sizeScale, minLength_three, maxNeutral_three]

theorem sizeScale_three_one : D.sizeScale 3 1 3 0 = 0 := by
  simp [Landscape.sizeScale, maxNeutral_three]

theorem timeScale_two (n : ℕ) : D.timeScale n 2 = Real.log n := by
  rw [Landscape.timeScale, show D.growth D.wt = 2 by norm_num [Landscape.growth, D]]
  ring

theorem timeScale_one : D.timeScale 1 5 = 0 := by
  simp [Landscape.timeScale]

theorem stochExponent_four : D.stochExponent 2 (fun _ _ => 4) 1 3 = 4 := by
  have h4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Landscape.stochExponent, show D.growth D.wt = 2 by norm_num [Landscape.growth, D], h4,
    max_eq_right (by positivity)]
  push_cast
  field_simp
  ring

theorem stochExponent_one : D.stochExponent 2 (fun _ _ => 1) 1 3 = 0 := by
  simp [Landscape.stochExponent]

theorem wildTypeHitting_step :
    D.wildTypeHitting 2 (fun u _ => if 1 ≤ u then 10 else 0) 1 = 1 := by
  have h : {u : ℝ | 0 ≤ u ∧ (2 : ℝ) ^ (1 : ℝ) ≤ ((if 1 ≤ u then 10 else 0 : ℕ) : ℝ)} =
      Set.Ici 1 := by
    ext u
    simp only [Real.rpow_one, Set.mem_ofPred_eq, Set.mem_Ici]
    split_ifs with hu
    · simp only [Nat.cast_ofNat]
      exact ⟨fun _ => hu, fun _ => ⟨by linarith, by norm_num⟩⟩
    · simp only [Nat.cast_zero]
      exact ⟨fun h => by linarith [h.2], fun h => absurd h hu⟩
  rw [Landscape.wildTypeHitting, Nat.cast_ofNat, h, csInf_Ici]

theorem wildTypeHitting_never : D.wildTypeHitting 2 (fun _ _ => 0) 1 = 0 := by
  have h : {u : ℝ | 0 ≤ u ∧ (2 : ℝ) ^ (1 : ℝ) ≤ ((0 : ℕ) : ℝ)} = ∅ := by
    ext u; simp only [Real.rpow_one, Nat.cast_zero, Set.mem_ofPred_eq]; norm_num
  rw [Landscape.wildTypeHitting, Nat.cast_ofNat, h, Real.sInf_empty]

theorem totalHitting_zero : totalHitting 2 (fun _ (_ : Fin 4) => 1) 1 = 0 := by
  have h : {u : ℝ | 0 ≤ u ∧ (2 : ℝ) ^ (1 : ℝ) ≤ ∑ _ : Fin 4, ((1 : ℕ) : ℝ)} = Set.Ici 0 := by
    ext u; simp only [Real.rpow_one, Set.mem_ofPred_eq, Set.mem_Ici]; norm_num
  rw [totalHitting, Nat.cast_ofNat, h, csInf_Ici]

theorem totalHitting_never : totalHitting 2 (fun _ (_ : Fin 4) => 0) 1 = 0 := by
  have h : {u : ℝ | 0 ≤ u ∧ (2 : ℝ) ^ (1 : ℝ) ≤ ∑ _ : Fin 4, ((0 : ℕ) : ℝ)} = ∅ := by
    ext u; simp only [Real.rpow_one, Set.mem_ofPred_eq]; norm_num
  rw [totalHitting, Nat.cast_ofNat, h, Real.sInf_empty]

theorem wLaw_univ_half : wLaw (1 / 2) Set.univ = 1 := by
  have := isProbabilityMeasure_expMeasure (r := (1 / 2 : ℝ)) (by norm_num)
  simp only [wLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem wLaw_univ_two : wLaw 2 Set.univ = 2 := by
  have := isProbabilityMeasure_expMeasure (r := (2 : ℝ)) (by norm_num)
  simp only [wLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  norm_num

theorem pathRateMax_two : pathRateMax (fun j => if j = 1 then 5 else 1) 2 = 5 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j _ => by split_ifs <;> norm_num
  · exact le_trans (by norm_num)
      (Finset.le_sup' (fun j : ℕ => if j = 1 then (5 : ℝ) else 1) (b := 1) (by simp))

theorem pathRateMax_zero : pathRateMax (fun j => if j = 1 then 5 else 1) 0 = 1 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j hj => by
      simp only [zero_add, Finset.range_one, Finset.mem_singleton] at hj; subst hj; norm_num
  · exact le_trans (by norm_num)
      (Finset.le_sup' (fun j : ℕ => if j = 1 then (5 : ℝ) else 1) (b := 0) (by simp))

theorem pathDelay_two : pathDelay (fun _ => 1) (fun j => if j = 1 then 5 else 1) 2 = 6 / 5 := by
  rw [pathDelay, Finset.sum_range_succ, Finset.sum_range_one, pathRateMax_zero]
  have h1 : pathRateMax (fun j => if j = 1 then (5 : ℝ) else 1) 1 = 5 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => by split_ifs <;> norm_num
    · exact le_trans (by norm_num)
        (Finset.le_sup' (fun j : ℕ => if j = 1 then (5 : ℝ) else 1) (b := 1) (by simp))
  rw [h1]
  norm_num

theorem pathExponentLimit_two :
    pathExponentLimit (fun _ => 1) (fun j => if j = 1 then 5 else 1) 2 3 = 9 := by
  rw [pathExponentLimit, pathRateMax_two, pathDelay_two]
  norm_num

theorem pathExponentLimit_two_early :
    pathExponentLimit (fun _ => 1) (fun j => if j = 1 then 5 else 1) 2 1 = 0 := by
  rw [pathExponentLimit, pathRateMax_two, pathDelay_two]
  norm_num

theorem pathLandscape_adj : (pathLandscape (fun _ => 1) 1 1 1 2).adj 0 1 := rfl

theorem pathLandscape_not_adj : ¬ (pathLandscape (fun _ => 1) 1 1 1 2).adj 0 2 := by
  simp [pathLandscape]

theorem wildTypeOnly_birth : D.wildTypeOnly.birth () = 3 := rfl

theorem wildTypeOnly_not_adj : ¬ D.wildTypeOnly.adj () () := not_false

theorem daughterProb_none (p : Fin 4 → Fin 4 → ℝ) :
    D.daughterProb p 0 none = 1 - (p 0 1 + p 0 2) := by
  simp only [Landscape.daughterProb, Finset.sum_filter, Fin.sum_univ_four]
  simp [D, dEdges]

theorem daughterProb_some_off_edge (p : Fin 4 → Fin 4 → ℝ) :
    D.daughterProb p 0 (some 3) = 0 := by
  simp only [Landscape.daughterProb]
  rw [ite_eq_right (by decide)]

theorem eventRate_death : D.eventRate (fun _ _ => 0) (.inl 1) (Pi.single 1 2) = 2 := by
  norm_num [Landscape.eventRate, D]

theorem eventRate_death_empty : D.eventRate (fun _ _ => 0) (.inl 1) 0 = 0 := by
  simp [Landscape.eventRate]

theorem eventSucc_death : eventSucc (.inl 1) (Pi.single (1 : Fin 4) 2) = Pi.single 1 1 := by
  decide

theorem eventSucc_division :
    eventSucc (.inr (1, none, some 3)) (Pi.single (1 : Fin 4) 1) =
      Pi.single 1 1 + Pi.single 3 1 := by
  decide

theorem eventSucc_division_ne :
    eventSucc (.inr (1, none, some 3)) (Pi.single (1 : Fin 4) 1) ≠ Pi.single 1 2 := by
  decide

theorem mem_walksTo_01 : [0, 1] ∈ D.walksTo 1 := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  decide

theorem mem_walksTo_02 : [0, 2] ∈ D.walksTo 2 := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  decide

/-- The diamond with mutation probabilities `n^{-1} / 4` on every pair satisfies the standing
assumptions. -/
theorem isPowerLawModel_D : D.IsPowerLawModel (fun n _ _ => (n : ℝ) ^ (-1 : ℝ) / 4) := by
  have hle : ∀ n : ℕ, (n : ℝ) ^ (-1 : ℝ) ≤ 1 := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-1 : ℝ) := fun n => Real.rpow_nonneg (by positivity) _
  refine
    { loopless := by decide
      reachable := fun v => ?_
      label_pos := fun _ _ _ => by norm_num [D]
      birth_nonneg := fun v => ?_
      death_nonneg := fun _ => by norm_num [D]
      growth_wt_pos := by norm_num [Landscape.growth, D]
      prob_nonneg := fun n _ _ _ => by have := hnn n; positivity
      prob_sum_le := fun n v => ?_
      coeff_pos := fun _ _ _ => by norm_num [D]
      tendsto_scaled := fun v u _ => ?_ }
  · fin_cases v
    · exact ⟨[0], rfl, rfl, List.isChain_singleton _⟩
    · exact ⟨_, mem_walksTo_01⟩
    · exact ⟨_, mem_walksTo_02⟩
    · exact ⟨_, mem_walksTo_013⟩
  · fin_cases v <;> norm_num [D]
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => by have := hnn n; positivity) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith [hle n]
  · change Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-1 : ℝ) / 4))
      Filter.atTop (nhds (1 / 4))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    change (1 : ℝ) / 4 = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-1 : ℝ) / 4)
    rw [mul_div_assoc', ← Real.rpow_add hpos]
    norm_num

/-- A diamond whose wild type has death rate `5` violates the standing assumptions. -/
theorem not_isPowerLawModel_dead (p : ℕ → Fin 4 → Fin 4 → ℝ) :
    ¬ ({ D with death := fun _ => 5 } : Landscape (Fin 4)).IsPowerLawModel p := fun h =>
  absurd h.growth_wt_pos (by norm_num [Landscape.growth, D])

/-- The diamond with no division and no death. -/
noncomputable def Z0 : Landscape (Fin 4) := { D with birth := fun _ => 0, death := fun _ => 0 }

theorem eventRate_Z0 (p : Fin 4 → Fin 4 → ℝ) (e : Event (Fin 4)) (z : Fin 4 → ℕ) :
    Z0.eventRate p e z = 0 := by
  rcases e with v | ⟨v, a, b⟩ <;> simp [Landscape.eventRate, Z0]

theorem totalRate_Z0 (p : Fin 4 → Fin 4 → ℝ) (z : Fin 4 → ℕ) :
    EventJumpHold.totalRate (Z0.eventRate p) z = 0 := by
  simp [EventJumpHold.totalRate, eventRate_Z0]

/-- With no division and no death the chain stays at one wild-type cell: its law is the point
mass at the constant path. -/
theorem processLaw_Z0 (p : Fin 4 → Fin 4 → ℝ) :
    Z0.processLaw p = Measure.dirac (fun _ => Pi.single 0 1) := by
  set x : Fin 4 → ℕ := Pi.single 0 1
  have hP : EventJumpHold.jumpPMF (Z0.eventRate p) eventSucc (Z0.eventRate_nonneg p) =
      fun z => PMF.pure z := funext fun z => by
    simp [EventJumpHold.jumpPMF, totalRate_Z0]
  have hq : EventJumpHold.holdRate (Z0.eventRate p) = fun _ => 1 := funext fun z =>
    EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ (totalRate_Z0 p z)
  have hstate : ∀ (n : ℕ) (s : ℝ) (ω : ℕ → ((Fin 4 → ℕ) → (Fin 4 → ℕ)) × ℝ),
      (∀ k, (ω k).1 x = x) → JumpHold.stateAt (fun _ => 1) n x s ω = x := by
    intro n
    induction n with
    | zero => intro s ω _; rfl
    | succ n ih =>
      intro s ω hω
      simp only [JumpHold.stateAt]
      split_ifs
      · rfl
      · rw [hω 0]
        exact ih _ _ fun k => hω (1 + k)
  have hae : ∀ᵐ ω ∂(JumpHold.inputMeasure fun z : Fin 4 → ℕ => PMF.pure z),
      ∀ k, (ω k).1 x = x := by
    refine ae_all_iff.2 fun k => ?_
    refine (measurePreserving_eval_infinitePi
      (fun _ : ℕ => JumpHold.stepMeasure fun z : Fin 4 → ℕ => PMF.pure z)
      k).quasiMeasurePreserving.ae
      (p := fun y : ((Fin 4 → ℕ) → Fin 4 → ℕ) × ℝ => y.1 x = x) ?_
    refine (Measure.quasiMeasurePreserving_fst
      (μ := Measure.infinitePi fun z : Fin 4 → ℕ => (PMF.pure z).toMeasure)
      (ν := expMeasure 1)).ae
      (p := fun f : (Fin 4 → ℕ) → Fin 4 → ℕ => f x = x) ?_
    refine (measurePreserving_eval_infinitePi
      (fun z : Fin 4 → ℕ => (PMF.pure z).toMeasure) x).quasiMeasurePreserving.ae
      (p := fun y : Fin 4 → ℕ => y = x) ?_
    rw [ae_iff]
    change (PMF.pure x).toMeasure ({x}ᶜ) = 0
    rw [PMF.toMeasure_pure, Measure.dirac_apply' _ ((measurableSet_singleton x).compl)]
    simp
  rw [Landscape.processLaw, hP, hq]
  have hZ0 : Z0.wt = 0 := rfl
  rw [hZ0, Measure.map_congr (g := fun _ => fun _ => x), Measure.map_const, measure_univ,
    one_smul]
  filter_upwards [hae] with ω hω
  funext s
  simp only [JumpHold.path]
  split_ifs
  · exact hstate _ _ _ hω
  · rfl

theorem processLaw_Z0_ne (p : Fin 4 → Fin 4 → ℝ) :
    Z0.processLaw p ≠ Measure.dirac (fun _ => 0) := by
  rw [processLaw_Z0]
  intro h
  have hm : MeasurableSet {f : ℝ → Fin 4 → ℕ | f 0 0 = 0} :=
    ((measurable_pi_apply (0 : Fin 4)).comp (measurable_pi_apply (0 : ℝ)))
      (measurableSet_singleton 0)
  have := congrArg (fun μ : Measure (ℝ → Fin 4 → ℕ) => μ {f | f 0 0 = 0}) h
  simp only [Measure.dirac_apply' _ hm] at this
  simp [Set.indicator] at this

end DomainsTest.Biology.CancerGenomics.SupercriticalPowerLawMutants
