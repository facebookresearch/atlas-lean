/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationSFS
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Tests for the site frequency spectrum of an exponentially growing branching population:
the noise law on a product set; deterministic noises in which every potential individual lives
one time unit and has `0` or `2` offspring, with lifetimes, birth times, born and living
individuals, population sizes, survival, clone sizes, mutation ages and counts, spectra, total
mutation counts and hitting times computed exactly; the martingale limit of an extinct noise;
the size law before time `0`; offspring means and growth rates of point-mass laws; the Yule
values of the spectrum and burden constants; and the birth–death constants, the singleton
proportion and the extinction-probability estimate at `p = 0`, `1/2` and `1`. -/

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped unitInterval
open MathlibExt.Probability.LinearBirthDeath
  Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace DomainsTest.Biology.CancerGenomics.ExponentialPopulationSFS

/-! ### The noise law -/

example (u : PMF ℕ) : individualLaw u (univ ×ˢ ({2} ×ˢ univ)) = u 2 := by
  rw [individualLaw, Measure.prod_prod, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
  simp

-- Under the point mass at `0` offspring, two offspring have probability `0`.
example : individualLaw (PMF.pure 0) (univ ×ˢ ({2} ×ˢ univ)) = 0 := by
  rw [individualLaw, Measure.prod_prod, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
  simp [PMF.pure_apply]

example (u : PMF ℕ) : noiseLaw u univ = 1 := measure_univ

theorem noiseLaw_offspring_root (u : PMF ℕ) (n : ℕ) :
    noiseLaw u {ω | offspring ω [] = n} = u n := by
  have hset : {ω : Noise | offspring ω [] = n} =
      (↑({[]} : Finset Individual) : Set Individual).pi fun _ ↦ univ ×ˢ ({n} ×ˢ univ) := by
    ext ω
    simp [offspring]
  rw [hset, noiseLaw, Measure.infinitePi_pi _ fun _ _ ↦
      MeasurableSet.univ.prod ((measurableSet_singleton n).prod MeasurableSet.univ),
    Finset.prod_singleton, individualLaw, Measure.prod_prod, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  simp

-- The ancestor has two offspring with probability `u 2`.
example (u : PMF ℕ) : noiseLaw u {ω | offspring ω [] = 2} = u 2 :=
  noiseLaw_offspring_root u 2

-- Under the point mass at `0` offspring, the ancestor has two offspring with probability `0`.
example : noiseLaw (PMF.pure 0) {ω | offspring ω [] = 2} = 0 := by
  rw [noiseLaw_offspring_root]
  simp [PMF.pure_apply]

/-! ### Deterministic noises -/

/-- The clock coordinate `e⁻¹`, a lifetime of one time unit at rate `1`. -/
noncomputable def e1 : I := ⟨exp (-1), (exp_pos _).le, exp_le_one_iff.2 (by norm_num)⟩

/-- Every potential individual has clock coordinate `U`, `K` offspring and mutation coordinates
all equal to `V`. -/
def constNoise (U : I) (K : ℕ) (V : I) : Noise := fun _ ↦ (U, K, fun _ ↦ V)

theorem lifetime_e1 (K : ℕ) (V : I) (c : Individual) : lifetime 1 (constNoise e1 K V) c = 1 := by
  simp [lifetime, constNoise, e1]

-- A clock coordinate `1` gives lifetime `0`.
example (K : ℕ) (V : I) (c : Individual) : lifetime 1 (constNoise 1 K V) c = 0 := by
  simp [lifetime, constNoise]

example (V : I) (c : Individual) : offspring (constNoise e1 2 V) c = 2 := rfl

theorem isBorn_const (U : I) (K : ℕ) (V : I) (c : Individual) :
    IsBorn (constNoise U K V) c ↔ ∀ k ∈ c, k < K := by
  induction c with
  | nil => simp [IsBorn]
  | cons k c ih => simp [IsBorn, ih, offspring, constNoise, and_comm]

example (V : I) : IsBorn (constNoise e1 2 V) [1, 0] := by simp [isBorn_const]

example (V : I) : ¬ IsBorn (constNoise e1 2 V) [2] := by simp [isBorn_const]

theorem birthTime_const (K : ℕ) (V : I) (c : Individual) :
    birthTime 1 (constNoise e1 K V) c = c.length := by
  induction c with
  | nil => simp [birthTime]
  | cons k c ih => simp [birthTime, ih, lifetime_e1]

example (V : I) : birthTime 1 (constNoise e1 2 V) [0, 1] = 2 := by
  rw [birthTime_const]
  norm_num

example (V : I) : birthTime 1 (constNoise e1 2 V) [0, 1] ≠ 1 := by
  rw [birthTime_const]
  norm_num

theorem isAlive_const (K : ℕ) (V : I) (t : ℝ) (c : Individual) :
    IsAlive 1 (constNoise e1 K V) t c ↔
      (∀ k ∈ c, k < K) ∧ (c.length : ℝ) ≤ t ∧ t < c.length + 1 := by
  simp [IsAlive, isBorn_const, birthTime_const, lifetime_e1]

example (V : I) : IsAlive 1 (constNoise e1 2 V) (3 / 2) [0] := by
  rw [isAlive_const]
  norm_num

example (V : I) : ¬ IsAlive 1 (constNoise e1 2 V) (3 / 2) [] := by
  rw [isAlive_const]
  norm_num

theorem alive_early (K : ℕ) (V : I) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    {c | IsAlive 1 (constNoise e1 K V) t c} = {[]} := by
  ext c
  simp only [mem_ofPred_eq, mem_singleton_iff, isAlive_const]
  constructor
  · rintro ⟨-, hl, -⟩
    have h : (c.length : ℝ) < 1 := hl.trans_lt h1
    have h' : c.length < 1 := by exact_mod_cast h
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro rfl
    simp [h0, h1]

theorem alive_one (V : I) : {c | IsAlive 1 (constNoise e1 2 V) 1 c} = {[0], [1]} := by
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, isAlive_const]
  constructor
  · rintro ⟨hk, hl, hu⟩
    have h1 : c.length ≤ 1 := by exact_mod_cast hl
    have h2 : 0 < c.length := by
      have : (0 : ℝ) < c.length := by linarith
      exact_mod_cast this
    match c, h1, h2 with
    | [k], _, _ =>
      have := hk k (by simp)
      interval_cases k <;> simp
  · rintro (rfl | rfl) <;> norm_num

theorem alive_none (V : I) {t : ℝ} (ht : 1 ≤ t) : {c | IsAlive 1 (constNoise e1 0 V) t c} = ∅ := by
  ext c
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, isAlive_const, not_and]
  intro hk _ hu
  rcases c with _ | ⟨k, c⟩
  · simp at hu
    linarith
  · exact absurd (hk k (by simp)) (Nat.not_lt_zero k)

example (V : I) : popSize 1 (constNoise e1 2 V) (1 / 2) = 1 := by
  rw [popSize, alive_early 2 V (by norm_num) (by norm_num), ncard_singleton]

theorem popSize_one (V : I) : popSize 1 (constNoise e1 2 V) 1 = 2 := by
  rw [popSize, alive_one, ncard_pair (by simp)]

example (V : I) : popSize 1 (constNoise e1 0 V) 2 = 0 := by
  rw [popSize, alive_none V (by norm_num), ncard_empty]

example (V : I) : Survives 1 (constNoise e1 2 V) := by
  intro t ht
  refine ⟨List.replicate ⌊t⌋₊ 0, ?_⟩
  rw [isAlive_const]
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hk]
    norm_num
  · simpa using Nat.floor_le ht.le
  · simpa using Nat.lt_floor_add_one t

example (V : I) : ¬ Survives 1 (constNoise e1 0 V) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 (by norm_num)
  have hc' : c ∈ {c | IsAlive 1 (constNoise e1 0 V) 2 c} := hc
  rw [alive_none V (by norm_num)] at hc'
  exact hc'

example (V : I) : cloneSize 1 (constNoise e1 2 V) 1 [] = 2 := by
  simp only [cloneSize, List.nil_suffix, and_true]
  rw [alive_one, ncard_pair (by simp)]

example (V : I) : cloneSize 1 (constNoise e1 2 V) 1 [0] = 1 := by
  have : {e | IsAlive 1 (constNoise e1 2 V) 1 e ∧ [0] <:+ e} = {[0]} := by
    ext e
    have h := Set.ext_iff.1 (alive_one V) e
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at h ⊢
    rw [h]
    constructor
    · rintro ⟨rfl | rfl, hs⟩
      · rfl
      · exact absurd hs (by decide)
    · rintro rfl
      exact ⟨Or.inl rfl, List.suffix_refl _⟩
  rw [cloneSize, this, ncard_singleton]

example (V : I) : cloneSize 1 (constNoise e1 2 V) 1 [5] = 0 := by
  have : {e | IsAlive 1 (constNoise e1 2 V) 1 e ∧ [5] <:+ e} = ∅ := by
    ext e
    have h := Set.ext_iff.1 (alive_one V) e
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_and] at h ⊢
    rw [h]
    rintro (rfl | rfl) <;> decide
  rw [cloneSize, this, ncard_empty]

/-! ### Mutations -/

theorem mutationAge_e1 (U : I) (K : ℕ) (c : Individual) (n : ℕ) :
    mutationAge 2 (constNoise U K e1) c n = (n + 1) / 2 := by
  simp [mutationAge, constNoise, e1]
  ring

example : mutationAge 2 (constNoise e1 0 e1) [] 0 = 1 / 2 := by
  rw [mutationAge_e1]
  norm_num

example : mutationAge 2 (constNoise e1 0 e1) [] 1 ≠ 1 / 2 := by
  rw [mutationAge_e1]
  norm_num

theorem mutationCount_root {t : ℝ} (ht : 1 / 2 ≤ t) :
    mutationCount 1 2 (constNoise e1 0 e1) t [] = 1 := by
  have : {n : ℕ | mutationAge 2 (constNoise e1 0 e1) [] n < lifetime 1 (constNoise e1 0 e1) [] ∧
      birthTime 1 (constNoise e1 0 e1) [] + mutationAge 2 (constNoise e1 0 e1) [] n ≤ t} =
      {0} := by
    ext n
    simp only [mutationAge_e1, lifetime_e1, mem_ofPred_eq, mem_singleton_iff, birthTime]
    constructor
    · rintro ⟨h, -⟩
      have h' : (n : ℝ) < 1 := by linarith
      have : n < 1 := by exact_mod_cast h'
      omega
    · rintro rfl
      constructor <;> norm_num
      linarith
  rw [mutationCount, this, ncard_singleton]

example : mutationCount 1 2 (constNoise e1 0 e1) (1 / 4) [] = 0 := by
  have : {n : ℕ | mutationAge 2 (constNoise e1 0 e1) [] n < lifetime 1 (constNoise e1 0 e1) [] ∧
      birthTime 1 (constNoise e1 0 e1) [] + mutationAge 2 (constNoise e1 0 e1) [] n ≤ 1 / 4} =
      ∅ := by
    ext n
    simp only [mutationAge_e1, lifetime_e1, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_and, birthTime, not_le]
    intro _
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  rw [mutationCount, this, ncard_empty]

theorem isBorn_none (V : I) {c : Individual} (h : IsBorn (constNoise e1 0 V) c) : c = [] := by
  rw [isBorn_const] at h
  rcases c with _ | ⟨k, c⟩
  · rfl
  · exact absurd (h k (by simp)) (Nat.not_lt_zero k)

theorem cloneSize_root : cloneSize 1 (constNoise e1 0 e1) (3 / 4) [] = 1 := by
  simp only [cloneSize, List.nil_suffix, and_true]
  rw [alive_early 0 e1 (by norm_num) (by norm_num), ncard_singleton]

example : sfs 1 2 (constNoise e1 0 e1) (3 / 4) 1 = 1 := by
  classical
  rw [sfs, finsum_eq_single _ ([] : Individual)]
  · rw [finsum_eq_if]
    simp [IsBorn, cloneSize_root, mutationCount_root (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4)]
  · intro c hc
    rw [finsum_eq_if]
    have : ¬ (IsBorn (constNoise e1 0 e1) c ∧ cloneSize 1 (constNoise e1 0 e1) (3 / 4) c = 1) :=
      fun h ↦ hc (isBorn_none e1 h.1)
    simp only [this, ↓reduceIte]

example : sfs 1 2 (constNoise e1 0 e1) (3 / 4) 2 = 0 := by
  classical
  rw [sfs]
  refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
  rw [finsum_eq_if]
  have : ¬ (IsBorn (constNoise e1 0 e1) c ∧ cloneSize 1 (constNoise e1 0 e1) (3 / 4) c = 2) := by
    rintro ⟨hb, hc⟩
    rw [isBorn_none e1 hb, cloneSize_root] at hc
    exact absurd hc (by norm_num)
  simp only [this, ↓reduceIte]

example : totalMutations 1 2 (constNoise e1 0 e1) (3 / 4) = 1 := by
  classical
  rw [totalMutations, finsum_eq_single _ ([] : Individual)]
  · rw [finsum_eq_if]
    simp [IsBorn, cloneSize_root, mutationCount_root (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4)]
  · intro c hc
    rw [finsum_eq_if]
    have : ¬ (IsBorn (constNoise e1 0 e1) c ∧ 0 < cloneSize 1 (constNoise e1 0 e1) (3 / 4) c) :=
      fun h ↦ hc (isBorn_none e1 h.1)
    simp only [this, ↓reduceIte]

-- After the ancestor's death at time `1` no mutation has a living carrier.
example : totalMutations 1 2 (constNoise e1 0 e1) 2 = 0 := by
  classical
  rw [totalMutations]
  refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
  rw [finsum_eq_if]
  have : ¬ (IsBorn (constNoise e1 0 e1) c ∧ 0 < cloneSize 1 (constNoise e1 0 e1) 2 c) := by
    rintro ⟨-, hc⟩
    have h0 : {e | IsAlive 1 (constNoise e1 0 e1) 2 e ∧ c <:+ e} = ∅ := by
      ext e
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro he
      have he' : e ∈ {c | IsAlive 1 (constNoise e1 0 e1) 2 c} := he
      rw [alive_none e1 (by norm_num)] at he'
      exact absurd he' (Set.notMem_empty e)
    rw [cloneSize, h0, ncard_empty] at hc
    exact lt_irrefl 0 hc
  simp only [this, ↓reduceIte]

/-! ### Hitting times and the martingale limit -/

example (V : I) : hittingTime 1 (constNoise e1 2 V) 2 = 1 := by
  refine IsLeast.csInf_eq ⟨⟨zero_le_one, by rw [popSize_one V]⟩, fun t ht ↦ ?_⟩
  rcases lt_or_ge t 1 with h | h
  · have h2 := ht.2
    rw [popSize, alive_early 2 V ht.1 h, ncard_singleton] at h2
    norm_num at h2
  · exact h

example (V : I) : hittingTime 1 (constNoise e1 2 V) 1 = 0 := by
  refine IsLeast.csInf_eq ⟨⟨le_rfl, ?_⟩, fun t ht ↦ ht.1⟩
  rw [popSize, alive_early 2 V le_rfl (by norm_num), ncard_singleton]

theorem offspringMean_pure (n : ℕ) : offspringMean (PMF.pure n) = n := by
  rw [offspringMean, tsum_eq_single n (fun k hk ↦ by simp [PMF.pure_apply, hk])]
  simp [PMF.pure_apply]

example : offspringMean (PMF.pure 2) = 2 := by
  rw [offspringMean_pure]
  norm_num

example : offspringMean (PMF.pure 0) = 0 := by
  rw [offspringMean_pure]
  norm_num

example : growthRate 1 (PMF.pure 2) = 1 := by
  rw [growthRate, offspringMean_pure]
  norm_num

-- A subcritical law has a negative growth rate.
example : growthRate 1 (PMF.pure 0) = -1 := by
  rw [growthRate, offspringMean_pure]
  norm_num

theorem martingaleLimit_none (V : I) : martingaleLimit 1 (PMF.pure 0) (constNoise e1 0 V) = 0 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [popSize, alive_none V ht, ncard_empty]
  simp

example (V : I) : martingaleLimit 1 (PMF.pure 0) (constNoise e1 0 V) ≠ 1 := by
  rw [martingaleLimit_none]
  norm_num

/-! ### The size law before time `0` -/

theorem popSize_neg {a : ℝ} (ha : 0 < a) (ω : Noise) {s : ℝ} (hs : s < 0) : popSize a ω s = 0 := by
  have hl : ∀ c, 0 ≤ lifetime a ω c := fun c ↦
    div_nonneg (neg_nonneg.2 (log_nonpos (unitInterval.nonneg _) (unitInterval.le_one _))) ha.le
  have hb : ∀ c, 0 ≤ birthTime a ω c := by
    intro c
    induction c with
    | nil => simp [birthTime]
    | cons k c ih => simpa [birthTime] using add_nonneg ih (hl c)
  have : {c | IsAlive a ω s c} = ∅ := by
    ext c
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨-, h, -⟩
    linarith [hb c]
  rw [popSize, this, ncard_empty]

example (u : PMF ℕ) : sizeProb 1 u (-1) 0 = 1 := by
  have : {ω : Noise | popSize 1 ω (-1) = 0} = univ :=
    eq_univ_of_forall fun ω ↦ popSize_neg one_pos ω (by norm_num)
  rw [sizeProb, this, measureReal_def, measure_univ]
  rfl

example (u : PMF ℕ) : sizeProb 1 u (-1) 1 = 0 := by
  have : {ω : Noise | popSize 1 ω (-1) = 1} = ∅ := by
    ext ω
    simp [popSize_neg one_pos ω (by norm_num : (-1 : ℝ) < 0)]
  rw [sizeProb, this, measureReal_def, measure_empty]
  rfl

/-! ### The constants of the limits for Kendall's law -/

-- The Yule process at rate `1`: the singleton constant is `1/2`.
example : sfsConstant 1 (prob 1 0) 1 = 1 / 2 := by
  have h := sfsConstant_kendall (b := 1) (d := 0) le_rfl one_pos (j := 1) le_rfl
  rw [sub_zero] at h
  rw [h, ← (hasSum_bdSfsConstant (p := 0 / 1) (by norm_num) (by norm_num) le_rfl).tsum_eq,
    zero_div, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]
  norm_num

-- The constant for mutations carried by two individuals is `1/6`, not `1/2`.
example : sfsConstant 1 (prob 1 0) 2 ≠ 1 / 2 := by
  have h := sfsConstant_kendall (b := 1) (d := 0) le_rfl one_pos (j := 2) (by norm_num)
  rw [sub_zero] at h
  rw [h, ← (hasSum_bdSfsConstant (p := 0 / 1) (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 2)).tsum_eq,
    zero_div, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]
  norm_num

example : burdenConstant 1 (prob 1 0) = 1 := by
  have h := burdenConstant_kendall (b := 1) (d := 0) le_rfl one_pos
  rw [sub_zero, zero_div, bdBurdenConstant_zero, div_one] at h
  exact h

example : burdenConstant 2 (prob 2 0) = 1 / 2 := by
  have h := burdenConstant_kendall (b := 2) (d := 0) le_rfl two_pos
  rw [sub_zero, zero_div, bdBurdenConstant_zero] at h
  exact h

/-! ### The birth–death constants, the singleton proportion and the estimate -/

example : bdSfsConstant 0 1 = 1 / 2 := by
  rw [bdSfsConstant_zero]
  norm_num

example : bdSfsConstant 0 2 = 1 / 6 := by
  rw [bdSfsConstant_zero]
  norm_num

example : bdSfsConstant (1 / 2) 1 = 2 - 2 * log 2 := by
  rw [bdSfsConstant_one (by norm_num) (by norm_num),
    show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv]
  ring

theorem bdBurdenConstant_half : bdBurdenConstant (1 / 2) = log 2 := by
  rw [bdBurdenConstant]
  simp only [show (1 : ℝ) / 2 ≠ 0 by norm_num, ↓reduceIte]
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv]
  ring

example : bdBurdenConstant (1 / 2) ≠ 1 := by
  rw [bdBurdenConstant_half]
  have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  linarith

theorem singletonFraction_zero : singletonFraction 0 = 1 / 2 := by
  simp [singletonFraction]

theorem singletonFraction_half : singletonFraction (1 / 2) = 1 / log 2 - 1 := by
  have hL : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [singletonFraction]
  simp only [show (1 : ℝ) / 2 ≠ 0 by norm_num, ↓reduceIte]
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv]
  field_simp
  ring

example : singletonFraction (1 / 2) ≠ 1 / 2 := by
  have h := strictAntiOn_singletonFraction ⟨le_rfl, zero_le_one⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) < 1 / 2)
  rw [singletonFraction_zero] at h
  exact h.ne

example : singletonFraction 1 = 0 := singletonFraction_one

example : extinctionEstimate (1 / 2) = 0 := by
  have h := extinctionEstimate_singletonFraction (p := 0) ⟨le_rfl, zero_le_one⟩
  rwa [singletonFraction_zero] at h

example : extinctionEstimate 0 = 1 := by
  have h := extinctionEstimate_singletonFraction (p := 1) ⟨zero_le_one, le_rfl⟩
  rwa [singletonFraction_one] at h

example : extinctionEstimate (1 / log 2 - 1) = 1 / 2 := by
  have h := extinctionEstimate_singletonFraction (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  rwa [singletonFraction_half] at h

-- No extinction probability has singleton proportion `1`, so the estimate is `sSup ∅ = 0`.
example : extinctionEstimate 1 = 0 := by
  have : {r ∈ Icc (0 : ℝ) 1 | (1 : ℝ) ≤ singletonFraction r} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hr
    have h := strictAntiOn_singletonFraction.antitoneOn ⟨le_rfl, zero_le_one⟩ hr hr.1
    rw [singletonFraction_zero] at h
    linarith
  rw [extinctionEstimate, this, Real.sSup_empty]

-- Observed proportions tending to `φ₁(1/2)` give estimates tending to `1/2`.
example : Tendsto (fun n : ℕ ↦ extinctionEstimate (1 / log 2 - 1 + 1 / (n + 1))) atTop
    (𝓝 (1 / 2)) := by
  refine tendsto_extinctionEstimate ⟨by norm_num, by norm_num⟩ ?_
  rw [singletonFraction_half]
  simpa using (tendsto_const_nhds (x := 1 / log 2 - 1)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end DomainsTest.Biology.CancerGenomics.ExponentialPopulationSFS
