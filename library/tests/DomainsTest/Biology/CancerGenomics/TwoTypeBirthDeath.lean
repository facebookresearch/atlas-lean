/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypeBirthDeath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-type birth–death model

Concrete sample paths of `Domains.Biology.CancerGenomics.TwoTypeBirthDeath`. In the test noise
every wildtype and clone cell lives exactly one time unit at rates `(1, 0)` and never divides, and
every gap of the mutation clock is `1`. With `A₀ = 1`, `ν = 4` and `αB = βB = 0`, the wildtype
population is `1` on `[0, 1)` and `0` afterwards, `Λ(t) = 4 min(t, 1)`, `K(t) = ⌊Λ(t)⌋` and
`B(t) = K(t)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval

namespace DomainsTest.Biology.CancerGenomics.TwoTypeBirthDeath

open Domains.Biology.CancerGenomics
open Domains.Biology.CancerGenomics.TwoTypeBirthDeath

/-- The point `e⁻¹` of `[0, 1]`. -/
noncomputable def eInv : I :=
  ⟨Real.exp (-1), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by norm_num)⟩

/-- A cell forest noise in which, at rates `(1, 0)`, every cell lives one time unit and never
divides. -/
noncomputable def quietForest : BirthDeathTumourTree.Noise :=
  fun _ ↦ (eInv, 1, 0)

/-- The test noise: the quiet forest for the wildtype cells and every clone, and clock
coordinates `e⁻¹`. -/
noncomputable def testNoise : Noise :=
  (quietForest, fun _ ↦ eInv, fun _ ↦ quietForest)

/-- In the quiet forest at rates `(1, 0)` every lifetime is `1`. -/
theorem lifetime_quiet (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.lifetime 1 0 quietForest c = 1 := by
  simp [BirthDeathTumourTree.lifetime, quietForest, eInv, Real.log_exp]

/-- In the quiet forest at rates `(1, 0)` only the founders are born. -/
theorem isBorn_quiet (i : ℕ) (p : List Bool) :
    BirthDeathTumourTree.IsBorn 1 1 0 quietForest i p ↔ i = 0 ∧ p = [] := by
  cases p with
  | nil => simp [BirthDeathTumourTree.IsBorn]
  | cons x p =>
    simp [BirthDeathTumourTree.IsBorn, BirthDeathTumourTree.Divides, quietForest]

/-- In the quiet forest with one founder, the founder is the only cell alive, on `[0, 1)`. -/
theorem isAlive_quiet (t : ℝ) (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.IsAlive 1 1 0 quietForest t c ↔ c = (0, []) ∧ 0 ≤ t ∧ t < 1 := by
  obtain ⟨i, p⟩ := c
  simp only [BirthDeathTumourTree.IsAlive, BirthDeathTumourTree.BornBy, isBorn_quiet,
    lifetime_quiet, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, h0⟩, h1⟩
    simp only [BirthDeathTumourTree.birthTime] at h0 h1
    exact ⟨⟨rfl, rfl⟩, h0, by linarith⟩
  · rintro ⟨⟨rfl, rfl⟩, h0, h1⟩
    refine ⟨⟨⟨rfl, rfl⟩, ?_⟩, ?_⟩ <;> simp only [BirthDeathTumourTree.birthTime] <;> linarith

/-- The one-founder quiet forest has one living cell on `[0, 1)` and none elsewhere. -/
theorem popSize_quiet (t : ℝ) :
    BirthDeathTumourTree.popSize 1 1 0 t quietForest = if 0 ≤ t ∧ t < 1 then 1 else 0 := by
  unfold BirthDeathTumourTree.popSize
  split_ifs with h
  · have hs : {c | BirthDeathTumourTree.IsAlive 1 1 0 quietForest t c} =
        {((0 : ℕ), ([] : List Bool))} := by
      ext c
      simp only [mem_ofPred_eq, isAlive_quiet, mem_singleton_iff]
      tauto
    rw [hs, ncard_singleton]
  · have hs : {c | BirthDeathTumourTree.IsAlive 1 1 0 quietForest t c} = ∅ := by
      ext c
      simp only [mem_ofPred_eq, isAlive_quiet, mem_empty_iff_false, iff_false]
      tauto
    rw [hs, ncard_empty]

/-- The test wildtype population. -/
theorem wildSize_test (t : ℝ) :
    wildSize 1 1 0 t testNoise = if 0 ≤ t ∧ t < 1 then 1 else 0 :=
  popSize_quiet t

/-- The test wildtype population is the indicator of `[0, 1)`. -/
theorem wildSize_test_real (t : ℝ) :
    (wildSize 1 1 0 t testNoise : ℝ) = (Ico (0 : ℝ) 1).indicator 1 t := by
  rw [wildSize_test]
  split_ifs with h
  · rw [indicator_of_mem (show t ∈ Ico (0 : ℝ) 1 from h)]
    simp
  · rw [indicator_of_notMem (show t ∉ Ico (0 : ℝ) 1 from h)]
    simp

/-- The integral of the test wildtype population over `[0, t]` is `min t 1`. -/
theorem integral_wildSize_test {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (wildSize 1 1 0 s testNoise : ℝ) = min t 1 := by
  have hf : (fun s ↦ (wildSize 1 1 0 s testNoise : ℝ)) = (Ico (0 : ℝ) 1).indicator 1 :=
    funext wildSize_test_real
  rw [hf, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ico]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  rcases le_total t 1 with h | h
  · have hs : Ioo (0 : ℝ) t ∩ Ico 0 1 = Ioo 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Ico]
      constructor
      · rintro ⟨hx, -⟩
        exact hx
      · rintro ⟨h0, h1⟩
        exact ⟨⟨h0, h1⟩, h0.le, by linarith⟩
    rw [hs, min_eq_left h, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht]
  · have hs : Ioo (0 : ℝ) t ∩ Ico 0 1 = Ioo 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Ico]
      constructor
      · rintro ⟨⟨h0, -⟩, -, h1⟩
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨h0, by linarith⟩, h0.le, h1⟩
    rw [hs, min_eq_right h, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]

/-- The test cumulative intensity at `ν = 4` is `4 min(t, 1)`. -/
theorem cumIntensity_test {t : ℝ} (ht : 0 ≤ t) :
    cumIntensity 1 1 0 4 t testNoise = 4 * min t 1 := by
  rw [cumIntensity, integral_wildSize_test ht]

/-- Every gap of the test clock is `1`. -/
theorem clockGap_test (k : ℕ) : clockGap k testNoise = 1 := by
  simp [clockGap, testNoise, eInv, Real.log_exp]

/-- The `k`-th arrival of the test clock is at time `k`. -/
theorem arrivalTime_test (k : ℕ) :
    PoissonProcess.arrivalTime clockGap k testNoise = k := by
  simp [PoissonProcess.arrivalTime, clockGap_test]

/-- The test mutation count is `k` when `k ≤ 4 min(t, 1) < k + 1`. -/
theorem mutationCount_test {t : ℝ} {k : ℕ} (ht : 0 ≤ t) (h1 : (k : ℝ) ≤ 4 * min t 1)
    (h2 : 4 * min t 1 < k + 1) : mutationCount 1 1 0 4 t testNoise = k :=
  mutationCount_eq (by rw [arrivalTime_test, cumIntensity_test ht]; exact h1)
    (by rw [arrivalTime_test, cumIntensity_test ht]; push_cast; exact h2)

/-- With neutral clones that never change (`αB = βB = 0`), the test mutant population is the
mutation count. -/
theorem mutantSize_test (t : ℝ) :
    mutantSize 1 1 0 0 0 4 t testNoise = mutationCount 1 1 0 4 t testNoise := by
  simp [mutantSize, cloneSize]

/-- The point `1/2` of `[0, 1]`. -/
noncomputable def half : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- A cell forest noise in which, at rates `(1, 0)`, every cell lives one time unit and then
divides. -/
noncomputable def splitForest : BirthDeathTumourTree.Noise :=
  fun _ ↦ (eInv, 0, 0)

/-- The test noise with a dividing wildtype forest. -/
noncomputable def growNoise : Noise :=
  (splitForest, fun _ ↦ eInv, fun _ ↦ quietForest)

/-- In the dividing forest with one founder, the born cells are the descendants of founder `0`. -/
theorem isBorn_split (i : ℕ) (p : List Bool) :
    BirthDeathTumourTree.IsBorn 1 1 0 splitForest i p ↔ i = 0 := by
  induction p with
  | nil => simp [BirthDeathTumourTree.IsBorn]
  | cons x p ih =>
    simp [BirthDeathTumourTree.IsBorn, BirthDeathTumourTree.Divides, splitForest, ih]

/-- In the dividing forest every lifetime is `1`. -/
theorem lifetime_split (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.lifetime 1 0 splitForest c = 1 := by
  simp [BirthDeathTumourTree.lifetime, splitForest, eInv, Real.log_exp]

/-- In the dividing forest a cell of generation `k` is born at time `k`. -/
theorem birthTime_split (i : ℕ) (p : List Bool) :
    BirthDeathTumourTree.birthTime 1 0 splitForest i p = p.length := by
  induction p with
  | nil => simp [BirthDeathTumourTree.birthTime]
  | cons x p ih =>
    simp only [BirthDeathTumourTree.birthTime, ih, lifetime_split, List.length_cons]
    push_cast
    ring

/-- In the dividing forest, a cell of generation `k` is alive on `[k, k + 1)`. -/
theorem isAlive_split (t : ℝ) (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.IsAlive 1 1 0 splitForest t c ↔
      c.1 = 0 ∧ (c.2.length : ℝ) ≤ t ∧ t < c.2.length + 1 := by
  obtain ⟨i, p⟩ := c
  simp only [BirthDeathTumourTree.IsAlive, BirthDeathTumourTree.BornBy, isBorn_split,
    birthTime_split, lifetime_split, and_assoc]

/-- The growing wildtype population is `1` on `[0, 1)`. -/
theorem wildSize_grow_of_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    wildSize 1 1 0 t growNoise = 1 := by
  have hs : {c | BirthDeathTumourTree.IsAlive 1 1 0 splitForest t c} =
      {((0 : ℕ), ([] : List Bool))} := by
    ext ⟨i, p⟩
    simp only [mem_ofPred_eq, isAlive_split, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h0, -⟩
      have h : p.length < 1 := by exact_mod_cast (show (p.length : ℝ) < 1 by linarith)
      exact ⟨rfl, List.eq_nil_of_length_eq_zero (by omega)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by simpa using ht0, by simpa using ht1⟩
  unfold wildSize BirthDeathTumourTree.popSize
  rw [show growNoise.1 = splitForest from rfl, hs, ncard_singleton]

/-- The growing wildtype population is `2` at time `1`. -/
theorem wildSize_grow_one : wildSize 1 1 0 1 growNoise = 2 := by
  have hs : {c | BirthDeathTumourTree.IsAlive 1 1 0 splitForest 1 c} =
      {((0 : ℕ), [false]), ((0 : ℕ), [true])} := by
    ext ⟨i, p⟩
    simp only [mem_ofPred_eq, isAlive_split, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h0, h1⟩
      have h0' : p.length ≤ 1 := by exact_mod_cast h0
      have h1' : 0 < p.length := by exact_mod_cast (show (0 : ℝ) < p.length by linarith)
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show p.length = 1 by omega)
      cases x <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  unfold wildSize BirthDeathTumourTree.popSize
  rw [show growNoise.1 = splitForest from rfl, hs, ncard_pair (by simp)]

/-- The first clock coordinate is at most `1/2` with probability `1/2`. -/
theorem noiseLaw_clock_le_half :
    noiseLaw {ω : Noise | (ω.2.1 0 : ℝ) ≤ 1 / 2} = ENNReal.ofReal (1 / 2) := by
  have hs : {ω : Noise | (ω.2.1 0 : ℝ) ≤ 1 / 2} =
      univ ×ˢ (((fun x : ℕ → I ↦ x 0) ⁻¹' Iic half) ×ˢ univ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_prod, mem_univ, mem_preimage, mem_Iic, true_and, and_true]
    change ((ω.2.1 0 : ℝ) ≤ (half : ℝ)) ↔ ω.2.1 0 ≤ half
    exact Subtype.coe_le_coe
  rw [hs, noiseLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
    Measure.infinitePi_map_eval, unitInterval.volume_Iic]
  rfl

/-! ### The noise law -/

example : noiseLaw univ = 1 := measure_univ

example : noiseLaw {ω : Noise | (ω.2.1 0 : ℝ) ≤ 1 / 2} = ENNReal.ofReal (1 / 2) :=
  noiseLaw_clock_le_half

example : noiseLaw {ω : Noise | (ω.2.1 0 : ℝ) ≤ 1 / 2} ≠ 1 := by
  rw [noiseLaw_clock_le_half, Ne, ENNReal.ofReal_eq_one]
  norm_num

/-! ### Wildtype population, intensity and clock -/

example : wildSize 1 1 0 (1 / 2) testNoise = 1 := by
  rw [wildSize_test]
  norm_num

example : wildSize 1 1 0 2 testNoise = 0 := by
  rw [wildSize_test]
  norm_num

example : cumIntensity 1 1 0 4 (1 / 2) testNoise = 2 := by
  rw [cumIntensity_test (by norm_num), min_eq_left (by norm_num)]
  norm_num

example : cumIntensity 1 1 0 4 3 testNoise = 4 := by
  rw [cumIntensity_test (by norm_num), min_eq_right (by norm_num)]
  norm_num

example : cumIntensity 1 1 0 4 3 testNoise ≠ 12 := by
  rw [cumIntensity_test (by norm_num), min_eq_right (by norm_num)]
  norm_num

/-- A clock coordinate `1` gives a gap `0` (with `log 1 = 0`). -/
example : clockGap 0 (quietForest, fun _ ↦ 1, fun _ ↦ quietForest) = 0 := by
  simp [clockGap]

example : clockGap 3 testNoise ≠ 0 := by
  rw [clockGap_test]
  norm_num

/-! ### Mutation counts and times -/

example : mutationCount 1 1 0 4 (1 / 2) testNoise = 2 :=
  mutationCount_test (by norm_num) (by rw [min_eq_left (by norm_num)]; norm_num)
    (by rw [min_eq_left (by norm_num)]; norm_num)

example : mutationCount 1 1 0 4 (1 / 8) testNoise = 0 :=
  mutationCount_test (by norm_num) (by rw [min_eq_left (by norm_num)]; norm_num)
    (by rw [min_eq_left (by norm_num)]; norm_num)

example : mutationCount 1 1 0 4 5 testNoise ≠ 5 := by
  rw [mutationCount_test (k := 4) (by norm_num) (by rw [min_eq_right (by norm_num)]; norm_num)
    (by rw [min_eq_right (by norm_num)]; norm_num)]
  norm_num

/-- The first mutation happens when `Λ(t) = 4t` reaches `1`, at `t = 1/4`. -/
example : mutationTime 1 1 0 4 1 testNoise = 1 / 4 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · exact mutationCount_test (by norm_num) (by rw [min_eq_left (by norm_num)]; norm_num)
      (by rw [min_eq_left (by norm_num)]; norm_num)
  · rintro t ⟨ht0, ht⟩
    by_contra hlt
    rw [not_le] at hlt
    have h0 : mutationCount 1 1 0 4 t testNoise = 0 :=
      mutationCount_test ht0 (by rw [min_eq_left (by linarith)]; push_cast; linarith)
        (by rw [min_eq_left (by linarith)]; push_cast; linarith)
    omega

example : mutationTime 1 1 0 4 1 testNoise ≠ 0 := by
  have : mutationTime 1 1 0 4 1 testNoise = 1 / 4 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨by norm_num, ?_⟩, ?_⟩
    · exact mutationCount_test (by norm_num) (by rw [min_eq_left (by norm_num)]; norm_num)
        (by rw [min_eq_left (by norm_num)]; norm_num)
    · rintro t ⟨ht0, ht⟩
      by_contra hlt
      rw [not_le] at hlt
      have h0 : mutationCount 1 1 0 4 t testNoise = 0 :=
        mutationCount_test ht0 (by rw [min_eq_left (by linarith)]; push_cast; linarith)
          (by rw [min_eq_left (by linarith)]; push_cast; linarith)
      omega
  rw [this]
  norm_num

/-! ### Clones and the mutant population -/

example (s : ℝ) : cloneSize 0 0 s quietForest = 1 := by
  simp [cloneSize]

example : cloneSize 1 0 (1 / 2) quietForest = 1 := by
  norm_num [cloneSize, popSize_quiet]

example : cloneSize 1 0 2 quietForest = 0 := by
  norm_num [cloneSize, popSize_quiet]

example : mutantSize 1 1 0 0 0 4 (1 / 2) testNoise = 2 := by
  rw [mutantSize_test]
  exact mutationCount_test (by norm_num) (by rw [min_eq_left (by norm_num)]; norm_num)
    (by rw [min_eq_left (by norm_num)]; norm_num)

example : mutantSize 1 1 0 0 0 4 (1 / 2) testNoise ≠ 3 := by
  rw [mutantSize_test, mutationCount_test (k := 2) (by norm_num)
    (by rw [min_eq_left (by norm_num)]; norm_num) (by rw [min_eq_left (by norm_num)]; norm_num)]
  norm_num

/-! ### Hitting times -/

example : wildHittingTime 1 1 0 1 testNoise = 0 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨le_rfl, ?_⟩, fun t ht ↦ ht.1⟩
  rw [wildSize_test]
  norm_num

/-- The test wildtype population never reaches `2`, so `τ_2` takes the junk value `0`. -/
example : wildHittingTime 1 1 0 2 testNoise = 0 := by
  have : {t : ℝ | 0 ≤ t ∧ 2 ≤ wildSize 1 1 0 t testNoise} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _
    rw [wildSize_test]
    split_ifs <;> omega
  rw [wildHittingTime, this, Real.sInf_empty]

/-- With a dividing forest the wildtype population first reaches `2` at `t = 1`. -/
theorem wildHittingTime_grow_two : wildHittingTime 1 1 0 2 growNoise = 1 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨zero_le_one, wildSize_grow_one.ge⟩, ?_⟩
  rintro t ⟨ht0, ht⟩
  by_contra hlt
  rw [not_le] at hlt
  rw [wildSize_grow_of_lt ht0 hlt] at ht
  omega

example : wildHittingTime 1 1 0 2 growNoise ≠ 0 := by
  rw [wildHittingTime_grow_two]
  norm_num

/-- `A + B` reaches `1` at once, as `A(0) = 1`. -/
example : totalHittingTime 1 1 0 0 0 4 1 testNoise = 0 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨le_rfl, ?_⟩, fun t ht ↦ ht.1⟩
  simp only [wildSize_test]
  norm_num

/-- `A + B` first reaches `3` when the second mutation happens, at `t = 1/2`. -/
theorem totalHittingTime_test_three : totalHittingTime 1 1 0 0 0 4 3 testNoise = 1 / 2 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [mutantSize_test, mutationCount_test (k := 2) (by norm_num)
      (by rw [min_eq_left (by norm_num)]; norm_num) (by rw [min_eq_left (by norm_num)]; norm_num),
      wildSize_test]
    norm_num
  · rintro t ⟨ht0, ht⟩
    by_contra hlt
    rw [not_le] at hlt
    have hA : wildSize 1 1 0 t testNoise ≤ 1 := by
      rw [wildSize_test]
      split_ifs <;> omega
    have hK : mutationCount 1 1 0 4 t testNoise ≤ 1 := by
      rcases lt_or_ge t (1 / 4) with h | h
      · rw [mutationCount_test (k := 0) ht0 (by rw [min_eq_left (by linarith)]; push_cast; linarith)
          (by rw [min_eq_left (by linarith)]; push_cast; linarith)]
        omega
      · rw [mutationCount_test (k := 1) ht0 (by rw [min_eq_left (by linarith)]; push_cast; linarith)
          (by rw [min_eq_left (by linarith)]; push_cast; linarith)]
    rw [mutantSize_test] at ht
    omega

example : totalHittingTime 1 1 0 0 0 4 3 testNoise ≠ 1 / 4 := by
  rw [totalHittingTime_test_three]
  norm_num

/-! ### The limits `W` and `V` -/

example : wildLimit 1 1 0 testNoise = 0 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hn : ¬ (0 ≤ t ∧ t < 1) := fun h ↦ by linarith [h.2]
  simp [wildSize_test, hn]

example : wildLimit 1 1 0 testNoise ≠ 1 := by
  have : wildLimit 1 1 0 testNoise = 0 := by
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn : ¬ (0 ≤ t ∧ t < 1) := fun h ↦ by linarith [h.2]
    simp [wildSize_test, hn]
  rw [this]
  norm_num

/-- With `λB = 0`, `e^{-λB t} B(t) = K(t) = 4` for `t ≥ 1`, so `V = 4`. -/
example : mutantLimit 1 1 0 0 0 4 testNoise = 4 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [mutantSize_test, mutationCount_test (k := 4) (by linarith)
    (by rw [min_eq_right ht]; norm_num) (by rw [min_eq_right ht]; norm_num)]
  simp

example : mutantLimit 1 1 0 0 0 4 testNoise ≠ 0 := by
  have : mutantLimit 1 1 0 0 0 4 testNoise = 4 := by
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [mutantSize_test, mutationCount_test (k := 4) (by linarith)
      (by rw [min_eq_right ht]; norm_num) (by rw [min_eq_right ht]; norm_num)]
    simp
  rw [this]
  norm_num

/-! ### The law of `W` -/

example : wildLimitFactorLaw 1 = expMeasure 1 := by
  rw [wildLimitFactorLaw_eq one_pos le_rfl]
  simp

example : wildLimitFactorLaw (1 / 2) {0} = ENNReal.ofReal (1 / 2) := by
  rw [wildLimitFactorLaw_singleton_zero (by norm_num) (by norm_num)]
  norm_num

example : wildLimitFactorLaw (1 / 2) {0} ≠ 0 := by
  rw [wildLimitFactorLaw_singleton_zero (by norm_num) (by norm_num)]
  norm_num

/-- For `p > 1` the Bernoulli weight is clipped to `1`, so the summand law is exponential. -/
example : wildLimitFactorLaw 2 = expMeasure 2 := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  have hm : Measurable fun x : ℝ × ℝ ↦ x.1 * x.2 := measurable_fst.mul measurable_snd
  have h1 : ((fun x : ℝ × ℝ ↦ x.1 * x.2) ∘ Prod.mk (1 : ℝ)) = id := by
    funext x
    simp
  have hq : Set.projIcc (0 : ℝ) 1 zero_le_one 2 = 1 := by
    rw [Set.projIcc_of_right_le _ (by norm_num)]
    rfl
  rw [wildLimitFactorLaw, hq, bernoulliMeasure_one, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left, h1, Measure.map_id]

example (p : ℝ) : wildLimitLaw p 0 = Measure.dirac 0 :=
  Measure.convPow_zero _

example : IsProbabilityMeasure (wildLimitLaw (1 / 2) 3) :=
  isProbabilityMeasure_wildLimitLaw (by norm_num) 3

/-- For `p > 0`, the law of the wildtype limit from one founder is the law of one summand. -/
theorem wildLimitLaw_one {p : ℝ} (hp : 0 < p) : wildLimitLaw p 1 = wildLimitFactorLaw p := by
  have := isProbabilityMeasure_expMeasure hp
  have : SFinite (wildLimitFactorLaw p) := by
    unfold wildLimitFactorLaw
    infer_instance
  rw [wildLimitLaw, Measure.convPow_one]

example : wildLimitLaw 1 1 = expMeasure 1 := by
  rw [wildLimitLaw_one one_pos, wildLimitFactorLaw_eq one_pos le_rfl]
  simp

example : wildLimitLaw (1 / 2) 1 {0} = ENNReal.ofReal (1 / 2) := by
  rw [wildLimitLaw_one (by norm_num),
    wildLimitFactorLaw_singleton_zero (by norm_num) (by norm_num)]
  norm_num

example : wildLimitLaw (1 / 2) 1 {0} ≠ 0 := by
  rw [wildLimitLaw_one (by norm_num),
    wildLimitFactorLaw_singleton_zero (by norm_num) (by norm_num)]
  norm_num

example : wildLimitLaw 1 1 ≠ Measure.dirac 0 := by
  intro h
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) h
  rw [wildLimitLaw_one one_pos, wildLimitFactorLaw_singleton_zero one_pos le_rfl] at h0
  simp at h0

end DomainsTest.Biology.CancerGenomics.TwoTypeBirthDeath
