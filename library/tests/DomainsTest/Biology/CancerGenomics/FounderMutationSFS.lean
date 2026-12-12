/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FounderMutationSFS
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.ZetaValues

/-!
# Tests for the founder-mutation spectrum of the two-type tumour model

Concrete values, positive and negative, of every definition of
`Domains.Biology.CancerGenomics.FounderMutationSFS`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped unitInterval
open Domains.Biology.CancerGenomics.FounderMutationSFS
open Domains.Biology.CancerGenomics.BirthDeathTumourTree

namespace DomainsTest.Biology.CancerGenomics.FounderMutationSFS

/-! ### Constants of Theorem 1 -/

theorem medianSuccessTime_example : medianSuccessTime 1 1 (1 / 4) = Real.log 4 := by
  norm_num [medianSuccessTime]

example : medianSuccessTime 1 1 (1 / 4) ≠ 0 := by
  rw [medianSuccessTime_example]
  exact (Real.log_pos (by norm_num)).ne'

theorem familyTail_example (u₁ V₀ : ℝ) : familyTail (1 / 2) 1 u₁ V₀ 1 = u₁ * V₀ * √π := by
  rw [familyTail, div_one, Real.Gamma_one_half_eq, mul_one, Real.one_rpow, mul_one]

example : familyTail (1 / 2) 1 1 1 1 ≠ 0 := by
  rw [familyTail_example, one_mul, one_mul]
  exact (Real.sqrt_pos.2 pi_pos).ne'

theorem founderTailConst_half : founderTailConst (1 / 2) 1 = √π / 4 := by
  rw [founderTailConst, div_one, Real.one_rpow, Real.Gamma_one_half_eq]
  ring

example : founderTailConst (1 / 2) 1 ≠ √π / 2 := by
  rw [founderTailConst_half]
  intro h
  have := Real.sqrt_pos.2 pi_pos
  linarith

/-- The source's concrete rates `λ₀ = 0.02`, `λ₁ = 0.04` give `c_α = √π / 20`. -/
example : founderTailConst (1 / 50) (1 / 25) = √π / 20 := by
  have h1 : (1 / 50 : ℝ) / (1 / 25) = 1 / 2 := by norm_num
  have h2 : (1 / 25 : ℝ) ^ (-(1 / 2 : ℝ)) = 5 := by
    rw [Real.rpow_neg (by norm_num), show (1 / 25 : ℝ) = (1 / 5) ^ (2 : ℝ) by
      rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [founderTailConst, h1, h2, Real.Gamma_one_half_eq]
  ring

/-! ### Points of the limit and the founder spectrum -/

theorem arrivalTime_ones (j : ℕ) :
    ProbabilityTheory.PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k) (j + 1)
      (fun _ => 1) = (j : ℝ) + 1 := by
  simp [ProbabilityTheory.PoissonProcess.arrivalTime]

theorem founderPoint_ones (j : ℕ) :
    founderPoint 1 (1 / 2) (fun _ => 1) j = 1 / ((j : ℝ) + 1) ^ 2 := by
  rw [founderPoint, arrivalTime_ones, div_one, show (-(1 / (1 / 2)) : ℝ) = -2 by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_two, one_div]

example : founderPoint 1 (1 / 2) (fun _ => 1) 1 = 1 / 4 := by
  rw [founderPoint_ones]
  norm_num

example : founderPoint 1 (1 / 2) (fun _ => 1) 1 ≠ 1 / 2 := by
  rw [founderPoint_ones]
  norm_num

theorem founderSum_ones : founderSum 1 (1 / 2) (fun _ => 1) = π ^ 2 / 6 := by
  have h : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  unfold founderSum
  simp_rw [founderPoint_ones]
  exact h.tsum_eq

example : founderSum 1 (1 / 2) (fun _ => 1) ≠ 1 := by
  rw [founderSum_ones]
  intro h
  nlinarith [Real.pi_gt_three]

theorem founderCount_ones : founderCount 1 (1 / 2) (1 / 2) (fun _ => 1) = 1 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_d2
  have hset : {j : ℕ | 1 / 2 * founderSum 1 (1 / 2) (fun _ => 1) ≤
      founderPoint 1 (1 / 2) (fun _ => 1) j} = {0} := by
    ext j
    rw [Set.mem_singleton_iff]
    change 1 / 2 * founderSum 1 (1 / 2) (fun _ => 1) ≤ founderPoint 1 (1 / 2) (fun _ => 1) j ↔
      j = 0
    rw [founderSum_ones, founderPoint_ones]
    constructor
    · intro h
      by_contra hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      have h4j : (4 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
      have : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4j
      nlinarith
    · rintro rfl
      norm_num
      nlinarith
  rw [founderCount, hset, Set.encard_singleton]

example : founderCount 1 (1 / 2) (1 / 2) (fun _ => 1) ≠ 2 := by
  rw [founderCount_ones]
  exact_mod_cast (show (1 : ℕ) ≠ 2 by decide)

theorem founderSFS_half_half : founderSFS (1 / 2) (1 / 2) = 2 / π := by
  rw [founderSFS_half]
  norm_num

example : founderSFS (1 / 2) (1 / 2) ≠ 1 := by
  rw [founderSFS_half_half]
  intro h
  rw [div_eq_one_iff_eq pi_pos.ne'] at h
  linarith [Real.pi_gt_three]

example {α : ℝ} (hα : α ≠ 0) : founderSFS α 1 = 0 := by
  rw [founderSFS, div_one, sub_self, Real.zero_rpow hα, mul_zero]

/-! ### The random two-type model -/

example : arrivalLaw Set.univ = 1 := measure_univ

example : arrivalLaw ≠ 0 := by
  intro h
  have h1 := measure_univ (μ := arrivalLaw)
  rw [h] at h1
  simp at h1

example : twoTypeLaw Set.univ = 1 := measure_univ

example : twoTypeLaw ≠ 0 := by
  intro h
  have h1 := measure_univ (μ := twoTypeLaw)
  rw [h] at h1
  simp at h1

/-- Each interarrival time has the exponential law of rate `1`. -/
theorem arrivalLaw_map_eval (k : ℕ) : arrivalLaw.map (fun e => e k) = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  unfold arrivalLaw
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) k).map_eq

/-- The rate is `1`, not `2`: the distribution functions differ at `1`. -/
example : arrivalLaw.map (fun e => e 0) ≠ expMeasure 2 := by
  rw [arrivalLaw_map_eval]
  intro h
  have h1 := cdf_expMeasure_eq (one_pos : (0 : ℝ) < 1) 1
  have h2 := cdf_expMeasure_eq (two_pos : (0 : ℝ) < 2) 1
  rw [h] at h1
  rw [h1] at h2
  norm_num at h2

/-- The first marginal of the two-type law is `arrivalLaw`. -/
theorem twoTypeLaw_map_fst : twoTypeLaw.map Prod.fst = arrivalLaw := by
  unfold twoTypeLaw
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- The mutation count of the founder of family `0` is `0` almost surely (`noiseLaw 0`). -/
theorem twoTypeLaw_map_count :
    twoTypeLaw.map (fun p => (p.2 0 (0, [])).2.2) = poissonMeasure 0 := by
  have m1 : Measurable (Prod.snd : (ℕ → ℝ) × (ℕ → Noise) → ℕ → Noise) := measurable_snd
  have m2 : Measurable (fun w : ℕ → Noise => w 0) := measurable_pi_apply 0
  have m3 : Measurable (fun ω : Noise => ω (0, [])) := measurable_pi_apply _
  have m4 : Measurable (fun c : CellNoise => c.2.2) := measurable_snd.snd
  have h1 : twoTypeLaw.map Prod.snd = Measure.infinitePi fun _ : ℕ => noiseLaw 0 := by
    unfold twoTypeLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h2 : (Measure.infinitePi fun _ : ℕ => noiseLaw 0).map (fun w : ℕ → Noise => w 0) =
      noiseLaw 0 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => noiseLaw 0) 0).map_eq
  have h3 : (noiseLaw 0).map (fun ω : Noise => ω (0, [])) = cellLaw 0 := by
    unfold noiseLaw
    exact (measurePreserving_eval_infinitePi (fun _ : Cell => cellLaw 0) (0, [])).map_eq
  calc twoTypeLaw.map (fun p => (p.2 0 (0, [])).2.2)
      = (((twoTypeLaw.map Prod.snd).map (fun w : ℕ → Noise => w 0)).map
          (fun ω : Noise => ω (0, []))).map (fun c : CellNoise => c.2.2) := by
        rw [Measure.map_map m4 m3, Measure.map_map (m4.comp m3) m2,
          Measure.map_map ((m4.comp m3).comp m2) m1]
        rfl
    _ = ((cellLaw 0).map Prod.snd).map Prod.snd := by
        rw [h1, h2, h3, Measure.map_map measurable_snd measurable_snd]
        rfl
    _ = poissonMeasure 0 := by
        unfold cellLaw
        rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ,
          one_smul]

/-- The noise is `noiseLaw 0`, not `noiseLaw 1`: the count is not `Poisson(1)`. -/
example : twoTypeLaw.map (fun p => (p.2 0 (0, [])).2.2) ≠ poissonMeasure 1 := by
  rw [twoTypeLaw_map_count]
  intro h
  have h0 := congrArg (fun μ : Measure ℕ => μ.real {0}) h
  simp only [poissonMeasure_real_singleton] at h0
  norm_num at h0
  have he : Real.exp (-1) < 1 := by
    simp
  linarith

theorem mutationTime_ones (i : ℕ) :
    mutationTime (1 / 2) (1 / 2) 1 (fun _ => 1) i = 2 * Real.log ((i : ℝ) + 1) := by
  rw [mutationTime, arrivalTime_ones,
    show (1 / 2 : ℝ) * ((i : ℝ) + 1) / (1 / 2 * 1) = (i : ℝ) + 1 by ring,
    show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]

example : mutationTime (1 / 2) (1 / 2) 1 (fun _ => 1) 0 = 0 := by
  rw [mutationTime_ones]
  simp

example : mutationTime (1 / 2) (1 / 2) 1 (fun _ => 1) 1 ≠ 0 := by
  rw [mutationTime_ones]
  norm_num

/-- No type-1 family is founded by time `-1` when the founding times are `2 log (i + 1) ≥ 0`. -/
example (ω : ℕ → Noise) : typeOneSize (1 / 2) 1 (1 / 2) 1 (-1) (fun _ => 1, ω) = 0 := by
  have h : ∀ i : ℕ, ¬ mutationTime (1 / 2) (1 / 2) 1 (fun _ => 1) i ≤ -1 := by
    intro i
    rw [mutationTime_ones, not_le]
    have : 0 ≤ Real.log ((i : ℝ) + 1) := Real.log_nonneg (by linarith [i.cast_nonneg (α := ℝ)])
    linarith
  unfold typeOneSize
  dsimp only
  simp only [h, ↓reduceIte, tsum_zero]

/-- Noise under which every cell lives `log 2` and never divides. -/
noncomputable def noDivisionNoise : Noise :=
  fun _ => (⟨1 / 2, by norm_num, by norm_num⟩, 1, 0)

theorem isAlive_noDivision_iff (c : Cell) :
    IsAlive 1 1 0 noDivisionNoise 0 c ↔ c = (0, []) := by
  obtain ⟨i, p⟩ := c
  cases p with
  | nil =>
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp [IsAlive, BornBy, IsBorn, birthTime, lifetime, noDivisionNoise, hl]
  | cons x q =>
    simp [IsAlive, BornBy, IsBorn, Divides, noDivisionNoise]

theorem popSize_noDivision : popSize 1 1 0 0 noDivisionNoise = 1 := by
  have h : {c | IsAlive 1 1 0 noDivisionNoise 0 c} = {(0, [])} := by
    ext c
    exact isAlive_noDivision_iff c
  rw [popSize, h, Set.ncard_singleton]

/-- A family founded at time `0` whose founder is alive and has not divided contributes one cell
at time `0`; the later families, founded at `2 log (100 i + 1) > 0`, contribute nothing. -/
theorem typeOneSize_example :
    typeOneSize (1 / 2) 1 (1 / 2) 1 0
      (fun k => if k = 0 then 1 else 100, fun _ => noDivisionNoise) = 1 := by
  have hΓ : ∀ i : ℕ, ProbabilityTheory.PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k)
      (i + 1) (fun k => if k = 0 then (1 : ℝ) else 100) = 100 * i + 1 := by
    intro i
    simp only [ProbabilityTheory.PoissonProcess.arrivalTime]
    rw [Finset.sum_range_succ']
    simp [mul_comm]
  have hm : ∀ i : ℕ, mutationTime (1 / 2) (1 / 2) 1 (fun k => if k = 0 then 1 else 100) i =
      2 * Real.log (100 * i + 1) := by
    intro i
    rw [mutationTime, hΓ, show (1 / 2 : ℝ) * (100 * (i : ℝ) + 1) / (1 / 2 * 1) = 100 * i + 1 by
      ring, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
  unfold typeOneSize
  dsimp only
  simp only [hm]
  rw [tsum_eq_single 0]
  · simp [popSize_noDivision]
  · intro i hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    have hpos : 0 < 2 * Real.log (100 * (i : ℝ) + 1) :=
      mul_pos two_pos (Real.log_pos (by linarith))
    simp only [not_le.2 hpos, ↓reduceIte]

example : typeOneSize (1 / 2) 1 (1 / 2) 1 0
    (fun k => if k = 0 then 1 else 100, fun _ => noDivisionNoise) ≠ 0 := by
  rw [typeOneSize_example]
  exact one_ne_zero

/-! ### The `1 / f` law -/

example : expPopulation 2 1 0 0 = 2 := by
  simp [expPopulation]

example : expPopulation 2 1 0 0 ≠ 1 := by
  norm_num [expPopulation]

example : frequencyTime 1 1 0 1 = 0 := by
  simp [frequencyTime]

theorem frequencyTime_half : frequencyTime 1 1 0 (1 / 2) = Real.log 2 := by
  rw [frequencyTime, mul_one, inv_one, one_mul, one_div, Real.log_inv]
  ring

example : frequencyTime 1 1 0 (1 / 2) ≠ 0 := by
  rw [frequencyTime_half]
  exact (Real.log_pos (by norm_num)).ne'

example : neutralSFS 1 (expPopulation 1 1 0) 0 1 = 1 := by
  rw [neutralSFS_eq one_pos one_pos one_pos 0 1 (by simp [frequencyTime])]
  norm_num

/-- Before the frequency time the count is the total `ν N(t) / λ = 1`, short of
`ν / (λ f) = 2`. -/
example : neutralSFS 1 (expPopulation 1 1 0) 0 (1 / 2) ≠ 1 / (1 * (1 / 2)) := by
  rw [neutralSFS_eq_of_lt one_pos one_pos (by norm_num) 0 1
    (by rw [frequencyTime_half]; exact Real.log_pos (by norm_num))]
  norm_num [expPopulation]

end DomainsTest.Biology.CancerGenomics.FounderMutationSFS
