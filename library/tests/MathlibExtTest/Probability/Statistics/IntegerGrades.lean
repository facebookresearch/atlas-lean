/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.IntegerGrades
import Mathlib.Probability.Distributions.Uniform

@[expose] public section

/-!
# Tests for integer grades

* At $x = 7/2$ the grade with uniform noise has mean $7/2$ and variance $1/4$.
* At $x = 3$ the grade with uniform noise has variance $0$.
* The constant grade $3$ has variance $0$, the least variance for the integer mean $3$; every
  integer-valued random variable with finite second moment, mean $3$ and variance $0$ is $3$ almost
  surely.
* At $x = -13/10$ the grade with uniform noise has mean $-13/10$ and variance $21/100$.
* At $x = 17/5$ the average of $2$ grades with independent uniform noises has mean squared error
  $3/25$, smaller than the squared error $4/25$ of the nearest integer, while one grade (variance
  $6/25$) is not smaller.
* At $x = 1/3$ and $n = 2$, the comparison criterion shows that the mean squared error of the
  average is not smaller than the squared error of the nearest integer.
* A grade taking the values $1, 2, 2, 5$ on four equally likely points has mean $5/2$ and variance
  larger than $1/4$.
* For $x = 0$, $y = 1$ and one grade each, a tie or the reverse order has probability $0$; for
  $x = 1/2$ and $y = 3/2$ it has probability at most $1/2$.
* The noise $U$ uniform on $[0, 1)$ gives the bias $0$ for every quality, and the noise $1 + U$ the
  bias $1$; the fractional part of $1 + U$ is uniform.
* For an integrable noise with a uniform fractional part the biases at $0$ and at $1/3$ are equal.
* The constant noise $1/3$ does not give the same bias for every quality.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.IntegerGrades

namespace MathlibExtTest.Probability.Statistics.IntegerGrades

-- The coordinates of a product of uniform laws are uniform and pairwise independent.
private theorem uniform_coordinates (ι : Type) [Fintype ι] :
    (∀ i : ι, HasLaw (fun ω : ι → ℝ => ω i) (volume.restrict (Set.Ico 0 1))
      (Measure.pi fun _ : ι => volume.restrict (Set.Ico (0 : ℝ) 1))) ∧
    Set.Pairwise (Finset.univ : Finset ι) fun i j =>
      IndepFun (fun ω : ι → ℝ => ω i) (fun ω => ω j)
        (Measure.pi fun _ : ι => volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have hind : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i)
      (Measure.pi fun _ : ι => volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  exact ⟨fun i => (measurePreserving_eval
    (fun _ : ι => volume.restrict (Set.Ico (0 : ℝ) 1)) i).hasLaw,
    fun i _ j _ hij => hind.indepFun hij⟩

/-- At $x = 7/2$ the grade with uniform noise has mean $7/2$ and variance $1/4$. -/
example : ∫ u in Set.Ico (0 : ℝ) 1, (⌊7 / 2 + u⌋ : ℝ) = 7 / 2 ∧
    ∫ u in Set.Ico (0 : ℝ) 1, ((⌊7 / 2 + u⌋ : ℝ) - 7 / 2) ^ 2 = 1 / 4 := by
  have hf : Int.fract (7 / 2 : ℝ) = 1 / 2 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 3, by norm_num⟩
  obtain ⟨h1, h2⟩ := noise_before_rounding (7 / 2)
  refine ⟨h1, ?_⟩
  rw [h2, hf]
  norm_num

/-- At $x = 3$ the grade with uniform noise has variance $0$. -/
example : ∫ u in Set.Ico (0 : ℝ) 1, ((⌊3 + u⌋ : ℝ) - 3) ^ 2 = 0 := by
  rw [(noise_before_rounding 3).2]
  have : Int.fract (3 : ℝ) = 0 := by exact_mod_cast Int.fract_intCast 3
  rw [this]
  norm_num

/-- The constant grade $3$ has variance $0$, the least variance for the integer mean $3$. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    variance (fun _ : Ω => (3 : ℝ)) μ = 0 ∧
      Int.fract (μ[fun _ : Ω => (3 : ℝ)]) * (1 - Int.fract (μ[fun _ : Ω => (3 : ℝ)])) = 0 := by
  have hint : ∀ᵐ ω ∂μ, ∃ k : ℤ, (fun _ : Ω => (3 : ℝ)) ω = k :=
    Filter.Eventually.of_forall fun _ => ⟨3, by norm_num⟩
  have hf : Int.fract (μ[fun _ : Ω => (3 : ℝ)]) = 0 := by
    rw [integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    exact_mod_cast Int.fract_intCast 3
  obtain ⟨-, -, h3⟩ := least_variance (memLp_const (3 : ℝ)) hint
  refine ⟨(h3 hf).2 (Filter.Eventually.of_forall fun _ => ?_), by rw [hf]; ring⟩
  rw [integral_const]
  simp

/-- An integer-valued random variable with finite second moment, mean $3$ and variance $0$ is $3$
almost surely. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → ℝ}
    (hG : MemLp G 2 μ) (hint : ∀ᵐ ω ∂μ, ∃ k : ℤ, G ω = k) (hm : μ[G] = 3)
    (hv : variance G μ = 0) : ∀ᵐ ω ∂μ, G ω = 3 := by
  obtain ⟨-, -, h3⟩ := least_variance hG hint
  have hf : Int.fract (μ[G]) = 0 := by
    rw [hm]
    exact_mod_cast Int.fract_intCast 3
  simpa only [hm] using (h3 hf).1 hv

/-- At $x = -13/10$ the grade with uniform noise has mean $-13/10$ and variance $21/100$. -/
example : ∫ u in Set.Ico (0 : ℝ) 1, (⌊-13 / 10 + u⌋ : ℝ) = -13 / 10 ∧
    ∫ u in Set.Ico (0 : ℝ) 1, ((⌊-13 / 10 + u⌋ : ℝ) - -13 / 10) ^ 2 = 21 / 100 := by
  have hf : Int.fract (-13 / 10 : ℝ) = 7 / 10 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, -2, by norm_num⟩
  obtain ⟨h1, h2⟩ := noise_before_rounding (-13 / 10)
  refine ⟨h1, ?_⟩
  rw [h2, hf]
  norm_num

/-- At $x = 17/5$ the average of $2$ grades with independent uniform noises has mean squared error
$3/25$, smaller than the squared error $4/25$ of the nearest integer, and the variance $6/25$ of one
grade is not smaller. -/
example :
    ∫ ω, ((∑ i : Fin 2, (⌊17 / 5 + ω i⌋ : ℝ)) / 2 - 17 / 5) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => volume.restrict (Set.Ico (0 : ℝ) 1)) = 3 / 25 ∧
      (3 / 25 : ℝ) < (17 / 5 - round (17 / 5 : ℝ)) ^ 2 ∧
      ¬ (Int.fract (17 / 5 : ℝ) * (1 - Int.fract (17 / 5 : ℝ)) / 1 <
        (17 / 5 - round (17 / 5 : ℝ)) ^ 2) := by
  obtain ⟨hU, hind⟩ := uniform_coordinates (Fin 2)
  obtain ⟨h1, -, -⟩ := average_of_noisy_grades (by norm_num : 1 ≤ 2) hU hind (17 / 5)
  have hf : Int.fract (17 / 5 : ℝ) = 2 / 5 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 3, by norm_num⟩
  have hr : round (17 / 5 : ℝ) = 3 := by
    rw [round_eq, Int.floor_eq_iff]
    norm_num
  rw [hf] at h1
  push_cast at h1
  refine ⟨by rw [h1]; norm_num, ?_, ?_⟩
  · rw [hr]
    norm_num
  · rw [hf, hr]
    norm_num

/-- At $x = 1/3$ and $n = 2$, the comparison criterion shows that the mean squared error of the
average is not smaller than the squared error of the nearest integer. -/
example :
    ¬ (Int.fract (1 / 3 : ℝ) * (1 - Int.fract (1 / 3 : ℝ)) / 2 <
      (1 / 3 - round (1 / 3 : ℝ)) ^ 2) := by
  obtain ⟨hU, hind⟩ := uniform_coordinates (Fin 2)
  obtain ⟨-, -, h3⟩ := average_of_noisy_grades (by norm_num : 1 ≤ 2) hU hind (1 / 3)
  have hr : round (1 / 3 : ℝ) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    norm_num
  push_cast at h3
  rw [h3, hr, Int.cast_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  norm_num

/-- A grade taking the values $1, 2, 2, 5$ on four equally likely points has mean $5/2$ and variance
larger than $1/4$. -/
example : (1 / 4 : ℝ) < variance (fun i : Fin 4 => ![(1 : ℝ), 2, 2, 5] i)
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) := by
  set μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)) with hμ
  set G : Fin 4 → ℝ := fun i => ![(1 : ℝ), 2, 2, 5] i with hG
  have hsing' : ∀ i : Fin 4, μ {i} = 1 / 4 := by
    intro i
    rw [hμ, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)]
    simp
  have : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ,
      Fintype.card_fin]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hsing : ∀ i : Fin 4, μ.real {i} = 1 / 4 := by
    intro i
    rw [measureReal_def, hsing' i]
    simp
  have hmean : μ[G] = 5 / 2 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [hsing, Fin.sum_univ_four, hG, smul_eq_mul]
    norm_num
  have hint : ∀ᵐ i ∂μ, ∃ k : ℤ, G i = k := by
    refine Filter.Eventually.of_forall fun i => ?_
    fin_cases i
    · exact ⟨1, by simp [hG]⟩
    · exact ⟨2, by simp [hG]⟩
    · exact ⟨2, by simp [hG]⟩
    · exact ⟨5, by simp [hG]⟩
  obtain ⟨hle, hiff, -⟩ := least_variance (μ := μ) (G := G) MemLp.of_discrete hint
  have hf : Int.fract (μ[G]) = 1 / 2 := by
    rw [hmean, Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 2, by norm_num⟩
  have hfl : ⌊μ[G]⌋ = 2 := by
    rw [hmean, Int.floor_eq_iff]
    norm_num
  rw [hf] at hle hiff
  refine lt_of_le_of_ne (by linarith) fun h => ?_
  have hae := hiff.1 (by rw [← h]; norm_num)
  rw [hfl, ae_iff] at hae
  have hpos : μ {i | ¬(G i = ((2 : ℤ) : ℝ) ∨ G i = ((2 : ℤ) : ℝ) + 1)} ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := {3}) fun i hi => ?_))
    · rw [hsing' 3]
      simp
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      simp only [Set.mem_ofPred_eq, hG]
      norm_num
  exact hpos hae

-- One grade for each of two qualities, on a product of two uniform laws.
private theorem one_grade_each {x y : ℝ} (hxy : x < y) :
    (Measure.pi fun _ : Fin 1 ⊕ Fin 1 => volume.restrict (Set.Ico (0 : ℝ) 1)).real
        {ω | (∑ i : Fin 1, (⌊y + ω (Sum.inr i)⌋ : ℝ)) / (1 : ℕ) ≤
          (∑ i : Fin 1, (⌊x + ω (Sum.inl i)⌋ : ℝ)) / (1 : ℕ)} ≤
        (Int.fract x * (1 - Int.fract x) + Int.fract y * (1 - Int.fract y)) /
          ((1 : ℕ) * (y - x) ^ 2) ∧
      (Int.fract x * (1 - Int.fract x) + Int.fract y * (1 - Int.fract y)) /
          ((1 : ℕ) * (y - x) ^ 2) ≤ 1 / (2 * (1 : ℕ) * (y - x) ^ 2) := by
  obtain ⟨hlaw, hind⟩ := uniform_coordinates (Fin 1 ⊕ Fin 1)
  have hsum : Sum.elim (fun (i : Fin 1) (ω : Fin 1 ⊕ Fin 1 → ℝ) => ω (Sum.inl i))
      (fun i ω => ω (Sum.inr i)) = fun j ω => ω j := by
    funext j
    cases j <;> rfl
  exact order_of_two_qualities (le_refl 1) (fun i => hlaw (Sum.inl i))
    (fun i => hlaw (Sum.inr i)) (by rw [hsum]; exact hind) hxy

/-- For $x = 0$, $y = 1$ and one grade each, the average for $y$ is at most the average for $x$ with
probability $0$. -/
example :
    (Measure.pi fun _ : Fin 1 ⊕ Fin 1 => volume.restrict (Set.Ico (0 : ℝ) 1)).real
      {ω | (∑ i : Fin 1, (⌊1 + ω (Sum.inr i)⌋ : ℝ)) / (1 : ℕ) ≤
        (∑ i : Fin 1, (⌊0 + ω (Sum.inl i)⌋ : ℝ)) / (1 : ℕ)} = 0 := by
  refine le_antisymm ((one_grade_each (zero_lt_one' ℝ)).1.trans (le_of_eq ?_)) measureReal_nonneg
  rw [Int.fract_zero, Int.fract_one]
  norm_num

/-- For $x = 1/2$, $y = 3/2$ and one grade each, the average for $y$ is at most the average for $x$
with probability at most $1/2$. -/
example :
    (Measure.pi fun _ : Fin 1 ⊕ Fin 1 => volume.restrict (Set.Ico (0 : ℝ) 1)).real
      {ω | (∑ i : Fin 1, (⌊3 / 2 + ω (Sum.inr i)⌋ : ℝ)) / (1 : ℕ) ≤
        (∑ i : Fin 1, (⌊1 / 2 + ω (Sum.inl i)⌋ : ℝ)) / (1 : ℕ)} ≤ 1 / 2 := by
  have h := one_grade_each (x := 1 / 2) (y := 3 / 2) (by norm_num)
  exact (h.1.trans h.2).trans (by norm_num)

/-- The noise uniform on $[0, 1)$ gives the same bias, $0$, for every quality. -/
example : ∃ c : ℝ, ∀ x : ℝ, (∫ u in Set.Ico (0 : ℝ) 1, (⌊x + u⌋ : ℝ)) - x = c :=
  ⟨0, fun x => by rw [(noise_before_rounding x).1, sub_self]⟩

/-- The noise $1 + U$, with $U$ uniform on $[0, 1)$, gives the bias $1$ for every quality, so its
fractional part is uniform: a constant bias need not be $0$. -/
example : (∀ x : ℝ, (∫ u in Set.Ico (0 : ℝ) 1, (⌊x + (1 + u)⌋ : ℝ)) - x = 1) ∧
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun u => Int.fract (1 + u)) =
      volume.restrict (Set.Ico 0 1) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have hbias : ∀ x : ℝ, (∫ u in Set.Ico (0 : ℝ) 1, (⌊x + (1 + u)⌋ : ℝ)) - x = 1 := by
    intro x
    have h := (noise_before_rounding (x + 1)).1
    simp only [add_assoc] at h
    rw [h]
    ring
  have hV : Integrable (fun u : ℝ => 1 + u) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ((continuous_const.add continuous_id).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  exact ⟨hbias, (constant_bias_iff_uniform_fract hV).1 ⟨1, hbias⟩⟩

/-- For an integrable noise whose fractional part is uniform on $[0, 1)$, the biases at the
qualities $0$ and $1/3$ are equal. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℝ}
    (hV : Integrable V μ)
    (hlaw : μ.map (fun ω => Int.fract (V ω)) = volume.restrict (Set.Ico 0 1)) :
    ∫ ω, (⌊0 + V ω⌋ : ℝ) ∂μ - 0 = ∫ ω, (⌊1 / 3 + V ω⌋ : ℝ) ∂μ - 1 / 3 := by
  obtain ⟨c, hc⟩ := (constant_bias_iff_uniform_fract hV).2 hlaw
  rw [hc, hc]

/-- The constant noise $1/3$ does not give the same bias for every quality: the bias is $0$ at
$x = 0$ and $1/3$ at $x = 2/3$. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ ∃ c : ℝ, ∀ x : ℝ, ∫ _ : Ω, (⌊x + 1 / 3⌋ : ℝ) ∂μ - x = c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc (2 / 3)
  have e0 : ⌊(0 : ℝ) + 1 / 3⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have e1 : ⌊(2 / 3 : ℝ) + 1 / 3⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  rw [integral_const, e0] at h0
  rw [integral_const, e1] at h1
  simp only [probReal_univ, smul_eq_mul, one_mul, Int.cast_zero, Int.cast_one] at h0 h1
  linarith

end MathlibExtTest.Probability.Statistics.IntegerGrades
