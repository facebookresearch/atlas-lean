/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ChenSteinBlockSums

namespace MathlibExtTest.Probability.ChenSteinBlockSums

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open ProbabilityTheory.ChenStein
open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

/-- The two weights of a coin showing heads with probability `1/10` add up to `1`. -/
private theorem inv_ten_add : (10 : ℝ≥0∞)⁻¹ + 9 * 10⁻¹ = 1 :=
  calc (10 : ℝ≥0∞)⁻¹ + 9 * 10⁻¹ = 10 * 10⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- A biased coin: heads (`true`) with probability `1/10`. -/
private noncomputable def P : Measure Bool :=
  (10 : ℝ≥0∞)⁻¹ • Measure.dirac true + (9 * (10 : ℝ≥0∞)⁻¹) • Measure.dirac false

private instance instIsProbabilityMeasureP : IsProbabilityMeasure P where
  measure_univ := by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact inv_ten_add

/-- On a countable space with measurable singletons, the mean of a variable with values in `ℕ`, as a
real number, is the real value of `pr`. -/
private theorem integral_eq_pr {Ω I : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (X : I → Ω → ℕ) (a : I) :
    ∫ ω, (X a ω : ℝ) ∂μ = (pr μ X a).toReal := by
  rw [pr, ← integral_toReal (measurable_of_countable _).aemeasurable
    (ae_of_all _ fun ω => ENNReal.natCast_lt_top _)]
  simp

/-- The factor `1 ∧ 1.4 (min_j λ_j)^{-1/2}` of the bound is at most `1`. -/
private theorem ofReal_min_le_one (x : ℝ) : ENNReal.ofReal (min 1 x) ≤ 1 :=
  ENNReal.ofReal_le_one.2 (min_le_left _ _)

/-! ### One indicator, heads, in one block, with the whole index set as its neighbourhood -/

private def X (_ : Unit) (ω : Bool) : ℕ := if ω then 1 else 0

private def B (_ : Unit) : Set Unit := Set.univ

private theorem pr_eq (a : Unit) : pr P X a = (10 : ℝ≥0∞)⁻¹ := by
  simp [pr, P, X, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private theorem setting : BernoulliSetting P X B where
  nonempty := inferInstance
  measurable a := measurable_of_countable (X a)
  le_one a ω := by cases ω <;> simp [X]
  pos a := by
    change 0 < pr P X a
    rw [pr_eq]
    simp
  sum_ne_top := by
    change (∑' a : Unit, pr P X a) ≠ ⊤
    rw [tsum_fintype]
    simp [pr_eq]
  mem _ := Set.mem_univ _

/-! Here `b₁ = p² = 1/100`, while `b₂ = 0` (no neighbour besides the index itself) and `b₃ = 0`
(nothing lies outside the neighbourhood, so the conditional mean of `X - p` is its mean, `0`). -/

private theorem b₁_eq : b₁ P X B = (10 : ℝ≥0∞)⁻¹ * 10⁻¹ := by
  simp [b₁, B, pr_eq, tsum_fintype]

private theorem b₂_eq : b₂ P X B = 0 := by
  simp [b₂, B]

private theorem b₃_eq : b₃ P X B = 0 := by
  have hσ : outsideSigma X B () = ⊥ := by simp [outsideSigma, B]
  have hmean : ∫ ω, ((X () ω : ℝ) - (pr P X ()).toReal) ∂P = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_eq_pr P,
      probReal_univ, one_smul, sub_self]
  simp only [b₃, tsum_fintype, Finset.univ_unique, Finset.sum_singleton, hσ, condExp_bot,
    hmean]
  simp

/-- **The block bound** on this example, with one block (`d = 1`): the law of the number of
heads and the Poisson law of mean `1/10` are within total variation `2 (2/100) = 1/25`. -/
example : ENNReal.ofReal (tvDist
    (P.map fun ω j => (∑' a : {a : Unit // (fun _ => (0 : Fin 1)) a = j}, (X a ω : ℕ∞)).toNat)
    (Measure.pi fun j : Fin 1 => poissonMeasure
      (∑' a : {a : Unit // (fun _ => (0 : Fin 1)) a = j}, pr P X a).toNNReal)) ≤
      4 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) := by
  have h := tvDist_blockSums_le P X B setting 1 Nat.one_pos (fun _ => 0) fun j =>
    ⟨(), Subsingleton.elim _ _⟩
  rw [b₁_eq, b₂_eq, b₃_eq] at h
  calc _ ≤ _ := h
    _ ≤ 2 * 1 * (2 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) + 2 * 0 + 0) := by
      gcongr
      exact ofReal_min_le_one _
    _ = _ := by ring

/-! ### Two indicators, one of which never occurs, in one block

The second indicator has mean `0`, which the dependent Bernoulli setting excludes; the general
form `tvDist_blockSums_le_of_countable` still applies, since the block has mean `1/10`. -/

private def X₂ (a ω : Bool) : ℕ := if a && ω then 1 else 0

private def B₂ (a : Bool) : Set Bool := {a}

private theorem pr₂_true : pr P X₂ true = (10 : ℝ≥0∞)⁻¹ := by
  simp [pr, P, X₂, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private theorem pr₂_false : pr P X₂ false = 0 := by
  simp [pr, X₂]

example : ¬ BernoulliSetting P X₂ B₂ := fun h => by
  have := h.pos false
  rw [show ∫⁻ ω, (X₂ false ω : ℝ≥0∞) ∂P = pr P X₂ false from rfl, pr₂_false] at this
  exact lt_irrefl _ this

private theorem b₁₂_eq : b₁ P X₂ B₂ = (10 : ℝ≥0∞)⁻¹ * 10⁻¹ := by
  simp [b₁, B₂, pr₂_true, pr₂_false, tsum_fintype]

private theorem b₂₂_eq : b₂ P X₂ B₂ = 0 := by
  simp [b₂, B₂]

private theorem b₃₂_eq : b₃ P X₂ B₂ = 0 := by
  -- Outside the neighbourhood of `true` lies only the indicator that never occurs.
  have hσ : outsideSigma X₂ B₂ true = ⊥ := by
    have hX : X₂ false = fun _ => 0 := by
      funext ω
      simp [X₂]
    simp [outsideSigma, B₂, hX]
  have hmean : ∫ ω, ((X₂ true ω : ℝ) - (pr P X₂ true).toReal) ∂P = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_eq_pr P,
      probReal_univ, one_smul, sub_self]
  have hzero : (fun ω => (X₂ false ω : ℝ) - (pr P X₂ false).toReal) = 0 := by
    funext ω
    simp [X₂, pr₂_false]
  simp only [b₃, tsum_fintype, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hσ, condExp_bot, hmean, hzero,
    condExp_zero]
  simp

/-- The general form on this example: the same bound `1/25` holds. -/
example : ENNReal.ofReal (tvDist
    (P.map fun ω j => (∑' a : {a : Bool // (fun _ => (0 : Fin 1)) a = j}, (X₂ a ω : ℕ∞)).toNat)
    (Measure.pi fun j : Fin 1 => poissonMeasure
      (∑' a : {a : Bool // (fun _ => (0 : Fin 1)) a = j}, pr P X₂ a).toNNReal)) ≤
      4 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) := by
  have hblock : ∀ j : Fin 1,
      0 < ∑' a : {a : Bool // (fun _ => (0 : Fin 1)) a = j}, pr P X₂ a := fun j =>
    (show (0 : ℝ≥0∞) < pr P X₂ true by simp [pr₂_true]).trans_le
      (le_tsum (fun a : {a : Bool // (fun _ => (0 : Fin 1)) a = j} => pr P X₂ a)
        ⟨true, Subsingleton.elim _ _⟩)
  have h := tvDist_blockSums_le_of_countable P X₂ B₂ (fun a => measurable_of_countable (X₂ a))
    (fun a ω => by cases a <;> cases ω <;> simp [X₂])
    (by rw [tsum_fintype]; simp [pr₂_true, pr₂_false]) (fun a => Set.mem_singleton a) 1
    Nat.one_pos (fun _ => 0) hblock
  rw [b₁₂_eq, b₂₂_eq, b₃₂_eq] at h
  calc _ ≤ _ := h
    _ ≤ 2 * 1 * (2 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) + 2 * 0 + 0) := by
      gcongr
      exact ofReal_min_le_one _
    _ = _ := by ring

/-! ### Two independent coins, each in its own block

Each of two independent coins shows heads with probability `1/10`; the indicator of heads of each
coin is its own block (`d = 2`), and each neighbourhood is the whole index set. -/

/-- Two independent coins, each showing heads (`true`) with probability `1/10`. -/
private noncomputable def Q : Measure (Bool × Bool) :=
  (10⁻¹ * 10⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) +
    (10⁻¹ * (9 * 10⁻¹) : ℝ≥0∞) • Measure.dirac (true, false) +
    (9 * 10⁻¹ * 10⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
    (9 * 10⁻¹ * (9 * 10⁻¹) : ℝ≥0∞) • Measure.dirac (false, false)

private instance instIsProbabilityMeasureQ : IsProbabilityMeasure Q where
  measure_univ := by
    simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    calc (10⁻¹ * 10⁻¹ : ℝ≥0∞) + 10⁻¹ * (9 * 10⁻¹) + 9 * 10⁻¹ * 10⁻¹ + 9 * 10⁻¹ * (9 * 10⁻¹) =
        (10⁻¹ + 9 * 10⁻¹) * (10⁻¹ + 9 * 10⁻¹) := by ring
      _ = 1 := by rw [inv_ten_add, one_mul]

/-- The indicators of heads of the first coin (`true`) and of the second coin (`false`). -/
private def Y (a : Bool) (ω : Bool × Bool) : ℕ := if (if a then ω.1 else ω.2) then 1 else 0

private def C (_ : Bool) : Set Bool := Set.univ

/-- Each coin is its own block. -/
private def blk : Bool → Fin 2
  | true => 0
  | false => 1

private theorem prY (a : Bool) : pr Q Y a = (10 : ℝ≥0∞)⁻¹ := by
  cases a
  · simp [pr, Q, Y, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    calc _ = ((10 : ℝ≥0∞)⁻¹ + 9 * 10⁻¹) * 10⁻¹ := by ring
      _ = _ := by rw [inv_ten_add, one_mul]
  · simp [pr, Q, Y, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    calc _ = (10 : ℝ≥0∞)⁻¹ * (10⁻¹ + 9 * 10⁻¹) := by ring
      _ = _ := by rw [inv_ten_add, mul_one]

private theorem settingQ : BernoulliSetting Q Y C where
  nonempty := inferInstance
  measurable a := measurable_of_countable (Y a)
  le_one a ω := by unfold Y; split_ifs <;> simp
  pos a := by
    change 0 < pr Q Y a
    rw [prY]
    simp
  sum_ne_top := by
    change (∑' a : Bool, pr Q Y a) ≠ ⊤
    rw [tsum_fintype, Fintype.sum_bool, prY, prY]
    exact ENNReal.add_ne_top.2 ⟨by simp, by simp⟩
  mem _ := Set.mem_univ _

/-! Here `b₁ = (1/10 + 1/10)² = 4/100`, `b₂ = 2 E(Y_1 Y_2) = 2/100` (both coins show heads with
probability `1/100`) and `b₃ = 0` (nothing lies outside the neighbourhoods). -/

private theorem b₁Y : b₁ Q Y C = 4 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) := by
  simp [b₁, C, prY, tsum_fintype]
  ring

private theorem b₂Y : b₂ Q Y C = 2 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) := by
  have hC : ∀ a : Bool, (C a \ {a} : Set Bool) = {!a} := fun a => by
    ext x; cases a <;> cases x <;> simp [C]
  have key : ∀ a : Bool, ∑' b : (C a \ {a} : Set Bool), ∫⁻ ω, (Y a ω * Y b ω : ℝ≥0∞) ∂Q =
      ∫⁻ ω, (Y a ω * Y (!a) ω : ℝ≥0∞) ∂Q := fun a => by
    rw [hC a]
    exact tsum_singleton (!a) fun b => ∫⁻ ω, (Y a ω * Y b ω : ℝ≥0∞) ∂Q
  rw [b₂, tsum_congr key, tsum_fintype, Fintype.sum_bool]
  simp [Q, Y, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  ring

private theorem b₃Y : b₃ Q Y C = 0 := by
  have hσ : ∀ a, outsideSigma Y C a = ⊥ := fun a => by simp [outsideSigma, C]
  have hmean : ∀ a, ∫ ω, ((Y a ω : ℝ) - (pr Q Y a).toReal) ∂Q = 0 := fun a => by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_eq_pr Q,
      probReal_univ, one_smul, sub_self]
  simp only [b₃, tsum_fintype, hσ, condExp_bot, hmean]
  simp

/-- **The block bound** with two blocks (`d = 2`): the law of the two indicators of heads and the
law of two independent Poisson variables of mean `1/10` are within total variation
`2 (2 (4/100) + 2 (2/100)) = 24/100`. -/
example : ENNReal.ofReal (tvDist
    (Q.map fun ω j => (∑' a : {a : Bool // blk a = j}, (Y a ω : ℕ∞)).toNat)
    (Measure.pi fun j : Fin 2 => poissonMeasure
      (∑' a : {a : Bool // blk a = j}, pr Q Y a).toNNReal)) ≤
      24 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) := by
  have h := tvDist_blockSums_le Q Y C settingQ 2 two_pos blk fun j => by
    fin_cases j
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  rw [b₁Y, b₂Y, b₃Y] at h
  calc _ ≤ _ := h
    _ ≤ 2 * 1 * (2 * (4 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹)) + 2 * (2 * (10⁻¹ * 10⁻¹)) + 0) := by
      gcongr
      exact ofReal_min_le_one _
    _ = _ := by ring

end MathlibExtTest.Probability.ChenSteinBlockSums
