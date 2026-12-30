/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteFamilySums
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.TwoValued

/-! # Finite-family normalization and conditional signs -/

open MeasureTheory ProbabilityTheory Finset ProbabilityTheory.FiniteFamily

namespace MathlibExtTest.Probability.FiniteFamilySums

private noncomputable def fair := bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩
private def coin (b : Bool) : ℝ := if b then 1 else 0

/-- A constant family has zero sum of marginal variances, including the empty family. -/
public theorem constant_family_sumVariance {n : ℕ} (p : Measure Bool) [IsProbabilityMeasure p] :
    sumVariance p (fun _ : Fin n => (fun _ : Bool => (1 : ℝ))) = 0 := by
  simp only [sumVariance, variance_eq_integral (aemeasurable_const (b := (1 : ℝ))), integral_const,
    probReal_univ, one_smul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]

private theorem var_coin : variance coin fair = 1 / 4 := by
  let _ : IsProbabilityMeasure fair := by unfold fair; infer_instance
  rw [variance_of_ae_eq_zero_or_one (measurable_of_countable coin).aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [coin])]
  unfold fair
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ .of_discrete (by simp [coin]) (by simp [coin]),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp [coin]) (by simp [coin])]
  norm_num

private theorem mean_coin : (∫ b, coin b ∂fair) = 1 / 2 := by
  rw [integral_of_ae_eq_zero_or_one (measurable_of_countable coin).aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [coin])]
  unfold fair
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp [coin]) (by simp [coin])]

-- Three copies of a single fair coin: Ω = 3/4 but the count's actual variance is 9/4.
example : sumVariance fair (fun _ : Fin 3 => coin) = 3 / 4 ∧
    variance (fun b => ∑ _ : Fin 3, coin b) fair = 9 / 4 := by
  constructor
  · norm_num [sumVariance, var_coin]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [variance_const_mul, var_coin]; norm_num

-- Center all three summands, not just once; divide by the marginal, not the total, deviation.
example : normalizedCenteredSum fair (fun _ : Fin 3 => coin) true = (3 / 2) / √(3 / 4) := by
  norm_num [normalizedCenteredSum, centered, mean_coin, sumVariance, var_coin,
    show coin true = 1 by rfl]

/-! ## Conditional sign on finite probability spaces -/

noncomputable section

private noncomputable abbrev equiprob (n : ℕ) : Measure (Fin n) := uniformOn Set.univ

private theorem integral_uniform {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∫ t, f t ∂equiprob n) = (∑ t, f t) / n := by
  rw [integral_fintype Integrable.of_finite]
  simp [equiprob, measureReal_def, uniformOn_univ, smul_eq_mul,
    div_eq_inv_mul, ← mul_sum]

-- The actual conditional mean is constant on a fiber of the conditioning observation Y.
-- Integrating there computes it from the rows, without conditioning on any finer partition.
private theorem fiber_balance {n : ℕ} [NeZero n] {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (Y : Fin n → E) (F : Fin n → ℝ) (t : Fin n) :
    (∑ u, if Y u = Y t then (1 : ℝ) else 0) * ((equiprob n)[F | MeasurableSpace.comap Y
      inferInstance]) t = ∑ u, if Y u = Y t then F u else 0 := by
  classical
  let μ := equiprob n
  let G := μ[F | MeasurableSpace.comap Y inferInstance]
  have hm := (measurable_of_countable Y).comap_le
  have hg : G.FactorsThrough Y := stronglyMeasurable_condExp.factorsThrough
  let A := Y ⁻¹' {Y t}
  have hA : MeasurableSet[MeasurableSpace.comap Y inferInstance] A :=
    ⟨{Y t}, measurableSet_singleton _, rfl⟩
  have block (f : Fin n → ℝ) : (∫ u in A, f u ∂μ) =
      (∑ u, if Y u = Y t then f u else 0) / n := by
    rw [← integral_indicator (hm _ hA), integral_uniform]
    simp only [A, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  have hmass := block (fun _ => (1 : ℝ))
  rw [setIntegral_const, smul_eq_mul, mul_one] at hmass
  have hI : μ.real A * G t = (∑ u, if Y u = Y t then F u else 0) / n := by
    calc
      _ = ∫ _ in A, G t ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ = ∫ u in A, G u ∂μ := setIntegral_congr_fun (hm _ hA) (fun u hu => (hg hu).symm)
      _ = ∫ u in A, F u ∂μ := setIntegral_condExp hm Integrable.of_finite hA
      _ = _ := block F
  rw [hmass, div_mul_eq_mul_div] at hI
  exact (div_left_inj₀ (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)).mp hI

private theorem condExp_nonneg_of_fiber_totals {n : ℕ} [NeZero n] (Y F : Fin n → ℝ)
    (ht : ∀ t, 0 ≤ ∑ u : Fin n, if Y u = Y t then F u else 0) :
    ∀ᵐ t ∂equiprob n, 0 ≤ ((equiprob n)[F | MeasurableSpace.comap Y (borel ℝ)]) t := by
  apply Filter.Eventually.of_forall
  intro t
  have hpos : 0 < ∑ u : Fin n, if Y u = Y t then (1 : ℝ) else 0 := by
    apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    exact ⟨t, mem_univ _, by simp⟩
  exact nonneg_of_mul_nonneg_right ((fiber_balance Y F t).symm ▸ ht t) hpos

-- Five equally likely rows: 000, 000, 001, 110, 111. Every column mean is 2/5.
private def rows : Fin 3 → Fin 5 → ℝ :=
  ![![0, 0, 0, 1, 1], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 1]]

private theorem rows_mean (i : Fin 3) : (∫ u, rows i u ∂equiprob 5) = 2 / 5 := by
  rw [integral_uniform]; fin_cases i <;> norm_num [rows, Fin.sum_univ_succ]

private def otherSum (i : Fin 3) (u : Fin 5) : ℝ :=
  (∑ j, rows j u) - rows i u - 4 / 5

private def productOnRow (i : Fin 3) (u : Fin 5) : ℝ := (rows i u - 2 / 5) * otherSum i u

-- The sum-fiber totals are all positive even though some individual products are negative.
example : ConditionalSign (equiprob 5) rows := by
  classical
  intro i
  have hrest (u : Fin 5) : (∑ j, centered (equiprob 5) rows j u) - centered (equiprob 5) rows i u =
      otherSum i u := by simp only [centered, rows_mean, otherSum, sum_sub_distrib]; simp; ring
  simp_rw [hrest]
  apply condExp_nonneg_of_fiber_totals
  intro t
  simp only [centered, rows_mean]
  fin_cases i <;> fin_cases t <;> norm_num [rows, otherSum, Fin.sum_univ_succ]

-- With index zero omitted, rows 2 and 3 have equal other-sum but opposite product signs.
-- The pair of other coordinates distinguishes them. Its (0,1) fiber is the singleton {2}.
private def otherVector (t : Fin 5) : ℝ × ℝ := (rows 1 t - 2 / 5, rows 2 t - 2 / 5)

example : otherSum 0 2 = otherSum 0 3 ∧ otherVector 2 ≠ otherVector 3 ∧
    productOnRow 0 2 = -2 / 25 ∧ productOnRow 0 3 = 3 / 25 := by
  norm_num [otherSum, otherVector, productOnRow, rows, Fin.sum_univ_succ, Prod.ext_iff]

-- At the very same outcome, conditioning on the scalar sum gives 1/50, while conditioning
-- on the vector gives -2/25. Both fibers have positive mass (two versus one of the five rows).
example : ((equiprob 5)[productOnRow 0 | MeasurableSpace.comap (otherSum 0) (borel ℝ)]) 2 =
      1 / 50 ∧ ((equiprob 5)[productOnRow 0 | MeasurableSpace.comap otherVector inferInstance]) 2 =
      -2 / 25 := by
  have hS := fiber_balance (otherSum 0) (productOnRow 0) 2
  have hV := fiber_balance otherVector (productOnRow 0) 2
  have hsCount : (∑ u, if otherSum 0 u = otherSum 0 2 then (1 : ℝ) else 0) = 2 := by
    simp only [Fin.sum_univ_succ]; norm_num [otherSum, rows, Fin.sum_univ_succ]
  have hsTotal : (∑ u, if otherSum 0 u = otherSum 0 2 then productOnRow 0 u else 0) = 1 / 25 := by
    norm_num [otherSum, productOnRow, rows, Fin.sum_univ_succ]
  have hvCount : (∑ u, if otherVector u = otherVector 2 then (1 : ℝ) else 0) = 1 := by
    simp only [Fin.sum_univ_succ]; norm_num [otherVector, rows, Prod.ext_iff]
  have hvTotal : (∑ u, if otherVector u = otherVector 2 then productOnRow 0 u else 0) =
      -2 / 25 := by
    norm_num [otherVector, otherSum, productOnRow, rows, Fin.sum_univ_succ, Prod.ext_iff]
  rw [hsCount, hsTotal] at hS
  rw [hvCount, hvTotal, one_mul] at hV
  change 2 * ((equiprob 5)[productOnRow 0 | MeasurableSpace.comap (otherSum 0) (borel ℝ)]) 2 =
    1 / 25 at hS
  exact ⟨by linarith only [hS], hV⟩

-- Uniform one-hot indicators on three outcomes: the other-count-one atom has mass 2/3.
private def oneHot (i u : Fin 3) : ℝ := if u = i then 1 else 0

private def negAtom : Set (Fin 3) := {u | (∑ j, oneHot j u) - oneHot 0 u - (3 - 1) * (1 / 3) =
  (1 / 3 : ℝ)}

private theorem negAtom_eq : negAtom = {1, 2} := by
  ext u; fin_cases u <;> norm_num [negAtom, oneHot, Fin.sum_univ_succ]

private theorem negAtom_mass : (equiprob 3).real negAtom = 2 / 3 := by
  have hset : ({1, 2} : Set (Fin 3)) = (↑({1, 2} : Finset (Fin 3)) : Set _) := by ext; simp
  rw [negAtom_eq, hset, measureReal_def, uniformOn_univ, Measure.count_apply_finset]
  norm_num

private theorem oneHot_mean (i : Fin 3) : (∫ u, oneHot i u ∂equiprob 3) = 1 / 3 := by
  rw [integral_uniform]; fin_cases i <;> norm_num [oneHot, Fin.sum_univ_succ]

-- On this positive-mass atom the product tested by ConditionalSign is exactly -1/9.
example (u : Fin 3) (hu : u ∈ negAtom) :
    centered (equiprob 3) oneHot 0 u *
      ((∑ j, centered (equiprob 3) oneHot j u) - centered (equiprob 3) oneHot 0 u) = -1 / 9 := by
  rw [negAtom_eq] at hu
  simp only [centered, oneHot_mean]
  fin_cases u <;> norm_num [oneHot, Fin.sum_univ_succ] at *

example : ¬ ConditionalSign (equiprob 3) oneHot := by
  apply not_conditionalSign_of_zero_on_positive_atom (equiprob 3) oneHot 0 (1 / 3) (1 / 3)
  · exact fun _ => measurable_of_countable _
  · intro i u; unfold oneHot; split <;> simp
  · exact oneHot_mean
  · norm_num
  · norm_num
  · change 0 < (equiprob 3).real negAtom
    rw [negAtom_mass]; norm_num
  · intro u hu; fin_cases u <;> norm_num [oneHot, Fin.sum_univ_succ] at *

-- The complements have mean 2/3. On the same atom the other two sum to 1, below their mean 4/3,
-- and the omitted one is 1, so the sign fails with the constant one and a negative atom.
example : ¬ ConditionalSign (equiprob 3) (fun i u => 1 - oneHot i u) := by
  have hatom : {u | (∑ j, (1 - oneHot j u)) - (1 - oneHot 0 u) -
      ((Fintype.card (Fin 3) : ℝ) - 1) * (2 / 3) = -1 / 3} = negAtom := by
    ext u; fin_cases u <;> norm_num [negAtom, oneHot, Fin.sum_univ_succ]
  apply not_conditionalSign_of_const_on_atom (equiprob 3) _ 0 (2 / 3) 1 (-1 / 3)
  · exact fun _ => measurable_of_countable _
  · intro i u; unfold oneHot; split <;> simp
  · intro i; rw [integral_uniform]; fin_cases i <;> norm_num [oneHot, Fin.sum_univ_succ]
  · norm_num
  · rw [hatom, negAtom_mass]; norm_num
  · intro u hu; fin_cases u <;> norm_num [oneHot, Fin.sum_univ_succ] at *

end

end MathlibExtTest.Probability.FiniteFamilySums
