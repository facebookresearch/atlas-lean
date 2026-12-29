/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevenueApproximationComplexity

open scoped ENNReal NNReal
open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

-- With a loss of at least one, the factor `max (1 - ε) 0` vanishes and no entry is needed.
private theorem revenueApproximationComplexity_test_of_one_le {n : ℕ} {ε : ℝ} (hε : 1 ≤ ε) :
    revenueApproximationComplexity n ε = 0 := by
  have h : IsEnoughMenuSize n ε 0 := fun F _ => by
    rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    exact zero_le
  have hle := revenueApproximationComplexity_le_iff.mpr h
  rw [Nat.floor_zero, Nat.cast_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

-- With no items every mechanism has payments at most zero, so no entry is needed either.
example (ε : ℝ) : revenueApproximationComplexity 0 ε = 0 := by
  have hrev (μ : Measure (Valuation (Fin 0))) :
      MeasurableSellingMechanism.optimalRevenue (additiveValue (ι := Fin 0)) μ = 0 := by
    refine nonpos_iff_eq_zero.mp (iSup_le fun M => ?_)
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards with v
    have h := M.ir v
    simp only [additiveValue, Finset.univ_eq_empty, Finset.sum_empty, zero_sub,
      Left.nonneg_neg_iff] at h
    simpa using ENNReal.ofReal_of_nonpos h
  have h : IsEnoughMenuSize 0 ε 0 := fun F _ => by
    rw [hrev, mul_zero]
    exact zero_le
  have hle := revenueApproximationComplexity_le_iff.mpr h
  rw [Nat.floor_zero, Nat.cast_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

-- For at least one item and a loss below one, the null menu alone is never enough: a buyer who
-- values every item at `1` buys the grand bundle at price `1`.
example {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε < 1) : 1 ≤ revenueApproximationComplexity n ε := by
  refine Order.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h : IsEnoughMenuSize n ε 0 := by
    rw [← revenueApproximationComplexity_le_iff, h0]
    exact zero_le
  let F : Fin n → Measure ℝ≥0 := fun _ => Measure.dirac 1
  have hF := h F
  have hzero : menuRevenue (Measure.pi F) ⌊(0 : ℝ≥0)⌋₊ = 0 := by
    rw [Nat.floor_zero]
    simpa using menuRevenue_le (Measure.pi F) 0
  have hone : 1 ≤ MeasurableSellingMechanism.optimalRevenue (additiveValue (ι := Fin n))
      (Measure.pi F) := by
    refine le_trans ?_ (menuRevenue_le_optimalRevenue _ 1)
    rw [menuRevenue_one]
    refine le_iSup_of_le 1 ?_
    have hsub : Function.eval (0 : Fin n) ⁻¹' Ici 1 ⊆
        {v : Valuation (Fin n) | 1 ≤ bundleValue v} := by
      intro v hv
      have hs := Finset.single_le_sum (f := fun j => v j) (fun j _ => zero_le)
        (Finset.mem_univ (0 : Fin n))
      exact le_trans hv hs
    have hmeas := (measurePreserving_eval F (0 : Fin n)).measure_preimage (s := Ici 1)
      measurableSet_Ici.nullMeasurableSet
    have hdirac : F 0 (Ici 1) = 1 := Measure.dirac_apply_of_mem (mem_Ici.mpr le_rfl)
    calc (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) * F 0 (Ici 1) := by rw [hdirac]; simp
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * (Measure.pi F) {v | 1 ≤ bundleValue v} := by
        rw [← hmeas]
        exact mul_le_mul_right (measure_mono hsub) _
  rw [hzero] at hF
  have hpos : ENNReal.ofReal (1 - ε) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  exact hpos (by simpa using (mul_le_mul_right hone _).trans hF)

-- The revenue approximation complexity is the least enough size when the loss is at least one.
example {n : ℕ} : IsLeast {C : ℝ≥0 | IsEnoughMenuSize n 1 C} 0 := by
  have h := isLeast_revenueApproximationComplexity (n := n) (ε := 1)
    (by rw [revenueApproximationComplexity_test_of_one_le le_rfl]; exact ENat.zero_ne_top)
  rwa [revenueApproximationComplexity_test_of_one_le le_rfl, ENat.toNat_zero, Nat.cast_zero]
    at h

open scoped Classical in
-- A rule that breaks ties between utility maximizers arbitrarily, ignoring prices.
private noncomputable def anyUtilityMaximizer {ι : Type*} [Fintype ι] (S : Finset (Offer ι))
    (v : Valuation ι) : Option (Offer ι) :=
  ((insert none (S.image some)).exists_max_image (utility v)
    ⟨none, Finset.mem_insert_self _ _⟩).choose

open scoped Classical in
private theorem anyUtilityMaximizer_spec {ι : Type*} [Fintype ι] (S : Finset (Offer ι))
    (v : Valuation ι) : Available S (anyUtilityMaximizer S v) ∧
      ∀ d, Available S d → utility v d ≤ utility v (anyUtilityMaximizer S v) := by
  unfold anyUtilityMaximizer
  obtain ⟨hmem, hmax⟩ := ((insert none (S.image some)).exists_max_image (utility v)
    ⟨none, Finset.mem_insert_self _ _⟩).choose_spec
  have havail (c : Option (Offer ι)) : c ∈ insert none (S.image some) ↔ Available S c := by
    cases c <;> simp [Available]
  exact ⟨(havail _).mp hmem, fun d hd => hmax d ((havail d).mpr hd)⟩

open scoped Classical in
-- Bounded-menu revenue with ties broken by that rule is the usual bounded-menu revenue.
example (μ : Measure (Valuation (Fin 2))) (m : ℕ) :
    ⨆ (S : Finset (Offer (Fin 2))) (_ : (S.erase outsideOffer).card ≤ m),
        ∫⁻ v, (price (anyUtilityMaximizer S v) : ℝ≥0∞) ∂μ = menuRevenue μ m :=
  iSup_lintegral_price_tieRule_eq_menuRevenue anyUtilityMaximizer anyUtilityMaximizer_spec μ m

-- A product of two heavy-tailed laws: menus with at most three entries besides opting out earn an
-- infinite supremum that no finite menu attains.
example : ∃ μ : Measure (Valuation (Fin 2)), IsProbabilityMeasure μ ∧
    menuRevenue μ 3 = ∞ ∧ ∀ M : Menu (Fin 2), M.revenue μ < ∞ := by
  obtain ⟨ν, hν, htop⟩ := exists_monopolyRevenue_eq_top
  exact ⟨Measure.pi fun _ : Fin 2 => ν, inferInstance, menuRevenue_pi_eq_top ν htop (by norm_num),
    fun M => M.revenue_lt_top _⟩
