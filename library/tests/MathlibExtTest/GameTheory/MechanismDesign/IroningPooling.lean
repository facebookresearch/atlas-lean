/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.IroningPooling
import MathlibExtTest.GameTheory.MechanismDesign.IroningFixture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Clients of the pooling characterization.

* **Finite.** Values `1, 2, 8` with equal masses. The least concave majorant lies strictly above
  the revenue curve at the knot of value `2` and touches it at the knot of value `8`. Posting the
  price `2` splits the pooled values `1` and `2`, so its virtual surplus is strictly below its
  ironed virtual surplus. Posting the price `8` pools them and attains equality, although its
  allocation jumps across the touching knot, so equality does not force constancy at knots
  without a strict gap.
* **Continuous.** The step density of `IroningFixture`, whose ironed value pools `[1/4, 1/2]`
  with a strict tail gap exactly on `(1/4, 1/2)`. Posting the price `1/3` splits the pool and
  earns strictly less. Serving exactly the positive pooled values attains equality and jumps at
  `1/2`, so the tail gap must vanish there, and equality does not force local constancy
  everywhere. -/

namespace MathlibExtTest.GameTheory.MechanismDesign.IroningPooling

open MathlibExt.GameTheory.MechanismDesign.SingleParameter Set MeasureTheory
open MathlibExtTest.GameTheory.MechanismDesign.IroningFixture

/-! ### Finite: values `1, 2, 8` with equal masses -/

/-- Values `1 < 2 < 8`, each with probability `1/3`. -/
noncomputable def prior128 : FiniteValuePrior 2 where
  value := ![1, 2, 8]
  strictMono_value := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | (exfalso; exact (by decide : ¬ _ < _) hab) | norm_num
  mass := fun _ ↦ 1 / 3
  mass_pos := by intro _; norm_num
  sum_mass := by rw [Fin.sum_univ_three]; norm_num

theorem quantile2 : prior128.tailQuantile 2 = 1 / 3 := by
  have h := prior128.tailQuantile_sub_tailQuantile_succ (2 : Fin 3)
  change prior128.tailQuantile 2 - prior128.tailQuantile (Fin.last 3) = 1 / 3 at h
  rwa [FiniteValuePrior.tailQuantile_last, sub_zero] at h

theorem quantile1 : prior128.tailQuantile 1 = 2 / 3 := by
  have h := prior128.tailQuantile_sub_tailQuantile_succ (1 : Fin 3)
  change prior128.tailQuantile 1 - prior128.tailQuantile 2 = 1 / 3 at h
  rw [quantile2] at h
  linarith

theorem knot0 : prior128.revenueKnot 0 = 1 := by
  change 1 * prior128.tailQuantile 0 = 1
  rw [FiniteValuePrior.tailQuantile_zero]; norm_num

theorem knot1 : prior128.revenueKnot 1 = 4 / 3 := by
  change 2 * prior128.tailQuantile 1 = 4 / 3
  rw [quantile1]; norm_num

theorem knot2 : prior128.revenueKnot 2 = 8 / 3 := by
  change 8 * prior128.tailQuantile 2 = 8 / 3
  rw [quantile2]; norm_num

theorem knot3 : prior128.revenueKnot 3 = 0 := by
  norm_num [FiniteValuePrior.revenueKnot]

/-- The majorant lies strictly above the revenue curve at the knot of value `2`: concavity puts
it at least at the midpoint `11/6` of the knots at quantiles `1` and `1/3`. -/
theorem gap_knot1 :
    prior128.revenueKnot 1 < prior128.ironingMajorant (prior128.tailQuantile 1) := by
  have hR := prior128.isRevenueCurve_revenueCurve
  have h0 := FiniteValuePrior.le_ironingMajorant hR (prior128.tailQuantile_mem_Icc 0)
  have h2 := FiniteValuePrior.le_ironingMajorant hR (prior128.tailQuantile_mem_Icc 2)
  rw [hR.apply_tailQuantile, FiniteValuePrior.tailQuantile_zero, knot0] at h0
  rw [hR.apply_tailQuantile, quantile2, knot2] at h2
  have hc := prior128.concaveOn_ironingMajorant.2 (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 / 3 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * (1 / 3) = 2 / 3 by norm_num] at hc
  rw [knot1, quantile1]
  linarith

/-- The majorant touches the revenue curve at the knot of value `8`: the line `q ↦ 8 q` lies
above every knot and passes through it. -/
theorem touch_knot2 :
    prior128.ironingMajorant (prior128.tailQuantile 2) = prior128.revenueKnot 2 := by
  refine le_antisymm ?_ ?_
  · have hc : ((0 : ℝ), (8 : ℝ)) ∈ prior128.affineMajorants := by
      intro j
      fin_cases j
      · change prior128.revenueKnot 0 ≤ 0 + 8 * prior128.tailQuantile 0
        rw [knot0, FiniteValuePrior.tailQuantile_zero]; norm_num
      · change prior128.revenueKnot 1 ≤ 0 + 8 * prior128.tailQuantile 1
        rw [knot1, quantile1]; norm_num
      · change prior128.revenueKnot 2 ≤ 0 + 8 * prior128.tailQuantile 2
        rw [knot2, quantile2]; norm_num
      · change prior128.revenueKnot 3 ≤ 0 + 8 * prior128.tailQuantile 3
        rw [knot3]
        have := prior128.tailQuantile_nonneg 3
        linarith
    have := FiniteValuePrior.ironingMajorant_le hc (prior128.tailQuantile_mem_Icc 2)
    rw [quantile2] at this ⊢
    rw [knot2]
    linarith
  · have hR := prior128.isRevenueCurve_revenueCurve
    have := FiniteValuePrior.le_ironingMajorant hR (prior128.tailQuantile_mem_Icc 2)
    rwa [hR.apply_tailQuantile] at this

/-- The characterization, instantiated for the prior `(1, 2, 8)`. -/
example {x : Fin 3 → ℝ} (hx : Monotone x) :
    (∑ i, prior128.mass i * prior128.rawSlope i * x i =
        ∑ i, prior128.mass i * prior128.ironedSlope i * x i) ↔
      ∀ i : Fin 2, prior128.revenueKnot i.succ.castSucc <
        prior128.ironingMajorant (prior128.tailQuantile i.succ.castSucc) →
          x i.castSucc = x i.succ :=
  prior128.areIronedVirtualValues_ironedSlope.sum_rawSlope_eq_iff hx

theorem monotone_price2 : Monotone (![0, 1, 1] : Fin 3 → ℝ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | norm_num

theorem monotone_price8 : Monotone (![0, 0, 1] : Fin 3 → ℝ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | norm_num

/-- **A failing allocation.** Posting the price `2` serves values `2` and `8` but not value `1`,
splitting the pool across the strict-gap knot, so its virtual surplus is strictly below its ironed
virtual surplus. -/
theorem sum_rawSlope_lt_price2 :
    ∑ i, prior128.mass i * prior128.rawSlope i * (![0, 1, 1] : Fin 3 → ℝ) i <
      ∑ i, prior128.mass i * prior128.ironedSlope i * (![0, 1, 1] : Fin 3 → ℝ) i :=
  prior128.areIronedVirtualValues_ironedSlope.sum_rawSlope_lt monotone_price2 0 gap_knot1
    (by norm_num)

/-- **A pooling allocation.** Posting the price `8` serves neither pooled value, so it attains
equality. -/
theorem sum_rawSlope_eq_price8 :
    ∑ i, prior128.mass i * prior128.rawSlope i * (![0, 0, 1] : Fin 3 → ℝ) i =
      ∑ i, prior128.mass i * prior128.ironedSlope i * (![0, 0, 1] : Fin 3 → ℝ) i := by
  refine (prior128.areIronedVirtualValues_ironedSlope.sum_rawSlope_eq_iff monotone_price8).mpr ?_
  intro i hi
  fin_cases i
  · rfl
  · change prior128.revenueKnot 2 < prior128.ironingMajorant (prior128.tailQuantile 2) at hi
    rw [touch_knot2] at hi
    exact (lt_irrefl _ hi).elim

/-- **Control: the strict gap is needed.** Equality does not force constancy across a knot where
the majorant touches the revenue curve: the price-`8` allocation attains equality and jumps
across the knot of value `8`. -/
theorem not_pooling_at_touching_knot :
    ¬ ∀ x : Fin 3 → ℝ, Monotone x →
      ∑ i, prior128.mass i * prior128.rawSlope i * x i =
          ∑ i, prior128.mass i * prior128.ironedSlope i * x i →
        ∀ i : Fin 2, x i.castSucc = x i.succ := by
  intro hall
  have h := hall _ monotone_price8 sum_rawSlope_eq_price8 1
  norm_num at h

/-! ### Continuous: the step density -/

/-- The characterization, instantiated for the step density. -/
example {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, virtualValue stepDensity 0 1 stepTotal t * Q t * stepDensity t =
        ∫ t in (0 : ℝ)..1, pooledValue t * Q t * stepDensity t ↔
      ∀ v ∈ Icc (0 : ℝ) 1, virtualTail stepDensity (virtualValue stepDensity 0 1 stepTotal) v 1 <
          virtualTail stepDensity pooledValue v 1 →
        ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - v| < ε → Q t = Q v :=
  step_isIronedVirtualValue.integral_virtualValue_mul_eq_iff hQ

/-- The tail inequality of the pooled value is strict at `1/3`. -/
theorem gap_third : virtualTail stepDensity (virtualValue stepDensity 0 1 stepTotal) (1 / 3) 1 <
    virtualTail stepDensity pooledValue (1 / 3) 1 := by
  apply sub_pos.mp
  have hv : (1 / 3 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  rw [tail_gap _ hv, integral_gap _ hv]
  norm_num

/-- **A failing allocation.** The posted price `1/3` lies inside the pool and is not locally
constant there, so its virtual surplus is strictly below its ironed virtual surplus. -/
theorem integral_virtualValue_mul_lt_postedPrice_third :
    ∫ t in (0 : ℝ)..1, virtualValue stepDensity 0 1 stepTotal t * postedPriceAlloc (1 / 3) t *
        stepDensity t <
      ∫ t in (0 : ℝ)..1, pooledValue t * postedPriceAlloc (1 / 3) t * stepDensity t := by
  refine step_isIronedVirtualValue.integral_virtualValue_mul_lt
    ((monotone_postedPriceAlloc _).monotoneOn _) (by norm_num [mem_Icc]) gap_third fun ε hε ↦ ?_
  refine ⟨1 / 3 + min (ε / 2) (1 / 3), ⟨by positivity, ?_⟩, ?_, ?_⟩
  · linarith [min_le_right (ε / 2) (1 / 3)]
  · rw [show 1 / 3 + min (ε / 2) (1 / 3) - 1 / 3 = min (ε / 2) (1 / 3) by ring,
      abs_of_pos (lt_min (half_pos hε) (by norm_num))]
    linarith [min_le_left (ε / 2) (1 / 3)]
  · have hpos : 0 < min (ε / 2) (1 / 3) := lt_min (half_pos hε) (by norm_num)
    simp only [postedPriceAlloc]
    rw [ite_eq_left (by linarith), ite_eq_right (lt_irrefl _)]
    norm_num

/-- Serving exactly the positive pooled values. -/
noncomputable def servePositive (t : ℝ) : ℝ := if 0 < pooledValue t then 1 else 0

theorem monotoneOn_servePositive : MonotoneOn servePositive (Icc 0 1) := by
  intro s hs t ht hst
  have := step_isIronedVirtualValue.monotoneOn hs ht hst
  unfold servePositive
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le this) h2
  · norm_num
  · exact le_rfl

/-- `servePositive` attains equality: it is constant on the pool. -/
theorem servePositive_eq :
    ∫ t in (0 : ℝ)..1, virtualValue stepDensity 0 1 stepTotal t * servePositive t *
        stepDensity t =
      ∫ t in (0 : ℝ)..1, pooledValue t * servePositive t * stepDensity t := by
  refine (step_isIronedVirtualValue.integral_virtualValue_mul_eq_iff
    monotoneOn_servePositive).mpr fun v hv hg ↦ ?_
  obtain ⟨ε, hε, hloc⟩ := step_isIronedVirtualValue.locally_constant v hv hg
  exact ⟨ε, hε, fun t ht htv ↦ by simp only [servePositive, hloc t ht htv]⟩

/-- `servePositive` is not locally constant at `1/2`. -/
theorem servePositive_jump (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Icc (0 : ℝ) 1, |t - 1 / 2| < ε ∧ servePositive t ≠ servePositive (1 / 2) := by
  have hpos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  refine ⟨1 / 2 + min (ε / 2) (1 / 2), ⟨by positivity, ?_⟩, ?_, ?_⟩
  · linarith [min_le_right (ε / 2) (1 / 2)]
  · rw [show 1 / 2 + min (ε / 2) (1 / 2) - 1 / 2 = min (ε / 2) (1 / 2) by ring,
      abs_of_pos hpos]
    linarith [min_le_left (ε / 2) (1 / 2)]
  · have h1 : 0 < pooledValue (1 / 2 + min (ε / 2) (1 / 2)) := by
      unfold pooledValue
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      linarith
    have h2 : pooledValue (1 / 2) = 0 := pooled_zero (by norm_num) le_rfl
    simp only [servePositive, h1, h2, lt_irrefl, ite_true, ite_false]
    norm_num

/-- **No strict gap at the end of the pool.** Since `servePositive` attains equality and jumps at
`1/2`, the characterization forces the tail inequality at `1/2` to be an equality. -/
theorem not_gap_half :
    ¬ virtualTail stepDensity (virtualValue stepDensity 0 1 stepTotal) (1 / 2) 1 <
      virtualTail stepDensity pooledValue (1 / 2) 1 := by
  intro hgap
  obtain ⟨ε, hε, hloc⟩ :=
    step_isIronedVirtualValue.locally_constant_of_integral_virtualValue_mul_eq
      monotoneOn_servePositive servePositive_eq (by norm_num [mem_Icc]) hgap
  obtain ⟨t, ht, htv, hne⟩ := servePositive_jump ε hε
  exact hne (hloc t ht htv)

/-- **Control: the strict gap is needed.** Equality does not force local constancy at every
point of `[0, 1]`: `servePositive` attains equality but jumps at `1/2`. -/
theorem not_locally_constant_everywhere :
    ¬ ∀ Q : ℝ → ℝ, MonotoneOn Q (Icc 0 1) →
      ∫ t in (0 : ℝ)..1, virtualValue stepDensity 0 1 stepTotal t * Q t * stepDensity t =
          ∫ t in (0 : ℝ)..1, pooledValue t * Q t * stepDensity t →
        ∀ v ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - v| < ε → Q t = Q v := by
  intro hall
  obtain ⟨ε, hε, hloc⟩ := hall servePositive monotoneOn_servePositive servePositive_eq (1 / 2)
    (by norm_num [mem_Icc])
  obtain ⟨t, ht, htv, hne⟩ := servePositive_jump ε hε
  exact hne (hloc t ht htv)

end MathlibExtTest.GameTheory.MechanismDesign.IroningPooling
