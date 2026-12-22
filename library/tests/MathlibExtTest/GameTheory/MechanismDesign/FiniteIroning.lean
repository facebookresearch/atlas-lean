/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteIroningAuction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Worked nonregular finite prior for ironing: values `(1, 2, 8)` with equal masses.
The tail quantiles are `1, 2/3, 1/3, 0` and the revenue knots `1, 4/3, 8/3, 0`. From the
highest value down, the raw slopes are `8, -4, -1`; the revenue curve is not concave, and the
least concave majorant replaces the last two slopes by their mass-weighted average `-5/2`. -/

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteIroning

open MathlibExt.GameTheory.MechanismDesign.SingleParameter Set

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

theorem quantile0 : prior128.tailQuantile 0 = 1 := FiniteValuePrior.tailQuantile_zero _

theorem quantile3 : prior128.tailQuantile 3 = 0 := FiniteValuePrior.tailQuantile_last _

theorem knot0 : prior128.revenueKnot 0 = 1 := by
  change 1 * prior128.tailQuantile 0 = 1
  rw [quantile0]; norm_num

theorem knot1 : prior128.revenueKnot 1 = 4 / 3 := by
  change 2 * prior128.tailQuantile 1 = 4 / 3
  rw [quantile1]; norm_num

theorem knot2 : prior128.revenueKnot 2 = 8 / 3 := by
  change 8 * prior128.tailQuantile 2 = 8 / 3
  rw [quantile2]; norm_num

theorem knot3 : prior128.revenueKnot 3 = 0 := by
  norm_num [FiniteValuePrior.revenueKnot]

/-- Raw slopes (discrete virtual values) by increasing value: `-1, -4, 8`. -/
theorem rawSlope_prior128 : prior128.rawSlope = ![-1, -4, 8] := by
  funext i
  fin_cases i
  · change (prior128.revenueKnot 0 - prior128.revenueKnot 1) / (1 / 3) = -1
    rw [knot0, knot1]; norm_num
  · change (prior128.revenueKnot 1 - prior128.revenueKnot 2) / (1 / 3) = -4
    rw [knot1, knot2]; norm_num
  · change (prior128.revenueKnot 2 - prior128.revenueKnot 3) / (1 / 3) = 8
    rw [knot2, knot3]; norm_num

/-- Boundary: raw virtual values are not monotone in the value. -/
theorem not_monotone_rawSlope : ¬ Monotone prior128.rawSlope := by
  intro h
  have := h (show (0 : Fin 3) ≤ 1 by decide)
  rw [rawSlope_prior128] at this
  norm_num at this

/-- The revenue curve: slopes `8, -4, -1` on `[0, 1/3]`, `[1/3, 2/3]`, `[2/3, 1]`. -/
noncomputable def revenue128 (q : ℝ) : ℝ :=
  if q < 1 / 3 then 8 * q else if q < 2 / 3 then 4 - 4 * q else 2 - q

/-- Its least concave majorant: slope `8`, then `-5/2`. -/
noncomputable def majorant128 (q : ℝ) : ℝ := min (8 * q) (7 / 2 - 5 / 2 * q)

theorem revenue128_isRevenueCurve : prior128.IsRevenueCurve revenue128 := by
  intro i t ht
  fin_cases i
  · change revenue128 ((1 - t) * prior128.tailQuantile 1 + t * prior128.tailQuantile 0) =
      (1 - t) * prior128.revenueKnot 1 + t * prior128.revenueKnot 0
    rw [quantile1, quantile0, knot1, knot0]
    unfold revenue128
    split_ifs <;> linarith [ht.1, ht.2]
  · change revenue128 ((1 - t) * prior128.tailQuantile 2 + t * prior128.tailQuantile 1) =
      (1 - t) * prior128.revenueKnot 2 + t * prior128.revenueKnot 1
    rw [quantile2, quantile1, knot2, knot1]
    unfold revenue128
    split_ifs <;> linarith [ht.1, ht.2]
  · change revenue128 ((1 - t) * prior128.tailQuantile 3 + t * prior128.tailQuantile 2) =
      (1 - t) * prior128.revenueKnot 3 + t * prior128.revenueKnot 2
    rw [quantile3, quantile2, knot3, knot2]
    unfold revenue128
    split_ifs <;> linarith [ht.1, ht.2]

/-- The revenue curve is not concave: the chord from `1/3` to `1` passes above `2/3`. -/
theorem not_concaveOn_revenue128 : ¬ ConcaveOn ℝ (Icc 0 1) revenue128 := by
  intro h
  have hh := h.2 (x := 1 / 3) (by norm_num [mem_Icc]) (y := 1) (by norm_num [mem_Icc])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [revenue128, smul_eq_mul] at hh

theorem majorant128_isLeast : IsLeastConcaveMajorant revenue128 majorant128 := by
  have ha : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ ↦ 8 * q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    ring_nf
    exact le_rfl
  have hb : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ ↦ 7 / 2 - 5 / 2 * q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linarith only [hab]
  refine ⟨ha.inf hb, ?_, ?_⟩
  · intro q hq
    unfold majorant128 revenue128
    apply le_min <;> split_ifs <;> linarith [hq.1, hq.2]
  · intro D hD hle q hq
    have h0 := hle 0 (by norm_num [mem_Icc])
    have h₃ := hle (1 / 3) (by norm_num [mem_Icc])
    have h1 := hle 1 (by norm_num [mem_Icc])
    norm_num [revenue128] at h0 h₃ h1
    by_cases hq' : q ≤ 1 / 3
    · have ha : 0 ≤ 1 - 3 * q := by linarith
      have hb : 0 ≤ 3 * q := by linarith [hq.1]
      have hh := hD.2 (x := 0) (by norm_num [mem_Icc]) (y := 1 / 3)
        (by norm_num [mem_Icc]) ha hb (by ring)
      simp only [smul_eq_mul] at hh
      rw [show (1 - 3 * q) * 0 + (3 * q) * (1 / 3) = q by ring] at hh
      refine (min_le_left _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h0 ha, mul_le_mul_of_nonneg_left h₃ hb]
    · have ha : 0 ≤ 3 * (1 - q) / 2 := by linarith [hq.2]
      have hb : 0 ≤ (3 * q - 1) / 2 := by linarith
      have hh := hD.2 (x := 1 / 3) (by norm_num [mem_Icc]) (y := 1)
        (by norm_num [mem_Icc]) ha hb (by ring)
      simp only [smul_eq_mul] at hh
      rw [show 3 * (1 - q) / 2 * (1 / 3) + (3 * q - 1) / 2 * 1 = q by ring] at hh
      refine (min_le_right _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h₃ ha, mul_le_mul_of_nonneg_left h1 hb]

/-- The ironed values by increasing value: `-5/2, -5/2, 8`. -/
theorem areIronedVirtualValues_prior128 :
    prior128.AreIronedVirtualValues ![-5 / 2, -5 / 2, 8] := by
  refine ⟨revenue128, majorant128, revenue128_isRevenueCurve, majorant128_isLeast, ?_⟩
  intro i
  fin_cases i
  · change (-5 / 2 : ℝ) = (majorant128 (prior128.tailQuantile 0) -
        majorant128 (prior128.tailQuantile 1)) /
      (prior128.tailQuantile 0 - prior128.tailQuantile 1)
    rw [quantile0, quantile1]; norm_num [majorant128, min_def]
  · change (-5 / 2 : ℝ) = (majorant128 (prior128.tailQuantile 1) -
        majorant128 (prior128.tailQuantile 2)) /
      (prior128.tailQuantile 1 - prior128.tailQuantile 2)
    rw [quantile1, quantile2]; norm_num [majorant128, min_def]
  · change (8 : ℝ) = (majorant128 (prior128.tailQuantile 2) -
        majorant128 (prior128.tailQuantile 3)) /
      (prior128.tailQuantile 2 - prior128.tailQuantile 3)
    rw [quantile2, quantile3]; norm_num [majorant128, min_def]

/-- These are the only ironed values, and the canonical construction computes them. -/
theorem areIronedVirtualValues_prior128_iff (bar : Fin 3 → ℝ) :
    prior128.AreIronedVirtualValues bar ↔ bar = ![-5 / 2, -5 / 2, 8] :=
  ⟨fun h ↦ h.unique areIronedVirtualValues_prior128, fun h ↦ h ▸ areIronedVirtualValues_prior128⟩

theorem ironedSlope_prior128 : prior128.ironedSlope = ![-5 / 2, -5 / 2, 8] :=
  (FiniteValuePrior.areIronedVirtualValues_iff.mp areIronedVirtualValues_prior128).symm

/-- The pooled value is the mass-weighted average of the two raw slopes. -/
example : (prior128.mass 0 * prior128.rawSlope 0 + prior128.mass 1 * prior128.rawSlope 1) /
    (prior128.mass 0 + prior128.mass 1) = -5 / 2 := by
  rw [rawSlope_prior128]
  norm_num [prior128]

/-- The canonical majorant lies strictly above the middle knot (pooling) and touches the top
knot. -/
theorem gap_middle : prior128.revenueKnot 1 < prior128.ironingMajorant (prior128.tailQuantile 1) ∧
    prior128.ironingMajorant (prior128.tailQuantile 2) = prior128.revenueKnot 2 := by
  have hE := majorant128_isLeast.eqOn_ironingMajorant revenue128_isRevenueCurve
  rw [← hE (prior128.tailQuantile_mem_Icc 1), ← hE (prior128.tailQuantile_mem_Icc 2), quantile1,
    quantile2, knot1, knot2]
  norm_num [majorant128, min_def]

/-- Serving the types whose raw virtual value exceeds `-2`: the two highest in the raw ranking. -/
noncomputable def rawRankingAlloc (i : Fin 3) : ℝ := if -2 < prior128.rawSlope i then 1 else 0

theorem rawRankingAlloc_eq : rawRankingAlloc = ![1, 0, 1] := by
  funext i
  fin_cases i <;> norm_num [rawRankingAlloc, rawSlope_prior128]

/-- Boundary: the raw-ranking allocation `(1, 0, 1)` is not monotone, so no payment rule
implements it truthfully. -/
theorem not_incentiveCompatible_rawRanking (p : Fin 3 → ℝ) :
    ¬ prior128.IsIncentiveCompatible rawRankingAlloc p := by
  intro h
  have := h.monotone (show (0 : Fin 3) ≤ 1 by decide)
  rw [rawRankingAlloc_eq] at this
  norm_num at this

/-- Splitting the pooled interval makes the ironing inequality strict: posting price `2`
allocates `(0, 1, 1)`; its virtual surplus is `4/3`, its ironed virtual surplus `11/6`. -/
example : ∑ i, prior128.mass i * prior128.rawSlope i * ![0, 1, 1] i = 4 / 3 ∧
    ∑ i, prior128.mass i * (![-5 / 2, -5 / 2, 8] : Fin 3 → ℝ) i * ![0, 1, 1] i = 11 / 6 := by
  rw [rawSlope_prior128, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [prior128]

theorem postedPrice8_ic : prior128.IsIncentiveCompatible ![0, 0, 1] ![0, 0, 8] := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [prior128]

/-- **Optimal single-buyer revenue for `(1, 2, 8)`.** Every incentive-compatible, individually
rational mechanism with allocation probabilities in `[0, 1]` earns at most `8/3`, and posting
price `8` earns `8/3`. -/
theorem revenue_le_eight_thirds {x p : Fin 3 → ℝ} (h : prior128.IsIncentiveCompatible x p)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ prior128.value 0 * x 0 - p 0) :
    ∑ i, prior128.mass i * p i ≤ 8 / 3 := by
  refine (h.sum_mass_mul_payment_le_max areIronedVirtualValues_prior128 hx hU).trans_eq ?_
  rw [Fin.sum_univ_three]
  norm_num [prior128]

example : ∑ i, prior128.mass i * (![0, 0, 8] : Fin 3 → ℝ) i = 8 / 3 := by
  rw [Fin.sum_univ_three]
  norm_num [prior128]

/-- The price `8` meets the equality conditions: its adjacent downward constraints bind, and
its allocation is constant across the only gap knot, at quantile `2/3`. -/
example : ∑ i, prior128.mass i * (![0, 0, 8] : Fin 3 → ℝ) i =
    ∑ i, prior128.mass i * (![-5 / 2, -5 / 2, 8] : Fin 3 → ℝ) i * (![0, 0, 1] : Fin 3 → ℝ) i -
      (prior128.value 0 * (![0, 0, 1] : Fin 3 → ℝ) 0 - (![0, 0, 8] : Fin 3 → ℝ) 0) := by
  refine FiniteValuePrior.sum_mass_mul_payment_eq_ironed areIronedVirtualValues_prior128 ?_ ?_
  · intro i
    fin_cases i <;> norm_num [prior128]
  · intro i hg
    fin_cases i
    · rfl
    · exfalso
      change prior128.revenueKnot 2 < prior128.ironingMajorant (prior128.tailQuantile 2) at hg
      rw [gap_middle.2] at hg
      exact lt_irrefl _ hg

/-- The gap at quantile `2/3` pools the two lower values. -/
example : prior128.ironedSlope 0 = prior128.ironedSlope 1 :=
  FiniteValuePrior.ironedSlope_eq_of_gap (0 : Fin 2) gap_middle.1

/-- The canonical ironed values are nondecreasing. -/
example : Monotone prior128.ironedSlope :=
  (FiniteValuePrior.areIronedVirtualValues_iff.mpr rfl).monotone

/-- The ironing inequality for the monotone allocation `(0, 1, 1)` of the price `2`. -/
example : ∑ i, prior128.mass i * prior128.rawSlope i * (![0, 1, 1] : Fin 3 → ℝ) i ≤
    ∑ i, prior128.mass i * (![-5 / 2, -5 / 2, 8] : Fin 3 → ℝ) i * (![0, 1, 1] : Fin 3 → ℝ) i :=
  areIronedVirtualValues_prior128.sum_rawSlope_le (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | norm_num)

/-- Summation by parts at `(0, 1, 1)`: the ironed surplus minus the virtual surplus is the
majorant's gap `1/2` at quantile `2/3` times the allocation's increment `1` there; the increment
at the touching quantile `1/3` is `0`. -/
example : ∑ i, prior128.mass i * ((majorant128 (prior128.tailQuantile i.castSucc) -
        majorant128 (prior128.tailQuantile i.succ)) /
        (prior128.tailQuantile i.castSucc - prior128.tailQuantile i.succ)) *
        (![0, 1, 1] : Fin 3 → ℝ) i -
      ∑ i, prior128.mass i * prior128.rawSlope i * (![0, 1, 1] : Fin 3 → ℝ) i = 1 / 2 := by
  rw [majorant128_isLeast.sum_slope_sub_sum_rawSlope revenue128_isRevenueCurve, Fin.sum_univ_two]
  change (majorant128 (prior128.tailQuantile 1) - prior128.revenueKnot 1) * (1 - 0) +
      (majorant128 (prior128.tailQuantile 2) - prior128.revenueKnot 2) * (1 - 1) = 1 / 2
  rw [quantile1, knot1]
  norm_num [majorant128, min_def]

/-- The ironed bound applied to the price `8` is tight: `8/3`. -/
example : ∑ i, prior128.mass i * (![0, 0, 8] : Fin 3 → ℝ) i ≤
    ∑ i, prior128.mass i * (![-5 / 2, -5 / 2, 8] : Fin 3 → ℝ) i * (![0, 0, 1] : Fin 3 → ℝ) i -
      (prior128.value 0 * (![0, 0, 1] : Fin 3 → ℝ) 0 - (![0, 0, 8] : Fin 3 → ℝ) 0) :=
  postedPrice8_ic.sum_mass_mul_payment_le_ironed areIronedVirtualValues_prior128

example : ∑ i, prior128.mass i * (![-5 / 2, -5 / 2, 8] : Fin 3 → ℝ) i *
      (![0, 0, 1] : Fin 3 → ℝ) i -
      (prior128.value 0 * (![0, 0, 1] : Fin 3 → ℝ) 0 - (![0, 0, 8] : Fin 3 → ℝ) 0) = 8 / 3 := by
  rw [Fin.sum_univ_three]
  norm_num [prior128]

/-! ### Two bidders -/

open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
  (IsScoreWinner scoreWinAlloc scoreWinAlloc_of_not_isScoreWinner)

/-- Two bidders with independent values `(1, 2, 8)`, each with probability `1/3`. -/
noncomputable def twoBidders : Fin 2 → FiniteValuePrior 2 := fun _ ↦ prior128

theorem ironedSlope_twoBidders (i : Fin 2) :
    (twoBidders i).ironedSlope = ![-5 / 2, -5 / 2, 8] := ironedSlope_prior128

theorem value_twoBidders (i : Fin 2) : (twoBidders i).value = ![1, 2, 8] := rfl

theorem mass_twoBidders (i : Fin 2) (k : Fin 3) : (twoBidders i).mass k = 1 / 3 := rfl

/-- The ironed auction for two bidders is dominant-strategy incentive compatible. -/
example : MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
    (Θ := fun _ : Fin 2 ↦ Fin 3)
    (bidderUtility twoBidders) (ironedAuction twoBidders) :=
  ironedAuction_isDominantStrategyIncentiveCompatible twoBidders

/-- When both values are `8`, the tie goes to bidder `0`. -/
example : (ironedAuction twoBidders ![2, 2]).1 = ![1, 0] := by
  funext i
  fin_cases i <;>
    simp [ironedAuction, finiteScoreMechanism, finiteScoreAlloc, IsScoreWinner, scoreWinAlloc,
      ironedSlope_twoBidders,
      Fin.forall_fin_two]

/-- The pooled low values never win: values `1` and `2` both have ironed value `-5/2`. -/
example : (ironedAuction twoBidders ![0, 1]).1 = ![0, 0] := by
  funext i
  fin_cases i <;>
    simp [ironedAuction, finiteScoreMechanism, finiteScoreAlloc, IsScoreWinner, scoreWinAlloc,
      ironedSlope_twoBidders,
      Fin.forall_fin_two]

/-- The winner with value `8` pays `8`: no lower value of its own would have won. -/
example : (ironedAuction twoBidders ![1, 2]).2 1 = 8 := by
  simp [ironedAuction, finiteScoreMechanism, finiteScorePayment, finiteScoreAlloc, IsScoreWinner,
      scoreWinAlloc, ironedSlope_twoBidders,
    value_twoBidders, Fin.forall_fin_two, Finset.sum_filter, Fin.sum_univ_two]
  norm_num

/-- With two bidders, the others' mass is the single opponent's mass `1/3`. -/
theorem othersMass_twoBidders (i : Fin 2) (θ : ∀ _ : Fin 2, Fin 3) :
    othersMass twoBidders i θ = 1 / 3 := by
  unfold othersMass
  simp only [mass_twoBidders]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  norm_num

/-- **Interim allocation, conditioned on the own value.** Bidder `1` at value `8` wins against the
opponent's values `1` and `2` and loses the tie at `8` to bidder `0`; each opponent value has mass
`1/3`, so its interim allocation is `2/3`. -/
theorem finiteInterimAlloc_ironedAuction_one_eight :
    finiteInterimAlloc twoBidders (ironedAuction twoBidders) 1 2 = 2 / 3 := by
  simp [finiteInterimAlloc, othersMass_twoBidders, Finset.sum_filter,
    ← (piFinTwoEquiv fun _ ↦ Fin 3).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three,
    ironedAuction, finiteScoreMechanism, finiteScoreAlloc, IsScoreWinner,
    scoreWinAlloc, ironedSlope_twoBidders, Fin.forall_fin_two]
  norm_num

/-- **Interim payment, conditioned on the own value.** Each of bidder `1`'s two wins at value `8`
costs `8`, so its interim payment is `2/3 · 8 = 16/3`. -/
theorem finiteInterimPayment_ironedAuction_one_eight :
    finiteInterimPayment twoBidders (ironedAuction twoBidders) 1 2 = 16 / 3 := by
  simp [finiteInterimPayment, othersMass_twoBidders, Finset.sum_filter,
    ← (piFinTwoEquiv fun _ ↦ Fin 3).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three,
    ironedAuction, finiteScoreMechanism, finiteScorePayment,
    finiteScoreAlloc, IsScoreWinner, scoreWinAlloc, ironedSlope_twoBidders, value_twoBidders,
    Fin.forall_fin_two, Fin.sum_univ_two]
  norm_num

/-- **Control: the conditioning weight.** The interim rules weight the opponent's profiles by the
opponent's mass alone: weighting by the full profile mass would give `2/9`, not `2/3`. -/
example : finiteInterimAlloc twoBidders (ironedAuction twoBidders) 1 2 ≠ 2 / 9 ∧
    finiteInterimPayment twoBidders (ironedAuction twoBidders) 1 2 ≠ 16 / 9 := by
  rw [finiteInterimAlloc_ironedAuction_one_eight, finiteInterimPayment_ironedAuction_one_eight]
  norm_num

/-- The unnormalized truthful interim utility of bidder `1` at value `8` is the mass `1/3` times
`8 · 2/3 - 16/3 = 0`. -/
example : MathlibExt.GameTheory.MechanismDesign.interimUtility (productMass twoBidders)
    (fun i θ ↦ bidderUtility twoBidders i (θ i)) 1 2 (ironedAuction twoBidders) = 0 := by
  rw [interimUtility_eq, finiteInterimAlloc_ironedAuction_one_eight,
    finiteInterimPayment_ironedAuction_one_eight, value_twoBidders]
  norm_num

/-- **A middle-index rent.** With the values themselves as scores, bidder `1` at value `8` beats
bidder `0` at value `1`. Reporting `1` would lose the tie to bidder `0` and reporting `2` would
win, so the rents are `(2 - 1) · 0 + (8 - 2) · 1 = 6` and the payment is `8 - 6 = 2`, the lowest
winning value. -/
example : (finiteScoreMechanism twoBidders (fun i ↦ (twoBidders i).value) ![0, 2]).2 1 = 2 := by
  simp [finiteScoreMechanism, finiteScorePayment, finiteScoreAlloc, IsScoreWinner, scoreWinAlloc,
    value_twoBidders, Fin.forall_fin_two, Finset.sum_filter, Fin.sum_univ_two]

/-- One bidder with values `1 < 2`, each with probability `1/2`. -/
noncomputable def oneBidder : Fin 1 → FiniteValuePrior 1 := fun _ ↦
  { value := ![1, 2]
    strictMono_value := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | (exfalso; exact (by decide : ¬ _ < _) hab) | norm_num
    mass := fun _ ↦ 1 / 2
    mass_pos := by intro _; norm_num
    sum_mass := by rw [Fin.sum_univ_two]; norm_num }

/-- **Control: payments for nonmonotone scores.** With scores `1, -1` the higher report does not
win and there is no winner, yet its payment is `2 · 0 - (2 - 1) · 1 = -1`. -/
example : finiteScoreAlloc (fun _ : Fin 1 ↦ (![1, -1] : Fin 2 → ℝ)) (fun _ ↦ 1) 0 = 0 ∧
    finiteScorePayment oneBidder (fun _ : Fin 1 ↦ (![1, -1] : Fin 2 → ℝ)) (fun _ ↦ 1) 0 = -1 := by
  constructor
  · simp [finiteScoreAlloc, scoreWinAlloc, IsScoreWinner]
  · simp [finiteScorePayment, finiteScoreAlloc, scoreWinAlloc, IsScoreWinner, oneBidder,
      Finset.sum_filter]
    norm_num

/-- **Optimality on the example.** Every Bayesian incentive-compatible mechanism for the two
bidders with feasible allocations and interim-individually-rational lowest types earns at most
the ironed auction. -/
example (f : (∀ _ : Fin 2, Fin 3) → (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (hf : MathlibExt.GameTheory.MechanismDesign.IsBayesIncentiveCompatible (productMass twoBidders)
      (productMass_nonneg twoBidders) (sum_productMass twoBidders)
      (fun i θ ↦ bidderUtility twoBidders i (θ i)) f)
    (hfeas0 : ∀ θ i, 0 ≤ (f θ).1 i) (hfeas1 : ∀ θ, ∑ i, (f θ).1 i ≤ 1)
    (hIR : ∀ i, 0 ≤ MathlibExt.GameTheory.MechanismDesign.interimUtility (productMass twoBidders)
      (fun i θ ↦ bidderUtility twoBidders i (θ i)) i 0 f) :
    ∑ θ, productMass twoBidders θ * ∑ i, (f θ).2 i ≤
      ∑ θ, productMass twoBidders θ * ∑ i, (ironedAuction twoBidders θ).2 i :=
  revenue_le_revenue_ironedAuction twoBidders f hf hfeas0 hfeas1 hIR

/-- **Expected revenue of the ironed auction for two bidders**: the item sells at price `8`
exactly when some value is `8`, which has probability `5/9`. -/
theorem revenue_ironedAuction_twoBidders :
    ∑ θ, productMass twoBidders θ * ∑ i, (ironedAuction twoBidders θ).2 i = 40 / 9 := by
  rw [revenue_ironedAuction, ← (piFinTwoEquiv fun _ ↦ Fin 3).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, productMass, Fin.sum_univ_two, ironedAuction,
    finiteScoreMechanism, finiteScoreAlloc, IsScoreWinner,
      scoreWinAlloc, ironedSlope_twoBidders, Fin.forall_fin_two, mass_twoBidders]
  norm_num

open MathlibExt.GameTheory.MechanismDesign in
/-- The ironed auction belongs to the optimality class: it is Bayesian incentive compatible... -/
example : IsBayesIncentiveCompatible (productMass twoBidders) (productMass_nonneg twoBidders)
      (sum_productMass twoBidders) (fun i θ ↦ bidderUtility twoBidders i (θ i))
      (ironedAuction twoBidders) :=
  isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible
    (ironedAuction_isDominantStrategyIncentiveCompatible twoBidders) _ _

/-- ... its allocations are feasible ... -/
example (θ : ∀ _ : Fin 2, Fin 3) : (ironedAuction twoBidders θ).1 ∈
    MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction.feasibleSet (Fin 2) :=
  finiteScoreAlloc_mem_feasibleSet θ

/-- ... and its lowest types have nonnegative interim utility. -/
example (i : Fin 2) : 0 ≤ MathlibExt.GameTheory.MechanismDesign.interimUtility
      (productMass twoBidders) (fun i θ ↦ bidderUtility twoBidders i (θ i)) i 0
      (ironedAuction twoBidders) := by
  unfold MathlibExt.GameTheory.MechanismDesign.interimUtility
  exact Finset.sum_nonneg fun θ _ ↦ mul_nonneg (productMass_nonneg _ θ)
    (bidderUtility_finiteScoreMechanism_nonneg θ i)

/-- The pooled values `1` and `2` never win. -/
example (θ : ∀ _ : Fin 2, Fin 3) (i : Fin 2) (h : θ i ≠ 2) :
    (ironedAuction twoBidders θ).1 i = 0 := by
  have hb : (twoBidders i).ironedSlope (θ i) ≤ 0 := by
    rw [ironedSlope_twoBidders]
    generalize θ i = k at h ⊢
    fin_cases k <;> simp_all <;> norm_num
  exact scoreWinAlloc_of_not_isScoreWinner (fun hw ↦ absurd hw.1 (not_lt.mpr hb))

/-- The pooled block `{1, 2}`: its common ironed value is the chord slope `-5/2` of the revenue
curve between quantiles `1/3` and `1`. -/
example : prior128.ironedSlope 0 = (prior128.revenueKnot 0 - prior128.revenueKnot 2) /
    (prior128.tailQuantile 0 - prior128.tailQuantile 2) :=
  prior128.ironedSlope_eq_of_block (s := 0) (t := 1) (by omega) (by omega)
    (by
      change prior128.ironingMajorant (prior128.tailQuantile 0) = prior128.revenueKnot 0
      have hE := majorant128_isLeast.eqOn_ironingMajorant revenue128_isRevenueCurve
      rw [quantile0, ← hE (by norm_num [Set.mem_Icc] : (1 : ℝ) ∈ Set.Icc 0 1), knot0]
      norm_num [majorant128, min_def])
    gap_middle.2
    (fun k hk ↦ by
      obtain rfl : k = 1 := by omega
      exact gap_middle.1) 0 ⟨le_rfl, by omega⟩

/-- The single-buyer bridge to dominant-strategy incentive compatibility, at the price `8`. -/
example : MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
    (Θ := fun _ : Unit ↦ Fin 3) prior128.buyerUtility
    (FiniteValuePrior.directMechanism ![0, 0, 1] ![0, 0, 8]) :=
  (prior128.isIncentiveCompatible_iff_isDominantStrategyIncentiveCompatible _ _).mp postedPrice8_ic

/-- Binding downward constraints give incentive compatibility, for the price `8`. -/
example : prior128.IsIncentiveCompatible ![0, 0, 1] ![0, 0, 8] :=
  prior128.isIncentiveCompatible_of_monotone_of_binding
    (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | norm_num)
    (by intro i; fin_cases i <;> norm_num [prior128])

/-! ### Always selling by raw virtual value

Two bidders draw from `prior128`, whose knots, raw slopes and pooled ironed values are computed
above. The second bidder has value `2`, whose raw
virtual value is `-4`. Always selling to the higher raw virtual value, with ties to the second
bidder, serves the first bidder at value `1` but not at value `2`. With ironed values the
comparison is monotone, and the raw rule has no truthful payments. -/

/-- Always sell to the first bidder when its score is strictly higher, and otherwise to the
second bidder. -/
noncomputable def alwaysSell (s : Fin 3 → ℝ) (θ : ∀ _ : Fin 2, Fin 3) : Fin 2 → ℝ :=
  if s (θ 1) < s (θ 0) then ![1, 0] else ![0, 1]

/-- Against value `2`, the raw rule serves the first bidder at value `1`. -/
theorem rawAlwaysSell_one_wins : alwaysSell prior128.rawSlope ![0, 1] 0 = 1 := by
  norm_num [alwaysSell, rawSlope_prior128]

/-- Against value `2`, the raw rule does not serve the first bidder at value `2`: the tie goes to
the second bidder. -/
theorem rawAlwaysSell_two_loses : alwaysSell prior128.rawSlope ![1, 1] 0 = 0 := by
  norm_num [alwaysSell, rawSlope_prior128]

/-- With ironed values, the first bidder's allocation is nondecreasing in its own value against
each opponent value. -/
theorem monotone_ironedAlwaysSell (k : Fin 3) :
    Monotone fun j : Fin 3 ↦ alwaysSell prior128.ironedSlope ![j, k] 0 := by
  rw [ironedSlope_prior128]
  intro a b hab
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    first | (exfalso; revert hab; decide) | norm_num [alwaysSell]

private theorem update_zero_one :
    Function.update (![0, 1] : ∀ _ : Fin 2, Fin 3) 0 1 = ![1, 1] := by
  funext j
  fin_cases j <;> rfl

private theorem update_one_one :
    Function.update (![1, 1] : ∀ _ : Fin 2, Fin 3) 0 0 = ![0, 1] := by
  funext j
  fin_cases j <;> rfl

/-- **The raw rule has no truthful payments.** For every payment rule, the raw always-sell rule
is not dominant-strategy incentive compatible for the two bidders: the first bidder of value
`2` would report `1`, or the first bidder of value `1` would report `2`. -/
theorem not_truthful_rawAlwaysSell (p : (∀ _ : Fin 2, Fin 3) → Fin 2 → ℝ) :
    ¬ MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
      (Θ := fun _ : Fin 2 ↦ Fin 3) (bidderUtility twoBidders)
      (fun θ ↦ (alwaysSell prior128.rawSlope θ, p θ)) := by
  intro h
  have h1 := h 0 ![0, 1] 1
  have h2 := h 0 ![1, 1] 0
  rw [update_zero_one] at h1
  rw [update_one_one] at h2
  simp only [bidderUtility, value_twoBidders] at h1 h2
  rw [rawAlwaysSell_one_wins, rawAlwaysSell_two_loses] at h1 h2
  norm_num at h1 h2
  linarith

end MathlibExtTest.GameTheory.MechanismDesign.FiniteIroning
