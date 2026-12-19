/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Reduction
import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw

/-! # From regular buyers to triangular lists: client checks

End to end: any regular environment, duplicate-free order and nonnegative prices yield a
triangular list with the same value of the revenue formula `seqRevenue` and, at every
nonnegative common price, anonymous revenue no larger; ordering, the split of Lemma 11 and the
reduction of the deterministic unit act on such lists. The formulas also take signed prices,
outside the source's model: there a nonempty list earns the negative price, the empty list
earns `0`, and the first case of `triRefuse` takes precedence. -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.Reduction

/-- Lemma 2 for an arbitrary regular environment, duplicate-free order and nonnegative prices:
same value of the revenue formula, anonymous revenue no larger at every nonnegative price, valid
triangular parameters. -/
example {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) (hμ : ∀ i, IsRegularLaw (μ i))
    (order : List ι) (hnd : order.Nodup) (price : ι → ℝ) (hp : ∀ i, 0 ≤ price i) :
    seqRevenue μ order price = seqRevenueList (toTri μ order price) ∧
      Valid (toTri μ order price) ∧
      ∀ x, 0 ≤ x → triAP (toTri μ order price) x ≤ anonymousRevenue μ x :=
  ⟨seqRevenue_eq_toTri μ order price, valid_toTri (fun i => (hμ i).toIsValueLaw) order hp,
    fun _ hx => triAP_toTri_le hμ hnd hp hx⟩

-- The anonymous comparison needs a duplicate-free list: a buyer with `Pr[b ≥ 1] = 1/2` (for
-- instance uniform on `[0, 2]`, whose revenue curve `2u(1 - u)` is concave) listed twice gives
-- `3/4` at the common price `1`, above its anonymous revenue `1/2`.
example (μ : Measure ℝ) (h : IsValueLaw μ) (h1 : acceptProb μ 1 = 1 / 2) :
    triAP (toTri (fun _ : Fin 1 => μ) [0, 0] (fun _ => 1)) 1 = 3 / 4 ∧
      anonymousRevenue (fun _ : Fin 1 => μ) 1 = 1 / 2 := by
  have := h.isProb
  constructor
  · simp only [triAP, triProd, toTri, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      h1, triRefuse_self one_pos]
    norm_num
  · simp only [anonymousRevenue, Fin.prod_univ_one, refuseProb,
      MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.real_Iio_eq_one_sub_acceptProb, h1]
    norm_num

-- It also needs a nonnegative common price: at `-1` the empty list gives `0`, while a buyer
-- with a value law accepts surely and pays `-1`.
example (μ : Measure ℝ) (h : IsValueLaw μ) :
    triAP (toTri (fun _ : Fin 1 => μ) [] (fun _ => 1)) (-1) = 0 ∧
      anonymousRevenue (fun _ : Fin 1 => μ) (-1) = -1 := by
  constructor
  · simp [triAP, triProd, toTri]
  · simp only [anonymousRevenue, Fin.prod_univ_one,
      h.refuseProb_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
    norm_num

-- Lemma 1 (ordering): visiting the higher value first gains `1/2` here.
example : seqRevenueList [(1, 1 / 2), (3, 1 / 2)] = 5 / 4 := by norm_num [seqRevenueList]
example : seqRevenueList [(3, 1 / 2), (1, 1 / 2)] = 7 / 4 := by norm_num [seqRevenueList]
example : seqRevenueList [(1, 1 / 2), (3, 1 / 2)] ≤
    seqRevenueList ([(1, 1 / 2), (3, 1 / 2)].insertionSort GeFst) :=
  seqRevenueList_le_insertionSort fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> norm_num

-- The deterministic-unit step on a concrete list.
example : seqRevenueList [(3, 1 / 2), (1, 1 / 2)] ≤
    1 + excess ([(3, 1 / 2), (1, 1 / 2)].filter Keep) := by
  refine seqRevenueList_le_one_add_excess fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> norm_num

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (anonymousReceipt expectedAnonymousRevenue_eq triangularInfLaw triangularInfLaw_real_Iio
    triangularInfLaw_real_Iio_of_nonpos triangularInfLaw_real_Ici)

-- On independent probability laws the common-price formula integrates actual receipts, including
-- at signed prices. The limiting triangular law's fraction p/(1+p) only applies for p ≥ 0.
private theorem commonPrice_eq_receipt (p : ℝ) :
    anonymousRevenue (fun _ : Fin 1 => triangularInfLaw) p =
      ∫ b, anonymousReceipt p b ∂Measure.pi (fun _ : Fin 1 => triangularInfLaw) := by
  rw [expectedAnonymousRevenue_eq]
  rfl

example : (∫ b, anonymousReceipt (-1) b ∂Measure.pi (fun _ : Fin 1 => triangularInfLaw)) = -1 := by
  rw [← commonPrice_eq_receipt]
  norm_num [anonymousRevenue, refuseProb, triangularInfLaw_real_Iio_of_nonpos (by norm_num :
    (-1 : ℝ) ≤ 0)]

example : (∫ b, anonymousReceipt 2 b ∂Measure.pi (fun _ : Fin 1 => triangularInfLaw)) = 2 / 3 := by
  rw [← commonPrice_eq_receipt]
  norm_num [anonymousRevenue, refuseProb, triangularInfLaw_real_Iio (by norm_num : (0 : ℝ) ≤ 2)]

-- A list can use the same bidder twice. Its formula then counts two chances to sell; the buyer
-- with one fixed draw does not get a second independent chance at the same price.
example : seqRevenue (fun _ : Fin 1 => triangularInfLaw) [0, 0] (fun _ => 1) = 3 / 4 ∧
    (∫ b, anonymousReceipt 1 b ∂Measure.pi (fun _ : Fin 1 => triangularInfLaw)) = 1 / 2 := by
  constructor
  · norm_num [seqRevenue, seqRevenueList, acceptProb,
      triangularInfLaw_real_Ici (by norm_num : (0 : ℝ) ≤ 1)]
  · rw [← commonPrice_eq_receipt]
    norm_num [anonymousRevenue, refuseProb, triangularInfLaw_real_Iio (by norm_num : (0 : ℝ) ≤ 1)]

-- Triangular dominance at the price `v` itself is exact (buying at equality): both sides equal
-- `1 - Pr[b ≥ v]`.
example (μ : Measure ℝ) (h : IsRegularLaw μ) (v : ℝ) (hv : 0 < v) :
    refuseProb μ v = triRefuse v (acceptProb μ v) v ∧
      triRefuse v (acceptProb μ v) v = 1 - acceptProb μ v := by
  have := h.isProb
  refine ⟨?_, triRefuse_self hv⟩
  rw [triRefuse_self hv, refuseProb,
    MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.real_Iio_eq_one_sub_acceptProb]

-- At the top `v` the triangular refusal formula is `1 - q` only for `v > 0`. At `v = 0` the
-- price `0` gives `0` for every `q`; the point mass at `0` refuses `0` with probability `0` too.
example : triRefuse 0 (1 / 2) 0 = 0 ∧ (0 : ℝ) ≠ 1 - 1 / 2 ∧
    refuseProb (Measure.dirac (0 : ℝ)) 0 = triRefuse 0 (1 / 2) 0 ∧
    acceptProb (Measure.dirac (0 : ℝ)) 0 = 1 := by
  refine ⟨by simp [triRefuse], by norm_num, ?_, ?_⟩
  · simp [refuseProb, triRefuse]
  · simp [acceptProb]

-- Positive-top control: at `v = 1` the formula is `1 - q`, and the point mass at `1` (the law
-- `TRI(1, 1)`) refuses the price `1` with probability `0 = 1 - 1`.
example : triRefuse 1 (1 / 2) 1 = 1 / 2 ∧
    refuseProb (Measure.dirac (1 : ℝ)) 1 = triRefuse 1 1 1 := by
  refine ⟨by rw [triRefuse_self one_pos]; norm_num, ?_⟩
  rw [triRefuse_self one_pos]
  simp [refuseProb]

-- The first case of `triRefuse` takes precedence: at `v = -2`, `p = -1` both `p ≤ 0` and
-- `p > v` hold, and the value is `0` for every `q`.
example (q : ℝ) : triRefuse (-2) q (-1) = 0 := by
  norm_num [triRefuse]

-- Control: the case `p > v` alone would give `1`; this fails if the cases are reordered.
example : (-2 : ℝ) < -1 ∧ ∀ q : ℝ, triRefuse (-2) q (-1) ≠ 1 := by
  refine ⟨by norm_num, fun q => ?_⟩
  norm_num [triRefuse]

-- Signed common prices, which the source does not post: at `-1` a nonempty list earns `-1`
-- (the offered buyer accepts), while the empty list earns `0` (no buyer pays).
example : triAP [((1 : ℝ), 1 / 2)] (-1) = -1 ∧ triAP [] (-1) = 0 := by
  norm_num [triAP, triProd, triRefuse]

-- A negative price need not sell for an arbitrary probability law. The buyer of value `-2`
-- rejects `-1`: the actual expected receipt is then `0`, not the price.
example : (∫ b, anonymousReceipt (-1) b ∂Measure.pi (fun _ : Fin 1 =>
    Measure.dirac (-2 : ℝ))) = 0 := by
  rw [expectedAnonymousRevenue_eq]
  norm_num [Fin.prod_univ_one, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

-- At the lower endpoint, refusal is the strict CDF even for a point mass at zero.
example : triRefuse 1 0 0 = 0 ∧ (Measure.dirac (0 : ℝ)).real (Iic 0) = 1 := by
  simp [triRefuse, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]

-- `refuseProb` is the real value of a mass: for the infinite measure `volume` the mass below `0`
-- is `∞`, and its real value is `0`.
example : (volume : Measure ℝ) (Iio 0) = ⊤ ∧ refuseProb (volume : Measure ℝ) 0 = 0 := by
  refine ⟨Real.volume_Iio, ?_⟩
  simp [refuseProb, measureReal_def, Real.volume_Iio]

/-! ### The split of Lemma 11 on `[(2, 2/5), (1, 1/2)]` -/

private theorem splitList_valid : Valid [((2 : ℝ), (2 : ℝ) / 5), (1, 1 / 2)] := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> norm_num

-- The list is valid, sorted by value and satisfies the anonymous constraint at every price.
example : Valid [((2 : ℝ), (2 : ℝ) / 5), (1, 1 / 2)] ∧
    [((2 : ℝ), (2 : ℝ) / 5), (1, 1 / 2)].Pairwise GeFst ∧
    ∀ x, 0 < x → triAP [((2 : ℝ), (2 : ℝ) / 5), (1, 1 / 2)] x ≤ 1 := by
  refine ⟨splitList_valid, by norm_num [List.pairwise_cons, GeFst], fun x hx => ?_⟩
  unfold triAP
  rcases le_or_gt x 1 with hx1 | hx1
  · have := triProd_nonneg splitList_valid x
    nlinarith
  have h1 : triRefuse 1 (1 / 2) x = 1 := triRefuse_of_lt zero_le_one hx1
  rcases le_or_gt x 2 with hx2 | hx2
  · have hd : (0 : ℝ) < 3 * x + 4 := by linarith
    have e : triRefuse 2 (2 / 5) x = 3 * x / (3 * x + 4) := by
      rw [triRefuse_of_le hx hx2, div_eq_div_iff (by nlinarith) hd.ne']
      ring
    simp only [triProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h1, e]
    rw [show x * (1 - 3 * x / (3 * x + 4) * (1 * 1)) = 4 * x / (3 * x + 4) by
      field_simp; ring, div_le_one hd]
    linarith
  · have h2 : triRefuse 2 (2 / 5) x = 1 := triRefuse_of_lt (by norm_num) hx2
    simp only [triProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h1, h2]
    norm_num

-- Value of the objective before the split: `2 · 2/5 + 3/5 · 1/2 = 11/10`.
example : seqRevenueList [((2 : ℝ), (2 : ℝ) / 5), (1, 1 / 2)] = 11 / 10 := by
  norm_num [seqRevenueList]

-- The source's construction splits at the second buyer (the first prefix with `∑ vᵢqᵢ > 1`) and
-- keeps `(1, q̄)` with `1 · q̄ = 2 · 2/5 + 1 · 1/2 - 1`, so `q̄ = 3/10`. With the unit of `TRI(∞)`
-- the objective rises to `13/10`: the direction proved in `exists_equalRevenue_reduction`, not
-- the reverse comparison printed in the source.
example : (2 : ℝ) * (2 / 5) + 1 * (1 / 2) - 1 = 1 * (3 / 10) ∧
    1 + seqRevenueList [((1 : ℝ), (3 : ℝ) / 10)] = 13 / 10 ∧
    seqRevenueList [((2 : ℝ), (2 : ℝ) / 5), (1, 1 / 2)] ≤
      1 + seqRevenueList [((1 : ℝ), (3 : ℝ) / 10)] ∧
    ¬ 1 + seqRevenueList [((1 : ℝ), (3 : ℝ) / 10)] ≤
      seqRevenueList [((2 : ℝ), (2 : ℝ) / 5), (1, 1 / 2)] := by
  norm_num [seqRevenueList]

-- At the split price `1` the remaining buyer refuses with probability exactly `1 - 3/10`
-- (a tie buys), so the combined anonymous revenue with `TRI(∞)` is `13/20`, not the `1/2` of
-- `TRI(∞)` alone. Strictly above the split price only `TRI(∞)` counts.
example : triRefuse 1 (3 / 10) 1 = 1 - 3 / 10 ∧
    (1 : ℝ) * (1 - 1 / (1 + 1) * triProd [((1 : ℝ), (3 : ℝ) / 10)] 1) = 13 / 20 ∧
    (13 / 20 : ℝ) ≠ 1 / (1 + 1) ∧
    ∀ x : ℝ, 1 < x →
      x * (1 - x / (x + 1) * triProd [((1 : ℝ), (3 : ℝ) / 10)] x) = x / (x + 1) := by
  refine ⟨triRefuse_self one_pos, ?_, by norm_num, fun x hx => ?_⟩
  · simp only [triProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      triRefuse_self one_pos]
    norm_num
  · have hx0 : x + 1 ≠ 0 := (by linarith : (0 : ℝ) < x + 1).ne'
    simp only [triProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      triRefuse_of_lt zero_le_one hx]
    field_simp
    ring

end MathlibExtTest.SequentialAnonymousGap.Reduction
