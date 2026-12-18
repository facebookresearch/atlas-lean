/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InterimRevenueEquivalence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.GameTheory.MechanismDesign.InterimRevenueEquivalence

open MathlibExt.GameTheory.MechanismDesign.SingleParameter Set MeasureTheory

/-! ## Basic exercise: the interim payment for `Q(t) = t` -/

-- With interim allocation `Q t = t` on `[0, 1]` and zero utility for the lowest type, every
-- incentive-compatible interim payment is `t ^ 2 / 2`.
example {P : ℝ → ℝ} (h : IsIncentiveCompatibleOn (fun t => t) P 0 1)
    (h0 : truthfulUtility (fun t => t) P 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P t = t ^ 2 / 2 := by
  have hP := h.payment_formula ht
  simp only [h0, integral_id] at hP
  rw [hP]
  ring

-- And that payment is incentive compatible, with zero utility for the lowest type.
example : IsIncentiveCompatibleOn (fun t => t) (fun t => t ^ 2 / 2) 0 1 ∧
    truthfulUtility (fun t => t) (fun t => t ^ 2 / 2) 0 = 0 := by
  refine ⟨fun s _ t _ => ?_, by simp [truthfulUtility]⟩
  simp only [truthfulUtility]
  nlinarith [sq_nonneg (t - s)]

/-! ## Two uniform bidders -/

/-- The uniform density `1` on `[0, 1]`, for two bidders. -/
private def unif : Fin 2 → ℝ → ℝ := fun _ _ => 1

private theorem unif_total (i : Fin 2) : ∫ t in (0 : ℝ)..1, unif i t = 1 := by
  simp [unif]

/-- The common independent prior: the product of the two uniform value laws. -/
local notation "μU" => Measure.pi (valueLaw unif (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)))

private theorem valueLaw_unif (i : Fin 2) :
    valueLaw unif (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) i = volume.restrict (Icc 0 1) := by
  simp [valueLaw, unif]

private instance (i : Fin 2) :
    IsProbabilityMeasure (valueLaw unif (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) i) :=
  isProbabilityMeasure_valueLaw zero_lt_one continuousOn_const (fun _ _ => zero_lt_one)
    (unif_total i)

/-- Integrating a continuous function of one coordinate against the uniform product law. -/
private theorem integral_coord {g : ℝ → ℝ} (hg : Continuous g) (j : Fin 2) :
    ∫ t, g (t j) ∂μU = ∫ u in (0 : ℝ)..1, g u := by
  rw [integral_comp_eval hg.aestronglyMeasurable, valueLaw_unif, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private theorem integrable_coord {g : ℝ → ℝ} (hg : Continuous g) (j : Fin 2) :
    Integrable (fun t => g (t j)) μU := by
  apply integrable_comp_eval
  rw [valueLaw_unif]
  exact hg.integrableOn_Icc

/-- Clamp a report to `[0, 1]`, so that allocation formulas are probabilities at every
profile, not only on the support. -/
private noncomputable def clip (s : ℝ) : ℝ := max 0 (min s 1)

private theorem clip_mem (s : ℝ) : clip s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clip_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clip s = s := by
  simp [clip, hs.1, hs.2]

private theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The rival of bidder `i` among two bidders. -/
private theorem rival_ne (i : Fin 2) : (if i = 0 then 1 else 0 : Fin 2) ≠ i := by
  fin_cases i <;> decide

/-- The tilt `(1/2 - clip u)/4` has mean zero under the uniform law. -/
private theorem integral_tilt : ∫ u in (0 : ℝ)..1, (1 / 2 - clip u) / 4 = 0 := by
  have h : ∫ u in (0 : ℝ)..1, (1 / 2 - clip u) / 4 = ∫ u in (0 : ℝ)..1, (1 / 2 - u) / 4 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [clip_of_mem hu]
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable 0 1), integral_id]
  norm_num

/-- The rival report `u - 1/2` has mean zero under the uniform law. -/
private theorem integral_centered : ∫ u in (0 : ℝ)..1, (u - 1 / 2) = 0 := by
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
    intervalIntegrable_const, integral_id]
  norm_num

/-! ### Two different ex-post allocation rules with the same interim allocation -/

/-- Each bidder wins with probability `1/4 + clip(tᵢ)/4`, which depends on its own report
only. -/
private noncomputable def pOwn : (Fin 2 → ℝ) → Fin 2 → ℝ := fun t i => 1 / 4 + clip (t i) / 4

/-- Each bidder's winning probability is tilted by the rival's report, by an amount with mean
zero under the uniform law. -/
private noncomputable def pTilt : (Fin 2 → ℝ) → Fin 2 → ℝ := fun t =>
  ![1 / 4 + clip (t 0) / 4 + (1 / 2 - clip (t 1)) / 4,
    1 / 4 + clip (t 1) / 4 + (1 / 2 - clip (t 0)) / 4]

-- Both rules are feasible single-item allocations at every profile: measurable, with
-- probabilities in `[0, 1]` summing to at most one.
private theorem pOwn_mem (t : Fin 2 → ℝ) (i : Fin 2) : pOwn t i ∈ Icc (0 : ℝ) 1 := by
  have := clip_mem (t i)
  simp only [pOwn, mem_Icc] at this ⊢
  constructor <;> linarith [this.1, this.2]

example (t : Fin 2 → ℝ) : ∑ i, pOwn t i ≤ 1 := by
  have h0 := clip_mem (t 0)
  have h1 := clip_mem (t 1)
  simp only [Fin.sum_univ_two, pOwn]
  linarith [h0.2, h1.2]

private theorem measurable_pOwn (i : Fin 2) : Measurable fun t => pOwn t i :=
  (continuous_const.add ((continuous_clip.comp (continuous_apply i)).div_const 4)).measurable

private theorem pTilt_mem (t : Fin 2 → ℝ) (i : Fin 2) : pTilt t i ∈ Icc (0 : ℝ) 1 := by
  have h0 := clip_mem (t 0)
  have h1 := clip_mem (t 1)
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
  · simp only [pTilt, mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

example (t : Fin 2 → ℝ) : ∑ i, pTilt t i = 3 / 4 := by
  simp only [Fin.sum_univ_two, pTilt, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem measurable_pTilt (i : Fin 2) : Measurable fun t => pTilt t i := by
  have hc : ∀ j : Fin 2, Continuous fun t : Fin 2 → ℝ => clip (t j) :=
    fun j => continuous_clip.comp (continuous_apply j)
  refine Continuous.measurable ?_
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [pTilt, Matrix.cons_val_zero]
    exact (continuous_const.add ((hc 0).div_const 4)).add
      ((continuous_const.sub (hc 1)).div_const 4)
  · simp only [pTilt, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (continuous_const.add ((hc 1).div_const 4)).add
      ((continuous_const.sub (hc 0)).div_const 4)

-- The two ex-post rules differ: at the zero profile bidder `0` wins with probability `1/4`
-- under `pOwn` and `3/8` under `pTilt`.
example : pOwn ≠ pTilt := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  norm_num [pOwn, pTilt, clip] at h0

private theorem interimAlloc_pOwn (i : Fin 2) (s : ℝ) :
    interimAlloc μU pOwn i s = 1 / 4 + clip s / 4 := by
  simp [interimAlloc, pOwn]

private theorem interimAlloc_pTilt (i : Fin 2) (s : ℝ) :
    interimAlloc μU pTilt i s = 1 / 4 + clip s / 4 := by
  have hc : Continuous fun u => (1 / 2 - clip u) / 4 :=
    (continuous_const.sub continuous_clip).div_const 4
  have key : ∀ j : Fin 2, j ≠ i →
      (fun t : Fin 2 → ℝ => pTilt (Function.update t i s) i) =
        fun t => (1 / 4 + clip s / 4) + (fun u => (1 / 2 - clip u) / 4) (t j) := by
    intro j hj
    funext t
    fin_cases i <;> fin_cases j <;> simp_all [pTilt]
  have hj := rival_ne i
  rw [interimAlloc, key _ hj, integral_add (integrable_const _) (integrable_coord hc _),
    integral_const, integral_coord hc, integral_tilt]
  simp

-- **Same interim allocation, different ex-post allocations.**
example : interimAlloc μU pOwn = interimAlloc μU pTilt := by
  funext i s
  rw [interimAlloc_pOwn, interimAlloc_pTilt]

/-! ### Payments: differing realized receipts, equal expected revenue -/

/-- Each bidder pays `tᵢ ^ 2 / 8`. -/
private noncomputable def xOwn : (Fin 2 → ℝ) → Fin 2 → ℝ := fun t i => t i ^ 2 / 8

/-- Each bidder pays `tᵢ ^ 2 / 8` plus the rival's centered report. -/
private noncomputable def xTilt : (Fin 2 → ℝ) → Fin 2 → ℝ := fun t =>
  ![t 0 ^ 2 / 8 + (t 1 - 1 / 2), t 1 ^ 2 / 8 + (t 0 - 1 / 2)]

/-- Each bidder pays `tᵢ ^ 2 / 8` and receives a subsidy of `1`. -/
private noncomputable def xSub : (Fin 2 → ℝ) → Fin 2 → ℝ := fun t i => t i ^ 2 / 8 - 1

-- Realized receipts differ: at the zero profile the seller receives `0` under `xOwn` and
-- `-1` under `xTilt`.
example : ∑ i, xOwn 0 i = 0 ∧ ∑ i, xTilt 0 i = -1 := by
  constructor <;> norm_num [xOwn, xTilt, Fin.sum_univ_two]

private theorem continuous_sq8 : Continuous fun u : ℝ => u ^ 2 / 8 := by fun_prop

private theorem interimPayment_xOwn (i : Fin 2) (s : ℝ) :
    interimPayment μU xOwn i s = s ^ 2 / 8 := by
  simp [interimPayment, xOwn]

private theorem interimPayment_xSub (i : Fin 2) (s : ℝ) :
    interimPayment μU xSub i s = s ^ 2 / 8 - 1 := by
  simp [interimPayment, xSub]

private theorem interimPayment_xTilt (i : Fin 2) (s : ℝ) :
    interimPayment μU xTilt i s = s ^ 2 / 8 := by
  have hc : Continuous fun u : ℝ => u - 1 / 2 := by fun_prop
  have key : ∀ j : Fin 2, j ≠ i →
      (fun t : Fin 2 → ℝ => xTilt (Function.update t i s) i) =
        fun t => s ^ 2 / 8 + (fun u => u - 1 / 2) (t j) := by
    intro j hj
    funext t
    fin_cases i <;> fin_cases j <;> simp_all [xTilt]
  have hj := rival_ne i
  rw [interimPayment, key _ hj, integral_add (integrable_const _) (integrable_coord hc _),
    integral_const, integral_coord hc, integral_centered]
  simp

/-- The interim rule `(1/4 + clip s/4, s ^ 2 / 8 - c)` is incentive compatible on `[0, 1]` for
every constant `c`. -/
private theorem ic_interim (c : ℝ) :
    IsIncentiveCompatibleOn (fun s => 1 / 4 + clip s / 4) (fun s => s ^ 2 / 8 - c) 0 1 := by
  intro s hs t ht
  simp only [truthfulUtility, clip_of_mem hs, clip_of_mem ht]
  nlinarith [sq_nonneg (t - s)]

private theorem ic_pOwn_xOwn (i : Fin 2) :
    IsIncentiveCompatibleOn (interimAlloc μU pOwn i) (interimPayment μU xOwn i) 0 1 := by
  rw [funext (interimAlloc_pOwn i), funext (interimPayment_xOwn i)]
  simpa using ic_interim 0

private theorem ic_pTilt_xTilt (i : Fin 2) :
    IsIncentiveCompatibleOn (interimAlloc μU pTilt i) (interimPayment μU xTilt i) 0 1 := by
  rw [funext (interimAlloc_pTilt i), funext (interimPayment_xTilt i)]
  simpa using ic_interim 0

private theorem ic_pTilt_xSub (i : Fin 2) :
    IsIncentiveCompatibleOn (interimAlloc μU pTilt i) (interimPayment μU xSub i) 0 1 := by
  rw [funext (interimAlloc_pTilt i), funext (interimPayment_xSub i)]
  exact ic_interim 1

private theorem integrable_xOwn (i : Fin 2) : Integrable (fun t => xOwn t i) μU :=
  integrable_coord continuous_sq8 i

private theorem integrable_xSub (i : Fin 2) : Integrable (fun t => xSub t i) μU :=
  (integrable_coord continuous_sq8 i).sub (integrable_const 1)

private theorem integrable_xTilt (i : Fin 2) : Integrable (fun t => xTilt t i) μU := by
  have hc : Continuous fun u : ℝ => u - 1 / 2 := by fun_prop
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [xTilt, Matrix.cons_val_zero]
    exact (integrable_coord continuous_sq8 0).add (integrable_coord hc 1)
  · simp only [xTilt, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (integrable_coord continuous_sq8 1).add (integrable_coord hc 0)

private theorem integrable_slice_xOwn (i : Fin 2) (s : ℝ) :
    Integrable (fun t => xOwn (Function.update t i s) i) μU := by
  simp [xOwn]

private theorem integrable_slice_xSub (i : Fin 2) (s : ℝ) :
    Integrable (fun t => xSub (Function.update t i s) i) μU := by
  simp [xSub]

private theorem integrable_slice_xTilt (i : Fin 2) (s : ℝ) :
    Integrable (fun t => xTilt (Function.update t i s) i) μU := by
  have hc : Continuous fun u : ℝ => u - 1 / 2 := by fun_prop
  fin_cases i
  · simpa [xTilt] using (integrable_const (s ^ 2 / 8)).add (integrable_coord hc 1)
  · simpa [xTilt] using (integrable_const (s ^ 2 / 8)).add (integrable_coord hc 0)

private theorem lowest_utility (c : ℝ) :
    truthfulUtility (fun s => 1 / 4 + clip s / 4) (fun s => s ^ 2 / 8 - c) 0 = c := by
  simp [truthfulUtility, clip]

-- **Revenue equivalence for different ex-post allocations.** `(pOwn, xOwn)` and
-- `(pTilt, xTilt)` differ in their ex-post allocations and in their realized receipts, but have
-- the same interim allocation and zero utility for the lowest types, so they raise the same
-- expected revenue under the common uniform prior.
private theorem revenue_own_eq_tilt : ∫ t, ∑ i, xOwn t i ∂μU = ∫ t, ∑ i, xTilt t i ∂μU :=
  integral_sum_payment_eq_of_interimAlloc_eqOn unif (fun _ => 0) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => continuousOn_const) (fun _ _ _ => zero_lt_one) unif_total
    measurable_pOwn pOwn_mem measurable_pTilt pTilt_mem integrable_xOwn integrable_xTilt
    (fun i s _ => integrable_slice_xOwn i s) (fun i s _ => integrable_slice_xTilt i s)
    ic_pOwn_xOwn ic_pTilt_xTilt
    (fun i s _ => by rw [interimAlloc_pOwn, interimAlloc_pTilt])
    (fun i => by
      rw [funext (interimAlloc_pOwn i), funext (interimPayment_xOwn i),
        funext (interimAlloc_pTilt i), funext (interimPayment_xTilt i)])

/-- The expected revenue of `(pOwn, xOwn)` is `2 * ∫₀¹ u ^ 2 / 8 = 1 / 12`. -/
private theorem revenue_own : ∫ t, ∑ i, xOwn t i ∂μU = 1 / 12 := by
  rw [integral_finsetSum _ fun i _ => integrable_xOwn i]
  simp only [xOwn, integral_coord continuous_sq8, intervalIntegral.integral_div, integral_pow,
    Fin.sum_univ_two]
  norm_num

-- Hence `(pTilt, xTilt)` also raises `1 / 12`, although it can pay out at some profiles.
example : ∫ t, ∑ i, xTilt t i ∂μU = 1 / 12 := revenue_own_eq_tilt.symm.trans revenue_own

-- The interim payment functions coincide on `[0, 1]`, as the general theorem predicts.
example (i : Fin 2) : EqOn (interimPayment μU xOwn i) (interimPayment μU xTilt i) (Icc 0 1) :=
  payment_eqOn_of_allocation_eqOn (ic_pOwn_xOwn i) (ic_pTilt_xTilt i)
    (fun s _ => by rw [interimAlloc_pOwn, interimAlloc_pTilt])
    (by rw [funext (interimAlloc_pOwn i), funext (interimPayment_xOwn i),
      funext (interimAlloc_pTilt i), funext (interimPayment_xTilt i)])

/-! ### The common-allocation theorem is the instance `p₁ = p₂`

`integral_sum_payment_eq_of_truthfulUtility_eq` (one common ex-post allocation rule) follows
from the source-facing theorem with identical allocation rules, under exactly its hypotheses. -/

example {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x₁ x₂ : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hx₁ : ∀ i, Integrable (fun t => x₁ t i) (Measure.pi (valueLaw f a b)))
    (hx₂ : ∀ i, Integrable (fun t => x₂ t i) (Measure.pi (valueLaw f a b)))
    (hxs₁ : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x₁ (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hxs₂ : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x₂ (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hIC₁ : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) (b i))
    (hIC₂ : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₂ i) (a i) (b i))
    (hU : ∀ i, truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
        (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) =
      truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
        (interimPayment (Measure.pi (valueLaw f a b)) x₂ i) (a i)) :
    ∫ t, ∑ i, x₁ t i ∂(Measure.pi (valueLaw f a b)) =
      ∫ t, ∑ i, x₂ t i ∂(Measure.pi (valueLaw f a b)) :=
  integral_sum_payment_eq_of_interimAlloc_eqOn f a b hab hfc hfpos hf1 hpm hp hpm hp hx₁ hx₂
    hxs₁ hxs₂ hIC₁ hIC₂ (fun _ _ _ => rfl) hU

/-! ### Boundary: equal interim assignment without a common lowest-type utility -/

-- `(pOwn, xOwn)` and `(pTilt, xSub)` are both Bayesian incentive compatible with the same
-- interim allocation under the same prior, but the lowest types get `0` and `1`, and the
-- expected revenues differ (`1/12` against `1/12 - 2`). The common lowest-type utility
-- hypothesis cannot be dropped.
example :
    (∀ i, IsIncentiveCompatibleOn (interimAlloc μU pOwn i) (interimPayment μU xOwn i) 0 1) ∧
    (∀ i, IsIncentiveCompatibleOn (interimAlloc μU pTilt i) (interimPayment μU xSub i) 0 1) ∧
    interimAlloc μU pOwn = interimAlloc μU pTilt ∧
    (∀ i, truthfulUtility (interimAlloc μU pOwn i) (interimPayment μU xOwn i) 0 = 0) ∧
    (∀ i, truthfulUtility (interimAlloc μU pTilt i) (interimPayment μU xSub i) 0 = 1) ∧
    ∫ t, ∑ i, xOwn t i ∂μU ≠ ∫ t, ∑ i, xSub t i ∂μU := by
  have hU₁ : ∀ i, truthfulUtility (interimAlloc μU pOwn i) (interimPayment μU xOwn i) 0 = 0 := by
    intro i
    rw [funext (interimAlloc_pOwn i), funext (interimPayment_xOwn i)]
    simpa using lowest_utility 0
  have hU₂ : ∀ i, truthfulUtility (interimAlloc μU pTilt i) (interimPayment μU xSub i) 0 = 1 := by
    intro i
    rw [funext (interimAlloc_pTilt i), funext (interimPayment_xSub i)]
    exact lowest_utility 1
  refine ⟨ic_pOwn_xOwn, ic_pTilt_xSub, funext fun i => funext fun s => by
    rw [interimAlloc_pOwn, interimAlloc_pTilt], hU₁, hU₂, ?_⟩
  -- The revenue gap is the gap of the lowest types' utilities, `1 + 1`.
  have h := integral_sum_payment_sub_eq_of_interimAlloc_eqOn unif (fun _ => 0) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => continuousOn_const) (fun _ _ _ => zero_lt_one) unif_total
    (p₁ := pOwn) measurable_pTilt (fun t i => pTilt_mem t i) integrable_xOwn integrable_xSub
    (fun i s _ => integrable_slice_xOwn i s) (fun i s _ => integrable_slice_xSub i s)
    ic_pOwn_xOwn ic_pTilt_xSub (fun i s _ => by rw [interimAlloc_pOwn, interimAlloc_pTilt])
  simp only [hU₁, hU₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  intro hEq
  rw [hEq, sub_self] at h
  norm_num at h

-- The same boundary, computed directly: the subsidy lowers expected revenue by `2`.
example : ∫ t, ∑ i, xSub t i ∂μU = 1 / 12 - 2 := by
  have h : ∀ t, ∑ i, xSub t i = ∑ i, xOwn t i - 2 := by
    intro t
    simp only [xSub, xOwn, Fin.sum_univ_two]
    ring
  simp only [h]
  rw [integral_sub (integrable_finsetSum _ fun i _ => integrable_xOwn i) (integrable_const 2),
    revenue_own, integral_const]
  simp

/-! ### Boundary: correlated values

`interimAlloc` and `interimPayment` overwrite one bidder's coordinate and integrate the others
against the whole profile law, that is, against the unconditional law of the rivals' values.
Under independence this is the interim expectation; under correlation it is not, and the interim
objects no longer determine expected revenue. -/

/-- Perfectly correlated values: both bidders have the same value, uniform on `[0, 1]`. -/
private noncomputable def μC : Measure (Fin 2 → ℝ) :=
  (valueLaw unif (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) 0).map fun u _ => u

private theorem measurable_diag : Measurable fun (u : ℝ) (_ : Fin 2) => u :=
  measurable_pi_iff.2 fun _ => measurable_id

private instance : IsProbabilityMeasure μC := by
  unfold μC
  infer_instance

private theorem integral_μC {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ t, g t ∂μC = ∫ u in (0 : ℝ)..1, g fun _ => u := by
  rw [μC, integral_map measurable_diag.aemeasurable hg.aestronglyMeasurable, valueLaw_unif,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Never sell and charge nothing. -/
private def zeroRule : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ => 0

/-- Never sell; charge bidder `0` the product of the two centered values. -/
private noncomputable def xC : (Fin 2 → ℝ) → Fin 2 → ℝ := fun t =>
  ![(t 0 - 1 / 2) * (t 1 - 1 / 2), 0]

-- Against the unconditional rival law, bidder `0`'s interim payment is `0` at every report.
private theorem interimPayment_xC (i : Fin 2) (s : ℝ) : interimPayment μC xC i s = 0 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h : (fun t : Fin 2 → ℝ => xC (Function.update t 0 s) 0) =
        fun t => (s - 1 / 2) * (t 1 - 1 / 2) := by
      funext t
      simp [xC]
    rw [interimPayment, h, integral_const_mul, integral_μC (by fun_prop)]
    simp only [integral_centered, mul_zero]
  · simp [interimPayment, xC]

-- But the seller's expected revenue under the correlated law is `∫₀¹ (u - 1/2) ^ 2 = 1/12`.
private theorem revenue_xC : ∫ t, ∑ i, xC t i ∂μC = 1 / 12 := by
  have h : (fun t : Fin 2 → ℝ => ∑ i, xC t i) = fun t => (t 0 - 1 / 2) * (t 1 - 1 / 2) := by
    funext t
    simp [xC, Fin.sum_univ_two]
  have e : (fun u : ℝ => (u - 1 / 2) * (u - 1 / 2)) = fun u => (u ^ 2 - u) + 1 / 4 := by
    funext u
    ring
  rw [h, integral_μC (by fun_prop)]
  dsimp only
  have hc : Continuous fun u : ℝ => u ^ 2 - u := by fun_prop
  rw [e, intervalIntegral.integral_add (hc.intervalIntegrable 0 1)
    intervalIntegrable_const, intervalIntegral.integral_sub
    ((continuous_pow 2).intervalIntegrable 0 1) (continuous_id'.intervalIntegrable 0 1),
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

-- Never selling with no charge (`zeroRule`) and never selling with the charges `xC` have the
-- same interim allocation and the same interim payment functions with respect to the correlated
-- law. So both are incentive compatible in that sense with lowest-type utility `0` (stated for
-- `xC`; `zeroRule` has the same interim objects), yet their expected revenues are `0` and `1/12`.
example :
    (∀ i, interimPayment μC xC i = interimPayment μC zeroRule i) ∧
    (∀ i, IsIncentiveCompatibleOn (interimAlloc μC zeroRule i) (interimPayment μC xC i) 0 1) ∧
    (∀ i, truthfulUtility (interimAlloc μC zeroRule i) (interimPayment μC xC i) 0 = 0) ∧
    ∫ t, ∑ i, xC t i ∂μC ≠ ∫ t, ∑ i, zeroRule t i ∂μC := by
  have hP : ∀ i, interimPayment μC xC i = fun _ => 0 := fun i => funext (interimPayment_xC i)
  have hQ : ∀ i, interimAlloc μC zeroRule i = fun _ => 0 := fun i => by
    funext s
    simp [interimAlloc, zeroRule]
  refine ⟨fun i => by rw [hP]; funext s; simp [interimPayment, zeroRule], fun i => ?_,
    fun i => ?_, ?_⟩
  · rw [hP, hQ]
    intro s _ t _
    simp [truthfulUtility]
  · rw [hP, hQ]
    simp [truthfulUtility]
  · rw [revenue_xC]
    simp [zeroRule]

end MathlibExtTest.GameTheory.MechanismDesign.InterimRevenueEquivalence
