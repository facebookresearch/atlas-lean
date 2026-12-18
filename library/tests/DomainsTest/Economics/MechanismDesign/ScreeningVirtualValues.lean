/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.ScreeningVirtualValues
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for generalized virtual values in finite screening problems

* With no flow along the arrows and `κ = π`, the multipliers satisfy the flow conservation
  equations and the generalized virtual values are the utilities.
* Selling one good to a buyer of value `1` or `2`, equally likely: the types are `{1, 2}` and the
  allocations `{0, 1}`, the quantity sold, with utility `u(a, θ) = a θ`. With the flow
  `λ[1 → 2] = 1/2`, `κ[1] = 1` and `κ[2] = 0`, the generalized virtual values are `0` for the type
  `1` and `2 a` for the type `2`, and the expected maximum generalized virtual value is `1`.
  Posting the price `1` earns `1`, so that the optimal revenue is `1`.
-/

namespace DomainsTest.Economics.MechanismDesign.ScreeningVirtualValues

open MeasureTheory Finset Domains.Economics.MechanismDesign.RobustScreening
  Domains.Economics.MechanismDesign.ScreeningVirtualValues

-- With no flow along the arrows and `κ = π`, the multipliers form a flow, and the generalized
-- virtual values are the utilities.
example {Θ X : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype Θ] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype X]
    (E : ScreeningEnvironment Θ X) (π : ProbabilityMeasure Θ) :
    IsFlow π (fun _ _ => 0) (fun θ => (π : Measure Θ).real {θ}) ∧
      ∀ a θ, virtualValue E π (fun _ _ => 0) a θ = E.utility a θ := by
  refine ⟨⟨fun _ _ => le_rfl, fun _ => rfl, fun _ => measureReal_nonneg, fun θ => by simp⟩,
    fun a θ => by simp [virtualValue]⟩

/-! ### Selling one good to a buyer of value `1` or `2` -/

-- The buyer's values.
private abbrev T : Type := ({1, 2} : Finset ℝ)

-- The quantities sold.
private abbrev Q : Type := ({0, 1} : Finset ℝ)

private def lo : T := ⟨1, by simp⟩

private def hi : T := ⟨2, by simp⟩

private def one : Q := ⟨1, by simp⟩

private instance : Nonempty Q := ⟨one⟩

-- The utility `a θ` is Lipschitz on the quantities and values.
private theorem lipschitzWith_mul : LipschitzWith 3 fun p : Q × T => (p.1 : ℝ) * p.2 := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := q
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have h2 := le_max_left |a - c| |b - d|
  have h3 := le_max_right |a - c| |b - d|
  push_cast
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> norm_num at h2 h3 ⊢

-- Selling one good.
private noncomputable def sale : ScreeningEnvironment T Q where
  utility a θ := (a : ℝ) * θ
  exists_lipschitzWith := ⟨3, lipschitzWith_mul⟩

-- The two values, equally likely.
private noncomputable def even : ProbabilityMeasure T :=
  ⟨(PMF.ofFintype (fun _ => (2 : ENNReal)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2), nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).toMeasure, inferInstance⟩

private theorem even_real (θ : T) : (even : Measure T).real {θ} = 1 / 2 := by
  simp only [even, ProbabilityMeasure.coe_mk, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton θ), PMF.ofFintype_apply]
  norm_num

-- Sums over the two values.
private theorem sum_T (f : ℝ → ℝ) : ∑ θ : T, f θ = f 1 + f 2 := by
  rw [Finset.sum_coe_sort ({1, 2} : Finset ℝ) f, Finset.sum_pair (by norm_num)]

private theorem sum_Q (f : ℝ → ℝ) : ∑ a : Q, f a = f 0 + f 1 := by
  rw [Finset.sum_coe_sort ({0, 1} : Finset ℝ) f, Finset.sum_pair (by norm_num)]

-- The flow `λ[1 → 2] = 1/2`, with `κ[1] = 1` and `κ[2] = 0`.
private noncomputable def lam (θ θ' : T) : ℝ := if (θ : ℝ) = 1 ∧ (θ' : ℝ) = 2 then 1 / 2 else 0

private noncomputable def κ (θ : T) : ℝ := if (θ : ℝ) = 1 then 1 else 0

private theorem mem_T (θ : T) : (θ : ℝ) = 1 ∨ (θ : ℝ) = 2 := by
  have h := θ.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  exact h

-- The multipliers form a flow.
private theorem isFlow_lam : IsFlow even lam κ := by
  refine ⟨fun θ θ' => ?_, fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · unfold lam
    split_ifs <;> norm_num
  · unfold lam
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) (by norm_num)
    · rfl
  · unfold κ
    split_ifs <;> norm_num
  · rw [even_real]
    have hs := sum_T (fun r => if (r = 1 ∧ (θ : ℝ) = 2) then 1 / 2 else 0)
    have hs' := sum_T (fun r => if ((θ : ℝ) = 1 ∧ r = 2) then 1 / 2 else 0)
    simp only [lam, κ]
    rw [hs, hs']
    rcases mem_T θ with h | h <;> norm_num [h]

-- The generalized virtual values: `0` for the type `1`, `2 a` for the type `2`.
private theorem virtualValue_sale (a : Q) (θ : T) :
    virtualValue sale even lam a θ = if (θ : ℝ) = 1 then 0 else 2 * (a : ℝ) := by
  simp only [virtualValue, even_real, sale, lam]
  rw [sum_T (fun r => (if (θ : ℝ) = 1 ∧ r = 2 then 1 / 2 else 0) / (1 / 2) * (a * r - a * θ))]
  rcases mem_T θ with h | h <;> simp [h] <;> ring

-- The largest generalized virtual values are `0` and `2`, and their expectation is `1`.
private theorem sum_maxVirtualValue :
    ∑ θ, (even : Measure T).real {θ} * maxVirtualValue sale even lam θ = 1 := by
  have hmax : ∀ θ : T, maxVirtualValue sale even lam θ = if (θ : ℝ) = 1 then 0 else 2 := by
    intro θ
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
    · rw [virtualValue_sale]
      have ha := a.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      split_ifs
      · exact le_rfl
      · rcases ha with h | h <;> rw [h] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ one))
      rw [virtualValue_sale]
      split_ifs <;> norm_num [one]
  simp only [even_real, hmax]
  rw [sum_T (fun r => 1 / 2 * if r = 1 then 0 else 2)]
  norm_num

-- Posting the price `1`: both values buy at the price `1`.
private noncomputable def sure (a : Q) : ProbabilityMeasure Q := ⟨Measure.dirac a, inferInstance⟩

private theorem isMechanism_posted : sale.IsMechanism (fun _ => sure one) (fun _ => 1) := by
  refine ⟨measurable_const, fun θ θ' => le_rfl, fun θ => ?_⟩
  simp only [ScreeningEnvironment.expectedUtility, sure, sale, ProbabilityMeasure.coe_mk,
    integral_dirac, one]
  rcases mem_T θ with h | h <;> rw [h] <;> norm_num

-- The optimal revenue is `1`: posting the price `1` earns it, and the bound of the flow `lam`
-- caps every mechanism at it.
example : sale.optimalRevenue even = 1 := by
  refine le_antisymm (csSup_le ⟨_, _, _, isMechanism_posted, rfl⟩ ?_) ?_
  · rintro r ⟨x, t, hm, rfl⟩
    have h := (profit_le_virtualValue sale even fun θ => by rw [even_real]; norm_num).1 lam κ
      isFlow_lam x t hm
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    linarith [h.1, h.2, sum_maxVirtualValue]
  · have h := sale.integral_le_optimalRevenue isMechanism_posted even
    simpa using h

end DomainsTest.Economics.MechanismDesign.ScreeningVirtualValues
