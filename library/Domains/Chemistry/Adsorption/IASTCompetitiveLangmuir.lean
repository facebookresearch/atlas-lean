/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Adsorption.AdsorptionSelectivity
public import Domains.Chemistry.Adsorption.IdealAdsorbedSolutionTheory
public import Domains.Chemistry.Adsorption.LangmuirIsotherm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# IAST with equal Langmuir capacities gives competitive Langmuir adsorption

Let `n ≥ 2` components have pure-component Langmuir isotherms `L_i(f) = M K_i f / (1 + K_i f)`
(`langmuirLoading M (K i)`) with a common saturation loading `M > 0` and affinities `K_i > 0`, and
let the bulk partial fugacities be `f_i > 0`. Then ideal adsorbed solution theory (`IsIASTSolution`)
has exactly one solution, and its loadings are the competitive Langmuir loadings
`N_i = M K_i f_i / (1 + ∑_j K_j f_j)`; in particular the fugacity selectivity of `i` over `j` is
`K_i / K_j` (`isIASTSolution_langmuirLoading_competitive`). With unequal capacities this fails in
general: an explicit binary mixture has IAST loadings that differ from
`M_i K_i f_i / (1 + ∑_j K_j f_j)` and a fugacity selectivity different from `K_i / K_j`
(`exists_isIASTSolution_langmuirLoading_ne_competitive`).

## Main results

* `isIASTSolution_langmuirLoading_competitive`: existence and uniqueness of the IAST solution
  with equal Langmuir capacities, its competitive Langmuir loadings and its fugacity selectivity.
* `exists_isIASTSolution_langmuirLoading_ne_competitive`: a binary mixture with unequal capacities
  whose IAST loadings are not the competitive Langmuir ones.

## Proof

The reduced spreading pressure of `L_i` is `M log (1 + K_i P)`
(`reducedSpreadingPressure_langmuir`), so equal spreading pressures force `K_i P_i⁰ = c` for a
common `c > 0`. Then `x_i = f_i / P_i⁰ = K_i f_i / c`, and `∑_i x_i = 1`, which follows from
`x_i` being the mole fractions of the loadings, gives `c = s := ∑_j K_j f_j`. Every
`L_i(P_i⁰)` equals `M s / (1 + s)`, so the total loading is `M s / (1 + s)` and
`N_i = x_i M s / (1 + s) = M K_i f_i / (1 + s)`. Conversely these values solve the equations.
For the binary example take `M = (1, 2)`, `K = (1, 1)`, `f = (3/2, 1/2)`: the reference fugacities
`(3, 1)` have equal spreading pressures `log 4 = 2 log 2`, the fractions are `(1/2, 1/2)`, the
total loading is `6/7`, and both loadings are `3/7`, while `M_0 K_0 f_0 / (1 + K_0 f_0 + K_1 f_1)`
is `1/2` and the fugacity selectivity is `1/3`.

## References

* [R. Krishna and J. M. van Baten, *How Reliable Is the Ideal Adsorbed Solution Theory for the
  Estimation of Mixture Separation Selectivities in Microporous Crystalline Adsorbents?*
  (equations (1)–(7))][krishna-van-baten2021iast] (not read; unverified).
* C. M. Simon, B. Smit and M. Haranczyk, *pyIAST documentation*, section "Competitive Langmuir
  adsorption" (not read; unverified).
-/

namespace Domains.Chemistry.Adsorption.IASTCompetitiveLangmuir

open Chemistry.Amounts (moleFraction)
open Domains.Chemistry.Adsorption.AdsorptionSelectivity
  (adsorptionSelectivity adsorptionSelectivity_competitive_langmuir)
open Domains.Chemistry.Adsorption.IdealAdsorbedSolutionTheory (IsIASTSolution)
open Domains.Chemistry.Adsorption.LangmuirIsotherm (langmuirCoverage langmuirLoading)
open Domains.Chemistry.Adsorption.ReducedSpreadingPressure
  (reducedSpreadingPressure reducedSpreadingPressure_langmuir)
open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The Langmuir loading as one quotient. -/
private theorem langmuirLoading_eq_div (M K t : ℝ) :
    langmuirLoading M K t = M * K * t / (1 + K * t) := by
  simp only [langmuirLoading, langmuirCoverage]
  ring

/-- The reduced spreading pressure of a Langmuir loading. -/
private theorem reducedSpreadingPressure_langmuirLoading (M : ℝ) {K p : ℝ} (hK : 0 < K)
    (hp : 0 ≤ p) :
    reducedSpreadingPressure (langmuirLoading M K) p = M * Real.log (1 + K * p) := by
  have h : langmuirLoading M K = fun t ↦ M * K * t / (1 + K * t) :=
    funext (langmuirLoading_eq_div M K)
  rw [h]
  exact reducedSpreadingPressure_langmuir M hK hp

/-- The ratio of a Langmuir loading to the fugacity is integrable on `0..p` for `p ≥ 0`. -/
private theorem intervalIntegrable_langmuirLoading_div (M : ℝ) {K p : ℝ} (hK : 0 < K)
    (hp : 0 ≤ p) : IntervalIntegrable (fun t ↦ langmuirLoading M K t / t) volume 0 p := by
  have hden (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + K * t := by
    have := mul_nonneg hK.le ht
    linarith
  have hc : ContinuousOn (fun t ↦ M * K / (1 + K * t)) (Set.uIcc 0 p) := by
    refine continuousOn_const.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun t ht ↦ ?_
    rw [Set.uIcc_of_le hp] at ht
    exact (hden t ht.1).ne'
  refine IntervalIntegrable.congr (fun t ht ↦ ?_) hc.intervalIntegrable
  rw [Set.uIoc_of_le hp] at ht
  have ht0 : t ≠ 0 := ht.1.ne'
  have hd : 1 + K * t ≠ 0 := (hden t ht.1.le).ne'
  simp only [langmuirLoading_eq_div]
  field_simp

/-- The Langmuir loading at the fugacity `c / K`. -/
private theorem langmuirLoading_div (M c : ℝ) {K : ℝ} (hK : K ≠ 0) :
    langmuirLoading M K (c / K) = M * c / (1 + c) := by
  rw [langmuirLoading_eq_div, mul_assoc, mul_div_cancel₀ c hK]

/-- A Langmuir loading with nonnegative capacity and affinity is nonnegative at `t ≥ 0`. -/
private theorem langmuirLoading_nonneg {M K t : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 ≤ langmuirLoading M K t := by
  rw [langmuirLoading_eq_div]
  have := mul_nonneg hK ht
  exact div_nonneg (mul_nonneg (mul_nonneg hM hK) ht) (by linarith)

/-- Every IAST solution for Langmuir isotherms with a common capacity has reference fugacities
`s / K i`, fractions `K i * f i / s`, total loading `M * s / (1 + s)` and loadings
`M * (K i * f i) / (1 + s)`, where `s = ∑ j, K j * f j`. -/
private theorem eq_of_isIASTSolution {M : ℝ} (hM : 0 < M) {K f x p q : ι → ℝ} {qₜ : ℝ}
    (hK : ∀ i, 0 < K i)
    (h : IsIASTSolution (fun i ↦ langmuirLoading M (K i)) f x p qₜ q) :
    (∀ i, p i = (∑ j, K j * f j) / K i) ∧ (∀ i, x i = K i * f i / ∑ j, K j * f j) ∧
      qₜ = M * (∑ j, K j * f j) / (1 + ∑ j, K j * f j) ∧
      ∀ i, q i = M * (K i * f i) / (1 + ∑ j, K j * f j) := by
  obtain ⟨hcard, hpos, -, -, hfx, hspread, hqt, hq, hx⟩ := h
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hKp (i : ι) : K i * p i = K i₀ * p i₀ := by
    have h : reducedSpreadingPressure (langmuirLoading M (K i)) (p i) =
        reducedSpreadingPressure (langmuirLoading M (K i₀)) (p i₀) := hspread i i₀
    rw [reducedSpreadingPressure_langmuirLoading M (hK i) (hpos i).2.1.le,
      reducedSpreadingPressure_langmuirLoading M (hK i₀) (hpos i₀).2.1.le] at h
    have hlog := mul_left_cancel₀ hM.ne' h
    have h₁ : 0 < 1 + K i * p i := by
      have := mul_pos (hK i) (hpos i).2.1
      linarith
    have h₂ : 0 < 1 + K i₀ * p i₀ := by
      have := mul_pos (hK i₀) (hpos i₀).2.1
      linarith
    have := Real.log_injOn_pos (Set.mem_Ioi.2 h₁) (Set.mem_Ioi.2 h₂) hlog
    linarith
  set c := K i₀ * p i₀ with hc
  have hc0 : 0 < c := mul_pos (hK i₀) (hpos i₀).2.1
  have hp (i : ι) : p i = c / K i := by
    rw [← hKp i, mul_div_cancel_left₀ _ (hK i).ne']
  have hxi (i : ι) : x i = K i * f i / c := by
    have hKi := (hK i).ne'
    have h := hfx i
    rw [hp i] at h
    field_simp at h
    rw [eq_div_iff hc0.ne']
    linarith
  have hsumq : ∑ j, q j ≠ 0 := by
    intro h0
    have h := hx i₀
    rw [moleFraction, h0, div_zero] at h
    exact (hpos i₀).1.1.ne' h
  have hsumx : ∑ i, x i = 1 := by
    have h (i : ι) : x i = q i / ∑ j, q j := by rw [hx i, moleFraction]
    rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.sum_div, div_self hsumq]
  have hcs : c = ∑ j, K j * f j := by
    have h₁ : ∑ i, x i = (∑ i, K i * f i) / c := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ hxi i
    rw [hsumx, eq_div_iff hc0.ne', one_mul] at h₁
    exact h₁
  have hc1 : 1 + c ≠ 0 := by linarith
  have hcne : c ≠ 0 := hc0.ne'
  have hload (i : ι) : langmuirLoading M (K i) (p i) = M * c / (1 + c) := by
    rw [hp i, langmuirLoading_div M c (hK i).ne']
  have hqtv : qₜ = M * c / (1 + c) := by
    have h : 1 / qₜ = 1 / (M * c / (1 + c)) := by
      have hqt' : 1 / qₜ = ∑ i, x i / langmuirLoading M (K i) (p i) := hqt
      rw [hqt']
      simp only [hload]
      rw [← Finset.sum_div, hsumx]
    rw [one_div, one_div] at h
    exact inv_inj.1 h
  refine ⟨fun i ↦ by rw [hp i, hcs], fun i ↦ by rw [hxi i, hcs], by rw [hqtv, hcs], fun i ↦ ?_⟩
  rw [hq i, hxi i, hqtv, ← hcs]
  field_simp

/-- **IAST with equal Langmuir capacities gives competitive Langmuir adsorption.** Let `n ≥ 2`
components have pure-component Langmuir isotherms `L_i(f) = M K_i f / (1 + K_i f)` with a common
saturation loading `M > 0` and affinities `K_i > 0`, at one temperature on one adsorbent, and let
the bulk partial fugacities be `f_i > 0`. Then ideal adsorbed solution theory has exactly one
solution (adsorbed fractions, reference fugacities, total loading and loadings). Every solution
has the competitive Langmuir loadings `N_i = M K_i f_i / (1 + ∑_j K_j f_j)`, and its fugacity
selectivity of component `i` over component `j` is `K_i / K_j`, independent of composition and
pressure.

Source: [R. Krishna and J. M. van Baten, *How Reliable Is the Ideal Adsorbed Solution Theory for the
Estimation of Mixture Separation Selectivities in Microporous Crystalline Adsorbents?*
(equations (1)–(7))][krishna-van-baten2021iast] (not read; unverified); C. M. Simon, B. Smit and
M. Haranczyk, *pyIAST documentation*, section "Competitive Langmuir adsorption"
(not read; unverified). -/
public theorem isIASTSolution_langmuirLoading_competitive (hι : 2 ≤ Fintype.card ι) {M : ℝ}
    (hM : 0 < M) {K f : ι → ℝ} (hK : ∀ i, 0 < K i) (hf : ∀ i, 0 < f i) :
    (∃! z : (ι → ℝ) × (ι → ℝ) × ℝ × (ι → ℝ),
      IsIASTSolution (fun i ↦ langmuirLoading M (K i)) f z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    ∀ x p qₜ q, IsIASTSolution (fun i ↦ langmuirLoading M (K i)) f x p qₜ q →
      (∀ i, q i = M * (K i * f i) / (1 + ∑ j, K j * f j)) ∧
      ∀ i j, adsorptionSelectivity (q i) (q j) (f i) (f j) = K i / K j := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set s := ∑ j, K j * f j with hs
  have hKf (i : ι) : 0 < K i * f i := mul_pos (hK i) (hf i)
  have hs0 : 0 < s := Finset.sum_pos (fun i _ ↦ hKf i) ⟨i₀, Finset.mem_univ _⟩
  have hs1 : 1 + s ≠ 0 := by linarith
  have hsne : s ≠ 0 := hs0.ne'
  have hMne : M ≠ 0 := hM.ne'
  have hle (i : ι) : K i * f i ≤ s :=
    Finset.single_le_sum (f := fun j ↦ K j * f j) (fun j _ ↦ (hKf j).le) (Finset.mem_univ i)
  have hloads (x p : ι → ℝ) (qₜ : ℝ) (q : ι → ℝ)
      (h : IsIASTSolution (fun i ↦ langmuirLoading M (K i)) f x p qₜ q) :
      ∀ i, q i = M * (K i * f i) / (1 + s) := (eq_of_isIASTSolution hM hK h).2.2.2
  -- the explicit solution
  set x₀ : ι → ℝ := fun i ↦ K i * f i / s with hx₀
  set p₀ : ι → ℝ := fun i ↦ s / K i with hp₀
  set qₜ₀ : ℝ := M * s / (1 + s) with hqₜ₀
  set q₀ : ι → ℝ := fun i ↦ M * (K i * f i) / (1 + s) with hq₀
  have hload (i : ι) : langmuirLoading M (K i) (p₀ i) = M * s / (1 + s) :=
    langmuirLoading_div M s (hK i).ne'
  have hsumx : ∑ i, x₀ i = 1 := by
    simp only [hx₀]
    rw [← Finset.sum_div, ← hs, div_self hs0.ne']
  have hsumq : ∑ i, q₀ i = M * s / (1 + s) := by
    simp only [hq₀]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← hs]
  have hsol : IsIASTSolution (fun i ↦ langmuirLoading M (K i)) f x₀ p₀ qₜ₀ q₀ := by
    refine ⟨hι, fun i ↦ ⟨⟨div_pos (hKf i) hs0, (div_le_one hs0).2 (hle i)⟩,
      div_pos hs0 (hK i), ?_⟩, fun i t ht ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · change 0 < langmuirLoading M (K i) (p₀ i)
      rw [hload i]
      positivity
    · exact langmuirLoading_nonneg hM.le (hK i).le ht.1.le
    · exact intervalIntegrable_langmuirLoading_div M (hK i) (div_pos hs0 (hK i)).le
    · have hKi := (hK i).ne'
      simp only [hx₀, hp₀]
      field_simp
    · change reducedSpreadingPressure (langmuirLoading M (K i)) (p₀ i) =
        reducedSpreadingPressure (langmuirLoading M (K j)) (p₀ j)
      rw [reducedSpreadingPressure_langmuirLoading M (hK i) (div_pos hs0 (hK i)).le,
        reducedSpreadingPressure_langmuirLoading M (hK j) (div_pos hs0 (hK j)).le]
      simp only [mul_div_cancel₀ s (hK i).ne', mul_div_cancel₀ s (hK j).ne']
    · change 1 / qₜ₀ = ∑ i, x₀ i / langmuirLoading M (K i) (p₀ i)
      simp only [hload]
      rw [← Finset.sum_div, hsumx]
    · simp only [hq₀, hx₀, hqₜ₀]
      field_simp
    · rw [moleFraction, hsumq]
      simp only [hq₀, hx₀]
      field_simp
  refine ⟨⟨(x₀, p₀, qₜ₀, q₀), hsol, fun z hz ↦ ?_⟩, fun x p qₜ q h ↦ ⟨hloads x p qₜ q h, ?_⟩⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := eq_of_isIASTSolution hM hK hz
    obtain ⟨zx, zp, zqₜ, zq⟩ := z
    simp only [Prod.mk.injEq]
    exact ⟨funext h₂, funext h₁, h₃, funext h₄⟩
  · intro i j
    exact adsorptionSelectivity_competitive_langmuir hM.ne' hs1 (hf i).ne' (hf j).ne'
      (hloads x p qₜ q h i) (hloads x p qₜ q h j)

/-- **With unequal Langmuir capacities IAST need not give competitive Langmuir adsorption.** There
is a binary mixture with pure-component Langmuir isotherms `L_i(f) = M_i K_i f / (1 + K_i f)`,
positive capacities `M_0 ≠ M_1`, positive affinities `K_i` and positive bulk partial fugacities
`f_i`, for which ideal adsorbed solution theory has a solution whose loading of component `0`
differs from `M_0 K_0 f_0 / (1 + ∑_j K_j f_j)` and whose fugacity selectivity of component `0`
over component `1` differs from `K_0 / K_1`.

Source: introduced here, for the remark on unequal capacities in [R. Krishna and J. M. van Baten,
*How Reliable Is the Ideal Adsorbed Solution Theory for the Estimation of Mixture Separation
Selectivities in Microporous Crystalline Adsorbents?*
(equations (1)–(7))][krishna-van-baten2021iast] (not read; unverified). -/
public theorem exists_isIASTSolution_langmuirLoading_ne_competitive :
    ∃ (M K f x p : Fin 2 → ℝ) (qₜ : ℝ) (q : Fin 2 → ℝ),
      (∀ i, 0 < M i ∧ 0 < K i ∧ 0 < f i) ∧ M 0 ≠ M 1 ∧
      IsIASTSolution (fun i ↦ langmuirLoading (M i) (K i)) f x p qₜ q ∧
      q 0 ≠ M 0 * (K 0 * f 0) / (1 + ∑ j, K j * f j) ∧
      adsorptionSelectivity (q 0) (q 1) (f 0) (f 1) ≠ K 0 / K 1 := by
  refine ⟨![1, 2], ![1, 1], ![3 / 2, 1 / 2], ![1 / 2, 1 / 2], ![3, 1], 6 / 7, ![3 / 7, 3 / 7],
    ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · refine ⟨by simp, fun i ↦ ?_, fun i t ht ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [langmuirLoading_eq_div]
    · exact langmuirLoading_nonneg (by fin_cases i <;> norm_num) (by fin_cases i <;> norm_num)
        ht.1.le
    · exact intervalIntegrable_langmuirLoading_div _ (by fin_cases i <;> norm_num)
        (by fin_cases i <;> norm_num)
    · fin_cases i <;> norm_num
    · have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hspread4 (k : Fin 2) : reducedSpreadingPressure (langmuirLoading (![1, 2] k) (![1, 1] k))
          (![3, 1] k) = Real.log 4 := by
        rw [reducedSpreadingPressure_langmuirLoading _ (by fin_cases k <;> norm_num)
          (by fin_cases k <;> norm_num)]
        fin_cases k <;> norm_num [h4]
      change reducedSpreadingPressure (langmuirLoading (![1, 2] i) (![1, 1] i)) (![3, 1] i) =
        reducedSpreadingPressure (langmuirLoading (![1, 2] j) (![1, 1] j)) (![3, 1] j)
      rw [hspread4 i, hspread4 j]
    · norm_num [Fin.sum_univ_two, langmuirLoading_eq_div]
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [moleFraction, Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · norm_num [adsorptionSelectivity]

end Domains.Chemistry.Adsorption.IASTCompetitiveLangmuir
