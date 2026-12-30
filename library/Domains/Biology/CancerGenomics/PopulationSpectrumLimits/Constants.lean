/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.ResidualLife
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Coefficients for marked characteristics

At positive lifetime, mutation, and discount rates, integration over the
residual lifetime introduces a discount at rate `a + r` on the arrival age.
Summing the transforms over all arrival indices gives the coefficient for
an arbitrary set of carrier counts.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a ν r : ℝ}

/-- Discounted integral of the probability of the specified size event over
strictly positive ages. -/
@[expose] public def sizeIntegral (a r : ℝ) (u : PMF ℕ) (H : Set ℕ) :=
  ∫ s in Set.Ioi 0, exp (-r * s) * sizeEvent a u H s

private theorem discounted_shift (a r : ℝ) (u : PMF ℕ) (H : Set ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ s in Set.Ioi 0, exp (-r * s) *
      (if v ≤ s then exp (-(a * v)) * sizeEvent a u H (s - v) else 0)) =
        exp (-((a + r) * v)) * sizeIntegral a r u H := by
  let F (s : ℝ) := exp (-r * s) * (exp (-(a * v)) * sizeEvent a u H (s - v))
  refine Eq.trans ?_ ((translate_after hv F).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ v by simp [ae_iff])]
      with s hs
    rcases lt_or_gt_of_ne hs with h | h
    · simp [h.not_ge, h.not_gt]
    · simp [h, h.le, F]
  · rw [sizeIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F]
    rw [add_sub_cancel_left, ← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
    congr 2
    ring

private theorem oneMark_discount (ha : 0 < a) (hν : 0 < ν) (hr : 0 < r)
    (u : PMF ℕ) (H : Set ℕ) (n : ℕ) :
    IntegrableOn (fun s ↦ exp (-r * s) * ∫ ω, oneMark a ν H n s ω ∂noiseLaw u)
      (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, exp (-r * s) * ∫ ω, oneMark a ν H n s ω ∂noiseLaw u) =
      (ν / (ν + (a + r))) ^ (n + 1) * sizeIntegral a r u H := by
  let F (s : ℝ) (v : ℕ → unitInterval) :=
    exp (-r * s) * (if arrival ν n v ≤ s then exp (-(a * arrival ν n v)) *
      sizeEvent a u H (s - arrival ν n v) else 0)
  have hm : Measurable (sizeEvent a u H) :=
    (measurable_measure_prodMk_left (ν := noiseLaw u)
      ((Set.to_countable H).measurableSet.preimage (measurable_population a))).ennreal_toReal
  have hv : Measurable (fun z : ℝ × (ℕ → unitInterval) ↦ arrival ν n z.2) :=
    (measurable_arrival ν n).comp measurable_snd
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod gapLaw) := by
    have h₁ : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F
      apply Measurable.mul (by fun_prop)
      exact Measurable.ite (measurableSet_le hv measurable_fst)
        (((measurable_const.mul hv).neg.exp).mul (hm.comp (measurable_fst.sub hv))) measurable_const
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_prod
      (integrable_const (μ := gapLaw) (1 : ℝ)) |>.mono' h₁.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    split
    · rw [abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg
        (show 0 ≤ sizeEvent a u H _ from measureReal_nonneg)]
      exact (mul_le_of_le_one_left measureReal_nonneg (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg ha.le (arrival_nonneg hν n z.2))))).trans measureReal_le_one
    · simp
  have he (s : ℝ) : exp (-r * s) * (∫ ω, oneMark a ν H n s ω ∂noiseLaw u) =
      ∫ v, F s v ∂gapLaw := by
    rw [oneMark_integral ha hν, ← integral_const_mul]
  simp_rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  unfold F
  simp_rw [fun v ↦ discounted_shift a r u H (arrival_nonneg hν n v),
    integral_mul_const, arrival_transform hν (add_pos ha hr).le]

private theorem oneMark_nonneg (a ν : ℝ) (H : Set ℕ) (n : ℕ) (s : ℝ) (ω : Noise) :
    0 ≤ oneMark a ν H n s ω := by
  classical
  unfold oneMark
  rw [Set.indicator_apply]
  split_ifs <;> simp

private theorem mark_sum (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (H : Set ℕ)
    {ω : Noise} (hf : (prior a ν ω).Finite) (s : ℝ) :
    HasSum (fun n ↦ oneMark a ν H n s ω) ((marked ha hν u H).value s ω) := by
  classical
  let S := {n | mutationAge ν ω [] n < lifetime a ω [] ∧ mutationAge ν ω [] n ≤ s}
  have hS : S.Finite := hf.subset fun _ h ↦ h.1
  have he : mutationCount a ν ω s [] = hS.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card S hS]
    simp [mutationCount, S, birthTime]
  have hh : HasSum (fun n ↦ oneMark a ν H n s ω)
      (∑ n ∈ hS.toFinset, oneMark a ν H n s ω) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have h : ¬ (mutationAge ν ω [] n ≤ s ∧ mutationAge ν ω [] n < lifetime a ω []) :=
      fun h ↦ hn (hS.mem_toFinset.mpr h.symm)
    simp [oneMark, h]
  have heq : (∑ n ∈ hS.toFinset, oneMark a ν H n s ω) =
      (marked ha hν u H).value s ω := by
    rw [marked_value ha hν u H hf, he]
    have h' : ∀ n ∈ hS.toFinset, oneMark a ν H n s ω = H.indicator 1 (popSize a ω s) := by
      intro n hn
      exact ite_eq_left ((hS.mem_toFinset.mp hn).symm)
    rw [Finset.sum_congr rfl h']
    by_cases h : popSize a ω s ∈ H <;> simp [h]
  exact heq ▸ hh

private theorem profile_sum (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (H : Set ℕ) (s : ℝ) :
    HasSum (fun n ↦ ∫ ω, oneMark a ν H n s ω ∂noiseLaw u) ((marked ha hν u H).profile s) := by
  let F (n : ℕ) := oneMark a ν H n s
  have hm (n : ℕ) : Measurable (F n) := by
    have hv : Measurable (fun w ↦ mutationAge ν w [] n) :=
      (measurable_arrival ν n).comp (show Measurable (fun w : Noise ↦ (w []).2.2) by fun_prop)
    have hp : Measurable (fun w ↦ popSize a w s) :=
      (measurable_population a).comp (measurable_const.prodMk measurable_id)
    exact Measurable.ite ((measurableSet_le hv measurable_const).inter
      (measurableSet_lt hv (show Measurable (fun w ↦ lifetime a w []) by
        unfold lifetime; fun_prop))) ((show Measurable (H.indicator (1 : ℕ → ℝ)) from
          measurable_from_nat).comp hp) measurable_const
  have hs : ∀ᵐ ω ∂noiseLaw u, HasSum (fun n ↦ F n ω) ((marked ha hν u H).value s ω) :=
    (prior_moment ha hν u).1.mono fun _ hf ↦ mark_sum ha hν u H hf s
  have hi : Integrable (fun w ↦ ∑' n, F n w) (noiseLaw u) :=
    ((marked ha hν u H).integrable s).congr (hs.mono fun _ h ↦ h.tsum_eq.symm)
  exact hasSum_integral_of_dominated_convergence F (fun n ↦ (hm n).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun w ↦ le_of_eq (Real.norm_of_nonneg (oneMark_nonneg ..)))
    (hs.mono fun _ h ↦ h.summable) hi hs

/-- For positive lifetime, mutation and discount rates and any offspring
distribution, the marked coefficient for a set of sizes is the mutation rate
times the discounted size-event probability integral. -/
public theorem coefficient_marked (ha : 0 < a) (hν : 0 < ν) (hr : 0 < r)
    (u : PMF ℕ) (H : Set ℕ) :
    coefficient a r (marked ha hν u H).profile = ν * sizeIntegral a r u H := by
  let p := ν / (ν + (a + r))
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one (by positivity : 0 < ν + (a + r))).mpr (by linarith)
  let G (n : ℕ) (s : ℝ) := exp (-r * s) * ∫ ω, oneMark a ν H n s ω ∂noiseLaw u
  have hsum : HasSum (fun n ↦ ∫ s in Set.Ioi 0, G n s)
      ((1 - p)⁻¹ * p * sizeIntegral a r u H) := by
    refine (((hasSum_geometric_of_lt_one hp.le hp').mul_right p).mul_right
      (sizeIntegral a r u H)).congr_fun fun n ↦ ?_
    rw [← pow_succ]
    exact (oneMark_discount ha hν hr u H n).2
  have hn (n : ℕ) (s : ℝ) : 0 ≤ G n s :=
    mul_nonneg (exp_pos _).le (integral_nonneg (oneMark_nonneg _ _ _ _ _))
  have hi : Summable fun n ↦ ∫ s in Set.Ioi 0, ‖G n s‖ := by
    simp_rw [Real.norm_of_nonneg (hn ..)]
    exact hsum.summable
  have he := integral_tsum_of_summable_integral_norm (F := G)
    (fun n ↦ (oneMark_discount ha hν hr u H n).1) hi
  have h (s : ℝ) : (∑' n, G n s) = exp (-r * s) * (marked ha hν u H).profile s :=
    ((profile_sum ha hν u H s).mul_left _).tsum_eq
  simp_rw [h] at he
  rw [coefficient, ← he, hsum.tsum_eq]
  have hne : 1 - p ≠ 0 := (sub_pos.mpr hp').ne'
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  field_simp
  unfold p
  field_simp
  ring

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
