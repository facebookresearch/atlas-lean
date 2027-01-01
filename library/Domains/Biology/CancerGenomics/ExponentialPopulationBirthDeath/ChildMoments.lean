/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Counts
public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Renewal
import Mathlib.Tactic

/-!
# First and second moments of the child sum

The second moment uses the product law of the two potential child trees.
It does not involve the characteristic at the root.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν r t : ℝ} {u : PMF ℕ} {X : ℝ → Noise → ℝ}

/-- The growth parameter satisfies the kernel normalization when the offspring
law is concentrated on zero and two. -/
public lemma kernel_rate (hu : u 0 + u 2 = 1) (a : ℝ) :
    a + growthRate a u = 2 * a * (u 2).toReal := by
  have h := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add (u.apply_ne_top _) (u.apply_ne_top _), ENNReal.toReal_one] at h
  rw [growthRate_binary hu]
  linarith only [congrArg (a * ·) h]

/-- Mean over the full tree at a specified time. -/
@[expose] public noncomputable def avg (u : PMF ℕ) (X : ℝ → Noise → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, X t ω ∂noiseLaw u

/-- A jointly measurable process for which each interval `[0,R]` admits a
single square-integrable bound holding almost surely throughout the interval. -/
public structure LocalSquare (u : PMF ℕ) (X : ℝ → Noise → ℝ) : Prop where
  measurable : Measurable (Function.uncurry X)
  bound : ∀ R, ∃ W : Noise → ℝ, MemLp W 2 (noiseLaw u) ∧
    ∀ᵐ ω ∂noiseLaw u, ∀ s, 0 ≤ s → s ≤ R → ‖X s ω‖ ≤ W ω

/-- The characteristic sum is locally bounded in second moment for positive
rates and binary offspring. -/
public theorem IsToll.localSquare {χ : ℝ → Noise → ℝ} (h : IsToll a ν χ) (ha : 0 < a)
    (hν : 0 < ν) (hu : u 0 + u 2 = 1) : LocalSquare u (total a χ) := by
  refine ⟨h.measurable_total, fun R ↦ ⟨_, memLp_envelope ha hν u R, ?_⟩⟩
  filter_upwards [ae_good ha hν hu] with ω hw s _ hs
  rw [Real.norm_eq_abs, abs_of_nonneg (h.total_nonneg ..)]
  exact h.total_le hw hs

/-- At each nonnegative time the process has finite second moment. -/
public theorem LocalSquare.memLp (h : LocalSquare u X) (ht : 0 ≤ t) :
    MemLp (X t) 2 (noiseLaw u) := by
  obtain ⟨_, hW, hb⟩ := h.bound t
  exact hW.mono' (h.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (hb.mono fun _ h' ↦ h' _ ht le_rfl)

/-- A jointly measurable process has a measurable mean by
`StronglyMeasurable.integral_prod_right`. -/
public theorem measurable_avg (u : PMF ℕ) (hm : Measurable (Function.uncurry X)) :
    Measurable (avg u X) :=
  hm.stronglyMeasurable.integral_prod_right.measurable

private lemma interval_avg (hm : Measurable (Function.uncurry X)) (ht : 0 ≤ t)
    {W : Noise → ℝ} (hW : Integrable W (noiseLaw u))
    (hb : ∀ᵐ ω ∂noiseLaw u, ∀ s, 0 ≤ s → s ≤ t → ‖X s ω‖ ≤ W ω) :
    IntervalIntegrable (avg u X) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.of_bound (measure_Ioc_lt_top) (measurable_avg u hm).aestronglyMeasurable
    (∫ ω, W ω ∂noiseLaw u)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact norm_integral_le_of_norm_le hW (hb.mono fun _ h ↦ h s hs.1.le hs.2)

/-- Local integrability of the mean and second moment on `[0,t]` for `t ≥ 0`. -/
public theorem LocalSquare.interval (h : LocalSquare u X) (ht : 0 ≤ t) :
    IntervalIntegrable (avg u X) volume 0 t ∧
    IntervalIntegrable (avg u (fun s ω ↦ X s ω ^ 2)) volume 0 t := by
  obtain ⟨_, hW, hb⟩ := h.bound t
  refine ⟨interval_avg h.measurable ht (hW.integrable one_le_two) hb,
    interval_avg (h.measurable.pow_const 2) ht hW.integrable_sq ?_⟩
  filter_upwards [hb] with ω hw s h₀ hs
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw s h₀ hs) _

/-- Child sum after a binary split, zero until the root dies. -/
@[expose] public noncomputable def children (a : ℝ) (X : ℝ → Noise → ℝ) (t : ℝ) (ω : Noise) :
    ℝ := if lifetime a ω [] ≤ t ∧ offspring ω [] = 2 then
      X (t - lifetime a ω []) (subtree [0] ω) + X (t - lifetime a ω []) (subtree [1] ω)
    else 0

/-- At positive lifetime rate, the child sum is square-integrable at every
real time if the process is jointly measurable and each interval `[0,R]`
has a common square-integrable bound holding almost surely. -/
public theorem LocalSquare.memLp_children (h : LocalSquare u X) (ha : 0 < a) (t : ℝ) :
    MemLp (children a X t) 2 (noiseLaw u) := by
  obtain ⟨W, hW, hb⟩ := h.bound t
  have hw (k : ℕ) := hW.comp_measurePreserving (measurePreserving_subtree u [k])
  have hm (k : ℕ) : Measurable (fun ω ↦ X (t - lifetime a ω []) (subtree [k] ω)) :=
    h.measurable.comp ((measurable_const.sub (by unfold lifetime; fun_prop)).prodMk
      (measurePreserving_subtree u [k]).measurable)
  refine ((hw 0).norm.add (hw 1).norm).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · have hs : MeasurableSet {ω | lifetime a ω [] ≤ t ∧ offspring ω [] = 2} := by
      unfold lifetime offspring
      simp only [Set.ofPred_and]
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)
    exact Measurable.ite hs ((hm 0).add (hm 1)) measurable_const
  have he (k : ℕ) := (measurePreserving_subtree u [k]).quasiMeasurePreserving.ae hb
  filter_upwards [he 0, he 1] with ω h₀ h₁
  simp only [children, Pi.add_apply, Function.comp_apply]
  split
  · rename_i hs
    have ht := sub_nonneg.mpr hs.1
    have hroot : 0 ≤ lifetime a ω [] := by
      simpa [birthTime] using birthTime_nonneg ha ω [0]
    have hle := sub_le_self t hroot
    exact (norm_add_le _ _).trans (add_le_add ((h₀ _ ht hle).trans (le_abs_self _))
      ((h₁ _ ht hle).trans (le_abs_self _)))
  · simp only [norm_zero]
    positivity

private lemma avg_transform (h : LocalSquare u X) (ha : 0 < a) (hu : u 0 + u 2 = 1)
    (ht : 0 ≤ t) {φ : ℝ → ℝ} (hm : Measurable φ) (hz : φ 0 = 0)
    (hi : Integrable (fun ω ↦ φ (children a X t ω)) (noiseLaw u))
    {f : ℝ → ℝ} (he : ∀ x ≥ 0, (∫ w : Noise × Noise, φ (X x w.1 + X x w.2)
      ∂(noiseLaw u).prod (noiseLaw u)) = 2 * f x) :
    (∫ ω, φ (children a X t ω) ∂noiseLaw u) = renewal a (growthRate a u) f t := by
  let := isProbabilityMeasure_expMeasure ha
  let F (z : ℝ × ℕ × Noise × Noise) :=
    if z.1 ≤ t ∧ z.2.1 = 2 then φ (X (t - z.1) z.2.2.1 + X (t - z.1) z.2.2.2) else 0
  have hF : Measurable F := by
    unfold F
    refine Measurable.ite ?_ (hm.comp (Measurable.add ?_ ?_)) measurable_const
    · simp only [Set.ofPred_and]
      exact (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_eq_fun measurable_snd.fst measurable_const)
    · exact h.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd.snd.fst)
    · exact h.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd.snd.snd)
  let p := measurePreserving_split ha u
  have hc : (fun ω ↦ φ (children a X t ω)) = F ∘
      (fun ω ↦ (lifetime a ω [], offspring ω [], subtree [0] ω, subtree [1] ω)) := by
    ext ω
    simp only [Function.comp_apply, F, children]
    split <;> simp [hz]
  rw [hc] at hi ⊢
  have hFi := (p.integrable_comp hF.aestronglyMeasurable).mp hi
  let g (x : ℝ) := if 0 ≤ x then (u 2).toReal * (2 * f x) else 0
  rw [p.hasLaw.integral_comp hF.aestronglyMeasurable, integral_prod _ hFi]
  trans ∫ s, g (t - s) ∂expMeasure a
  · apply integral_congr_ae
    filter_upwards [hFi.prod_right_ae] with s hs
    rw [integral_prod _ hs, integral_binary hu]
    by_cases hst : s ≤ t
    · simp [F, g, hst, sub_nonneg.mpr hst, he _ (sub_nonneg.mpr hst)]
    · simp [F, g, hst, sub_nonneg]
  rw [integral_delayed (f := g) ha ht (fun x hx ↦ ite_eq_right hx.not_ge), renewal, kernel_rate hu]
  have hg : (∫ x in (0 : ℝ)..t, exp (a * x) * g x) =
      ((u 2).toReal * 2) * ∫ x in (0 : ℝ)..t, exp (a * x) * f x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro x hx
    simp only [g, hx.1, ↓reduceIte]
    ring
  rw [hg]
  ring

/-- Suppose the process is jointly measurable and each interval `[0,R]` has a
common square-integrable bound holding almost surely. For positive lifetime
rate and binary offspring, the child sum has the exponential renewal mean
at each nonnegative time. -/
public theorem LocalSquare.avg_children (h : LocalSquare u X) (ha : 0 < a)
    (hu : u 0 + u 2 = 1) (ht : 0 ≤ t) :
    avg u (children a X) t = renewal a (growthRate a u) (avg u X) t := by
  refine avg_transform h ha hu ht measurable_id rfl
    ((h.memLp_children ha t).integrable one_le_two) fun x hx ↦ ?_
  have hi := (h.memLp hx).integrable one_le_two
  simp only [id_eq]
  rw [integral_add (hi.comp_fst _) (hi.comp_snd _),
    integral_fun_fst, integral_fun_snd, two_mul]
  simp [avg]

/-- For a process satisfying `LocalSquare`, the second moment of the child
sum at any nonnegative time is the renewal of the sum of the second moment
and the squared mean. This requires positive lifetime rate and binary offspring. -/
public theorem LocalSquare.avg_children_sq (h : LocalSquare u X) (ha : 0 < a)
    (hu : u 0 + u 2 = 1) (ht : 0 ≤ t) :
    (∫ ω, children a X t ω ^ 2 ∂noiseLaw u) = renewal a (growthRate a u)
      (fun x ↦ avg u (fun s ω ↦ X s ω ^ 2) x + avg u X x ^ 2) t := by
  refine avg_transform h ha hu ht (measurable_id.pow_const 2) (by norm_num)
    (h.memLp_children ha t).integrable_sq fun x hx ↦ ?_
  have hs := (h.memLp hx).integrable_sq
  have hi := (h.memLp hx).integrable one_le_two
  have he (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
  simp only [id_eq, he]
  rw [integral_add (f := fun w : Noise × Noise ↦ X x w.1 ^ 2 + X x w.2 ^ 2)
      ((hs.comp_fst _).add (hs.comp_snd _)) ((hi.mul_prod hi).const_mul _),
    integral_add (hs.comp_fst _) (hs.comp_snd _), integral_const_mul, integral_prod_mul,
    integral_fun_fst (fun ω ↦ X x ω ^ 2), integral_fun_snd (fun ω ↦ X x ω ^ 2)]
  simp [avg]
  ring

/-- At nonnegative times the sum splits into the root and the child sum
on good trees for positive lifetime rate. -/
public theorem total_eq_add_children {ω : Noise} (ha : 0 < a) (hw : Good a ν ω)
    (χ : ℝ → Noise → ℝ) (ht : 0 ≤ t) :
    total a χ t ω = χ t ω + children a (total a χ) t ω := by
  rw [total_split hw χ ht, children]
  by_cases hl : lifetime a ω [] ≤ t
  · simp [hl]
  · simp [hl, total_of_neg ha χ _ (sub_neg.mpr (not_le.mp hl))]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
