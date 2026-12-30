/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Means
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Tactic

/-!
# Generating function of the population

Given the root lifetime and offspring and two potential child trees,
the population size can be evaluated without the root mutation clocks.
Conditioning on the root gives an integral equation for its generating
function.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t z : ℝ} {u : PMF ℕ}

/-- Size at nonnegative time `t` in the binary construction with root lifetime
`l`, offspring `k` and potential child trees `w`. -/
@[expose] public noncomputable def rootSize (a t l : ℝ) (k : ℕ) (w : Noise × Noise) : ℕ :=
  if t < l then 1 else if k = 2 then popSize a w.1 (t - l) + popSize a w.2 (t - l) else 0

/-- The binary size formula is jointly measurable for every lifetime parameter. -/
public theorem measurable_rootSize (a : ℝ) :
    Measurable (fun x : ℝ × ℝ × ℕ × Noise × Noise ↦ rootSize a x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hm := measurable_popSize a
  unfold rootSize
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd.fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_snd.snd.fst measurable_const)
      ((hm.comp ((measurable_fst.sub measurable_snd.fst).prodMk measurable_snd.snd.snd.fst)).add
        (hm.comp ((measurable_fst.sub measurable_snd.fst).prodMk measurable_snd.snd.snd.snd)))
      measurable_const)

/-- With positive lifetime rate, on every good tree the size at each nonnegative
time is the binary formula in the root and potential child data. -/
public theorem popSize_split (ha : 0 < a) {ω : Noise} (hw : Good a ν ω) (ht : 0 ≤ t) :
    popSize a ω t = rootSize a t (lifetime a ω []) (offspring ω [])
      (subtree [0] ω, subtree [1] ω) := by
  have he := total_eq_add_children ha hw (living a) ht
  rw [total_living hw.root, children, total_living (hw [0]), total_living (hw [1]), living] at he
  apply Nat.cast_injective (R := ℝ)
  rw [he, rootSize]
  by_cases hl : t < lifetime a ω []
  · simp [hl, hl.not_ge]
  · by_cases ho : offspring ω [] = 2 <;> simp [hl, not_lt.mp hl, ho]

/-- Probability generating function of the population at `t`, evaluated at `z`. -/
@[expose] public noncomputable def generating (a : ℝ) (u : PMF ℕ) (z t : ℝ) : ℝ :=
  ∫ ω, z ^ popSize a ω t ∂noiseLaw u

/-- The population generating function is measurable in time. -/
public theorem measurable_generating (a : ℝ) (u : PMF ℕ) (z : ℝ) :
    Measurable (generating a u z) :=
  measurable_avg (X := fun t ω ↦ z ^ popSize a ω t) u
    (Measurable.of_discrete.comp (measurable_popSize a))

private lemma pow_bound (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ‖z ^ n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
  exact pow_le_one₀ hz.1 hz.2

/-- For `z ∈ [0,1]` the generating function takes values in `[0,1]` at all times. -/
public theorem generating_mem (a : ℝ) (u : PMF ℕ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    generating a u z t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun _ ↦ pow_nonneg hz.1 _, ?_⟩
  apply (le_abs_self _).trans
  unfold generating
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ := noiseLaw u) (f := fun ω ↦ z ^ popSize a ω t) (Eventually.of_forall fun _ ↦ pow_bound hz _)

private lemma split_integral (ha : 0 < a) (hu : u 0 + u 2 = 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    generating a u z t = ∫ l, (if t < l then z else
      (u 0).toReal + (u 2).toReal * generating a u z (t - l) ^ 2) ∂expMeasure a := by
  let := isProbabilityMeasure_expMeasure ha
  let F (x : ℝ × ℕ × Noise × Noise) := z ^ rootSize a t x.1 x.2.1 x.2.2
  let μ := u.toMeasure.prod ((noiseLaw u).prod (noiseLaw u))
  have hm : Measurable F := Measurable.of_discrete.comp
    ((measurable_rootSize a).comp (measurable_const.prodMk measurable_id))
  have hi : Integrable F ((expMeasure a).prod μ) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ pow_bound hz _)
  have hp := measurePreserving_split ha u
  refine Eq.trans (b := ∫ x, F x ∂(expMeasure a).prod μ) ?_ ?_
  · rw [← hp.hasLaw.integral_comp hm.aestronglyMeasurable]
    exact integral_congr_ae ((ae_good ha one_pos hu).mono fun _ hw ↦
      congrArg (z ^ ·) (popSize_split ha hw ht))
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with l hl
  by_cases hlt : t < l
  · simp [F, rootSize, hlt]
  rw [integral_prod _ hl, integral_binary hu]
  simp only [F, rootSize, hlt, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, pow_zero, integral_const,
    probReal_univ, one_smul, mul_one, pow_add]
  rw [integral_prod_mul (fun ω ↦ z ^ popSize a ω (t - l)) (fun ω ↦ z ^ popSize a ω (t - l)), sq]
  rfl

/-- The generating function multiplied by the integrating factor solves the integral form of the
backward equation for positive lifetime rate, binary offspring, `0 ≤ z ≤ 1`,
and nonnegative time. -/
public theorem generating_equation (ha : 0 < a) (hu : u 0 + u 2 = 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    exp (a * t) * generating a u z t = z + ∫ x in (0 : ℝ)..t, exp (a * x) *
      (a * (u 0).toReal + a * (u 2).toReal * generating a u z x ^ 2) := by
  let := isProbabilityMeasure_expMeasure ha
  let f (x : ℝ) := if 0 ≤ x then
    (u 0).toReal + (u 2).toReal * generating a u z x ^ 2 else 0
  have hm : Measurable f := Measurable.ite measurableSet_Ici (measurable_const.add
    (measurable_const.mul ((measurable_generating a u z).pow_const 2))) measurable_const
  have hi : Integrable (fun l ↦ f (t - l)) (expMeasure a) := by
    refine (integrable_const ((u 0).toReal + (u 2).toReal)).mono'
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun l ↦ ?_
    unfold f
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hg := generating_mem a u hz (t - l)
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hg.1 hg.2))
    · rw [norm_zero]
      positivity
  let Z := (Set.Ioi t).indicator (fun _ : ℝ ↦ z)
  have hZ : Integrable Z (expMeasure a) := (integrable_const z).indicator measurableSet_Ioi
  have he : generating a u z t = (∫ l, Z l ∂expMeasure a) +
      ∫ l, f (t - l) ∂expMeasure a := by
    rw [split_integral ha hu hz ht, ← integral_add hZ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun l ↦ ?_
    by_cases hl : t < l
    · simp [Z, f, hl, sub_nonneg, hl.not_ge]
    · simp [Z, f, hl, sub_nonneg.mpr (not_lt.mp hl)]
  have hz' : (∫ l, Z l ∂expMeasure a) = exp (-(a * t)) * z := by
    unfold Z
    rw [integral_indicator_const _ measurableSet_Ioi,
      expMeasure_real_Ioi_of_nonneg ha ht, smul_eq_mul]
  rw [he, hz', integral_delayed (f := f) ha ht (fun _ hx ↦ ite_eq_right hx.not_ge)]
  have hcancel : exp (a * t) * exp (-(a * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [mul_add, ← mul_assoc, hcancel, one_mul, ← mul_assoc, mul_left_comm (exp _),
    hcancel, mul_one, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  intro x hx
  simp only [f, hx.1, ↓reduceIte]
  ring

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
