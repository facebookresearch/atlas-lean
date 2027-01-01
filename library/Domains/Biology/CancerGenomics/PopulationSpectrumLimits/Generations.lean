/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.BirthMass
import Mathlib.Probability.Moments.Variance

/-!
# Second moments within one generation

Condition on the root lifetime and count by integrating an independent forest of
whole suffix subtrees. At each fixed count the child sum is finite. For centered
terms its conditional second moment grows linearly in that count, so the outer
integral permits unbounded reproduction. No comparison across depths is needed.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {u : PMF ℕ} {a q B : ℝ} {V : ℝ → Noise → ℝ}

/-- Sum a rooted observable at age `s` in the first `k` trees of a forest. -/
@[expose] public def childSum (V : ℝ → Noise → ℝ) (s : ℝ) (k : ℕ) (w : ℕ → Noise) :=
  ∑ i ∈ Finset.range k, V s (w i)

/-- Sum over the genealogically born vertices at depth `n`, translating age by
each parental lifetime. No restriction to nonnegative ages is made. -/
@[expose] public def generation (a : ℝ) (V : ℝ → Noise → ℝ) : ℕ → ℝ → Noise → ℝ
  | 0 => V
  | n + 1 => fun t ω ↦ childSum (generation a V n) (t - lifetime a ω [])
      (offspring ω []) (fun i ↦ below [i] ω)

private theorem childSum_measurable (hv : Measurable (Function.uncurry V)) :
    Measurable (fun p : (ℝ × (ℕ → Noise)) × ℕ ↦ childSum V p.1.1 p.2 p.1.2) := by
  apply measurable_from_prod_countable_left
  intro k
  refine Finset.measurable_fun_sum (f := fun i (p : ℝ × (ℕ → Noise)) ↦ V p.1 (p.2 i))
    (Finset.range k) ?_
  intro i _
  exact hv.comp (show Measurable (fun p : ℝ × (ℕ → Noise) ↦ (p.1, p.2 i)) by fun_prop)

/-- At any lifetime parameter each generation preserves joint measurability
of the observable in age and noise. -/
public theorem measurable_generation (hv : Measurable (Function.uncurry V)) (a : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (generation a V n)) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    have hm : Measurable fun p : ℝ × Noise ↦
        ((p.1 - lifetime a p.2 [], fun i ↦ below [i] p.2), offspring p.2 []) := by
      unfold lifetime below offspring
      fun_prop
    exact (childSum_measurable ih).comp hm

/-- With integrable root value at age `s`, the sum over `k` fresh subtrees at
that age is integrable and has mean `k` times the root mean. -/
public theorem integral_childSum {s : ℝ} (hv : Integrable (V s) (noiseLaw u)) (k : ℕ) :
    Integrable (childSum V s k) (forestLaw u) ∧
    (∫ w, childSum V s k w ∂forestLaw u) = k * ∫ ω, V s ω ∂noiseLaw u := by
  have hp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ noiseLaw u) i
  have hi (i : ℕ) : Integrable (fun w : ℕ → Noise ↦ V s (w i)) (forestLaw u) :=
    (hp i).integrable_comp_of_integrable hv
  refine ⟨integrable_finsetSum _ fun i _ ↦ hi i, ?_⟩
  unfold childSum
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  have he (i : ℕ) : (∫ w : ℕ → Noise, V s (w i) ∂forestLaw u) = ∫ ω, V s ω ∂noiseLaw u :=
    (hp i).hasLaw.integral_comp hv.aestronglyMeasurable
  simp [he]

/-- For a measurable centered square integrable root value at age `s`, the sum
over `k` fresh subtrees is square integrable with second moment `k` times the
root second moment, by `IndepFun.variance_sum`. -/
public theorem second_childSum {s : ℝ} (hm : Measurable (V s))
    (hv : MemLp (V s) 2 (noiseLaw u)) (hz : (∫ ω, V s ω ∂noiseLaw u) = 0) (k : ℕ) :
    MemLp (childSum V s k) 2 (forestLaw u) ∧
    (∫ w, (childSum V s k w) ^ 2 ∂forestLaw u) = k * ∫ ω, (V s ω) ^ 2 ∂noiseLaw u := by
  let X (i : ℕ) (w : ℕ → Noise) := V s (w i)
  have hp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ noiseLaw u) i
  have hi : iIndepFun X (forestLaw u) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ noiseLaw u) (X := fun _ ↦ V s) (fun _ ↦ hm)
  have hl (i : ℕ) : MemLp (X i) 2 (forestLaw u) := hv.comp_measurePreserving (hp i)
  have hs : MemLp (childSum V s k) 2 (forestLaw u) :=
    memLp_finsetSum _ (f := X) (fun i _ ↦ hl i)
  have hm₀ := (integral_childSum (hv.integrable (by norm_num)) k).2
  rw [hz, mul_zero] at hm₀
  have he (i : ℕ) : variance (X i) (forestLaw u) = ∫ ω, (V s ω) ^ 2 ∂noiseLaw u := by
    have hx : (∫ w, X i w ∂forestLaw u) = 0 :=
      ((hp i).hasLaw.integral_comp hv.aestronglyMeasurable).trans hz
    rw [variance_of_integral_eq_zero (hl i).aemeasurable hx]
    exact (hp i).hasLaw.integral_comp hv.integrable_sq.aestronglyMeasurable
  refine ⟨hs, ?_⟩
  rw [← variance_of_integral_eq_zero hs.aemeasurable hm₀,
    show childSum V s k = ∑ i ∈ Finset.range k, X i by ext; simp [childSum, X],
    IndepFun.variance_sum (fun i _ ↦ hl i) (fun _ _ _ _ h ↦ hi.indepFun h)]
  simp [he]

/-- For positive lifetime rate, let a nonnegative measurable function be
integrable over the forest at each root pair, with the resulting mean integrable
over the lifetime and offspring laws. Then the function is product integrable
and its tree expectation equals the iterated integral over these laws. -/
public theorem integrate_forest (ha : 0 < a)
    {F : (ℝ × ℕ) × (ℕ → Noise) → ℝ} (hm : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (hi : ∀ p, Integrable (fun w ↦ F (p, w)) (forestLaw u))
    (hj : Integrable (fun p ↦ ∫ w, F (p, w) ∂forestLaw u)
      ((expMeasure a).prod u.toMeasure)) :
    Integrable F (((expMeasure a).prod u.toMeasure).prod (forestLaw u)) ∧
    (∫ ω, F ((lifetime a ω [], offspring ω []), fun i ↦ below [i] ω) ∂noiseLaw u) =
      ∫ p, ∫ w, F (p, w) ∂forestLaw u ∂(expMeasure a).prod u.toMeasure := by
  let := isProbabilityMeasure_expMeasure ha
  have h : Integrable F (((expMeasure a).prod u.toMeasure).prod (forestLaw u)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using hj
  exact ⟨h, ((split_preserves ha u).hasLaw.integral_comp h.aestronglyMeasurable).trans
    (integral_prod F h)⟩

private theorem second_step (ha : 0 < a) (hq : 0 ≤ q)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure)
    (hm : Measurable (Function.uncurry V))
    (hv : ∀ s, MemLp (V s) 2 (noiseLaw u) ∧ (∫ ω, V s ω ∂noiseLaw u) = 0 ∧
      (∫ ω, (V s ω) ^ 2 ∂noiseLaw u) ≤ B * exp (q * s)) (t : ℝ) :
    MemLp (generation a V 1 t) 2 (noiseLaw u) ∧
    (∫ ω, generation a V 1 t ω ∂noiseLaw u) = 0 ∧
    (∫ ω, (generation a V 1 t ω) ^ 2 ∂noiseLaw u) ≤ B * ratio a q u * exp (q * t) := by
  let := isProbabilityMeasure_expMeasure ha
  let μ := (expMeasure a).prod u.toMeasure
  let S (z : (ℝ × ℕ) × (ℕ → Noise)) := childSum V (t - z.1.1) z.1.2 z.2
  have hs : Measurable S := (childSum_measurable hm).comp
    (show Measurable (fun z : (ℝ × ℕ) × (ℕ → Noise) ↦ ((t - z.1.1, z.2), z.1.2)) by fun_prop)
  have hf (p : ℝ × ℕ) := second_childSum (V := V) (s := t - p.1)
    hm.of_uncurry_left (hv _).1 (hv _).2.1 p.2
  let J (p : ℝ × ℕ) := ∫ w, (S (p, w)) ^ 2 ∂forestLaw u
  have hJ : Measurable J :=
    ((show Measurable (fun z ↦ (S z) ^ 2) by fun_prop).stronglyMeasurable.integral_prod_right'
      (ν := forestLaw u)).measurable
  have hle (p : ℝ × ℕ) : J p ≤ B * exp (q * t) * (exp (-(q * p.1)) * (p.2 : ℝ)) := by
    refine (hf p).2.trans_le ((mul_le_mul_of_nonneg_left (hv (t - p.1)).2.2
      (Nat.cast_nonneg p.2)).trans_eq ?_)
    rw [mul_sub, sub_eq_add_neg, exp_add]
    ring
  obtain ⟨hdi, hde⟩ := child_discount ha hq hk
  have hj : Integrable J μ :=
    (hdi.const_mul (B * exp (q * t))).mono_nonneg hJ.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (ae_of_all _ hle)
  obtain ⟨h₂, he⟩ := integrate_forest (u := u) ha (F := fun z ↦ S z ^ 2)
    (by fun_prop) (fun _ ↦ sq_nonneg _) (fun p ↦ (hf p).1.integrable_sq) hj
  have hL : MemLp S 2 (μ.prod (forestLaw u)) :=
    (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).2 h₂
  refine ⟨hL.comp_measurePreserving (split_preserves ha u), ?_, he.trans_le ?_⟩
  · refine ((split_preserves ha u).hasLaw.integral_comp hL.aestronglyMeasurable).trans ?_
    rw [integral_prod S (hL.integrable (by norm_num))]
    have hz (p : ℝ × ℕ) : (∫ w, S (p, w) ∂forestLaw u) = 0 := by
      rw [show (fun w ↦ S (p, w)) = childSum V (t - p.1) p.2 by rfl,
        (integral_childSum ((hv _).1.integrable (by norm_num)) _).2, (hv _).2.1, mul_zero]
    simp_rw [hz, integral_zero]
  · refine (integral_mono hj (hdi.const_mul (B * exp (q * t))) hle).trans_eq ?_
    rw [integral_const_mul, hde]
    ring

/-- Suppose the lifetime rate is positive, the discount `q` is nonnegative, and
the offspring count is square integrable. For a jointly measurable root value
centered and square integrable at every real age with second moment bounded by
`B * exp (q * s)`, the sum at depth `n` is centered, square integrable, and
satisfies the same bound multiplied by `ratio a q u ^ n`. -/
public theorem second_generation (ha : 0 < a) (hq : 0 ≤ q)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure)
    (hm : Measurable (Function.uncurry V))
    (hv : ∀ s, MemLp (V s) 2 (noiseLaw u) ∧ (∫ ω, V s ω ∂noiseLaw u) = 0 ∧
      (∫ ω, (V s ω) ^ 2 ∂noiseLaw u) ≤ B * exp (q * s)) (n : ℕ) (t : ℝ) :
    MemLp (generation a V n t) 2 (noiseLaw u) ∧
    (∫ ω, generation a V n t ω ∂noiseLaw u) = 0 ∧
    (∫ ω, (generation a V n t ω) ^ 2 ∂noiseLaw u) ≤ B * ratio a q u ^ n * exp (q * t) := by
  induction n generalizing t with
  | zero => simpa only [generation, pow_zero, mul_one] using hv t
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact second_step ha hq hk (measurable_generation hm a n) ih t

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
