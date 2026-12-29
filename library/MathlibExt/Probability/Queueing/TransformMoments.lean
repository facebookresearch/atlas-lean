/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Factorial and ordinary moments at the boundary of transform domains

The probability generating function is `MathlibExt.Probability.pgf`. Its values at zero
and one and its independent-sum rule are already available through `pgf_zero`, `pgf_one`,
and `pgf_add_of_indepFun`. The Laplace–Stieltjes transform is the moment-generating function
at the negated argument. Its normalization at zero is `ProbabilityTheory.mgf_zero`, and its
sum and convex-mixture rules use `IndepFun.mgf_add`, `mgf_add_measure`, and `mgf_smul_measure`.
-/

namespace WantedExt.Probability.QueueingTransformMomentsWanted

open Filter MathlibExt.Probability MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Fatou provides the lower bound, including when the limiting integral is infinite.
omit [IsProbabilityMeasure μ] in
private lemma approach {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (F : ℝ → Ω → ℝ) (g : Ω → ℝ≥0∞) (hm : ∀ s, Measurable (F s))
    (hpt : ∀ᵐ ω ∂μ, Tendsto (fun s ↦ ENNReal.ofReal (F s ω)) l (𝓝 (g ω)))
    (hd : ∀ᶠ s in l, ∀ᵐ ω ∂μ, ENNReal.ofReal (F s ω) ≤ g ω)
    (hi : ∀ᶠ s in l, Integrable (F s) μ ∧ 0 ≤ᵐ[μ] F s) :
    Tendsto (fun s ↦ ((∫ ω, F s ω ∂μ : ℝ) : EReal)) l (𝓝 ((∫⁻ ω, g ω ∂μ) : EReal)) := by
  have h : Tendsto (fun s ↦ ∫⁻ ω, ENNReal.ofReal (F s ω) ∂μ) l (𝓝 (∫⁻ ω, g ω ∂μ)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · exact (lintegral_congr_ae (hpt.mono fun ω hw ↦ hw.liminf_eq.symm)).trans_le
        (lintegral_liminf_le fun s ↦ (hm s).ennreal_ofReal)
    · exact limsup_le_of_le (by isBoundedDefault) (hd.mono fun s h ↦ lintegral_mono_ae h)
  apply (continuous_coe_ennreal_ereal.continuousAt.tendsto.comp h).congr'
  filter_upwards [hi] with s hs
  change ((∫⁻ ω, ENNReal.ofReal (F s ω) ∂μ) : EReal) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hs.1 hs.2, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hs.2)]

private noncomputable abbrev D (k n : ℕ) (s : ℝ) := (n.descFactorial k : ℝ) * s ^ (n - k)

-- On each smaller positive interval all derivatives of the individual monomials are uniformly
-- bounded, because exponential decay dominates any fixed power of the exponent.
private lemma uniform_bound (k : ℕ) {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∃ C : ℝ, ∀ n s, s ∈ Ioo 0 b → ‖D k n s‖ ≤ C := by
  obtain ⟨c, hc⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one k hb.1.le hb.2).bddAbove_range
  refine ⟨max 0 c / b ^ k, fun n s hs ↦ ?_⟩
  by_cases hn : k ≤ n
  · have hpow : s ^ (n - k) ≤ b ^ (n - k) := pow_le_pow_left₀ hs.1.le hs.2.le _
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _))]
    apply (le_div_iff₀ (pow_pos hb.1 k)).mpr
    calc _ ≤ ((n : ℝ) ^ k * b ^ (n - k)) * b ^ k := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb.1.le _)
              apply mul_le_mul _ hpow (pow_nonneg hs.1.le _) (by positivity)
              exact_mod_cast Nat.descFactorial_le_pow n k
         _ = (n : ℝ) ^ k * b ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
         _ ≤ _ := (hc (mem_range_self n)).trans (le_max_right ..)
  · simp [D, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hn),
      div_nonneg (le_max_left ..) (pow_nonneg hb.1.le _)]

private lemma deriv_monomial (k n : ℕ) (s : ℝ) : HasDerivAt (D k n) (D (k + 1) n s) s := by
  have h := (ContDiff.differentiable_iteratedDeriv k (n := ⊤)
    (contDiff_id.pow n : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ n)) (by simp)).differentiableAt (x := s)
  have he (j) : iteratedDeriv j (fun x : ℝ ↦ x ^ n) = D j n := funext fun _ ↦ iteratedDeriv_pow n j
  rw [← he k, ← he (k + 1), iteratedDeriv_succ]; exact h.hasDerivAt

private lemma pgf_interior {X : Ω → ℕ} (hX : Measurable X) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    iteratedDeriv k (pgf X μ) s = (∫ ω, D k (X ω) s ∂μ) ∧
      HasDerivAt (iteratedDeriv k (pgf X μ)) (∫ ω, D (k + 1) (X ω) s ∂μ) s := by
  have hmeas (j : ℕ) (t : ℝ) : Measurable (fun ω ↦ D j (X ω) t) :=
    (Measurable.of_discrete (f := fun n ↦ D j n t)).comp hX
  have hstep (j) {t : ℝ} (ht : t ∈ Ioo 0 1) : HasDerivAt (fun v ↦ ∫ ω, D j (X ω) v ∂μ)
      (∫ ω, D (j + 1) (X ω) t ∂μ) t := by
    obtain ⟨b, htb, hb⟩ := exists_between ht.2
    obtain ⟨C, hC⟩ := uniform_bound (j + 1) ⟨ht.1.trans htb, hb⟩
    obtain ⟨B, hB⟩ := uniform_bound j ⟨ht.1.trans htb, hb⟩
    have hmem : t ∈ Ioo 0 b := ⟨ht.1, htb⟩
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds ht.1 htb)
      (Eventually.of_forall fun v ↦ (hmeas j v).aestronglyMeasurable)
      (Integrable.of_bound (hmeas j t).aestronglyMeasurable B (ae_of_all _ fun ω ↦ hB _ _ hmem))
      (hmeas (j + 1) t).aestronglyMeasurable (ae_of_all _ fun ω v hv ↦ hC (X ω) v hv)
      (integrable_const C) (ae_of_all _ fun ω v _ ↦ deriv_monomial j (X ω) v)).2
  induction k generalizing s with
  | zero =>
    have he : pgf X μ = fun v ↦ ∫ ω, D 0 (X ω) v ∂μ := by funext v; simp [pgf_def, D]
    rw [iteratedDeriv_zero, he]; exact ⟨rfl, hstep 0 hs⟩
  | succ k ih =>
    have he : iteratedDeriv (k + 1) (pgf X μ) =ᶠ[𝓝 s] fun v ↦ ∫ ω, D (k + 1) (X ω) v ∂μ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv
      rw [iteratedDeriv_succ]; exact (ih hv).2.deriv
    exact ⟨he.eq_of_nhds, (hstep (k + 1) hs).congr_of_eventuallyEq he⟩

/-- For a measurable natural-valued random variable on a probability space and
`0 < s < 1`, the order-`k` derivative of its probability generating function at `s`
equals the expectation of the differentiated monomial, which is integrable. -/
public lemma _root_.MathlibExt.Probability.iteratedDeriv_pgf {X : Ω → ℕ} (hX : Measurable X)
    (k : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Integrable (fun ω ↦ ((X ω).descFactorial k : ℝ) * s ^ (X ω - k)) μ ∧
    iteratedDeriv k (pgf X μ) s = ∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ := by
  obtain ⟨b, hsb, hb⟩ := exists_between hs.2
  obtain ⟨c, hc⟩ := uniform_bound k ⟨hs.1.trans hsb, hb⟩
  have hm := (measurable_of_countable (fun n ↦ D k n s)).comp hX
  exact ⟨Integrable.of_bound hm.aestronglyMeasurable c (ae_of_all _ fun ω ↦ hc _ _ ⟨hs.1, hsb⟩),
    (pgf_interior hX k hs).1⟩

/-- **Endpoint moments of probability generating functions and Laplace–Stieltjes transforms.**
For a measurable natural-valued random variable, the $k$th interior derivative of its
probability generating function tends from the left at one to the $k$th falling-factorial
moment. For a nonnegative measurable real random variable, the $k$th interior derivative
of its Laplace–Stieltjes transform, multiplied by $(-1)^k$, tends from the right at zero
to its $k$th raw moment. Interior differentiability at every order is included. The limits
are in the extended reals, using the actual real derivatives rather than clipping negative
values. The moments are nonnegative integrals embedded in the extended reals, so an infinite
moment is not assigned a finite derivative at an endpoint.

On the convergence domain $|z| \le 1$, the generating function under a convex mixture of
probability measures is the same convex mixture of the two generating functions. This
models mixture of laws, not selection that can depend on the sampled value.

Source: I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf#page=11),
March 26, 2015, §§2.2–2.3, pp. 11–12. The one-sided limits make explicit the endpoint
interpretation, including infinite moments, rather than asserting finite derivatives at
the endpoints. Interior differentiability at every order and the endpoint limits when a moment
is infinite are derived here. -/
public theorem queueing_transform_moment_limits {Ω : Type*} [MeasurableSpace Ω] :
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ), Measurable X → ∀ k : ℕ,
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv k (pgf X μ)) s) ∧
      Tendsto (fun s => ((iteratedDeriv k (pgf X μ) s : ℝ) : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 ((∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ) : EReal))) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
      Measurable X → (∀ᵐ ω ∂μ, 0 ≤ X ω) → ∀ k : ℕ,
      let lst := fun s : ℝ => mgf X μ (-s)
      (∀ s > 0, DifferentiableAt ℝ (iteratedDeriv k lst) s) ∧
      Tendsto (fun s => (((-1 : ℝ) ^ k * iteratedDeriv k lst s : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫⁻ ω, (ENNReal.ofReal (X ω)) ^ k ∂μ) : EReal))) ∧
    (∀ (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (X : Ω → ℕ), Measurable X → ∀ (q : ℝ≥0) (z : ℝ), q ≤ 1 → |z| ≤ 1 →
      let r : ℝ≥0 := 1 - q
      pgf X ((q : ℝ≥0∞) • μ + (r : ℝ≥0∞) • ν) z =
        (q : ℝ) * pgf X μ z + (r : ℝ) * pgf X ν z) := by
  constructor
  · intro μ _ X hX k
    refine ⟨fun s hs ↦ (pgf_interior hX k hs).2.differentiableAt, ?_⟩
    let F := fun s ω ↦ D k (X ω) s
    have hm (s) : Measurable (F s) := (Measurable.of_discrete (f := fun n ↦ D k n s)).comp hX
    have hnear : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo 0 1 :=
      ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    have hi := approach (μ := μ) (l := 𝓝[<] 1) F (fun ω ↦ ((X ω).descFactorial k : ℝ≥0∞)) hm
    apply (hi ?_ ?_ ?_).congr' (hnear.mono fun s hs ↦ congrArg (fun a : ℝ ↦ (a : EReal))
      (pgf_interior hX k hs).1.symm)
    · filter_upwards with ω
      have hh : Continuous (fun s ↦ F s ω) := by dsimp [F, D]; fun_prop
      simpa [F, D] using
        ENNReal.tendsto_ofReal (hh.continuousAt (x := 1)).continuousWithinAt.tendsto
    · filter_upwards [hnear] with s hs; apply ae_of_all; intro ω
      rw [← ENNReal.ofReal_natCast]; apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hs.1.le hs.2.le)
    · filter_upwards [hnear] with s hs
      obtain ⟨b, hsb, hb⟩ := exists_between hs.2
      obtain ⟨c, hc⟩ := uniform_bound k ⟨hs.1.trans hsb, hb⟩
      exact ⟨Integrable.of_bound (hm s).aestronglyMeasurable c
        (ae_of_all _ fun ω ↦ hc _ _ ⟨hs.1, hsb⟩),
        ae_of_all _ fun ω ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _)⟩
  constructor
  · intro μ _ X hX hpos k lst
    have hint {t : ℝ} (ht : t < 0) : t ∈ interior (integrableExpSet X μ) := by
      refine interior_maximal (show Iio (0 : ℝ) ⊆ integrableExpSet X μ from ?_) isOpen_Iio ht
      intro a ha
      apply Integrable.of_bound (hX.const_mul a).exp.aestronglyMeasurable 1
      filter_upwards [hpos] with ω hw
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hw)
    have hneg (s : ℝ) : iteratedDeriv k lst s = (-1 : ℝ) ^ k * iteratedDeriv k (mgf X μ) (-s) :=
      iteratedDeriv_comp_neg ..
    let F := fun (s : ℝ) ω ↦ X ω ^ k * exp (-s * X ω)
    have he {s : ℝ} (hs : 0 < s) : (-1 : ℝ) ^ k * iteratedDeriv k lst s = ∫ ω, F s ω ∂μ := by
      rw [hneg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
        iteratedDeriv_mgf (hint (neg_lt_zero.mpr hs))]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [funext hneg]
      exact (((differentiableAt_iteratedDeriv_mgf (hint (neg_lt_zero.mpr hs)) k).comp s
        differentiableAt_id.neg).const_mul _)
    · have hf (s) : Measurable (F s) := by dsimp [F]; fun_prop
      have hh := approach (μ := μ) (l := 𝓝[>] 0) F (fun ω ↦ ENNReal.ofReal (X ω) ^ k) hf
      have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
      apply (hh ?_ ?_ ?_).congr' (hnear.mono fun s hs ↦
        congrArg (fun a : ℝ ↦ (a : EReal)) (he (show 0 < s from hs)).symm)
      · filter_upwards [hpos] with ω hω
        have hc : Continuous (fun s ↦ F s ω) := by dsimp [F]; fun_prop
        simpa [F, ENNReal.ofReal_pow (show 0 ≤ X ω from hω)] using
          ENNReal.tendsto_ofReal (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
      · filter_upwards [hnear] with s hs
        filter_upwards [hpos] with ω hω
        rw [← ENNReal.ofReal_pow hω]; apply ENNReal.ofReal_le_ofReal
        exact mul_le_of_le_one_right (pow_nonneg hω _) (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hs)) hω))
      · filter_upwards [hnear] with s hs
        exact ⟨integrable_pow_mul_exp_of_mem_interior_integrableExpSet
          (hint (neg_lt_zero.mpr hs)) k,
          hpos.mono fun ω hw ↦ mul_nonneg (pow_nonneg hw _) (exp_pos _).le⟩
  · intro μ ν _ _ X hX q z hq hz r
    have hi := integrable_pow_of_abs_le_one (μ := μ) hX hz
    have hj := integrable_pow_of_abs_le_one (μ := ν) hX hz
    simp only [pgf_def, integral_add_measure (hi.smul_measure (c := (q : ℝ≥0∞)) ENNReal.coe_ne_top)
      (hj.smul_measure (c := (r : ℝ≥0∞)) ENNReal.coe_ne_top), integral_smul_measure,
      ENNReal.coe_toReal, smul_eq_mul]

end WantedExt.Probability.QueueingTransformMomentsWanted
