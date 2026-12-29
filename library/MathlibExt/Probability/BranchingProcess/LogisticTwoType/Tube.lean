/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Generator

/-!
# Control of the total density up to a fixed time

For the two-type logistic chain in the scaling regime below, the probability of any
departure from a fixed neighborhood of unit total density by a bounded accelerated time
tends to zero. Use the fourth power of the deviation capped at one, so all overshoots
are covered. Its fast drift is strictly negative near but off the line of unit total
density. On the line the slow generator vanishes as well.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

/-- Two finite offspring measures and an initial probability law for each capacity, with
positive competition and limiting second moments, nonnegative mutation parameters, the
two offspring scaling conditions, and convergence of initial densities in distribution
to `(1 - w, w)` under the probability law `ρ`. -/
structure Regime where
  μp : ℕ → Measure ℕ
  μm : ℕ → Measure ℕ
  m : ℝ≥0
  θp : ℝ≥0
  θm : ℝ≥0
  sp : ℝ
  sm : ℝ
  vp : ℝ
  vm : ℝ
  ν : ℕ → Measure (ℕ × ℕ)
  ρ : Measure ℝ
  [finite_p : ∀ K, IsFiniteMeasure (μp K)]
  [finite_m : ∀ K, IsFiniteMeasure (μm K)]
  [prob_ν : ∀ K, IsProbabilityMeasure (ν K)]
  [prob_ρ : IsProbabilityMeasure ρ]
  hm : 0 < m
  hvp : 0 < vp
  hvm : 0 < vm
  hp : OffspringScaling μp m sp vp
  hn : OffspringScaling μm m sm vm
  initial : TendstoInDistribution densities atTop (fun w => (1 - w, w)) ν ρ

attribute [instance] Regime.finite_p Regime.finite_m Regime.prob_ν Regime.prob_ρ

/-- Count pairs whose total density differs from one by strictly less than `δ`. -/
def tube (K : ℕ) (δ : ℝ) : Set (ℕ × ℕ) :=
  {a | |(densities K a).1 + (densities K a).2 - 1| < δ}

variable {K : ℕ} {δ : ℝ} {a : ℕ × ℕ}

/-- For any natural `K` and pair of natural counts, both components of the density vector are
nonnegative. -/
lemma densities_nonneg (K : ℕ) (a : ℕ × ℕ) : 0 ≤ densities K a := by
  exact ⟨show (0 : ℝ) ≤ a.1 / (K : ℝ) by positivity, show (0 : ℝ) ≤ a.2 / (K : ℝ) by positivity⟩

private lemma densities_mem (hδ : δ ≤ 1 / 2) (ha : a ∈ tube K δ) :
    densities K a ∈ Set.Icc (0 : ℝ × ℝ) (2, 2) := by
  have h := (abs_lt.mp (show |(densities K a).1 + (densities K a).2 - 1| < δ from ha)).2
  obtain ⟨hp, hn⟩ := densities_nonneg K a
  change 0 ≤ (densities K a).1 at hp
  change 0 ≤ (densities K a).2 at hn
  exact ⟨densities_nonneg _ _, show (densities K a).1 ≤ 2 by linarith,
    show (densities K a).2 ≤ 2 by linarith⟩

/-- For any natural `K` and real `δ ≤ 1 / 2`, the set of count pairs whose total density differs
from one by strictly less than `δ` is finite. -/
lemma finite_tube (K : ℕ) (hδ : δ ≤ 1 / 2) : (tube K δ).Finite := by
  refine ((Set.finite_Iic (2 * K)).prod (Set.finite_Iic (2 * K))).subset fun a ha => ?_
  have hh := (densities_mem hδ ha).2
  have hk : 0 < (K : ℝ) := by
    by_contra! h
    have h0 : (K : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    simp [tube, densities, h0] at ha
    linarith
  constructor
  · have h := (div_le_iff₀ hk).mp hh.1
    change (a.1 : ℝ) ≤ 2 * K at h
    change a.1 ≤ 2 * K
    exact_mod_cast h
  · have h := (div_le_iff₀ hk).mp hh.2
    change (a.2 : ℝ) ≤ 2 * K at h
    change a.2 ≤ 2 * K
    exact_mod_cast h

/-- To prove an eventual assertion throughout tubes of radii at most one half, it suffices
to check it on sequences in those tubes with capacities diverging and densities converging. -/
lemma eventually_tube {r : ℕ → ℝ} (hr : ∀ K, r K ≤ 1 / 2) {p : ℕ → ℕ × ℕ → Prop}
    (h : ∀ (k : ℕ → ℕ) (a : ℕ → ℕ × ℕ) (x : ℝ × ℝ),
      Tendsto k atTop atTop → (∀ n, a n ∈ tube (k n) (r (k n))) →
      Tendsto (fun n => densities (k n) (a n)) atTop (𝓝 x) → ∀ᶠ n in atTop, p (k n) (a n)) :
    ∀ᶠ K in atTop, ∀ a ∈ tube K (r K), p K a := by
  by_contra hbad
  obtain ⟨k, hk, hb⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ K in atTop, ¬∀ a ∈ tube K (r K), p K a from not_eventually.mp hbad)
  push Not at hb
  choose a ha hna using hb
  obtain ⟨x, _, φ, hφ, hx⟩ := isCompact_Icc.tendsto_subseq
    (fun n => densities_mem (hr (k n)) (ha n))
  obtain ⟨n, hn⟩ := (h (k ∘ φ) (a ∘ φ) x (hk.tendsto_atTop.comp hφ.tendsto_atTop)
    (fun n => ha (φ n)) hx).exists
  exact hna (φ n) hn

private def penalty (x : ℝ × ℝ) := min 1 ((x.1 + x.2 - 1) ^ 4)

private lemma penalty_nonneg (x : ℝ × ℝ) : 0 ≤ penalty x := by
  unfold penalty
  positivity

private lemma penalty_le (x : ℝ × ℝ) : |penalty x| ≤ 1 :=
  (abs_of_nonneg (penalty_nonneg x)).trans_le (min_le_left _ _)

variable {x : ℝ × ℝ}

private lemma penalty_local (hx : |x.1 + x.2 - 1| < 1) :
    penalty =ᶠ[𝓝 x] fun z => (z.1 + z.2 - 1) ^ 4 := by
  have ht : Continuous fun z : ℝ × ℝ => |z.1 + z.2 - 1| := by fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  exact min_eq_right (by
    rw [← Even.pow_abs (by decide : Even 4)]
    exact pow_le_one₀ (abs_nonneg _) (le_of_lt hz))

private lemma penalty_first (hx : |x.1 + x.2 - 1| < 1) (v : ℝ × ℝ) :
    lineDeriv ℝ penalty x v = 4 * (x.1 + x.2 - 1) ^ 3 * (v.1 + v.2) := by
  rw [(penalty_local hx).lineDeriv_eq, lineDeriv]
  have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add x.1).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const v.2).const_add x.2)).sub_const 1
  simpa [Pi.pow_def] using (hd.pow 4).deriv

private lemma penalty_second (hx : x.1 + x.2 = 1) (v : ℝ × ℝ) :
    lineDeriv ℝ (fun z => lineDeriv ℝ penalty z v) x v = 0 := by
  have ht : Continuous fun z : ℝ × ℝ => |z.1 + z.2 - 1| := by fun_prop
  have he : (fun z => lineDeriv ℝ penalty z v) =ᶠ[𝓝 x]
      fun z => 4 * (z.1 + z.2 - 1) ^ 3 * (v.1 + v.2) := by
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (show |x.1 + x.2 - 1| < 1 by
      simp [hx]))] with z hz using penalty_first hz v
  rw [he.lineDeriv_eq, lineDeriv]
  have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add x.1).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const v.2).const_add x.2)).sub_const 1
  simpa [hx] using (((hd.pow 3).const_mul 4).mul_const (v.1 + v.2)).deriv

namespace Regime

variable (R : Regime)

/-- Rates of the two-type process in this regime at capacity `K`. -/
abbrev rates (K : ℕ) := rateMeasure (R.μp K) (R.μm K) R.m R.θp R.θm K

/-- Law of the initial state and jump inputs at capacity `K`. -/
abbrev inputs (K : ℕ) := law (R.rates K) (R.ν K)

/-- Generator of the limiting one-dimensional martingale problem in this regime. -/
abbrev generator := gillespieWrightFisherGenerator R.m R.sp R.sm R.vp R.vm R.θp R.θm

private lemma penalty_drift (hx : |x.1 + x.2 - 1| < 1) :
    fastDrift R.m penalty x = -(4 * R.m * (x.1 + x.2) * (x.1 + x.2 - 1) ^ 4) := by
  rw [fastDrift, penalty_first hx, penalty_first hx]
  ring

private lemma eventually_penalty (hd : δ ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ a ∈ tube K δ,
      jumpGenerator (R.rates K) K (penalty ∘ densities K) a ≤ ε := by
  refine eventually_tube (r := fun _ => δ) (fun _ => hd) fun k a x hk ha hy => ?_
  let y (n : ℕ) := densities (k n) (a n)
  let g (n : ℕ) := jumpGenerator (R.rates (k n)) (k n) (penalty ∘ densities (k n)) (a n)
  have ht : Tendsto (fun n => (y n).1 + (y n).2) atTop (𝓝 (x.1 + x.2)) :=
    hy.fst_nhds.add hy.snd_nhds
  have hx : |x.1 + x.2 - 1| < 1 :=
    lt_of_le_of_lt (le_of_tendsto (ht.sub_const 1).abs
      (.of_forall fun n => (show |(y n).1 + (y n).2 - 1| < δ from ha n).le)) (by linarith)
  have hf : ContDiffAt ℝ 2 penalty x :=
    (show ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (z.1 + z.2 - 1) ^ 4) x from by
      fun_prop).congr_of_eventuallyEq (penalty_local hx)
  have hg := tendsto_reducedGenerator R.hp R.hn R.θp R.θm hk hy penalty_le hf
  let b (z : ℝ × ℝ) := 4 * R.m * (z.1 + z.2) * (z.1 + z.2 - 1) ^ 4
  have hfast (n : ℕ) : fastDrift R.m penalty (y n) = -b (y n) :=
    R.penalty_drift ((show |(y n).1 + (y n).2 - 1| < δ from ha n).trans (by linarith))
  by_cases hx' : x.1 + x.2 = 1
  · simp only [slowGenerator, penalty_second hx', penalty_first hx, hx', sub_self] at hg
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul, add_zero, zero_div] at hg
    filter_upwards [hg.eventually (gt_mem_nhds hε)] with n hn
    have hz : 0 ≤ (k n : ℝ) * b (y n) := by
      unfold b y densities
      positivity
    change g n - (k n : ℝ) * fastDrift R.m penalty (y n) < ε at hn
    rw [hfast] at hn
    change g n ≤ ε
    linarith
  have hb : 0 < b x := by
    have hm : 0 < (R.m : ℝ) := R.hm
    have hx0 : 0 < x.1 + x.2 := by linarith [(abs_lt.mp hx).1]
    exact mul_pos (by positivity) (Even.pow_pos (by decide : Even 4) (sub_ne_zero.mpr hx'))
  have ht' : Tendsto (fun n => b (y n)) atTop (𝓝 (b x)) :=
    (ht.const_mul _).mul ((ht.sub_const 1).pow 4)
  have hr := hg.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    (hr.sub ht').eventually (gt_mem_nhds (sub_neg.mpr hb))] with n hn h
  have hK : 0 < (k n : ℝ) := Nat.cast_pos.mpr hn
  change (g n - k n * fastDrift R.m penalty (y n)) / k n - b (y n) < 0 at h
  rw [hfast, sub_neg, div_lt_iff₀ hK] at h
  change g n ≤ ε
  linarith

private lemma initial_penalty :
    Tendsto (fun K => ∫ a, penalty (densities K a) ∂R.ν K) atTop (𝓝 0) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup penalty
    (by unfold penalty; fun_prop) 1 (fun x => by rw [Real.norm_eq_abs]; exact penalty_le x)
  have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    R.initial.forall_aemeasurable R.initial.aemeasurable_limit).mp R.initial f
  have hz (w : ℝ) : f (1 - w, w) = 0 := by
    change penalty _ = 0
    simp [penalty]
  simp only [hz, integral_zero] at h
  exact h

/-- In the scaling regime, for each fixed positive radius at most one half and nonnegative
time, the probability of an exit from the tube by that accelerated time tends to zero. -/
theorem tendsto_exit (hδ : 0 < δ) (hd : δ ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K => (R.inputs K).real (exitBy (R.rates K) K (tube K δ) t)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let c := ε * δ ^ 4 / (t + 1)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop 0, R.eventually_penalty hd hc,
    R.initial_penalty.eventually (gt_mem_nhds hc)] with K hk hg hi
  have hh := exitBy_le (κ := R.rates K) (K := (K : ℝ)) (f := penalty ∘ densities K)
    (fun x => inferInstance) (Nat.cast_pos.mpr hk) (finite_tube K hd) (R.ν K)
    (B := 1) (fun a => by rw [Real.norm_eq_abs]; exact penalty_le _)
    (fun _ => penalty_nonneg _) (b := δ ^ 4) (by
      intro a ha
      apply le_min (pow_le_one₀ hδ.le (by linarith))
      conv_rhs => rw [← Even.pow_abs (by decide : Even 4)]
      exact pow_le_pow_left₀ hδ.le (le_of_not_gt ha) _) hc.le hg ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hδ.le 4)
  refine hh.trans_lt ?_
  have heq : ε * δ ^ 4 = c * (t + 1) := (div_mul_cancel₀ _ (by positivity : t + 1 ≠ 0)).symm
  rw [heq]
  change (∫ a, penalty (densities K a) ∂R.ν K) < c at hi
  simp only [Function.comp_apply]
  linarith

end Regime

end

end MathlibExt.Probability.LogisticBranching
