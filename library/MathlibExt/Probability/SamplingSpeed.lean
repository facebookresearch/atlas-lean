/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Order.IntermediateValue

/-!
# The speed needed to sample a law on the line

A real probability law can be sampled by a Lipschitz function of a uniform point of the unit
interval exactly when each interval between occupied tails has enough mass for a crossing at
that speed. Its monotone quantile on the open unit interval achieves every feasible Lipschitz
bound, even if the alternative sampler is not monotone. For two laws with a common speed bound,
a uniform cdf discrepancy strictly below one controls the discrepancy of their quantiles at
all interior levels, with the same speed as multiplier. For a target law on two points we compute
the exact cdf tolerance needed at each speed, allowing both endpoints and constant samplers.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace MathlibExt.SamplingSpeed

private noncomputable abbrev source := (volume : Measure ℝ).restrict (Icc 0 1)

private lemma quantile_law (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) : μ s = volume (cdfQuantile μ ⁻¹' s ∩ Ioo 0 1) := by
  conv_lhs => rw [← map_cdfQuantile_restrict_Icc μ,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 1) (μ := volume)),
    Measure.map_apply (measurable_cdfQuantile μ) hs,
    Measure.restrict_apply (hs.preimage (measurable_cdfQuantile μ))]

private abbrev MassTest (μ : Measure ℝ) (K : ℝ≥0) := ∀ a b : ℝ, a < b →
  0 < μ (Iic a) → 0 < μ (Ici b) → b-a ≤ K * μ.real (Ioo a b)

private lemma test_of_sampler {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f)
    (law : source.map f = μ) : MassTest μ K := by
  intro a b hab ha hb
  have mass {s : Set ℝ} (hs : MeasurableSet s) : μ s = volume (f ⁻¹' s ∩ Icc 0 1) := by
    rw [← law, Measure.map_apply hf.continuous.measurable hs, Measure.restrict_apply
      (hs.preimage hf.continuous.measurable)]
  rw [mass measurableSet_Iic] at ha; rw [mass measurableSet_Ici] at hb
  obtain ⟨u, fu, ut⟩ := nonempty_of_measure_ne_zero ha.ne'
  obtain ⟨v, fv, vt⟩ := nonempty_of_measure_ne_zero hb.ne'
  let s := f ⁻¹' Ioo a b ∩ Icc 0 1
  have covers : Ioo a b ⊆ f '' s := by
    intro z hz
    obtain ⟨x, hx, eq⟩ := isPreconnected_Icc.intermediate_value ut vt hf.continuous.continuousOn
      (show z ∈ Icc (f u) (f v) from ⟨fu.trans hz.1.le, hz.2.le.trans fv⟩)
    exact ⟨x, ⟨show f x ∈ Ioo a b from eq.symm ▸ hz, hx⟩, eq⟩
  have H := hf.hausdorffMeasure_image_le (d := 1) zero_le_one s
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at H
  have hvol := (measure_mono covers).trans H
  rw [Real.volume_Ioo, ← show μ (Ioo a b) = volume s from mass measurableSet_Ioo] at hvol
  simpa [ENNReal.toReal_mul, measureReal_def] using
    (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp hvol

private lemma quantile_of_test (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℝ≥0}
    (H : MassTest μ K) : LipschitzOnWith K (cdfQuantile μ) (Ioo 0 1) := by
  let Q := cdfQuantile μ
  have mono : MonotoneOn Q (Ioo 0 1) := cdfQuantile_monoOn μ
  apply LipschitzOnWith.of_le_add_mul; intro v hv u hu
  by_cases hq : Q u < Q v
  · have uv : u < v := lt_of_not_ge fun h ↦ hq.not_ge (mono hv hu h)
    have left : 0 < μ (Iic (Q u)) := by
      rw [quantile_law μ measurableSet_Iic]
      refine lt_of_lt_of_le (show 0 < volume (Ioo 0 u) by rw [Real.volume_Ioo]; simp [hu.1])
        (measure_mono fun t ht ↦ ?_)
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hu.2⟩
      exact ⟨mono ht' hu ht.2.le, ht'⟩
    have right : 0 < μ (Ici (Q v)) := by
      rw [quantile_law μ measurableSet_Ici]
      refine lt_of_lt_of_le (show 0 < volume (Ioo v 1) by rw [Real.volume_Ioo]; positivity [hv.2])
        (measure_mono fun t ht ↦ ?_)
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hv.1.trans ht.1, ht.2⟩
      exact ⟨mono hv ht' ht.1.le, ht'⟩
    have mass : μ.real (Ioo (Q u) (Q v)) ≤ v - u := by
      rw [measureReal_def, quantile_law μ measurableSet_Ioo, ← Real.volume_real_Ioo_of_le uv.le]
      apply measureReal_mono _ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rintro t ⟨ht, ti⟩
      exact ⟨lt_of_not_ge fun h ↦ ht.1.not_ge (mono ti hu h),
        lt_of_not_ge fun h ↦ ht.2.not_ge (mono hv ti h)⟩
    have h := (H _ _ hq left right).trans (mul_le_mul_of_nonneg_left mass K.2)
    change Q v ≤ Q u + (K : ℝ) * dist v u; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr uv.le)]
    linarith
  · exact (le_of_not_gt hq).trans (le_add_of_nonneg_right (mul_nonneg K.2 dist_nonneg))

/-- **Characterizing the Lipschitz speed of real samplers by interval masses.**
Let $\mu$ be a probability measure on the real line and $K\ge0$. Some $K$-Lipschitz function
maps a uniform point of $[0,1]$ to a variable of law $\mu$ exactly when, for every $a<b$ with
positive mass in both $(-\infty,a]$ and $[b,\infty)$, one has $b-a\le K\mu((a,b))$.
These are also precisely the speed bounds for the quantile on $(0,1)$. Mass at $a$ or $b$
does not count toward the cost of crossing the open interval. The sampler may be defined on
the whole real line; its values outside the unit interval do not affect the law.

Source: proved here. -/
theorem sampler_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℝ≥0) :
    ((∃ f : ℝ → ℝ, LipschitzWith K f ∧ (volume.restrict (Icc 0 1)).map f = μ) ↔
      ∀ a b : ℝ, a < b → 0 < μ (Iic a) → 0 < μ (Ici b) → b-a ≤ K * μ.real (Ioo a b)) ∧
    ((∃ f : ℝ → ℝ, LipschitzWith K f ∧ (volume.restrict (Icc 0 1)).map f = μ) ↔
      LipschitzOnWith K (cdfQuantile μ) (Ioo 0 1)) := by
  have make (q : LipschitzOnWith K (cdfQuantile μ) (Ioo 0 1)) : ∃ f : ℝ → ℝ,
      LipschitzWith K f ∧ source.map f = μ := by
    obtain ⟨f, hf, eq⟩ := q.extend_real
    refine ⟨f, hf, (Measure.map_congr ?_).trans (map_cdfQuantile_restrict_Icc μ)⟩
    change ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = cdfQuantile μ x
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 1) (μ := volume))]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with x hx; exact (eq hx).symm
  exact ⟨⟨fun ⟨_, hf, h⟩ ↦ test_of_sampler hf h, fun h ↦ make (quantile_of_test μ h)⟩,
    ⟨fun ⟨_, hf, h⟩ ↦ quantile_of_test μ (test_of_sampler hf h), make⟩⟩

private lemma compare (μ ν : Measure ℝ) {K : ℝ≥0} {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hm : LipschitzOnWith K (cdfQuantile μ) (Ioo 0 1))
    (hn : LipschitzOnWith K (cdfQuantile ν) (Ioo 0 1))
    (gap : ∀ x, cdf ν x - cdf μ x ≤ d) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile μ u - cdfQuantile ν u ≤ K*d := by
  obtain ⟨t, ht, tu, tv, hp⟩ : ∃ t, t ∈ Ioo (0 : ℝ) 1 ∧ t ≤ u ∧ u ≤ t+d ∧ t+d < 1 := by
    rcases hd.eq_or_lt with rfl | h
    · exact ⟨u, hu, le_rfl, by simp, by simpa using hu.2⟩
    obtain ⟨t, lo, hi⟩ := exists_between (show max 0 (u-d) < min u (1-d) from
      max_lt (lt_min hu.1 (by linarith)) (lt_min (by linarith) (by linarith [hu.2])))
    have l := max_lt_iff.mp lo; have r := lt_min_iff.mp hi
    exact ⟨t, ⟨l.1, r.1.trans hu.2⟩, r.1.le, by linarith, by linarith⟩
  have ht' : t+d ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], hp⟩
  have mid : cdfQuantile μ t ≤ cdfQuantile ν (t+d) := (cdfQuantile_le_iff μ ht).mpr
    (by linarith [cdfQuantile_mem ν ht', gap (cdfQuantile ν (t+d))])
  have first := hm.dist_le_mul u hu t ht
  have last := hn.dist_le_mul (t+d) ht' u hu
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr tu)] at first
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr tv)] at last
  linarith [(le_abs_self _).trans first, (le_abs_self _).trans last]

/-- **A cdf error below one controls all quantiles at the optimal speed scale.**
Let $F,G$ be the probability cdfs associated to two measures on the real line. They are
nondecreasing and right-continuous, with limits $0$ and $1$ at the two ends of the line; for a
probability law its cdf is its mass on $(-\infty,x]$ as a function of $x$. For $0<u<1$, write
$Q_F(u)=\inf\{x:u\le F(x)\}$, and define $Q_G$ likewise. If both quantiles are $K$-Lipschitz
on $(0,1)$ and $|F(x)-G(x)|\le d$ everywhere for $0\le d<1$, then
$|Q_F(u)-Q_G(u)|\le Kd$ for every $0<u<1$.

Source: proved here. -/
theorem quantile_gap_le (μ ν : Measure ℝ)
    {K : ℝ≥0} {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hm : LipschitzOnWith K (cdfQuantile μ) (Ioo 0 1))
    (hn : LipschitzOnWith K (cdfQuantile ν) (Ioo 0 1))
    (gap : ∀ x, |cdf μ x - cdf ν x| ≤ d) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |cdfQuantile μ u - cdfQuantile ν u| ≤ K*d := by
  exact abs_le.mpr ⟨by linarith [compare ν μ hd hd' hn hm (fun x ↦ (abs_le.mp (gap x)).2) hu],
    compare μ ν hd hd' hm hn (fun x ↦ by linarith [(abs_le.mp (gap x)).1]) hu⟩

private instance instIsProbabilityMeasureSource : IsProbabilityMeasure source :=
  ⟨by simp [source, Real.volume_Icc]⟩

private lemma sampler_cdf {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    cdf (source.map f) x = volume.real (f ⁻¹' Iic x ∩ Icc 0 1) := by
  let _ := (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure source)
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hf.measurable measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hf.measurable), measureReal_def]

private noncomputable abbrev twoCDF (a b p x : ℝ) := if x < a then 0 else if x < b then p else 1

/-- **Exact cdf error thresholds for speed-limited approximation of a two-point law.**
Let $a<b$, $0\le p\le1$, and put masses $p$ and $1-p$ at $a$ and $b$ respectively. For $K,d\ge0$,
there exists a $K$-Lipschitz real sampler whose output law, for uniform input on $[0,1]$, has
cdf error at most $d$ everywhere exactly when $d\ge p$, $d\ge1-p$, or $2Kd\ge b-a$.
The bounds are inclusive, including when $K=0$.

Source: proved here. -/
theorem two_point_threshold {a b p d : ℝ} (hab : a < b) (hp : p ∈ Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (K : ℝ≥0) : (∃ f : ℝ → ℝ, LipschitzWith K f ∧ ∀ x : ℝ,
      |cdf ((volume.restrict (Icc (0 : ℝ) 1)).map f) x -
        (if x < a then 0 else if x < b then p else 1)| ≤ d) ↔
      p ≤ d ∨ 1-p ≤ d ∨ b-a ≤ 2*K*d := by
  constructor
  · rintro ⟨f, hf, gap⟩
    by_cases h : p ≤ d
    · exact Or.inl h
    by_cases h' : 1-p ≤ d
    · exact Or.inr (Or.inl h')
    right; right; let ν := source.map f
    let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
      hf.continuous.measurable.aemeasurable).mpr (inferInstance : IsProbabilityMeasure source)
    have q := (sampler_iff ν K).2.mp ⟨f, hf, rfl⟩
    have hl : p-d ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hp.2]⟩
    have hr : p+d ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ql : cdfQuantile ν (p-d) ≤ a := (cdfQuantile_le_iff ν hl).mpr (by
      have H := (abs_le.mp (gap a)).1; simp only [lt_irrefl, ite_false, hab, ite_true] at H
      change p-d ≤ cdf (source.map f) a; linarith)
    have qr : b ≤ cdfQuantile ν (p+d) := by
      have hc := (q.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hr))
      apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (p+d))))
      filter_upwards [Ioo_mem_nhdsGT hr.2] with t ht
      have ti : t ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
      by_contra! bad
      let x := cdfQuantile ν t
      have v : t ≤ cdf ν x := cdfQuantile_mem ν ti
      have bound := (abs_le.mp (gap x)).2
      change cdf ν x - (if x < a then 0 else if x < b then p else 1) ≤ d at bound
      rw [ite_eq_left (show x < b from bad)] at bound
      split_ifs at bound <;> linarith [ht.1, hp.1]
    have diff := q.dist_le_mul (p+d) hr (p-d) hl
    simp only [Real.dist_eq, abs_of_nonneg (show 0 ≤ p+d-(p-d) by linarith)] at diff
    nlinarith [(le_abs_self _).trans diff]
  · intro budget
    have point (c : ℝ) x : cdf (source.map (fun _ : ℝ ↦ c)) x = if c ≤ x then 1 else 0 := by
      rw [sampler_cdf continuous_const]; by_cases h : c ≤ x <;>
        simp [h, Real.volume_real_Icc, Set.preimage, mem_Iic]
    rcases budget with low | high | speed
    · refine ⟨fun _ ↦ b, (LipschitzWith.const b).weaken (bot_le : 0 ≤ K), fun x ↦ ?_⟩
      rw [point]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2]
    · refine ⟨fun _ ↦ a, (LipschitzWith.const a).weaken (bot_le : 0 ≤ K), fun x ↦ ?_⟩
      rw [point]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2]
    · let f (t : ℝ) := min b (max a (a + K*(t-(p-d))))
      have aff : LipschitzWith K (fun t : ℝ ↦ a + K*(t-(p-d))) := by
        apply LipschitzWith.of_dist_le_mul; intro x y
        simp only [Real.dist_eq]; rw [show a+K*(x-(p-d))-(a+K*(y-(p-d))) = (K:ℝ)*(x-y) by ring,
          abs_mul]; simp
      have hf : LipschitzWith K f := (aff.const_max a).const_min b
      refine ⟨f, hf, fun x ↦ ?_⟩
      rw [sampler_cdf hf.continuous]; let s := f ⁻¹' Iic x ∩ Icc 0 1
      have lower t : a ≤ f t := le_min hab.le (le_max_left ..)
      have upper t : f t ≤ b := min_le_left ..
      change |volume.real s - twoCDF a b p x| ≤ d
      by_cases xl : x < a
      · have empty : s = ∅ := eq_empty_of_forall_notMem fun t ht ↦ xl.not_ge ((lower t).trans ht.1)
        simpa [empty, twoCDF, xl] using hd
      by_cases xb : x < b
      · simp only [twoCDF, xl, ite_false, xb, ite_true, abs_le]
        have lo : p-d ≤ volume.real s := by
          by_cases l : p-d ≤ 0
          · exact l.trans measureReal_nonneg
          have sub : Icc 0 (p-d) ⊆ s := by
            intro t ht; refine ⟨?_, ht.1, by linarith [ht.2, hp.2]⟩
            have hm : (K : ℝ) * (t - (p-d)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos K.2
              (sub_nonpos.mpr ht.2)
            have hval : f t ≤ a := (min_le_right ..).trans (max_le le_rfl (by linarith))
            exact hval.trans (le_of_not_gt xl)
          have finite : volume s ≠ ∞ := measure_ne_top_of_subset inter_subset_right
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          simpa [Real.volume_real_Icc, max_eq_left (le_of_not_ge l)] using
            measureReal_mono sub finite
        have hi : volume.real s ≤ p+d := by
          have sub : s ⊆ Icc 0 (p+d) := by
            rintro t ⟨fx, ht⟩; refine ⟨ht.1, ?_⟩; by_contra! tooLate
            have hval : b ≤ f t := le_min le_rfl (le_trans (by
              nlinarith [mul_nonneg K.2 (sub_nonneg.mpr tooLate.le)]) (le_max_right ..))
            exact xb.not_ge (hval.trans fx)
          have H := measureReal_mono (μ := volume) sub
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          simpa [Real.volume_real_Icc, max_eq_left (add_nonneg hp.1 hd)] using H
        exact ⟨by linarith, by linarith⟩
      · have full : s = Icc 0 1 := inter_eq_right.mpr fun t _ ↦ (upper t).trans (le_of_not_gt xb)
        simpa [full, twoCDF, xl, xb, Real.volume_real_Icc] using hd

end MathlibExt.SamplingSpeed
