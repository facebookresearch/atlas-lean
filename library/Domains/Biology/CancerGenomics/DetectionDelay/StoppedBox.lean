/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.StopIntegral
public import Domains.Biology.CancerGenomics.DetectionDelay.Exit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping at the sides of a finite cylinder

Use the stopped test identity on smaller rectangles. Only the field and its generator
are needed to pass to the limit as the rectangles approach the sides and terminal
time. In particular the partial derivatives need not extend to those faces.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ} {X : Ω → ℝ → ℝ} {a T l r x σ : ℝ} {u g b : ℝ → ℝ → ℝ}

/-- A test `u` and generator `g` continuous on `[a,T] × [l,r]`, with a classical
test field giving the generator on every inner rectangle `[a,S] × [p,q]` where
`a < S < T` and `l < p < q < r`. -/
structure BoxTest (a T l r σ : ℝ) (b u g : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn (Function.uncurry u) (Icc a T ×ˢ Icc l r)
  generator : ContinuousOn (Function.uncurry g) (Icc a T ×ˢ Icc l r)
  inner : ∀ S ∈ Ioo a T, ∀ p q, l < p → p < q → q < r →
    ∃ ut ux uxx, TestField a S p q u ut ux uxx ∧
      ∀ s ∈ Icc a S, ∀ y ∈ Icc p q,
        ut s y + ux s y * b s y + σ ^ 2 / 2 * uxx s y = g s y

/-- A family of continuous paths driven from `a` through `T` by `σ W` and drift `b`,
adapted on this interval and with common starting value `x`. -/
structure BoxPaths (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (a T σ x : ℝ) (b : ℝ → ℝ → ℝ) (X : Ω → ℝ → ℝ) : Prop where
  driven : ∀ ω, Driven T.toNNReal a σ (X ω) (fun s => W s.toNNReal ω) (fun s => b s (X ω s))
  adapted : ∀ s ∈ Icc a T, Measurable[F s.toNNReal] (fun ω => X ω s)
  start : ∀ ω, X ω a = x

/-- Terminal test value less the accumulated generator through time `s` along `Y`. -/
def payoff (u g : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (a s : ℝ) :=
  u s (Y s) - ∫ t in a..s, g t (Y t)

private theorem payoff_bound (hu : BoxTest a T l r σ b u g) (ha : a < T) (hx : x ∈ Ioo l r)
    (hX : BoxPaths F W a T σ x b X) :
    ∃ M, ∀ ω, ∀ s ∈ Icc a (exitAt (X ω) a T l r), |payoff u g (X ω) a s| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu.value
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu.generator
  refine ⟨C + max L 0 * (T - a), ?_⟩
  intro ω s hs
  have hm (t) (ht : t ∈ Icc a (exitAt (X ω) a T l r)) :
      (t, X ω t) ∈ Icc a T ×ˢ Icc l r := by
    have hy : X ω a ∈ Ioo l r := (hX.start ω).symm ▸ hx
    exact ⟨⟨ht.1, ht.2.trans (exitAt_mem ha.le _ _ _).2⟩,
      through_exit (hX.driven ω).path ha hy ht⟩
  apply (abs_sub ..).trans
  refine add_le_add ((Real.norm_eq_abs _).symm.le.trans (hC _ (hm s hs))) ?_
  rw [← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := max L 0) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [(hm s hs).1.2]) (le_max_right ..)
  · rw [uIoc_of_le hs.1]
    exact fun t ht => (hL _ (hm t ⟨ht.1.le, ht.2.trans hs.2⟩)).trans (le_max_left ..)

private theorem payoff_continuous (hu : BoxTest a T l r σ b u g) (ha : a < T)
    (hx : x ∈ Ioo l r) (hX : BoxPaths F W a T σ x b X) (ω : Ω) :
    ContinuousOn (payoff u g (X ω) a) (Icc a (exitAt (X ω) a T l r)) := by
  have h := (hX.driven ω).path
  have hstart : X ω a ∈ Ioo l r := (hX.start ω).symm ▸ hx
  have he := exitAt_mem ha.le (X ω) l r
  have hm : MapsTo (fun s => (s, X ω s)) (Icc a (exitAt (X ω) a T l r)) (Icc a T ×ˢ Icc l r) :=
    fun _ hs => ⟨⟨hs.1, hs.2.trans he.2⟩, through_exit h ha hstart hs⟩
  have hc : ContinuousOn (fun s => (s, X ω s)) (Icc a (exitAt (X ω) a T l r)) :=
    (continuous_id.prodMk h).continuousOn
  have hg : ContinuousOn (fun t => g t (X ω t)) (Icc a (exitAt (X ω) a T l r)) :=
    hu.generator.comp hc hm
  have hi := intervalIntegral.continuousOn_primitive_interval'
    (hg.intervalIntegrable_of_Icc (μ := volume) he.1) left_mem_uIcc
  rw [uIcc_of_le he.1] at hi
  exact (hu.value.comp hc hm).sub hi

private theorem inner_identity [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hu : BoxTest a T l r σ b u g) (hX : BoxPaths F W a T σ x b X) (ha : 0 ≤ a)
    {p q S : ℝ} (hl : l < p) (hp : p < x) (hq : x < q) (hr : q < r) (hs : S ∈ Ioo a T) :
    Integrable (fun ω => payoff u g (X ω) a (exitAt (X ω) a S p q)) P ∧
      (∫ ω, payoff u g (X ω) a (exitAt (X ω) a S p q) ∂P) = u a x := by
  let τ (ω) := exitAt (X ω) a S p q
  let U := (S + T) / 2
  let v := (l + p) / 2
  let w := (q + r) / 2
  have hSU : S < U := by unfold U; linarith [hs.2]
  have hUT : U < T := by unfold U; linarith [hs.2]
  have hU := hs.1.trans hSU
  have hv : v < p := by unfold v; linarith
  have hw : q < w := by unfold w; linarith
  obtain ⟨ut, ux, uxx, htest, hgen⟩ := hu.inner U ⟨hU, hUT⟩ v w (by unfold v; linarith)
    (by linarith) (by unfold w; linarith)
  have hT := hs.1.trans hs.2
  have h₀ := ha.trans hU.le
  have hc (ω) := (hX.driven ω).path
  have hτ (ω) : τ ω ∈ Icc a U :=
    Icc_subset_Icc le_rfl hSU.le (exitAt_mem hs.1.le _ _ _)
  have hi (ω) (s) (h : s ∈ Icc a (τ ω)) : X ω s ∈ Ioo v w := by
    have hy : X ω a ∈ Ioo p q := by rw [hX.start]; exact ⟨hp, hq⟩
    have hh := through_exit (hc ω) hs.1 hy h
    exact ⟨hv.trans_le hh.1, hh.2.trans_lt hw⟩
  have he (ω) : balance u ut ux uxx (X ω) (fun s => b s (X ω s)) σ a (τ ω) =
      payoff u g (X ω) a (τ ω) - u a x := by
    have eq : (∫ s in a..τ ω, ut s (X ω s) + ux s (X ω s) * b s (X ω s) +
        σ ^ 2 / 2 * uxx s (X ω s)) = ∫ s in a..τ ω, g s (X ω s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (hτ ω).1]
      exact fun s h => hgen s ⟨h.1, h.2.trans (hτ ω).2⟩ _ (mem_Icc_of_Ioo (hi ω s h))
    rw [balance, payoff, eq, hX.start]
    ring
  obtain ⟨M, hM⟩ := payoff_bound hu hT ⟨hl.trans hp, hq.trans hr⟩ hX
  have hbound (ω) : |balance u ut ux uxx (X ω) (fun s => b s (X ω s)) σ a (τ ω)| ≤
      M + |u a x| := by
    rw [he]
    exact (abs_sub ..).trans (add_le_add
      (hM ω _ ⟨(hτ ω).1, exitAt_mono (hc ω) hs.1.le hs.2.le hl.le hr.le⟩) le_rfl)
  have hdrive (ω) : Driven U.toNNReal a σ (X ω) (fun s => W s.toNNReal ω)
      (fun s => b s (X ω s)) := by
    have hh := hX.driven ω
    have sub := NNReal.coe_le_coe.mpr (Real.toNNReal_mono hUT.le)
    exact ⟨hh.path, hh.noise, hh.drift, fun _ hs _ ht => hh.increment _
      ⟨hs.1, hs.2.trans sub⟩ _ ⟨ht.1, ht.2.trans sub⟩⟩
  have hlive (s) (hst : s ∈ Icc a U) : MeasurableSet[F s.toNNReal] {ω | s < τ ω} := by
    rcases le_or_gt s S with h|h
    · exact exitAt_live hc (fun s hs' => hX.adapted s ⟨hs'.1, hs'.2.trans hs.2.le⟩) p q ⟨hst.1, h⟩
    · have he' : {ω | s < τ ω} = ∅ := by
        ext ω
        exact iff_of_false (not_lt.mpr ((exitAt_mem hs.1.le _ _ _).2.trans h.le)) (notMem_empty _)
      rw [he']
      exact @MeasurableSet.empty Ω (F s.toNNReal)
  have htest' : TestField a (U.toNNReal : ℝ) v w u ut ux uxx := by rwa [Real.coe_toNNReal _ h₀]
  have hs0 := stopped_mean_zero hW hWF hInd (τ := τ) (Y := X) (B := fun ω s => b s (X ω s))
    htest' ha (by rwa [Real.coe_toNNReal _ h₀]) (by rwa [Real.coe_toNNReal _ h₀])
    (by rw [Real.coe_toNNReal _ h₀]; exact fun s h => hX.adapted s ⟨h.1, h.2.trans hUT.le⟩)
    hdrive hi hbound
  simp_rw [he] at hs0
  have hpint : Integrable (fun ω => payoff u g (X ω) a (τ ω)) P := by
    apply (hs0.1.add (integrable_const (u a x))).congr
    exact ae_of_all _ fun ω => sub_add_cancel (payoff u g (X ω) a (τ ω)) (u a x)
  refine ⟨hpint, ?_⟩
  have hi' := hs0.2
  rw [integral_sub hpint (integrable_const _), integral_const, probReal_univ, one_smul] at hi'
  exact sub_eq_zero.mp hi'

/-- For adapted `BoxPaths`, the terminal test value less the accumulated generator
until the first exit from `(l,r)` or time `T` is integrable with expectation equal
to the initial test value. The test and
its generator extend continuously to the closed box; the test derivatives are required
only on inner rectangles. The driver has pre-Brownian law, is adapted, and its increments
are independent of the past. The paths start at `x ∈ (l,r)` at `0 ≤ a < T`. -/
theorem BoxTest.stopped [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hu : BoxTest a T l r σ b u g) (hX : BoxPaths F W a T σ x b X)
    (ha : 0 ≤ a) (haT : a < T) (hx : x ∈ Ioo l r) :
    Integrable (fun ω => payoff u g (X ω) a (exitAt (X ω) a T l r)) P ∧
      (∫ ω, payoff u g (X ω) a (exitAt (X ω) a T l r) ∂P) = u a x := by
  let d := min (min (x - l) (r - x)) (T - a) / 2
  have hd : 0 < d := half_pos (lt_min (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    (sub_pos.mpr haT))
  let e (n : ℕ) := d * (1 / ((n : ℝ) + 1))
  have he (n) : 0 < e n ∧ e n ≤ d := by
    refine ⟨by unfold e; positivity, mul_le_of_le_one_right hd.le ?_⟩
    exact div_le_one_of_le₀ (by simp) (by positivity)
  have lim : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d
  let p := fun n => l + e n
  let q := fun n => r - e n
  let S := fun n => T - e n
  have hbox (n) : l < p n ∧ p n < x ∧ x < q n ∧ q n < r ∧ S n ∈ Ioo a T := by
    have hi : 2 * d ≤ min (min (x - l) (r - x)) (T - a) := by unfold d; linarith
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (show (2 * d ≤ x - l ∧ 2 * d ≤ r - x) ∧ 2 * d ≤ T - a by
      simpa only [le_min_iff] using hi)
    unfold p q S
    exact ⟨by linarith [(he n).1], by linarith [(he n).2], by linarith [(he n).2],
      by linarith [(he n).1], by linarith [(he n).2], by linarith [(he n).1]⟩
  let τ := fun n ω => exitAt (X ω) a (S n) (p n) (q n)
  let t := fun ω => exitAt (X ω) a T l r
  let Z := fun n ω => payoff u g (X ω) a (τ n ω)
  let Y := fun ω => payoff u g (X ω) a (t ω)
  have hτ (n) (ω) : τ n ω ∈ Icc a (t ω) := by
    obtain ⟨hp, _, _, hq, hs⟩ := hbox n
    exact ⟨(exitAt_mem hs.1.le _ _ _).1,
      exitAt_mono (hX.driven ω).path hs.1.le hs.2.le hp.le hq.le⟩
  have hlim (ω) : Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω)) := by
    have ht : Tendsto (fun n => τ n ω) atTop (𝓝 (t ω)) := by
      apply exitAt_tendsto (hX.driven ω).path haT (by rw [hX.start]; exact hx)
        (show Tendsto p atTop (𝓝 l) by simpa using lim.const_add l)
        (show Tendsto q atTop (𝓝 r) by simpa using lim.const_sub r)
        (show Tendsto S atTop (𝓝 T) by simpa using lim.const_sub T)
      filter_upwards with n
      obtain ⟨hp, _, _, hq, hs⟩ := hbox n
      exact ⟨hs.1.le, hs.2.le, hp.le, hq.le⟩
    exact (payoff_continuous hu haT hx hX ω (t ω)
      ⟨(exitAt_mem haT.le _ _ _).1, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => hτ n ω⟩)
  have hi (n) : Integrable (Z n) P ∧ (∫ ω, Z n ω ∂P) = u a x := by
    obtain ⟨hp, hp', hq', hq, hs⟩ := hbox n
    exact inner_identity hW hWF hInd hu hX ha hp hp' hq' hq hs
  obtain ⟨M, hM⟩ := payoff_bound hu haT hx hX
  have hb (n) : ∀ᵐ ω ∂P, ‖Z n ω‖ ≤ M :=
    ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hM ω _ (hτ n ω))
  have hm (n) := (hi n).1.aestronglyMeasurable
  have hY := aestronglyMeasurable_of_tendsto_ae atTop hm (ae_of_all P hlim)
  refine ⟨Integrable.of_bound hY M (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans
    (hM ω _ ⟨(exitAt_mem haT.le _ _ _).1, le_rfl⟩)), ?_⟩
  have hh := tendsto_integral_of_dominated_convergence (fun _ => M) hm (integrable_const _) hb
    (ae_of_all P hlim)
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr fun n => (hi n).2.symm)

end

end Domains.Biology.CancerGenomics.DetectionDelay
