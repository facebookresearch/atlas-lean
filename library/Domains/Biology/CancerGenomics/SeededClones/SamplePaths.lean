/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.SeedingMeasure
public import Mathlib.Topology.Order.Cadlag

/-!
# Sample paths of a seeded population

Suppose the seeding intensity is nonnegative and right-continuous on `[0, ∞)` and has finite
left limits at every positive time. For any birth and death rates `b, d ≥ 0`, almost surely the
seeded population is right-continuous at every nonnegative time and has a finite left limit at
every positive time.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open MathlibExt.Analysis.WeightedPrimitive ProbabilityTheory.PoissonFutureReward

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open MathlibExt.Probability.Process.EventJumpHold
open MeasureTheory ProbabilityTheory Set Filter Topology Real Finset
open scoped NNReal ENNReal

/-- The exponential gap law at rate one is a probability measure. -/
local instance expProbForPaths : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos

/-- The cumulative-clock arrival epochs go to infinity almost surely. -/
lemma ae_locally_finite (b d : ℝ≥0) : ∀ᵐ w ∂seedInputMeasure b d,
    Tendsto (fun k => epoch k w.1) atTop atTop := by
  let P := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let X (k : ℕ) (e : ℕ → ℝ) := e k
  have hX (k : ℕ) : HasLaw (X k) (expMeasure 1) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) k).hasLaw
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ (v : ℝ) => v) fun _ => measurable_id
  have hn : (∫ e, X 0 e ∂P) = 1 := ((hX 0).integral_comp (f := id) aestronglyMeasurable_id).trans
    (by simpa using integral_id_expMeasure (r := 1) one_pos)
  have h := strong_law_ae_real X ((hX 0).integrable_comp (integrable_id_expMeasure one_pos))
    (fun _ _ hij => hi.indepFun hij) (fun k => (hX k).identDistrib (hX 0))
  let Q := Measure.infinitePi fun _ : ℕ => exactMeasure (cloneRates b d) 1
  exact (measurePreserving_fst (ν := Q)).quasiMeasurePreserving.ae (μb := P)
    (p := fun e => Tendsto (fun k => epoch k e) atTop atTop) (by
      filter_upwards [h] with e he
      rw [hn] at he
      have hsum := Filter.Tendsto.atTop_mul_pos zero_lt_one (tendsto_natCast_atTop_atTop (R := ℝ))
        he
      have hsum' : Tendsto (fun k => ∑ j ∈ range k, X j e) atTop atTop := hsum.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'; field_simp)
      exact hsum'.comp (tendsto_add_atTop_nat 1))

/-- Almost surely the single-clone path is locally constant on a right interval at every
nonnegative time and a left interval at every positive time. -/
lemma clone_intervals (b d : ℝ≥0) : ∀ᵐ w ∂exactMeasure (cloneRates b d) 1,
    (∀ s : ℝ, 0 ≤ s → ∃ r, s < r ∧ ∀ u ∈ Ico s r, cellCount (cloneRates b d) 1 1 w u =
      cellCount (cloneRates b d) 1 1 w s) ∧
    (∀ s : ℝ, 0 < s → ∃ l a, l < s ∧ ∀ u ∈ Ioo l s, cellCount (cloneRates b d) 1 1 w u = a) := by
  have hq := holdRate_pos (rates b d) (eventRate_nonneg _ _)
  filter_upwards [nonexplosion b d (initialState 1), JumpHold.ae_clock_nonneg (jumps b d)] with w hw
    hE
  let T := JumpHold.jumpTime (clock b d) (initialState 1) w
  have hold (k : ℕ) (s : ℝ) (h₁ : T k ≤ s) (h₂ : s < T (k + 1)) :
    cellCount (cloneRates b d) 1 1 w s = ctmcJumpChain (initialState 1) w k 1 :=
    congrFun (JumpHold.path_eq_ctmcJumpChain hq hE h₁ h₂) 1
  constructor
  · intro s hs
    obtain ⟨k, h₁, h₂⟩ := exists_jumpTime_le_lt hw hs
    exact ⟨T (k + 1), h₂, fun u hu => (hold k u (h₁.trans hu.1) hu.2).trans (hold k s h₁ h₂).symm⟩
  · intro s hs
    have hex : ∃ n, s ≤ T n := (hw.eventually_ge_atTop s).exists
    have hn := Nat.find_spec hex
    cases hk : Nat.find hex with
    | zero => rw [hk] at hn; exact False.elim (hs.not_ge (by simpa [T, JumpHold.jumpTime] using hn))
    | succ k =>
      have hl : T k < s := not_le.mp (Nat.find_min hex (show k < Nat.find hex by omega))
      rw [hk] at hn
      exact ⟨T k, _, hl, fun u hu => hold k u hu.1.le (hu.2.trans_le hn)⟩

private def delayed (τ : ℝ) (Y : ℝ → ℕ) (t : ℝ) : ℝ := if τ ≤ t then Y (t - τ) else 0

private lemma cadlag_delayed {Y : ℝ → ℕ}
    (hr : ∀ s : ℝ, 0 ≤ s → ∃ r, s < r ∧ ∀ u ∈ Ico s r, Y u = Y s)
    (hl : ∀ s : ℝ, 0 < s → ∃ l a, l < s ∧ ∀ u ∈ Ioo l s, Y u = a) (τ : ℝ) :
      IsCadlag (delayed τ Y) := by
  constructor
  · intro s
    apply tendsto_const_nhds.congr'
    by_cases hs : τ ≤ s
    · obtain ⟨r, hr₀, hr₁⟩ := hr (s - τ) (sub_nonneg.mpr hs)
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (show s < r + τ by linarith))] with u hu hu'
      have hsu : s < u := hu
      simp [delayed, hs, hs.trans hsu.le, hr₁ (u - τ) ⟨by linarith, by linarith⟩]
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (lt_of_not_ge hs))] with u hu
      simp [delayed, hs, not_le.mpr hu]
  · intro s
    by_cases hs : τ < s
    · obtain ⟨l, a, hl₀, hl₁⟩ := hl (s - τ) (sub_pos.mpr hs)
      refine ⟨(a : ℝ), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (show max (l + τ) τ < s from max_lt (by linarith) hs))] with u hu hu'
      have hus : u < s := hu
      obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hu'
      simp [delayed, h₂.le, hl₁ (u - τ) ⟨by linarith, by linarith⟩]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [delayed, not_le.mpr ((show u < s from hu).trans_le (le_of_not_gt hs))]

private abbrev born (f : ℝ → ℝ) (b d : ℝ≥0) (w : SeedInput) (k : ℕ) :=
  delayed (seedTime f w.1 k) (cellCount (cloneRates b d) 1 1 (w.2 k))

private lemma compact_repr {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hi : ∀ t, 0 ≤ t →
    IntervalIntegrable f volume 0 t)
    (hp : ∀ t, 0 ≤ t → 0 ≤ f t) (b d : ℝ≥0) (w : SeedInput)
    (hw : Tendsto (fun k => epoch k w.1) atTop atTop) : ∃ F : Finset ℕ, ∀ u ∈ Icc 0 T,
      seededClones f b d w u = ∑ k ∈ F, born f b d w k u := by
  have hm : MonotoneOn (prim f) (Ici 0) := by
    intro s hs t ht hst
    exact intervalIntegral.integral_mono_interval le_rfl hs hst
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hp x hx.1.le) (hi t ht)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.eventually_gt_atTop (prim f T))
  let F := (range N).filter fun k => epoch k w.1 ≤ prim f T
  have hF (k : ℕ) : k ∈ F ↔ epoch k w.1 ≤ prim f T := by
    simp only [F, mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hk; by_contra h; exact hk.not_gt (hN k (le_of_not_gt h))
  refine ⟨F, fun u hu => ?_⟩
  unfold seededClones
  rw [tsum_eq_sum (s := F) (fun k hk => ite_eq_right
    (fun hv => hk ((hF k).mpr (hv.trans (hm hu.1 hT hu.2))))) ]
  refine sum_congr rfl fun k hk => ?_
  have hv := (hF k).mp hk
  have hL := cutLeast hT (cont_prim hT (hi T hT)) (epoch k w.1)
  have heq := cutInv_epoch hT (cont_prim hT (hi T hT)) k w.1 hv
  have hiff : seedTime f w.1 k ≤ u ↔ epoch k w.1 ≤ prim f u := by
    rw [← heq]
    exact ⟨fun h => ((min_eq_left hv).ge.trans hL.1.2).trans (hm hL.1.1.1 hu.1 h),
      fun h => hL.2 ⟨hu, (min_le_left ..).trans h⟩⟩
  change (if epoch k w.1 ≤ prim f u then _ else _) = _
  simp only [born, delayed, hiff]

/-- Extending a right-continuous source with positive-time left limits constantly to negative
times gives a càdlàg function. -/
lemma extend_cadlag (f : ℝ → ℝ)
    (hr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    IsCadlag (fun t => if 0 ≤ t then f t else f 0) := by
  constructor
  · intro t
    by_cases h : 0 ≤ t
    · refine ((hr t h).mono Ioi_subset_Ici_self).congr (fun u hu => ?_) (by simp [h])
      simp [h.trans (le_of_lt hu)]
    · change Tendsto _ _ _
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (lt_of_not_ge h))] with u hu
      simp [h, not_le.mpr hu]
  · intro t
    by_cases h : 0 < t
    · obtain ⟨l, ht⟩ := hl t h
      refine ⟨l, ht.congr' ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h)] with u hu
      simp [hu.le]
    · refine ⟨f 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [not_le.mpr ((show u < t from hu).trans_le (le_of_not_gt h))]

/-- A right-continuous source with left limits is integrable on finite nonnegative intervals. -/
lemma source_interval {f : ℝ → ℝ} (hr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (T : ℝ) (hT : 0 ≤ T) :
      IntervalIntegrable f volume 0 T := by
  let g (t : ℝ) := if 0 ≤ t then f t else f 0
  have hg : IsCadlag g := extend_cadlag f hr hl
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_image_of_isCadlag_of_isCompact hg
    (s := Icc 0 T) isCompact_Icc)
  have hIg := Measure.integrableOn_of_bounded (μ := volume) (s := Ioc 0 T) (f := g) (M := C)
    measure_Ioc_lt_top.ne hg.1.measurable.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono
      fun x hx => hC (g x) ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hIg.congr_fun (fun x hx => by simp [g, hx.1.le]) measurableSet_Ioc)

/-- Almost surely the seeded population is right-continuous and has finite left limits at
positive times. -/
theorem ae_seeded_paths {f : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (b d : ℝ≥0) :
    ∀ᵐ w ∂seedInputMeasure b d, (∀ t, 0 ≤ t → ContinuousWithinAt (seededClones f b d w) (Ici t) t) ∧
      ∀ t, 0 < t → ∃ l, Tendsto (seededClones f b d w) (𝓝[<] t) (𝓝 l) := by
  let Q := exactMeasure (cloneRates b d) 1
  let P := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let R := Measure.infinitePi fun _ : ℕ => Q
  have hgood : ∀ᵐ w ∂seedInputMeasure b d, ∀ k, IsCadlag (born f b d w k) := by
    apply ae_all_iff.mpr
    intro k
    have mp : MeasurePreserving (fun w : SeedInput => w.2 k) (seedInputMeasure b d) Q :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) k).comp (measurePreserving_snd (μ := P)
        (ν := R))
    filter_upwards [mp.quasiMeasurePreserving.ae (clone_intervals b d)] with w hw
    exact cadlag_delayed hw.1 hw.2 _
  filter_upwards [hgood, ae_locally_finite b d] with w hgood hw
  have hsum (F : Finset ℕ) : IsCadlag (fun t => ∑ k ∈ F, born f b d w k t) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih => simpa [Finset.sum_insert hi] using (hgood i).fun_add ih
  constructor
  · intro t ht
    obtain ⟨F, hF⟩ := compact_repr (show 0 ≤ t + 1 by linarith) (source_interval hr hl) hp b d w hw
    apply (continuousWithinAt_Ioi_iff_Ici.mp ((hsum F).1 t)).congr_of_eventuallyEq _
      (hF t ⟨ht, by linarith⟩)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show t < t + 1 by linarith))] with s hs hs'
    exact hF _ ⟨ht.trans hs, hs'.le⟩
  · intro t ht
    obtain ⟨F, hF⟩ := compact_repr ht.le (source_interval hr hl) hp b d w hw
    obtain ⟨l, hlim⟩ := (hsum F).2 t
    refine ⟨l, hlim.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds ht)] with s hs hs'
    exact (hF _ ⟨hs'.le, (show s < t from hs).le⟩).symm

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
