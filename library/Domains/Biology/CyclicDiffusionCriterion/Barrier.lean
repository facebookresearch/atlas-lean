/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Weighted
public import Domains.Biology.CyclicDiffusionCriterion.Resident
import Mathlib.Topology.Order.IntermediateValue

/-!
# An obstruction to a stationary law near a boundary

An invariant probability on the exact face would supply good paths starting with an
arbitrarily small product. Until the first upcrossing, the product stays small. An early
upcrossing is impossible by the finite interval estimate. At a late upcrossing the log
increment is positive. If there is no upcrossing, stationarity gives arbitrarily late times
when the log increment divided by time is close to zero. Taking a limit therefore gives a
nonnegative score on the zero set of the product.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Real
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  {ν ρ : ProbabilityMeasure State} {w : Ambient} {F : State → ℝ}

/-- A weak occupation limit along a sequence of paths in one good family on `S`, at times
approaching infinity and with `F` bounded away from zero on the starting states. -/
@[expose] public def Attained (d : KolmogorovData) (P : Kernel State Trajectory)
    (S : Finset (Fin 3)) (F : State → ℝ) (ν : ProbabilityMeasure State) : Prop :=
  ∃ (l : Lyapunov d) (G : Set Trajectory) (ω : ℕ → Trajectory) (t : ℕ → ℝ≥0) (b : ℝ),
    Good l P S G ∧ (∀ n, ω n ∈ G) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν) ∧
      0 < b ∧ ∀ n, b ≤ F (ω n 0)

/-- An attained limit is invariant and integrates the growth control under the standing
assumptions. -/
public theorem Attained.law (h : Attained d P S F ν) (hd : StandingAssumptions d) :
    IsInvariant P ν ∧ Integrable (growthControl d) (ν : Measure State) := by
  obtain ⟨_, _, ω, t, _, hg, hw, ht, hv, _⟩ := h
  exact ⟨hg.invariant ω t ν hw ht hv, hg.integrable hd hw ht hv⟩

/-- For path segments with lengths tending to infinity, if a nonnegative continuous
observable on each whole segment is bounded above by numbers tending to zero, it vanishes
almost surely under the weak limit of the occupation laws. -/
public theorem vanishing {ω : ℕ → Trajectory} {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν))
    (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (he : ∀ n, ∀ s ≤ t n, F (ω n s) ≤ r n) : ∀ᵐ x ∂(ν : Measure State), F x = 0 := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (F x) 1)
    (hf.min continuous_const) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp x) zero_le_one)]; exact min_le_right _ _)
  have hn : 0 ≤ (f : State → ℝ) := fun x => le_min (hp x) zero_le_one
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hv f
  have h : (∫ x, f x ∂(ν : Measure State)) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hm hr ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n htn
    rw [occupation_integral _ htn f.continuous.measurable, div_le_iff₀ (NNReal.coe_pos.mpr htn)]
    have hc : Continuous (fun s : ℝ => f (ω n s.toNNReal)) := by fun_prop
    have h₀ := intervalIntegral.integral_mono_on (μ := volume) (t n).coe_nonneg
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := r n)) (by
        intro s hs
        refine (min_le_left _ _).trans (he n _ ?_)
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]
        exact hs.2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h₀
  have hz := (integral_eq_zero_iff_of_nonneg hn (f.integrable (ν : Measure State))).mp
    (le_antisymm h (integral_nonneg hn))
  filter_upwards [hz] with x hx
  change min (F x) 1 = 0 at hx
  exact le_antisymm (by grind) (hp x)

/-- Every coordinate absent on an exact face still vanishes almost surely under an
attained weak limit from that face. -/
public theorem Attained.missing (h : Attained d P S F ν) {i : Fin 3} (hi : i ∉ S) :
    ∀ᵐ z ∂(ν : Measure State), z i = 0 := by
  obtain ⟨_, _, ω, t, _, hg, hw, ht, hv, _⟩ := h
  have he := vanishing ht hv (F := fun x => (x i : ℝ)) (by fun_prop)
    (fun x => (x i).coe_nonneg) tendsto_const_nhds (fun n s _ =>
      NNReal.coe_le_coe.mpr (not_lt.mp fun hz => hi ((hg.face _ (hw n) s i).mp hz)))
  simpa using he

private theorem visit [Nonempty S] (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hv : IsInvariant P ρ) (hs : ∀ᵐ x ∂(ρ : Measure State), x ∈ Face.states S)
    {x : State} (hx : x ∈ closure (Face.states S)) {A : Set State} (ha : A ∈ 𝓝 x) :
    ∃ᵐ z ∂(ρ : Measure State), z ∈ A := by
  obtain ⟨U, hu, ho, hU⟩ := _root_.mem_nhds_iff.mp ha
  obtain ⟨z, hz, hface⟩ := mem_closure_iff.mp hx U ho hU
  have hz' : Face.chart S z ∈ Face.point S ⁻¹' U := by
    change Face.point S (Face.logs S (coordinates z)) ∈ U
    rwa [Face.point_logs hface]
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp
    (ho.preimage (Face.lip_point S).continuous) _ hz'
  have h : Stationary P (ρ : Measure State) := hv
  have hm := frequently_ae_mem_iff.mpr (h.support hd hp (NeZero.ne _) hs (Face.chart S z) hr)
  exact (hm.and_eventually hs).mono fun y hy => hu (by
    have e : Face.point S (Face.logs S (coordinates y)) ∈ U := hb hy.1
    rwa [Face.point_logs hy.2] at e)

private theorem segment {H : ℝ≥0 → ℝ} (hc : Continuous H) (hp : ∀ t, 0 < H t)
    {T : ℝ≥0} {r ε : ℝ} (he : 0 < ε) (h : ∀ t ≤ T, H t < r)
    {u : ℕ → ℝ≥0} (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun n => (log (H (u n)) - log (H 0)) / (u n : ℝ)) atTop (𝓝 0)) :
    ∃ t ≥ T, (∀ s ≤ t, H s ≤ r) ∧ -ε ≤ (log (H t) - log (H 0)) / (t : ℝ) := by
  obtain ⟨n, hn, hε⟩ := ((hu.eventually (eventually_ge_atTop T)).and
    (hl.eventually (lt_mem_nhds (neg_lt_zero.mpr he)))).exists
  by_cases hex : ∃ t ≤ u n, r ≤ H t
  · obtain ⟨s, hs, hs'⟩ := hex
    have h₀ := h 0 bot_le
    have hit := intermediate_value_Icc (show 0 ≤ s from bot_le) hc.continuousOn
      (show r ∈ Icc (H 0) (H s) from ⟨h₀.le, hs'⟩)
    obtain ⟨a, ha, ea⟩ := hit
    have hk : IsCompact (Icc 0 s ∩ H ⁻¹' {r}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
    obtain ⟨t, ⟨ht, et⟩, hm⟩ := hk.exists_isLeast ⟨a, ha, ea⟩
    change H t = r at et
    refine ⟨t, le_of_not_ge (fun hle => (h t hle).ne et), ?_, ?_⟩
    · intro b hb
      by_contra! hlt
      obtain ⟨c, hcb, hcr⟩ := intermediate_value_Icc (show 0 ≤ b from bot_le) hc.continuousOn
        (show r ∈ Icc (H 0) (H b) from ⟨h₀.le, hlt.le⟩)
      have htc := hm (show c ∈ Icc 0 s ∩ H ⁻¹' {r} from
        ⟨⟨bot_le, hcb.2.trans (hb.trans ht.2)⟩, hcr⟩)
      exact hlt.ne (by rw [le_antisymm hb (htc.trans hcb.2), et])
    · rw [et]
      exact (neg_nonpos.mpr he.le).trans (div_nonneg (sub_nonneg.mpr
        (log_le_log (hp 0) h₀.le)) t.coe_nonneg)
  exact ⟨u n, hn, fun s hs => (lt_of_not_ge fun h' => hex ⟨s, hs, h'⟩).le, hε.le⟩

private theorem segments [Nonempty S] (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hv : IsInvariant P ρ) (hs : ∀ᵐ x ∂(ρ : Measure State), x ∈ Face.states S)
    (hw : Supported S w) (hf : Continuous F) {x : State} (hx : x ∈ closure (Face.states S))
    (hx₀ : product w x = 0) (hx₁ : 0 < F x) (l : Lyapunov d) :
    ∃ G, Good l P S G ∧ ∀ T : ℝ≥0, ∀ r : ℝ, 0 < r → ∃ (ω : Trajectory) (t : ℝ≥0),
      ω ∈ G ∧ F x / 2 ≤ F (ω 0) ∧ T ≤ t ∧ (∀ s ≤ t, product w (ω s) ≤ r) ∧
      -r ≤ (log (product w (ω t)) - log (product w (ω 0))) / (t : ℝ) := by
  have := hp.probability
  let W := weight l.c l.a x + 1
  let A := {z | z ∈ Face.states S ∧ weight l.c l.a z ≤ W}
  have hW : 0 ≤ W := by unfold W; linarith [weight_one l.hc l.ha x]
  obtain ⟨G, hG, hg'⟩ := typical_good hd hp l (A := A) (fun _ h => h.1) hW (fun _ h => h.2)
    (1 / 2) (by norm_num)
  have hg := hg' G Subset.rfl
  refine ⟨G, hg, ?_⟩
  intro T r hr
  obtain ⟨M, hm⟩ := hg.early hd hw T
  have hc := continuous_product hw.1
  obtain ⟨u, _, hu, he⟩ := hv.endpoint hc.measurable.log
  have hpatch : {z | weight l.c l.a z < W ∧ F x / 2 < F z ∧
      product w z < exp (log r - M)} ∈ 𝓝 x := by
    exact ((weight_continuous l.hc l.a).continuousAt.eventually
      (gt_mem_nhds (show weight l.c l.a x < W from lt_add_one _))).and
      ((hf.continuousAt.eventually (lt_mem_nhds (half_lt_self hx₁))).and
        (hc.continuousAt.eventually (gt_mem_nhds (hx₀.trans_lt (exp_pos _)))))
  obtain ⟨z, ⟨hz, hf', hz'⟩, hzS, hZ⟩ := ((visit hd hp hv hs hx hpatch).and_eventually
    (hs.and (Measure.ae_ae_of_ae_comp he))).exists
  have eg : ∃ᵐ ω ∂P z, ω ∈ G := by
    intro h
    have h₁ : P z Gᶜ = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [← measure_univ (μ := P z)]
      exact measure_mono_ae (h.mono fun _ hω _ => hω)
    have h₂ := hG z ⟨hzS, hz.le⟩
    rw [h₁] at h₂
    norm_num at h₂
  obtain ⟨ω, hω, h₀, hl⟩ := (eg.and_eventually ((hp.initial z).and hZ)).exists
  have pos (s) := hw.pos (hg.face ω hω s)
  have early (s) (hs' : s ≤ T) : product w (ω s) < r := by
    have h₁ := hm ω hω s hs'
    rw [h₀] at h₁
    exact (log_lt_log_iff (pos s) hr).mp (by
      linarith [(log_lt_iff_lt_exp (hw.pos hzS)).mpr hz'])
  obtain ⟨t, ht, hb, he'⟩ := segment (hc.comp ω.continuous) pos hr early hu hl
  exact ⟨ω, t, hω, by rw [h₀]; exact hf'.le, ht, hb, he'⟩

/-- Suppose a state with positive `F` and zero product belongs to the
closure of a nonempty face, where `F` is continuous and the weights are supported on that
face. Under the standing and diffusion hypotheses, a stationary probability on the exact
face implies an attained limit supported on the zero set of the product with nonnegative
score. -/
public theorem barrier [Nonempty S] (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hv : IsInvariant P ρ) (hs : ∀ᵐ x ∂(ρ : Measure State), x ∈ Face.states S)
    (hw : Supported S w) (hf : Continuous F) {x : State} (hx : x ∈ closure (Face.states S))
    (hx₀ : product w x = 0) (hx₁ : 0 < F x) :
    ∃ ν : ProbabilityMeasure State, Attained d P S F ν ∧
      (∀ᵐ z ∂(ν : Measure State), product w z = 0) ∧ 0 ≤ score d w ν := by
  obtain ⟨l⟩ := lyapunov hd
  obtain ⟨G, hg, hh⟩ := segments hd hp hv hs hw hf hx hx₀ hx₁ l
  obtain ⟨r, _, hr, hlim⟩ : ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧
      Tendsto r atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  choose ω t hω hF hT hb he using fun n : ℕ => hh n _ (hr n)
  have ht := tendsto_atTop_mono hT tendsto_natCast_atTop_atTop
  obtain ⟨ν, _, _, k, hk, hv'⟩ := hg.extract hd hω ht
  have htk := ht.comp hk.tendsto_atTop
  have hwk (n) : (ω ∘ k) n ∈ G := hω _
  have h₀ := hlim.comp hk.tendsto_atTop
  refine ⟨ν, ⟨l, G, ω ∘ k, t ∘ k, _, hg, hwk, htk, hv', half_pos hx₁, fun n => hF _⟩,
    vanishing (ω := ω ∘ k) htk hv' (continuous_product hw.1)
      (fun z => Finset.prod_nonneg fun i _ => rpow_nonneg (z i).coe_nonneg _) h₀ (fun n => hb _),
    ?_⟩
  have h₁ := hg.score_limit hd hw hwk htk hv'
  simpa using le_of_tendsto_of_tendsto' h₀.neg h₁ (fun n => he (k n))

end WantedExt.Biology.StochasticRockPaperScissorsWanted
