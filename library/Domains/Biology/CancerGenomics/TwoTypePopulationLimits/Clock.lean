/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Founder
import Mathlib.Analysis.PSeries
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Renewal.ElementaryRate

/-!
# The time-changed mutation clock

Almost surely the rational schedule counts exactly the mutations of the model and retains
their first crossing times. Its start times avoid the potential endpoints of the initial forest.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree hiding Noise noiseLaw

/-- For every clone noise the schedule gives the model's counts at nonnegative times and
its mutation times for active indices.
The root count scaled by `exp (-(b - d) * t)` tends to `ν * value n b d x.1 / (b - d)`,
possibly zero, and the root weights are summable at every discount above `b - d`.
All positive indices occur if the wild limit is positive. Active start times are positive,
pairwise distinct, and disjoint from the wild forest's potential lifetime ends. -/
public structure ClockGood (n : ℕ) (b d ν : ℝ) (x : Environment) : Prop where
  /-- At nonnegative times precisely the positive indices through the count have entered. -/
  counts : ∀ (y : ℕ → BirthDeathTumourTree.Noise) (t : ℝ), 0 ≤ t →
    roots (schedule n b d ν x) t =
      ↑(Finset.Icc 1 (mutationCount n b d ν t (x.1, x.2, y)))
  /-- Each active root time is the infimum for the exact count in the model. -/
  times : ∀ (y : ℕ → BirthDeathTumourTree.Noise) (i : ℕ), schedule n b d ν x i ≠ ⊤ →
    (schedule n b d ν x i).toReal = mutationTime n b d ν i (x.1, x.2, y)
  /-- The root count times `exp (-(b - d) * t)` tends to `ν * value n b d x.1 / (b - d)`,
  which may be zero. -/
  growth : Tendsto (fun t ↦ exp (-(b - d) * t) * (roots (schedule n b d ν x) t).ncard)
    atTop (𝓝 (ν * value n b d x.1 / (b - d)))
  /-- Any larger discount gives summable root weights. -/
  discounted : ∀ q : ℝ, b - d < q → Summable (rootWeight (schedule n b d ν x) q)
  /-- When the wild limit is positive, every positive index occurs. -/
  active : 0 < value n b d x.1 → ∀ i : ℕ, 0 < i → schedule n b d ν x i ≠ ⊤
  /-- Every active root starts strictly after zero. -/
  positive : ∀ i : ℕ, schedule n b d ν x i ≠ ⊤ → 0 < (schedule n b d ν x i).toReal
  /-- Different active indices have different start times. -/
  distinct : ∀ i j : ℕ, schedule n b d ν x i ≠ ⊤ → schedule n b d ν x j ≠ ⊤ →
    (schedule n b d ν x i).toReal = (schedule n b d ν x j).toReal → i = j
  /-- No active start time coincides with a potential lifetime end in the wild forest. -/
  avoids : ∀ i : ℕ, schedule n b d ν x i ≠ ⊤ → ∀ c : Cell,
    (schedule n b d ν x i).toReal ≠ finish (initial n) b d x.1 c

open ProbabilityTheory MathlibExt.Biology.Biophysics.CompartmentKinetics
open scoped NNReal unitInterval

variable {n : ℕ} {b d ν : ℝ} {x : Environment}

private theorem intensity_path (hg : 0 < b + d) (hν : 0 < ν)
    (hf : LocallyFinite (initial n) b d x.1) :
    Continuous (intensity n b d ν x) ∧ Monotone (intensity n b d ν x) := by
  have hi (u v : ℝ) : IntervalIntegrable (fun t ↦ (popSize n b d t x.1 : ℝ)) volume u v := by
    have h := hf.integrable hg u v
    unfold size at h
    simpa only [living_initial, popSize] using h
  refine ⟨continuous_const.mul (intervalIntegral.continuous_primitive hi 0), ?_⟩
  intro u v huv
  apply mul_le_mul_of_nonneg_left _ hν.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u v)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg huv fun _ _ ↦ by positivity)

/-- A reached level has a first crossing even if the intensity later stays constant. -/
private theorem crossing (hc : Continuous (intensity n b d ν x))
    (hm : Monotone (intensity n b d ν x)) (ha : StrictMono (arrival x)) (i : ℕ) :
    (∀ t, 0 ≤ t → (i ∈ roots (schedule n b d ν x) t ↔
      0 < i ∧ arrival x i ≤ intensity n b d ν x t)) ∧
    (schedule n b d ν x i ≠ ⊤ → 0 < (schedule n b d ν x i).toReal ∧
      intensity n b d ν x (schedule n b d ν x i).toReal = arrival x i) := by
  by_cases hi : 0 < i
  · let S := {t : ℝ | 0 ≤ t ∧ arrival x i ≤ intensity n b d ν x t}
    by_cases hs : S.Nonempty
    · have hclosed : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const hc)
      have hl := hclosed.isLeast_csInf hs ⟨0, fun _ ht ↦ ht.1⟩
      have hiff (t : ℝ) (ht : 0 ≤ t) : arrival x i ≤ intensity n b d ν x t ↔ sInf S ≤ t :=
        ⟨fun h ↦ hl.2 ⟨ht, h⟩, fun h ↦ hl.1.2.trans (hm h)⟩
      have hp : intensity n b d ν x 0 < arrival x i := by
        simpa [intensity, arrival] using ha hi
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc hl.1.1 hc.continuousOn
        (show arrival x i ∈ Set.Icc _ _ from ⟨hp.le, hl.1.2⟩)
      have hu' := hu.2.antisymm (hl.2 ⟨hu.1, he.ge⟩)
      rw [hu'] at he
      have hpos : 0 < sInf S := lt_of_not_ge fun h ↦ hp.not_ge (he.ge.trans (hm h))
      have hstart := schedule_eq hi hpos.le hiff
      refine ⟨fun t ht ↦ ?_, fun _ ↦ ?_⟩
      · simp [roots, hstart, ENNReal.toReal_ofReal hpos.le, hi, hiff t ht]
      · rw [hstart, ENNReal.toReal_ofReal hpos.le]
        exact ⟨hpos, he⟩
    · have hlt (t : ℝ) (ht : 0 ≤ t) : intensity n b d ν x t < arrival x i :=
        lt_of_not_ge fun h ↦ hs ⟨t, ht, h⟩
      simpa [roots, schedule_eq_top hlt, hi] using hlt
  · have he : schedule n b d ν x i = ⊤ := by simp [schedule, hi]
    simp [roots, he, hi]

/-- The renewal rate transfers through the time change. At a zero limit the clock need not
run forever, so use a linear bound on its count instead of dividing by the intensity. -/
private theorem clock_growth {r L : ℝ} {f : ℝ → ℝ} {N : ℝ≥0 → ℕ} (hr : 0 < r) (hL : 0 ≤ L)
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t) (hm : Monotone N)
    (h : Tendsto (fun t ↦ exp (-r * t) * f t) atTop (𝓝 L))
    (hN : Tendsto (fun t : ℝ≥0 ↦ (N t : ℝ) / t) atTop (𝓝 1)) :
    Tendsto (fun t ↦ exp (-r * t) * N (f t).toNNReal) atTop (𝓝 L) ∧
      (0 < L → Tendsto f atTop atTop) := by
  rcases hL.eq_or_lt with he | hp
  · subst L
    refine ⟨?_, fun hpos ↦ (lt_irrefl _ hpos).elim⟩
    obtain ⟨a, ha⟩ := eventually_atTop.mp
      (hN.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)))
    have hu := ((tendsto_exp_neg_mul hr).mul_const (N a : ℝ)).add (h.const_mul 2)
    rw [zero_mul, mul_zero, add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun t ↦ by positivity
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hft := hf t ht
    have hb : (N (f t).toNNReal : ℝ) ≤ N a + 2 * f t := by
      rcases le_or_gt (f t).toNNReal a with hta | hta
      · exact (Nat.cast_le.mpr (hm hta)).trans (le_add_of_nonneg_right (by positivity))
      have hpos : 0 < f t := Real.toNNReal_pos.mp (lt_of_le_of_lt zero_le hta)
      have hratio : (N (f t).toNNReal : ℝ) / f t < 2 := by
        simpa only [Set.mem_Iio, Real.coe_toNNReal _ hft] using ha _ hta.le
      exact ((div_lt_iff₀ hpos).mp hratio).le.trans (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul_of_nonneg_left hb (exp_pos (-r * t)).le).trans_eq (by ring)
  · have htop : Tendsto f atTop atTop := by
      have he := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)
      refine (he.atTop_mul_pos hp h).congr fun t ↦ ?_
      simp [neg_mul, exp_neg]
    refine ⟨?_, fun _ ↦ htop⟩
    have hh := h.mul (hN.comp (tendsto_toNNReal_atTop.comp htop))
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [htop.eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, coe_toNNReal _ ht.le, mul_assoc, mul_div_cancel₀ _ ht.ne']

/-- For ordered root indices, evaluate the growth bound at the start of each active root
and compare the discounts with a convergent p-series of exponent `q / r`. -/
private theorem summable_discounts {s : ℕ → ℝ≥0∞} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hc : ∀ t : ℝ, 0 ≤ t → ∀ i ∈ roots s t, i ≤ (roots s t).ncard)
    (h : Tendsto (fun t ↦ exp (-r * t) * (roots s t).ncard) atTop (𝓝 L))
    (q : ℝ) (hq : r < q) : Summable (rootWeight s q) := by
  have hp : 1 < q / r := (one_lt_div hr).mpr hq
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (lt_add_one L)))
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_one_div_nat_rpow.mpr hp).mul_left ((L + 1) ^ (q / r)))
  filter_upwards [eventually_gt_atTop (roots s (max T 0)).ncard] with i hi
  unfold rootWeight
  split_ifs with hs
  · have ht : max T 0 < (s i).toReal :=
      lt_of_not_ge fun hle ↦ hi.not_ge (hc _ (le_max_right _ _) i ⟨hs, hle⟩)
    have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hi)
    have hb : exp (-r * (s i).toReal) ≤ (L + 1) / i := by
      apply (le_div_iff₀ hi').mpr
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (hc _ ENNReal.toReal_nonneg i ⟨hs, le_rfl⟩)) (exp_pos _).le).trans
        (le_of_lt (hT _ ((le_max_left _ _).trans ht.le)))
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_one_div,
      show -(q * (s i).toReal) = -r * (s i).toReal * (q / r) by field_simp,
      Real.exp_mul, ← Real.div_rpow (by positivity) hi'.le]
    exact Real.rpow_le_rpow (exp_pos _).le hb (zero_le_one.trans hp.le)
  · rw [norm_zero]
    positivity

local notation "U" => Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
local notation "G" => (fun (k : ℕ) (u : ℕ → I) ↦ -log (u k : ℝ))

/-- Apply the renewal strong law to the exponential gaps before time change. Each positive
arrival index has a gamma law and therefore avoids each fixed real number almost surely. -/
private theorem clock_laws :
    (∀ᵐ u ∂U, StrictMono fun i ↦ PoissonProcess.arrivalTime G i u) ∧
    (∀ᵐ u ∂U, Tendsto (fun i ↦ PoissonProcess.arrivalTime G i u) atTop atTop) ∧
    (∀ᵐ u ∂U, Monotone fun t ↦ PoissonProcess.count G t u) ∧
    (∀ᵐ u ∂U, Tendsto (fun t : ℝ≥0 ↦ (PoissonProcess.count G t u : ℝ) / t) atTop (𝓝 1)) ∧
    (∀ (i : ℕ) (t : ℝ), ∀ᵐ u ∂U, PoissonProcess.arrivalTime G (i + 1) u ≠ t) := by
  have hlaw (i : ℕ) : HasLaw (G i) (expMeasure ((1 : ℝ≥0) : ℝ)) U := by
    have h : HasLaw (fun v : I ↦ -log (v : ℝ)) (expMeasure 1) volume := by
      simpa using hasLaw_negLog (show (0 : ℝ) < 1 from one_pos)
    exact h.comp ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hind : iIndepFun G U :=
    iIndepFun_infinitePi (X := fun _ (v : I) ↦ -log (v : ℝ)) fun _ ↦ by fun_prop
  have hpos := PoissonProcess.ae_interarrival_pos one_pos hlaw
  have hm (i : ℕ) : Measurable (G i) := by fun_prop
  let p : RenewalProcess U := {
    gap := G
    measurable_gap := hm
    gap_nonneg := fun i u ↦ neg_nonneg.mpr (log_nonpos (u i).2.1 (u i).2.2)
    indep_gap := hind
    identDistrib_gap := fun i ↦ (hlaw i).identDistrib (hlaw 0)
    measure_gap_pos := by
      have he : {u | 0 < G 0 u} ∈ ae U := hpos.mono fun _ h ↦ h 0
      rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hm 0))).mp he]
      exact one_pos }
  refine ⟨hpos.mono fun _ h ↦ PoissonProcess.arrivalTime_strictMono h, p.ae_tendsto_arrivalTime,
    PoissonProcess.ae_count_monotone one_pos hlaw hind, ?_, ?_⟩
  · have h := p.ae_tendsto_count_div (p.isPositiveRecurrent_iff_integrable.mpr
      ((hlaw 0).integrable_of_expMeasure one_pos))
    rw [(p.rate_eq_and_isPoissonProcess_count one_pos (hlaw 0)).1] at h
    exact h
  · intro i t
    have h := PoissonProcess.hasLaw_arrivalTime one_pos hlaw hind i
    apply (h.ae_iff (measurable_id.eq measurable_const).not).mpr
    unfold gammaMeasure
    exact Measure.ae_ne _ t

/-- Condition on the wild coordinate before applying atomlessness at the intensity of each
potential endpoint. The event itself is measurable from the rational schedule. -/
private theorem avoids_finish (hg : 0 < b + d) (hν : 0 < ν)
    (hf : ∀ᵐ w ∂BirthDeathTumourTree.noiseLaw 0, LocallyFinite (initial n) b d w)
    (ha : ∀ᵐ u ∂U, StrictMono fun i ↦ PoissonProcess.arrivalTime G i u)
    (hγ : ∀ (i : ℕ) (t : ℝ), ∀ᵐ u ∂U, PoissonProcess.arrivalTime G (i + 1) u ≠ t) :
    ∀ᵐ x ∂environmentLaw, ∀ i, ∀ c : Cell, schedule n b d ν x i ≠ ⊤ →
      (schedule n b d ν x i).toReal ≠ finish (initial n) b d x.1 c := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun c ↦ ?_
  have hs : Measurable fun x ↦ schedule n b d ν x i :=
    (measurable_pi_apply i).comp (measurable_schedule n b d ν)
  have he : Measurable fun x : Environment ↦ finish (initial n) b d x.1 c := by
    simp only [finish, start_initial]
    exact ((measurable_birth b d c.1 c.2).comp measurable_fst).add (by unfold lifetime; fun_prop)
  apply (Measure.ae_prod_iff_ae_ae
    ((hs.eq measurable_const).not.imp (hs.ennreal_toReal.eq he).not).setOf).mpr
  filter_upwards [hf] with w hw
  cases i with
  | zero => simp [schedule]
  | succ i =>
    filter_upwards [ha, hγ i (intensity n b d ν (w, 0) (finish (initial n) b d w c))] with u hu hn
    intro hi ht
    obtain ⟨hc, hm⟩ := intensity_path (x := (w, u)) hg hν hw
    have heq := ((crossing hc hm hu (i + 1)).2 hi).2
    rw [ht] at heq
    exact hn heq.symm

/-- For nonnegative wild rates with positive growth and a positive mutation rate, the
random schedule has the clock properties almost surely in the wild and clock environment. -/
public theorem clock_good (n : ℕ) {b d ν : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d)
    (hν : 0 < ν) : ∀ᵐ x ∂environmentLaw, ClockGood n b d ν x := by
  have hg : 0 < b + d := by linarith
  obtain ⟨ha, hdiv, hmono, hrate, hγ⟩ := clock_laws
  have hw := initial_limit n hb hd hr
  have hav := avoids_finish hg hν (hw.mono fun _ h ↦ h.1) ha hγ
  filter_upwards [hav, Measure.quasiMeasurePreserving_fst.ae hw,
    Measure.quasiMeasurePreserving_snd.ae (ha.and (hdiv.and (hmono.and hrate)))]
    with x hx hwild hclock
  obtain ⟨hf, hv, _, harea⟩ := hwild
  obtain ⟨hstrict, htop, hmon, hN⟩ := hclock
  change StrictMono (arrival x) at hstrict
  change Tendsto (arrival x) atTop atTop at htop
  obtain ⟨hc, hm⟩ := intensity_path (x := x) hg hν hf
  have hcross := crossing hc hm hstrict
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ intensity n b d ν x t := by
    simpa [intensity] using hm ht
  let K (t : ℝ) := PoissonProcess.count G (intensity n b d ν x t).toNNReal x.2
  have hgap (t : ℝ) (ht : 0 ≤ t) : arrival x (K t) ≤ intensity n b d ν x t ∧
      intensity n b d ν x t < arrival x (K t + 1) := by
    obtain ⟨k, _, hk, hk'⟩ := htop.exists_le_lt_succ (a := 0) (x := intensity n b d ν x t)
      (by simpa [arrival] using hn t ht)
    have he : mutationCount n b d ν t (x.1, x.2, 0) = k := mutationCount_eq hk hk'
    change K t = k at he
    rw [he]
    exact ⟨hk, hk'⟩
  have hcount (t : ℝ) (ht : 0 ≤ t) : roots (schedule n b d ν x) t = ↑(Finset.Icc 1 (K t)) := by
    obtain ⟨hlo, hhi⟩ := hgap t ht
    ext i
    rw [(hcross i).1 t ht, Finset.mem_coe, Finset.mem_Icc]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ Nat.lt_succ_iff.mp
      (hstrict.lt_iff_lt.mp (h.trans_lt hhi)), fun h ↦ (hstrict.monotone h).trans hlo⟩
  have hcard (t : ℝ) (ht : 0 ≤ t) : (roots (schedule n b d ν x) t).ncard = K t := by
    rw [hcount t ht, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
  have hL : 0 ≤ ν * value n b d x.1 / (b - d) := by positivity
  have hΛ : Tendsto (fun t ↦ exp (-(b - d) * t) * intensity n b d ν x t) atTop
      (𝓝 (ν * value n b d x.1 / (b - d))) := by
    rw [mul_div_assoc]
    exact (harea.const_mul ν).congr fun t ↦ mul_left_comm _ _ _
  obtain ⟨hK, hdiverge⟩ := clock_growth hr hL hn hmon hΛ hN
  have hgrowth : Tendsto (fun t ↦ exp (-(b - d) * t) * (roots (schedule n b d ν x) t).ncard)
      atTop (𝓝 (ν * value n b d x.1 / (b - d))) := by
    apply hK.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hcard t ht]
  refine ⟨fun _ ↦ hcount, ?_, hgrowth, summable_discounts hr hL ?_ hgrowth, ?_,
    fun i hi ↦ ((hcross i).2 hi).1, ?_, fun i hi c ↦ hx i c hi⟩
  · intro y i hi
    obtain ⟨ht, he⟩ := (hcross i).2 hi
    unfold mutationTime
    symm
    apply IsLeast.csInf_eq
    refine ⟨⟨ht.le, mutationCount_eq he.ge (he.trans_lt (hstrict (Nat.lt_succ_self i)))⟩, ?_⟩
    rintro u ⟨hu, hu'⟩
    change K u = i at hu'
    have hlo := (hgap u hu).1
    rw [hu'] at hlo
    have hpos := ((hcross i).1 _ ht.le).mp ⟨hi, le_rfl⟩
    exact (((hcross i).1 u hu).mpr ⟨hpos.1, hlo⟩).2
  · intro t ht i hi
    rw [hcard t ht]
    rw [hcount t ht, Finset.mem_coe, Finset.mem_Icc] at hi
    exact hi.2
  · intro hpos i hi
    obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop 0).and
      ((hdiverge (by positivity)).eventually_ge_atTop (arrival x i))).exists
    exact (((hcross i).1 t ht).mpr ⟨hi, he⟩).1
  · intro i j hi hj he
    apply hstrict.injective
    rw [← ((hcross i).2 hi).2, ← ((hcross j).2 hj).2, he]

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
