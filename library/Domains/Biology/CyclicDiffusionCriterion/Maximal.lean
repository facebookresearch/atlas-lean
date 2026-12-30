/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Tail
public import Domains.Biology.CyclicDiffusionCriterion.Exit
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Fluctuation bounds on a face

At any bounded stopping time in a face box the integrated variance can be bounded directly
by the compensated increment of the power test. The resulting estimate is independent of
the box, so it also controls unrestricted paths by exhausting the face.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.Diffusion
open scoped NNReal ENNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  {x : State} {T : ℝ≥0} {τ : Trajectory → ℝ≥0} {φ : Ambient → ℝ} {U : Set Ambient}

namespace Lyapunov

variable (l : Lyapunov d)

/-- The product of the Lyapunov weight and growth control. -/
@[expose] public def cost (x : State) : ℝ := weight l.c l.a x * growthControl d x

/-- The weighted growth control is at least one everywhere. -/
public theorem cost_one (x : State) : 1 ≤ l.cost x := by
  exact one_le_mul_of_one_le_of_one_le (weight_one l.hc l.ha _) (growth_one d _)

/-- The weighted growth control is continuous under the standing assumptions. -/
public theorem continuous_cost (hd : StandingAssumptions d) : Continuous l.cost := by
  exact (weight_continuous l.hc _).mul (growth_continuous hd)

/-- Under the standing assumptions, the weight at time `t` plus accumulated weighted
dissipation along any trajectory is at most the initial weight plus `C t` and the
power-test fluctuation. -/
public theorem path_bound (hd : StandingAssumptions d) (ω : Trajectory) (t : ℝ≥0) :
    weight l.c l.a (ω t) + l.b * (∫ s in (0 : ℝ)..(t : ℝ), l.cost (ω s.toNNReal)) ≤
      weight l.c l.a (ω 0) + l.C * t + fluctuation d (power l.c l.a) t ω := by
  have hc := (l.continuous_cost hd).comp (ω.continuous.comp continuous_real_toNNReal)
  have hin : IntervalIntegrable (fun s : ℝ => l.cost (ω s.toNNReal)) volume 0 (t : ℝ) :=
    hc.intervalIntegrable _ _
  let G := fun s : ℝ => generator d (power l.c l.a) (ω s.toNNReal)
  have hld : Continuous (logDrift d 1 l.c) := by
    have hf (i) := (hd.drift_lipschitz i).continuous
    have hg (i) := (hd.noise_lipschitz i).continuous
    have hm := (mass_smooth 1 l.c).continuous.comp closed_coordinates.continuous
    have hn (x) : mass 1 l.c (coordinates x) ≠ 0 := (one_pos.trans_le (mass_one l.hc x)).ne'
    have hmd : Continuous (massDrift d l.c) := by unfold massDrift; fun_prop
    have hmn : Continuous (massNoise d l.c) := by unfold massNoise; fun_prop
    exact (hmd.div hm hn).sub ((continuous_const.mul hmn).div (hm.pow 2)
      fun x => pow_ne_zero _ (hn x))
  have hln : Continuous (logNoise d 1 l.c) := by
    have hg (i) := (hd.noise_lipschitz i).continuous
    have hm := (mass_smooth 1 l.c).continuous.comp closed_coordinates.continuous
    have hmn : Continuous (massNoise d l.c) := by unfold massNoise; fun_prop
    exact hmn.div (hm.pow 2) fun x => pow_ne_zero _ (one_pos.trans_le (mass_one l.hc x)).ne'
  have hG : Continuous G := by
    have e (x) : generator d (power l.c l.a) x = l.a * weight l.c l.a x *
        (logDrift d 1 l.c x + l.a / 2 * logNoise d 1 l.c x) :=
      (power_test d _ (one_pos.trans_le (mass_one l.hc x))).1
    have hw := weight_continuous l.hc l.a
    simp only [G, e]
    fun_prop
  have e := intervalIntegral.integral_mono_on t.coe_nonneg (hG.intervalIntegrable _ _)
    (intervalIntegrable_const.sub (hin.const_mul l.b)) (fun s _ => l.drift (ω s.toNNReal))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hin.const_mul _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul] at e
  change weight l.c l.a (ω t) + _ ≤ _ + (weight l.c l.a (ω t) - weight l.c l.a (ω 0) -
    ∫ r in (0 : ℝ)..(t : ℝ), G r)
  linarith

/-- Under the standing and diffusion hypotheses, assume the path remains almost surely in
one log-face box through a stopping time bounded by `T`. For a `C²` test on an open
neighborhood of the exact face with variance rate at most `B ≥ 0` times the weighted
growth control there, the squared stopped fluctuation is integrable with mean at most
`B / b` times the sum of initial weight and `C T`. -/
public theorem stopped_square (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hu : IsOpen U) (hs : coordinates '' Face.states S ⊆ U) (hf : ContDiffOn ℝ 2 φ U)
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ z ∈ Face.states S, varianceRate d φ z ≤ B * l.cost z)
    (hτ : IsStoppingTime trajectoryFiltration fun ω => (τ ω : WithTop ℝ≥0)) (ht : ∀ ω, τ ω ≤ T)
    {R : ℝ} (hx : ∀ᵐ ω ∂P x, ∀ t ≤ τ ω, ω t ∈ Face.box S R) :
    let M := fun ω => fluctuation d φ (τ ω) ω
    Integrable (fun ω => M ω ^ 2) (P x) ∧
      (∫ ω, M ω ^ 2 ∂P x) ≤ B / l.b * (weight l.c l.a x + l.C * T) := by
  have := hp.probability
  intro M
  let W := power l.c l.a
  let N := fun ω => fluctuation d W (τ ω) ω
  let K := coordinates '' Face.box S R
  have hk : IsCompact K := (Face.compact_box S R).image closed_coordinates.continuous
  have hx' : ∀ᵐ ω ∂P x, ∀ t ≤ τ ω, coordinates (ω t) ∈ K :=
    hx.mono fun ω hω t ht' => mem_image_of_mem _ (hω t ht')
  have hku : K ⊆ U := image_mono (fun _ hy => (Face.mem_box.mp hy).1) |>.trans hs
  have hφ := stopped_moments hd hp hk hu hku hf hτ ht hx'
  have hw := stopped_moments hd hp hk (isOpen_lt continuous_const (mass_smooth 1 l.c).continuous)
    (show K ⊆ {z | 0 < mass 1 l.c z} by
      rintro _ ⟨y, _, rfl⟩
      exact one_pos.trans_le (mass_one l.hc y)) (power_smooth l.c l.a) hτ ht hx'
  have hn : Integrable N (P x) := hw.1
  have hn₀ : (∫ ω, N ω ∂P x) = 0 := hw.2.1
  let A := weight l.c l.a x + l.C * T
  have hi : Integrable (fun ω => A + N ω) (P x) := (integrable_const _).add hn
  have he : ∀ᵐ ω ∂P x, (∫ s in (0 : ℝ)..(τ ω : ℝ), varianceRate d φ (ω s.toNNReal)) ≤
      B / l.b * (A + N ω) := by
    filter_upwards [hx, hp.initial x] with ω hω h₀
    let F := fun s : ℝ => ω s.toNNReal
    have hc : Continuous F := ω.continuous.comp continuous_real_toNNReal
    have hmem (s : ℝ) (h : s ∈ Icc 0 (τ ω : ℝ)) : F s ∈ Face.states S := by
      apply (Face.mem_box.mp (hω s.toNNReal ?_)).1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h.1]
      exact h.2
    have hm : ContinuousOn (fun s => fderiv ℝ φ (coordinates (F s))) (Icc 0 (τ ω : ℝ)) := by
      intro s h
      have h' := hf.contDiffAt (hu.mem_nhds (hs ⟨F s, hmem s h, rfl⟩))
      exact ((h'.continuousAt_fderiv (by decide)).comp (f := coordinates ∘ F)
        (closed_coordinates.continuous.comp hc).continuousAt).continuousWithinAt
    have hvar : ContinuousOn (fun s => varianceRate d φ (F s)) (Icc 0 (τ ω : ℝ)) := by
      have hg (i) := (hd.noise_lipschitz i).continuous
      unfold varianceRate
      fun_prop
    have hj : IntervalIntegrable (fun s => l.cost (F s)) volume 0 (τ ω : ℝ) :=
      ((l.continuous_cost hd).comp hc).intervalIntegrable _ _
    have e := intervalIntegral.integral_mono_on (τ ω).coe_nonneg
      (hvar.intervalIntegrable_of_Icc (τ ω).coe_nonneg) (hj.const_mul B)
      (fun s hs => hv _ (hmem s hs))
    rw [intervalIntegral.integral_const_mul] at e
    refine e.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hb
    rw [le_div_iff₀ l.hb]
    have h := l.path_bound hd ω (τ ω)
    rw [h₀] at h
    unfold F A N W
    linarith [weight_one l.hc l.ha (ω (τ ω)), mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (ht ω)) l.hC]
  refine ⟨hφ.2.2.1, hφ.2.2.2.2.le.trans
    ((integral_mono_ae hφ.2.2.2.1 (hi.const_mul _) he).trans_eq ?_)⟩
  rw [integral_const_mul, integral_add (integrable_const _) hn, integral_const, hn₀,
    probReal_univ, one_smul, add_zero]

private theorem localized_hit (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hu : IsOpen U) (hs : coordinates '' Face.states S ⊆ U) (hf : ContDiffOn ℝ 2 φ U)
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ z ∈ Face.states S, varianceRate d φ z ≤ B * l.cost z)
    {R : ℝ} (hx : x ∈ Face.box S R) (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (P x).real {ω | (∀ t ≤ T, ω t ∈ Face.box S R) ∧
      ∃ t ≤ T, a ≤ |fluctuation d φ t ω|} ≤ B / l.b * (weight l.c l.a x + l.C * T) := by
  have := hp.probability
  obtain ⟨_, _, he⟩ := Face.stop_box hd hp S R
  obtain ⟨τ, hτ, ht, hτT, hτx⟩ := he T
  have hK := (Face.compact_box S R).image closed_coordinates.continuous
  have hU : coordinates '' Face.box S R ⊆ U :=
    (image_mono fun _ hy => (Face.mem_box.mp hy).1).trans hs
  obtain ⟨ψ, hψ, hk, heq⟩ := local_test hK hu hU hf
  let M := fluctuation d ψ
  let Y := fun t ω => |M t ω| - a
  have hm : Martingale M trajectoryFiltration (P x) := hp.martingale x ψ hψ hk
  have cm (ω : Trajectory) : Continuous (M · ω) := by
    have h := (generator_continuous hd hψ).comp (ω.continuous.comp continuous_real_toNNReal)
    exact (((hψ.continuous.comp closed_coordinates.continuous).comp ω.continuous).sub
      continuous_const).sub
        ((intervalIntegral.differentiable_integral_of_continuous h).continuous.comp
          NNReal.continuous_coe)
  have cy (ω : Trajectory) : Continuous (Y · ω) := (cm ω).abs.sub continuous_const
  let ρ := hittingBtwn Y {0} 0 T
  have hρ := Stopped.stop_zero (ℱ := trajectoryFiltration) (X := Y)
    (fun t => (continuous_abs.measurable.comp
      (hm.stronglyAdapted t).measurable).sub measurable_const) cy T
  let σ := fun ω => min (τ ω) (ρ ω)
  have hσ : IsStoppingTime trajectoryFiltration fun ω => (σ ω : WithTop ℝ≥0) := by
    simpa [σ, ρ] using hτ.min hρ
  have hσT : ∀ ω, σ ω ≤ T := fun ω => (min_le_left _ _).trans (ht ω)
  have hσx : ∀ᵐ ω ∂P x, ∀ t ≤ σ ω, ω t ∈ Face.box S (R + 1) :=
    (hτx x hx).1.mono fun _ hω t hs' => hω t (hs'.trans (min_le_left _ _))
  have h := l.stopped_square hd hp hu hs hf hb hv hσ hσT hσx
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg a))
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg _) h.1 (a ^ 2)).trans h.2)
  rintro ω ⟨hw, t, ht', hhit⟩
  have eq (s : ℝ≥0) (hs' : s ≤ T) : M s ω = fluctuation d φ s ω := by
    have g (r : ℝ≥0) (hr : r ≤ T) := heq _ (mem_image_of_mem _ (hw r hr))
    unfold M fluctuation
    rw [(g s hs').eq_of_nhds, (g 0 bot_le).eq_of_nhds]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le s.coe_nonneg] at hr
    have e := g r.toNNReal (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
      exact hr.2.trans (NNReal.coe_le_coe.mpr hs'))
    have ej (v : Ambient) : fderiv ℝ (fun z => fderiv ℝ ψ z v) (coordinates (ω r.toNNReal)) =
        fderiv ℝ (fun z => fderiv ℝ φ z v) (coordinates (ω r.toNNReal)) := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [e.fderiv (𝕜 := ℝ)] with _ h using by rw [h]
    simp only [generator, ej, e.fderiv_eq (𝕜 := ℝ)]
  have h₀ : M 0 ω = 0 := by simp [M, fluctuation]
  have htY : 0 ≤ Y t ω := sub_nonneg.mpr (by rwa [eq t ht'])
  obtain ⟨s, hs', es⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ t from bot_le)
    (cy ω).continuousOn (show (0 : ℝ) ∈ Icc (Y 0 ω) (Y t ω) from
      ⟨by simp [Y, h₀, ha.le], htY⟩)
  have hsT : s ∈ Icc 0 T := ⟨bot_le, hs'.2.trans ht'⟩
  have hz : Y (ρ ω) ω = 0 := by
    have hc : IsCompact (Icc (0 : ℝ≥0) T ∩ (Y · ω) ⁻¹' {0}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage (cy ω))
    simp only [ρ, hittingBtwn_def, ite_eq_left (show ∃ s ∈ Icc 0 T, Y s ω ∈ ({0} : Set ℝ)
      from ⟨s, hsT, es⟩)]
    exact (hc.sInf_mem ⟨s, hsT, es⟩).2
  have eσ : σ ω = ρ ω := by
    unfold σ
    rw [hτT ω hw, min_eq_right (show ρ ω ≤ T from hittingBtwn_le ω)]
  change a ^ 2 ≤ fluctuation d φ (σ ω) ω ^ 2
  rw [← eq _ (hσT ω), eσ, ← sq_abs (M (ρ ω) ω), sub_eq_zero.mp hz]

/-- On an exact face, the probability of reaching an absolute fluctuation `a > 0` by `T`
times `a²` is at most `B / b` times the initial weight plus `C T` inside that factor.
Assume the standing and diffusion hypotheses, a `C²` test on an open set containing the
face and a variance rate at most `B ≥ 0` times the weighted growth control on the face. -/
public theorem maximal (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hu : IsOpen U) (hs : coordinates '' Face.states S ⊆ U) (hf : ContDiffOn ℝ 2 φ U)
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ z ∈ Face.states S, varianceRate d φ z ≤ B * l.cost z)
    (hx : x ∈ Face.states S) (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (P x).real {ω | ∃ t ≤ T, a ≤ |fluctuation d φ t ω|} ≤
      B / l.b * (weight l.c l.a x + l.C * T) := by
  have := hp.probability
  let E (n : ℕ) := {ω : Trajectory | (∀ t ≤ T, ω t ∈ Face.box S n) ∧
    ∃ t ≤ T, a ≤ |fluctuation d φ t ω|}
  have hm : Monotone E := by
    rintro m n h ω ⟨hω, he⟩
    exact ⟨fun t ht => Face.mem_box.mpr ⟨(Face.mem_box.mp (hω t ht)).1,
      (Face.mem_box.mp (hω t ht)).2.trans (by exact_mod_cast h)⟩, he⟩
  have he : {ω | ∃ t ≤ T, a ≤ |fluctuation d φ t ω|} ≤ᵐ[P x] ⋃ n, E n := by
    filter_upwards [Face.paths hp hx] with ω hω
    intro h
    have hc : Continuous (Face.chart S ∘ ω) :=
      (Face.continuous_chart S).comp_continuous ω.continuous hω
    obtain ⟨B, hb⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      hc.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt B
    exact mem_iUnion.mpr ⟨n, fun t ht => Face.mem_box.mpr
      ⟨hω t, (hb t ⟨bot_le, ht⟩).trans hn.le⟩, h⟩
  have ht : Tendsto (fun n => (P x).real (E n)) atTop (𝓝 ((P x).real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  refine (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)) (sq_nonneg a)).trans ?_
  refine le_of_tendsto (ht.const_mul (a ^ 2)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖Face.chart S x‖)] with n hn
  exact l.localized_hit hd hp hu hs hf hb hv (Face.mem_box.mpr ⟨hx, hn⟩) T ha

end Lyapunov
end WantedExt.Biology.StochasticRockPaperScissorsWanted
