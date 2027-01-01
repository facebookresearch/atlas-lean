/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.TreeGrassFire.Nonsingular
public import MathlibExt.Probability.Process.JumpFlow.Realization

/-!
# The savanna process as a realization of a jump flow

The competition flow, the fire intensity and the fire jump map form a jump flow. The processes of
the savanna model are the realizations of this jump flow in the state square, for the pre-fire
histories of the model.

## Main definitions

* `Params.jumpFlow`: the savanna model as a jump flow.

## Main results

* `Params.isRealization_of_isSavannaPDMP`: a process of the savanna model realizes the jump flow.
* `Params.isSavannaPDMP_of_isRealization`: a realization of the jump flow in the state square is a
  process of the savanna model.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TreeGrassFireWanted

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

section History

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ξ : ℝ≥0 → Ω → ℝ × ℝ}
  {fire : ℕ → Ω → ℝ≥0∞}

namespace Params

private lemma measurable_posAt (n : ℕ) (h1 : Measurable[m] (fire n))
    (h2 : Measurable[m] fun ω => ξ (fire n ω).toNNReal ω) :
    Measurable[m] (posAt ξ fire n) := by
  classical
  have h3 : posAt ξ fire n = fun ω => if fire n ω = ∞ then Sum.inr ()
      else Sum.inl (ξ (fire n ω).toNNReal ω) := by
    ext1 ω
    rw [posAt]
  rw [h3]
  exact Measurable.ite (h1 (measurableSet_singleton ∞)) measurable_const (measurable_inl.comp h2)

private lemma measurable_histAt (n : ℕ) (h0 : Measurable[m] (ξ 0))
    (h1 : ∀ i ≤ n, Measurable[m] (fire i))
    (h2 : ∀ i ≤ n, Measurable[m] fun ω => ξ (fire i ω).toNNReal ω) :
    Measurable[m] (histAt ξ fire n) := by
  have h3 : ∀ i : Fin (n + 1), i.val ≤ n := fun i => Nat.lt_succ_iff.1 i.2
  exact h0.prodMk (((@measurable_pi_iff _ _ _ m _ _).2 fun i => h1 i.val (h3 i)).prodMk
    ((@measurable_pi_iff _ _ _ m _ _).2 fun i =>
      measurable_posAt i.val (h1 i.val (h3 i)) (h2 i.val (h3 i))))

private lemma measurable_fire_of_histAt (n : ℕ) :
    Measurable[MeasurableSpace.comap (histAt ξ fire n) inferInstance] (fire n) :=
  ((measurable_pi_apply (Fin.last n)).comp measurable_snd.fst).comp
    (comap_measurable (histAt ξ fire n))

private lemma measurable_state_of_histAt (n : ℕ) :
    Measurable[MeasurableSpace.comap (histAt ξ fire n) inferInstance]
      fun ω => ξ (fire n ω).toNNReal ω := by
  -- the state is read off the last position, and off the initial state if there is no `n`-th fire
  obtain ⟨G, hG⟩ : ∃ G : (ℝ × ℝ) × ((ℝ × ℝ) ⊕ Unit) → ℝ × ℝ, G = fun q =>
      Sum.elim id (fun _ => 0) q.2 + (Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) q.2) • q.1 :=
    ⟨_, rfl⟩
  have hGm : Measurable G := by
    have h1 : Measurable (Sum.elim id (fun _ => 0) : (ℝ × ℝ) ⊕ Unit → ℝ × ℝ) :=
      measurable_id.sumElim measurable_const
    have h2 : Measurable (Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) : (ℝ × ℝ) ⊕ Unit → ℝ) :=
      measurable_const.sumElim measurable_const
    rw [hG]
    exact (h1.comp measurable_snd).add ((h2.comp measurable_snd).smul measurable_fst)
  have h1 : (fun ω => ξ (fire n ω).toNNReal ω) =
      (fun x : (ℝ × ℝ) × (Fin (n + 1) → ℝ≥0∞) × (Fin (n + 1) → (ℝ × ℝ) ⊕ Unit) =>
        G (x.1, x.2.2 (Fin.last n))) ∘ histAt ξ fire n := by
    ext1 ω
    simp only [Function.comp_apply, histAt, Fin.val_last, posAt, hG]
    split_ifs with h2
    · simp [h2]
    · simp
  rw [h1]
  exact (hGm.comp (measurable_fst.prodMk ((measurable_pi_apply (Fin.last n)).comp
    measurable_snd.snd))).comp (comap_measurable (histAt ξ fire n))

end Params

end History

namespace Params

variable (p : Params)

/-- **Extended fire intensity.** The fire intensity on the state square `[0,1]^2`, and zero outside
it. -/
noncomputable def intensity : ℝ × ℝ → ℝ := stateSpace.indicator p.lam

lemma intensity_of_mem {z : ℝ × ℝ} (hz : z ∈ stateSpace) : p.intensity z = p.lam z :=
  indicator_of_mem hz _

private lemma intensity_of_notMem {z : ℝ × ℝ} (hz : z ∉ stateSpace) : p.intensity z = 0 :=
  indicator_of_notMem hz _

lemma measurable_intensity : Measurable p.intensity := by
  classical
  have h : p.intensity = stateSpace.piecewise p.lam fun _ => 0 := by
    ext z
    by_cases hz : z ∈ stateSpace <;> simp [intensity, hz]
  rw [h]
  exact p.lam_cont.measurable_piecewise continuousOn_const measurableSet_stateSpace

lemma intensity_nonneg (z : ℝ × ℝ) : 0 ≤ p.intensity z :=
  indicator_nonneg (fun z (hz : z ∈ stateSpace) =>
    p.lam_nonneg z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2) z

lemma continuousOn_savannaFlow {z : ℝ × ℝ} (hz : z ∈ stateSpace) :
    ContinuousOn (fun s => p.savannaFlow s z) (Ici 0) := fun t ht =>
  (p.isFlow_savannaFlow.2.2.1 z hz t ht).continuousAt.continuousWithinAt

/-- **Jump flow of the savanna model.** The competition flow, the fire intensity and the fire jump
map; points outside the state square do not move and do not burn. -/
noncomputable def jumpFlow : JumpFlow (ℝ × ℝ) where
  flow := p.savannaFlow
  rate := p.intensity
  jump := p.jump
  bound := max p.lam_bounded.choose 0
  measurable_flow := p.measurable_savannaFlow
  measurable_rate := p.measurable_intensity
  measurable_jump := p.measurable_jump
  rate_nonneg := p.intensity_nonneg
  rate_le z := by
    by_cases hz : z ∈ stateSpace
    · rw [p.intensity_of_mem hz]
      exact ((le_abs_self _).trans
        (p.lam_bounded.choose_spec z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2)).trans (le_max_left _ _)
    · rw [p.intensity_of_notMem hz]
      exact le_max_right _ _
  continuousOn_rate_flow z := by
    by_cases hz : z ∈ stateSpace
    · have h1 : ContinuousOn (fun s => p.lam (p.savannaFlow s z)) (Ici 0) :=
        p.lam_cont.comp (p.continuousOn_savannaFlow hz) fun s hs => p.savannaFlow_mem hs hz
      exact h1.congr fun s hs => p.intensity_of_mem (p.savannaFlow_mem hs hz)
    · have h1 : (fun s => p.intensity (p.savannaFlow s z)) = fun _ => p.intensity z := by
        ext s
        rw [p.savannaFlow_of_notMem s hz]
      rw [h1]
      exact continuousOn_const
  flow_zero := p.savannaFlow_zero
  flow_add s t hs ht z := p.savannaFlow_add hs ht z

lemma hazard_jumpFlow {z : ℝ × ℝ} (hz : z ∈ stateSpace) (t : ℝ≥0) :
    p.jumpFlow.hazard z t = ∫ s in (0 : ℝ)..t, p.lam (p.savannaFlow s z) := by
  rw [p.jumpFlow.hazard_eq_intervalIntegral z t.coe_nonneg]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  exact p.intensity_of_mem (p.savannaFlow_mem hs.1 hz)

section Realization

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℝ≥0 → Ω → ℝ × ℝ} {fire : ℕ → Ω → ℝ≥0∞} {μ₀ : Measure (ℝ × ℝ)}

omit [IsProbabilityMeasure P] in
/-- The conditional survival probability of the model is the one of the jump flow. -/
private lemma ae_match_posAt_eq (hmem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω ∈ stateSpace) (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (match posAt ξ fire n ω with
      | Sum.inr () => 0
      | Sum.inl z => Real.exp
        (-(intervalIntegral (fun s => p.lam (p.savannaFlow s z)) 0 (t : ℝ) volume))) =
      {ω | fire n ω < ∞}.indicator
        (fun ω => Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t)) ω := by
  classical
  filter_upwards [hmem] with ω hω
  by_cases h : fire n ω = ∞
  · simp [posAt, h]
  · have h1 : ω ∈ {ω | fire n ω < ∞} := lt_top_iff_ne_top.2 h
    rw [indicator_of_mem h1, p.hazard_jumpFlow (hω _)]
    simp [posAt, h]

/-- The survival identity of a realization on an event, in terms of Bochner integrals. -/
private lemma measure_inter_eq_iff {n : ℕ} {t : ℝ≥0} (h1 : ∀ k, Measurable (fire k))
    (h2 : Measurable fun ω => ξ (fire n ω).toNNReal ω) (A : Set Ω) :
    P (A ∩ {ω | fire n ω + t < fire (n + 1) ω}) = ∫⁻ ω in A ∩ {ω | fire n ω < ∞},
        ENNReal.ofReal (Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t)) ∂P ↔
      ∫ ω in A, {ω | fire n ω < ∞}.indicator
        (fun ω => Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t)) ω ∂P =
      ∫ ω in A, {ω | fire n ω + t < fire (n + 1) ω}.indicator (1 : Ω → ℝ) ω ∂P := by
  have hW : MeasurableSet {ω | fire n ω + t < fire (n + 1) ω} :=
    measurableSet_lt ((h1 n).add_const _) (h1 (n + 1))
  have hT : MeasurableSet {ω | fire n ω < ∞} := h1 n measurableSet_Iio
  have hm : Measurable fun ω => Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t) :=
    Real.measurable_exp.comp (p.jumpFlow.measurable_hazard_comp measurable_const h2).neg
  have hint : Integrable (fun ω => Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t))
      (P.restrict (A ∩ {ω | fire n ω < ∞})) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    simpa using p.jumpFlow.hazard_nonneg _ _
  rw [setIntegral_indicator hT, setIntegral_indicator hW,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  have h3 : ∫ ω in A ∩ {ω | fire n ω + t < fire (n + 1) ω}, (1 : Ω → ℝ) ω ∂P =
      (P (A ∩ {ω | fire n ω + t < fire (n + 1) ω})).toReal := by
    simp [measureReal_def]
  rw [h3]
  have h4 : 0 ≤ ∫ ω in A ∩ {ω | fire n ω < ∞},
      Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t) ∂P :=
    integral_nonneg fun ω => (Real.exp_pos _).le
  constructor
  · intro h5
    rw [h5, ENNReal.toReal_ofReal h4]
  · intro h5
    rw [h5, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Processes of the savanna model realize its jump flow.** The histories of the realization are
the σ-algebras generated by the initial state, the fire times and the post-fire positions. -/
theorem isRealization_of_isSavannaPDMP (h : p.IsSavannaPDMP P ξ fire p.savannaFlow μ₀) :
    p.jumpFlow.IsRealization
      (fun n => MeasurableSpace.comap (histAt ξ fire n) inferInstance) P ξ fire := by
  obtain ⟨-, -, h3, h4, -, h6, h7, h8, h9, h10⟩ := h
  have hstate : ∀ n, Measurable fun ω => ξ (fire n ω).toNNReal ω := fun n =>
    h3.comp ((h4 n).ennreal_toNNReal.prodMk measurable_id)
  have hinit : Measurable (ξ 0) := h3.comp (measurable_const.prodMk measurable_id)
  have hle : ∀ n, MeasurableSpace.comap (histAt ξ fire n) inferInstance ≤ mΩ := fun n =>
    (measurable_histAt n hinit (fun i _ => h4 i) fun i _ => hstate i).comap_le
  refine
    { measurable_path := h3
      history_le := hle
      history_time := fun n => measurable_fire_of_histAt n
      history_state := fun n => measurable_state_of_histAt n
      time_zero := h7.mono fun ω hω => hω.1
      time_mono := h7.mono fun ω hω n => (hω.2 n).1
      time_lt := h7.mono fun ω hω n => (hω.2 n).2
      flow_between := h8
      jump_at := h9
      history_survival := fun n t A hA => ?_ }
  have hW : MeasurableSet {ω | fire n ω + t < fire (n + 1) ω} :=
    measurableSet_lt ((h4 n).add_const _) (h4 (n + 1))
  have hint : Integrable ({ω | fire n ω + t < fire (n + 1) ω}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hW
  rw [p.measure_inter_eq_iff h4 (hstate n) A, ← setIntegral_condExp (hle n) hint hA]
  refine setIntegral_congr_ae (hle n A hA) ?_
  filter_upwards [h10 n t, p.ae_match_posAt_eq h6 n t] with ω h11 h12 _
  exact h12.symm.trans h11.symm

/-- **Realizations of the jump flow are processes of the savanna model.** A realization of the jump
flow of the savanna model that almost surely stays in the state square, with increasing histories
that contain its initial state, is a process of the savanna model started from its initial law. -/
theorem isSavannaPDMP_of_isRealization {𝓕 : ℕ → MeasurableSpace Ω}
    (h : p.jumpFlow.IsRealization 𝓕 P ξ fire) (hmono : Monotone 𝓕)
    (hinit : ∀ n, Measurable[𝓕 n] (ξ 0)) (hlaw : P.map (ξ 0) = μ₀)
    (hmem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω ∈ stateSpace) :
    p.IsSavannaPDMP P ξ fire p.savannaFlow μ₀ := by
  refine ⟨p.isFlow_savannaFlow, fun t => (h.measurable_eval t).aemeasurable, h.measurable_path,
    h.measurable_time, hlaw, hmem, ?_, h.flow_between, h.jump_at, fun n t => ?_⟩
  · filter_upwards [h.time_zero, h.time_mono, h.time_lt] with ω h1 h2 h3
    exact ⟨h1, fun n => ⟨h2 n, h3 n⟩⟩
  have hR := h.mono_history (𝓖 := fun n => MeasurableSpace.comap (histAt ξ fire n) inferInstance)
    (fun n => (measurable_histAt (m := 𝓕 n) n (hinit n)
      (fun i hi => (h.history_time i).mono (hmono hi) le_rfl)
      (fun i hi => (h.history_state i).mono (hmono hi) le_rfl)).comap_le)
    (fun n => measurable_fire_of_histAt n) (fun n => measurable_state_of_histAt n)
  have hW : MeasurableSet {ω | fire n ω + t < fire (n + 1) ω} :=
    measurableSet_lt ((h.measurable_time n).add_const _) (h.measurable_time (n + 1))
  have hg : Measurable[MeasurableSpace.comap (histAt ξ fire n) inferInstance]
      ({ω | fire n ω < ∞}.indicator
        (fun ω => Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t))) :=
    (Real.measurable_exp.comp (p.jumpFlow.measurable_hazard.comp
      ((hR.history_state n).prodMk measurable_const)).neg).indicator
      (hR.history_time n measurableSet_Iio)
  have hint : Integrable ({ω | fire n ω < ∞}.indicator
      (fun ω => Real.exp (-p.jumpFlow.hazard (ξ (fire n ω).toNNReal ω) t))) P := by
    refine Integrable.of_bound (hg.mono (hR.history_le n) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    simpa using p.jumpFlow.hazard_nonneg _ _
  have h1 := ae_eq_condExp_of_forall_setIntegral_eq (hR.history_le n)
    ((integrable_const (1 : ℝ)).indicator hW) (fun s _ _ => hint.integrableOn)
    (fun s hs _ => (p.measure_inter_eq_iff h.measurable_time (h.measurable_state n) s).1
      (hR.history_survival n t s hs)) hg.aestronglyMeasurable
  filter_upwards [h1, p.ae_match_posAt_eq hmem n t] with ω h2 h3
  exact h2.symm.trans h3.symm

end Realization

end Params

end WantedExt.Biology.Ecology.TreeGrassFireWanted
