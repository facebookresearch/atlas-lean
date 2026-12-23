/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.JumpFlow.Semigroup
public import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.WithDensity

/-!
# Processes with jump times that realize a jump flow

A process with jump times *realizes* a jump flow if it follows the flow between two jumps, is moved
by the jump map at the jumps, and if its waiting times have the conditional laws prescribed by the
jump rate.

## Main definitions

* `ProbabilityTheory.JumpFlow.IsRealization`: realizations of a jump flow.

## Main results

* `ProbabilityTheory.JumpFlow.IsRealization.ae_exists_between`: the jump times do not accumulate.
* `ProbabilityTheory.JumpFlow.IsRealization.map_eval_eq`: the law at time `t` is the image of the
  initial law under the transition kernel of the jump flow.
* `ProbabilityTheory.JumpFlow.IsRealization.ae_mem_of_invariant`: a realization stays in a set that
  is stable under the flow and the jump map.
* `ProbabilityTheory.JumpFlow.IsRealization.ae_eq_flow`: without jump rate along its initial orbit,
  a realization follows this orbit.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.JumpFlow

variable {E : Type*} [MeasurableSpace E] (F : JumpFlow E)
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : ℕ → MeasurableSpace Ω} {P : Measure Ω}
  {ξ : ℝ≥0 → Ω → E} {T : ℕ → Ω → ℝ≥0∞}

/-- **Realization of a jump flow.** A jointly measurable process `ξ` with jump times `T n`, where
`T n = ∞` if fewer than `n` jumps occur. Almost surely, the jump times start at `T 0 = 0` and
increase strictly as long as they are finite, the path follows the flow between two consecutive
jump times, and it is moved by the jump map at each finite jump time `T (n + 1)`. The σ-algebra
`𝓕 n` is a history up to the `n`-th jump: it contains the time of this jump and the state `z` right
after it, and, conditionally on `𝓕 n` and on `T n < ∞`, the waiting time until the next jump exceeds
`t ≥ 0` with probability `exp (-hazard z t)`. -/
structure IsRealization (𝓕 : ℕ → MeasurableSpace Ω) (P : Measure Ω) (ξ : ℝ≥0 → Ω → E)
    (T : ℕ → Ω → ℝ≥0∞) : Prop where
  measurable_path : Measurable (Function.uncurry ξ)
  history_le : ∀ n, 𝓕 n ≤ mΩ
  history_time : ∀ n, Measurable[𝓕 n] (T n)
  history_state : ∀ n, Measurable[𝓕 n] fun ω => ξ (T n ω).toNNReal ω
  time_zero : ∀ᵐ ω ∂P, T 0 ω = 0
  time_mono : ∀ᵐ ω ∂P, ∀ n, T n ω ≤ T (n + 1) ω
  time_lt : ∀ᵐ ω ∂P, ∀ n, T n ω < ∞ → T n ω < T (n + 1) ω
  flow_between : ∀ᵐ ω ∂P, ∀ n, ∀ t : ℝ≥0, T n ω < t → t < T (n + 1) ω →
    ξ t ω = F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)
  jump_at : ∀ᵐ ω ∂P, ∀ n, T (n + 1) ω < ∞ → ξ (T (n + 1) ω).toNNReal ω =
    F.jump (F.flow ((T (n + 1) ω).toReal - (T n ω).toReal) (ξ (T n ω).toNNReal ω))
  history_survival : ∀ n, ∀ t : ℝ≥0, ∀ A : Set Ω, MeasurableSet[𝓕 n] A →
    P (A ∩ {ω | T n ω + t < T (n + 1) ω}) = ∫⁻ ω in A ∩ {ω | T n ω < ∞},
      ENNReal.ofReal (Real.exp (-F.hazard (ξ (T n ω).toNNReal ω) t)) ∂P

/-- The law of the first jump time, restricted to finite times. -/
private noncomputable def waiting : Kernel E ℝ :=
  Kernel.withDensity (Kernel.const E (volume.restrict (Ioi 0))) fun z s =>
    ENNReal.ofReal (F.density z s)

private instance instIsSFiniteKernelWaiting : IsSFiniteKernel F.waiting :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top

private lemma waiting_apply (z : E) : F.waiting z =
    (volume.restrict (Ioi 0)).withDensity fun s => ENNReal.ofReal (F.density z s) := by
  rw [waiting, Kernel.withDensity_apply _ (by
    change Measurable fun p : E × ℝ => ENNReal.ofReal (F.density p.1 p.2)
    fun_prop), Kernel.const_apply]

private lemma lintegral_waiting {G : ℝ → ℝ≥0∞} (hG : Measurable G) (z : E) :
    ∫⁻ s, G s ∂F.waiting z = ∫⁻ s in Ioi 0, ENNReal.ofReal (F.density z s) * G s := by
  rw [waiting_apply, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG]
  rfl

private lemma waiting_Iic (z : E) (u : ℝ) :
    F.waiting z (Iic u) = ENNReal.ofReal (1 - Real.exp (-F.hazard z u)) := by
  rw [waiting_apply, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, inter_comm, Ioi_inter_Iic, F.lintegral_density]

namespace IsRealization

variable {F} [IsProbabilityMeasure P] (h : F.IsRealization 𝓕 P ξ T)
include h

omit [IsProbabilityMeasure P] in
lemma measurable_time (n : ℕ) : Measurable (T n) := (h.history_time n).mono (h.history_le n) le_rfl

omit [IsProbabilityMeasure P] in
/-- The law of the next waiting time given the time and the state of the `n`-th jump. -/
private lemma survival (n : ℕ) (t : ℝ≥0) (A : Set (ℝ≥0∞ × E)) (hA : MeasurableSet A) :
    P ({ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞} ∩ {ω | T n ω + t < T (n + 1) ω}) =
      ∫⁻ ω in {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞},
        ENNReal.ofReal (Real.exp (-F.hazard (ξ (T n ω).toNNReal ω) t)) ∂P := by
  have h1 : MeasurableSet[𝓕 n] {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A} :=
    (h.history_time n).prodMk (h.history_state n) hA
  have h2 : MeasurableSet[𝓕 n] {ω | T n ω < ∞} := h.history_time n measurableSet_Iio
  have h3 := h.history_survival n t _ (h1.inter h2)
  rwa [inter_assoc _ {ω | T n ω < ∞} {ω | T n ω < ∞}, inter_self] at h3

omit [IsProbabilityMeasure P] in
-- The history may be replaced by a smaller one that still contains the time and state of each jump.
lemma mono_history {𝓖 : ℕ → MeasurableSpace Ω} (hle : ∀ n, 𝓖 n ≤ 𝓕 n)
    (ht : ∀ n, Measurable[𝓖 n] (T n)) (hs : ∀ n, Measurable[𝓖 n] fun ω => ξ (T n ω).toNNReal ω) :
    F.IsRealization 𝓖 P ξ T :=
  { h with
    history_le := fun n => (hle n).trans (h.history_le n)
    history_time := ht
    history_state := hs
    history_survival := fun n t A hA => h.history_survival n t A (hle n A hA) }

omit [IsProbabilityMeasure P] in
lemma measurable_state (n : ℕ) : Measurable fun ω => ξ (T n ω).toNNReal ω :=
  h.measurable_path.comp ((h.measurable_time n).ennreal_toNNReal.prodMk measurable_id)

omit [IsProbabilityMeasure P] in
lemma measurable_eval (t : ℝ≥0) : Measurable (ξ t) :=
  h.measurable_path.comp (measurable_const.prodMk measurable_id)

/-- The probability that the `n`-th jump occurs by time `t` decreases geometrically in `n`. -/
private lemma measure_time_le (t : ℝ≥0) (n : ℕ) :
    P {ω | T n ω ≤ t} ≤ ENNReal.ofReal (1 - Real.exp (-(F.bound * t))) ^ n := by
  induction n with
  | zero => simpa using prob_le_one
  | succ n ih =>
    have hC : ∀ ω, Real.exp (-(F.bound * t)) ≤
        Real.exp (-F.hazard (ξ (T n ω).toNNReal ω) t) := fun ω =>
      Real.exp_le_exp.2 (neg_le_neg (F.hazard_le _ t.coe_nonneg))
    have hA : MeasurableSet {x : ℝ≥0∞ × E | x.1 ≤ t} := measurableSet_le (by fun_prop) (by fun_prop)
    have hS : {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ {x : ℝ≥0∞ × E | x.1 ≤ t} ∧ T n ω < ∞} =
        {ω | T n ω ≤ t} := by
      ext ω
      exact ⟨fun hω => hω.1, fun hω => ⟨hω, lt_of_le_of_lt hω ENNReal.coe_lt_top⟩⟩
    have h1 := h.survival n t _ hA
    rw [hS] at h1
    have hm1 : MeasurableSet {ω | T n ω ≤ t} := measurableSet_le (h.measurable_time n) (by fun_prop)
    have hm2 : MeasurableSet {ω | T n ω + t < T (n + 1) ω} :=
      measurableSet_lt ((h.measurable_time n).add_const _) (h.measurable_time (n + 1))
    have h2 : ENNReal.ofReal (Real.exp (-(F.bound * t))) * P {ω | T n ω ≤ t} ≤
        P ({ω | T n ω ≤ t} ∩ {ω | T n ω + t < T (n + 1) ω}) := by
      rw [h1, ← setLIntegral_const]
      exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hC ω)
    have h3 : P {ω | T (n + 1) ω ≤ t} ≤
        P ({ω | T n ω ≤ t} \ {ω | T n ω + t < T (n + 1) ω}) := by
      refine measure_mono_ae ?_
      filter_upwards [h.time_mono] with ω hω hω1
      refine ⟨(hω n).trans hω1, fun hω2 => ?_⟩
      exact absurd (lt_of_le_of_lt le_add_self hω2) (not_lt.2 hω1)
    have hexp1 : Real.exp (-(F.bound * t)) ≤ 1 := by
      obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
      have := F.hazard_nonneg (ξ (T n ω).toNNReal ω) t
      exact (hC ω).trans (Real.exp_le_one_iff.2 (by linarith))
    calc P {ω | T (n + 1) ω ≤ t}
        ≤ P ({ω | T n ω ≤ t} \ {ω | T n ω + t < T (n + 1) ω}) := h3
      _ = P {ω | T n ω ≤ t} - P ({ω | T n ω ≤ t} ∩ {ω | T n ω + t < T (n + 1) ω}) := by
          rw [← sdiff_self_inter, measure_sdiff inter_subset_left (hm1.inter hm2).nullMeasurableSet
            (measure_ne_top _ _)]
      _ ≤ P {ω | T n ω ≤ t} - ENNReal.ofReal (Real.exp (-(F.bound * t))) * P {ω | T n ω ≤ t} :=
          tsub_le_tsub_left h2 _
      _ = ENNReal.ofReal (1 - Real.exp (-(F.bound * t))) * P {ω | T n ω ≤ t} := by
          rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one,
            ENNReal.sub_mul (fun _ _ => measure_ne_top _ _), one_mul]
      _ ≤ _ := by
          rw [pow_succ']
          gcongr

private lemma tendsto_measure_time_le (t : ℝ≥0) :
    Tendsto (fun n => P {ω | T n ω ≤ t}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    (h.measure_time_le t)
  refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith [Real.exp_pos (-(F.bound * t))])

/-- **No explosion.** Almost surely, every time `t` lies between two consecutive jump times: there
is an `n` with `T n ≤ t < T (n + 1)`. -/
theorem ae_exists_between : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ n, T n ω ≤ t ∧ t < T (n + 1) ω := by
  have h1 : ∀ N : ℕ, ∀ᵐ ω ∂P, ∃ n, (N : ℝ≥0∞) < T n ω := by
    intro N
    have h2 : P {ω | ∀ n, T n ω ≤ ((N : ℝ≥0) : ℝ≥0∞)} = 0 := by
      refine le_antisymm (ge_of_tendsto' (h.tendsto_measure_time_le N) fun n => ?_) zero_le
      exact measure_mono fun ω hω => hω n
    rw [ae_iff]
    refine measure_mono_null ?_ h2
    intro ω hω n
    simp only [not_exists, not_lt, mem_ofPred_eq] at hω
    simpa using hω n
  filter_upwards [ae_all_iff.2 h1, h.time_zero] with ω hω h0 t
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ≥0)
  have hex : ∃ n, (t : ℝ≥0∞) < T n ω := by
    obtain ⟨n, hn⟩ := hω N
    refine ⟨n, lt_trans ?_ hn⟩
    have : (t : ℝ≥0∞) < ((N : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hN
    simpa using this
  classical
  have hpos : Nat.find hex ≠ 0 := by
    intro h2
    have h3 := Nat.find_spec hex
    rw [h2, h0] at h3
    exact not_lt_zero h3
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨k, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  have := Nat.find_spec hex
  rwa [hk] at this

/-- The joint law of the time and state of the `n`-th jump and of the next, finite, waiting time. -/
private lemma lintegral_next (n : ℕ) {G : (ℝ≥0∞ × E) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in {ω | T (n + 1) ω < ∞}, G ((T n ω, ξ (T n ω).toNNReal ω),
        (T (n + 1) ω).toReal - (T n ω).toReal) ∂P =
      ∫⁻ ω in {ω | T n ω < ∞}, (∫⁻ s in Ioi 0, ENNReal.ofReal
        (F.density (ξ (T n ω).toNNReal ω) s) * G ((T n ω, ξ (T n ω).toNNReal ω), s)) ∂P := by
  have hX : Measurable fun ω => (T n ω, ξ (T n ω).toNNReal ω) :=
    (h.measurable_time n).prodMk (h.measurable_state n)
  have hτ : Measurable fun ω => (T (n + 1) ω).toReal - (T n ω).toReal :=
    (h.measurable_time (n + 1)).ennreal_toReal.sub (h.measurable_time n).ennreal_toReal
  have hfin : ∀ k, MeasurableSet {ω | T k ω < ∞} := fun k =>
    measurableSet_lt (h.measurable_time k) measurable_const
  have key : (P.restrict {ω | T (n + 1) ω < ∞}).map (fun ω => ((T n ω, ξ (T n ω).toNNReal ω),
      (T (n + 1) ω).toReal - (T n ω).toReal)) =
      ((P.restrict {ω | T n ω < ∞}).map fun ω => (T n ω, ξ (T n ω).toNNReal ω)) ⊗ₘ
        (F.waiting.comap Prod.snd measurable_snd) := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    have hXA : MeasurableSet {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A} := hX hA
    have hS : MeasurableSet {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞} :=
      hXA.inter (hfin n)
    have hlaw : (P.restrict ({ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A} ∩ {ω | T (n + 1) ω < ∞})).map
        (fun ω => (T (n + 1) ω).toReal - (T n ω).toReal) =
        (P.restrict {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞}).bind
          (F.waiting.comap (fun ω => ξ (T n ω).toNNReal ω) (h.measurable_state n)) := by
      refine Measure.ext_of_Iic _ _ fun u => ?_
      rw [Measure.map_apply hτ measurableSet_Iic, Measure.restrict_apply (hτ measurableSet_Iic),
        Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable _)]
      simp_rw [Kernel.comap_apply, waiting_Iic]
      rcases lt_or_ge u 0 with hu | hu
      · simp_rw [F.hazard_of_nonpos _ hu.le]
        simp only [neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero, lintegral_zero]
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [h.time_mono] with ω hω hω1
        have h2 := ENNReal.toReal_mono hω1.2.2.ne (hω n)
        have h3 : (T (n + 1) ω).toReal - (T n ω).toReal ≤ u := hω1.1
        linarith
      · lift u to ℝ≥0 using hu
        have hW : MeasurableSet {ω | T n ω + u < T (n + 1) ω} :=
          measurableSet_lt ((h.measurable_time n).add_const _) (h.measurable_time (n + 1))
        have a1 : P ((fun ω => (T (n + 1) ω).toReal - (T n ω).toReal) ⁻¹' Iic (u : ℝ) ∩
            ({ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A} ∩ {ω | T (n + 1) ω < ∞})) =
            P ({ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞} \
              {ω | T n ω + u < T (n + 1) ω}) := by
          refine measure_congr ?_
          filter_upwards [h.time_mono] with ω hω
          refine ⟨fun hω1 => ⟨⟨hω1.2.1, (hω n).trans_lt hω1.2.2⟩,
            fun hω2 : T n ω + u < T (n + 1) ω => not_lt.2 ?_ hω2⟩, fun hω1 => ?_⟩
          · have h3 : (T (n + 1) ω).toReal - (T n ω).toReal ≤ u := hω1.1
            have h4 : T n ω ≠ ∞ := ((hω n).trans_lt hω1.2.2).ne
            rw [← ENNReal.toReal_le_toReal hω1.2.2.ne (by finiteness),
              ENNReal.toReal_add h4 (by simp), ENNReal.coe_toReal]
            linarith
          · have h4 : T n ω ≠ ∞ := hω1.1.2.ne
            have h5 : T (n + 1) ω ≤ T n ω + u := not_lt.1 hω1.2
            have h6 : T (n + 1) ω < ∞ := h5.trans_lt (by finiteness)
            refine ⟨?_, hω1.1.1, h6⟩
            rw [← ENNReal.toReal_le_toReal h6.ne (by finiteness),
              ENNReal.toReal_add h4 (by simp), ENNReal.coe_toReal] at h5
            change (T (n + 1) ω).toReal - (T n ω).toReal ≤ u
            linarith
        have a2 := measure_inter_add_sdiff (μ := P)
          {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞} hW
        have a3 : ∫⁻ ω in {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞},
            ENNReal.ofReal (Real.exp (-F.hazard (ξ (T n ω).toNNReal ω) u)) ∂P +
            ∫⁻ ω in {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞},
              ENNReal.ofReal (1 - Real.exp (-F.hazard (ξ (T n ω).toNNReal ω) u)) ∂P =
            P {ω | (T n ω, ξ (T n ω).toNNReal ω) ∈ A ∧ T n ω < ∞} := by
          have hm : Measurable fun ω =>
              ENNReal.ofReal (Real.exp (-F.hazard (ξ (T n ω).toNNReal ω) u)) :=
            (Real.measurable_exp.comp (F.measurable_hazard_comp measurable_const
              (h.measurable_state n)).neg).ennreal_ofReal
          rw [← lintegral_add_left hm]
          simp_rw [F.ofReal_exp_add_ofReal_one_sub]
          simp
        rw [a1]
        rw [← h.survival n u A hA] at a3
        exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 (a2.trans a3.symm)
    have h1 := congrArg (fun ν => ν B) hlaw
    rw [Measure.map_apply hτ hB, Measure.restrict_apply (hτ hB),
      Measure.bind_apply hB (Kernel.aemeasurable _)] at h1
    rw [Measure.map_apply (hX.prodMk hτ) (hA.prod hB), Measure.restrict_apply
      ((hX.prodMk hτ) (hA.prod hB)), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe _ hB) hX, Measure.restrict_restrict (hX hA)]
    refine Eq.trans ?_ h1
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
    tauto
  have h2 := congrArg (fun ν => ∫⁻ x, G x ∂ν) key
  rw [lintegral_map hG (hX.prodMk hτ), Measure.lintegral_compProd hG,
    lintegral_map (hG.lintegral_kernel_prod_right') hX] at h2
  rw [h2]
  refine lintegral_congr fun ω => ?_
  rw [Kernel.comap_apply]
  exact F.lintegral_waiting (hG.comp measurable_prodMk_left) _

/-- The joint law of the `n`-th jump and of the next one, on the event that the latter occurs by
time `t`. -/
private lemma lintegral_next_le (n : ℕ) (t : ℝ≥0) {g : (ℝ≥0∞ × E) × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | T (n + 1) ω ≤ t}, g ((T n ω, ξ (T n ω).toNNReal ω),
        (T (n + 1) ω).toReal - (T n ω).toReal) ∂P =
      ∫⁻ ω in {ω | T n ω ≤ t}, (∫⁻ s in Ioc 0 ((t : ℝ) - (T n ω).toReal), ENNReal.ofReal
        (F.density (ξ (T n ω).toNNReal ω) s) * g ((T n ω, ξ (T n ω).toNNReal ω), s)) ∂P := by
  have hA : MeasurableSet {x : (ℝ≥0∞ × E) × ℝ | x.1.1 ≤ t ∧ x.2 ≤ (t : ℝ) - x.1.1.toReal} := by
    have h1 : MeasurableSet {x : (ℝ≥0∞ × E) × ℝ | x.1.1 ≤ t} :=
      measurableSet_le measurable_fst.fst measurable_const
    have h2 : MeasurableSet {x : (ℝ≥0∞ × E) × ℝ | x.2 ≤ (t : ℝ) - x.1.1.toReal} :=
      measurableSet_le measurable_snd (measurable_const.sub measurable_fst.fst.ennreal_toReal)
    exact h1.inter h2
  have hle : ∀ k, MeasurableSet {ω | T k ω ≤ t} := fun k =>
    measurableSet_le (h.measurable_time k) measurable_const
  have hfin : ∀ k, MeasurableSet {ω | T k ω < ∞} := fun k =>
    measurableSet_lt (h.measurable_time k) measurable_const
  have h1 := h.lintegral_next n (hg.indicator hA)
  have h2 : ∀ k, {ω | T k ω ≤ t} ⊆ {ω | T k ω < ∞} := fun k ω hω =>
    lt_of_le_of_lt hω ENNReal.coe_lt_top
  rw [← lintegral_indicator (hfin _), ← lintegral_indicator (hfin _)] at h1
  rw [← lintegral_indicator (hle _), ← lintegral_indicator (hle _)]
  refine Eq.trans (lintegral_congr_ae ?_) (h1.trans (lintegral_congr fun ω => ?_))
  · filter_upwards [h.time_mono] with ω hω
    by_cases h3 : T (n + 1) ω < ∞
    · have h4 : T n ω < ∞ := (hω n).trans_lt h3
      have h5 : (T n ω ≤ t ∧ (T (n + 1) ω).toReal - (T n ω).toReal ≤ (t : ℝ) - (T n ω).toReal) ↔
          T (n + 1) ω ≤ t := by
        rw [sub_le_sub_iff_right, ← ENNReal.coe_toReal t,
          ENNReal.toReal_le_toReal h3.ne ENNReal.coe_ne_top]
        exact ⟨fun h => h.2, fun h => ⟨(hω n).trans h, h⟩⟩
      simp only [indicator, mem_ofPred_eq, h3, ite_true, h5]
    · have h4 : ¬ T (n + 1) ω ≤ t := fun h => h3 (h2 _ h)
      simp [indicator, h3, h4]
  · by_cases h3 : T n ω ≤ t
    · have h4 : T n ω < ∞ := h2 n h3
      simp only [indicator, mem_ofPred_eq, h3, h4, ite_true, true_and]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s => ?_
      by_cases h5 : 0 < s <;> by_cases h6 : s ≤ (t : ℝ) - (T n ω).toReal <;>
        simp [indicator, h5, h6]
    · simp [indicator, h3]

/-- Conditioning on the next jump: the expected value given the `n`-th jump splits into the event
that no further jump occurs by time `t` and the expected value given the `(n+1)`-st jump. -/
private lemma lintegral_transition_step (n : ℕ) (t : ℝ≥0) {B : Set E} (hB : MeasurableSet B) :
    ∫⁻ ω in {ω | T n ω ≤ t},
        F.transition ((t : ℝ) - (T n ω).toReal, ξ (T n ω).toNNReal ω) B ∂P =
      ∫⁻ ω in {ω | T n ω ≤ t} \ {ω | T (n + 1) ω ≤ t}, B.indicator 1 (ξ t ω) ∂P +
      ∫⁻ ω in {ω | T (n + 1) ω ≤ t},
        F.transition ((t : ℝ) - (T (n + 1) ω).toReal, ξ (T (n + 1) ω).toNNReal ω) B ∂P := by
  have hle : ∀ k, MeasurableSet {ω | T k ω ≤ t} := fun k =>
    measurableSet_le (h.measurable_time k) measurable_const
  have hB1 : Measurable (B.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hB
  have hV : Measurable fun q : ℝ × E => F.transition q B := Kernel.measurable_coe _ hB
  have hz := h.measurable_state n
  have hr : Measurable fun ω => (t : ℝ) - (T n ω).toReal :=
    measurable_const.sub (h.measurable_time n).ennreal_toReal
  have hfl : Measurable fun ω => B.indicator (1 : E → ℝ≥0∞)
      (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)) :=
    hB1.comp (F.measurable_flow_comp hr hz)
  have hexp : Measurable fun ω => ENNReal.ofReal (Real.exp
      (-F.hazard (ξ (T n ω).toNNReal ω) ((t : ℝ) - (T n ω).toReal))) :=
    (Real.measurable_exp.comp (F.measurable_hazard_comp hr hz).neg).ennreal_ofReal
  have hmul : Measurable fun ω => ENNReal.ofReal (Real.exp
      (-F.hazard (ξ (T n ω).toNNReal ω) ((t : ℝ) - (T n ω).toReal))) * B.indicator (1 : E → ℝ≥0∞)
      (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)) := hexp.mul hfl
  -- the part with a further jump
  have eA := h.lintegral_next_le n t (g := fun x => F.transition
    ((t : ℝ) - x.1.1.toReal - x.2, F.jump (F.flow x.2 x.1.2)) B)
    (hV.comp (((measurable_const.sub measurable_fst.fst.ennreal_toReal).sub measurable_snd).prodMk
      (by fun_prop)))
  have eA' : ∫⁻ ω in {ω | T (n + 1) ω ≤ t}, F.transition ((t : ℝ) - (T (n + 1) ω).toReal,
      ξ (T (n + 1) ω).toNNReal ω) B ∂P = ∫⁻ ω in {ω | T (n + 1) ω ≤ t}, F.transition
      ((t : ℝ) - (T n ω).toReal - ((T (n + 1) ω).toReal - (T n ω).toReal), F.jump (F.flow
        ((T (n + 1) ω).toReal - (T n ω).toReal) (ξ (T n ω).toNNReal ω))) B ∂P := by
    refine setLIntegral_congr_fun_ae (hle _) ?_
    filter_upwards [h.jump_at] with ω hω hω1
    rw [hω n (lt_of_le_of_lt hω1 ENNReal.coe_lt_top)]
    congr 3
    ring
  -- the part without a further jump
  have eB := h.lintegral_next_le n t (g := fun x => B.indicator 1
    (F.flow ((t : ℝ) - x.1.1.toReal) x.1.2)) (hB1.comp (F.measurable_flow_comp
      (measurable_const.sub measurable_fst.fst.ennreal_toReal) measurable_fst.snd))
  have hne : ∀ x : E, B.indicator (1 : E → ℝ≥0∞) x ≠ ∞ := fun x => by
    by_cases hx : x ∈ B <;> simp [hx]
  simp_rw [fun ω => lintegral_mul_const' (μ := volume.restrict (Ioc 0 ((t : ℝ) - (T n ω).toReal))) _
    (fun s => ENNReal.ofReal (F.density (ξ (T n ω).toNNReal ω) s))
    (hne (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω))), F.lintegral_density] at eB
  have eC := lintegral_inter_add_sdiff (μ := P) (fun ω => B.indicator (1 : E → ℝ≥0∞)
    (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω))) {ω | T n ω ≤ t} (hle (n + 1))
  have eC' : {ω | T n ω ≤ t} ∩ {ω | T (n + 1) ω ≤ t} =ᵐ[P] {ω | T (n + 1) ω ≤ t} := by
    filter_upwards [h.time_mono] with ω hω
    exact ⟨fun h1 => h1.2, fun h1 => ⟨(hω n).trans h1, h1⟩⟩
  rw [setLIntegral_congr eC', eB] at eC
  have eD : ∫⁻ ω in {ω | T n ω ≤ t}, B.indicator (1 : E → ℝ≥0∞)
      (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)) ∂P =
      ∫⁻ ω in {ω | T n ω ≤ t}, ENNReal.ofReal (1 - Real.exp
        (-F.hazard (ξ (T n ω).toNNReal ω) ((t : ℝ) - (T n ω).toReal))) * B.indicator 1
        (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)) ∂P +
      ∫⁻ ω in {ω | T n ω ≤ t}, ENNReal.ofReal (Real.exp
        (-F.hazard (ξ (T n ω).toNNReal ω) ((t : ℝ) - (T n ω).toReal))) * B.indicator 1
        (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)) ∂P := by
    rw [← lintegral_add_right _ hmul]
    refine lintegral_congr fun ω => ?_
    rw [← add_mul, add_comm, F.ofReal_exp_add_ofReal_one_sub, one_mul]
  have hfin : ∫⁻ ω in {ω | T n ω ≤ t}, ENNReal.ofReal (1 - Real.exp
      (-F.hazard (ξ (T n ω).toNNReal ω) ((t : ℝ) - (T n ω).toReal))) * B.indicator 1
      (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)) ∂P ≠ ∞ := by
    rw [← eB]
    refine ne_top_of_le_ne_top (b := 1) (by simp) ?_
    calc _ ≤ ∫⁻ _ in {ω | T (n + 1) ω ≤ t}, 1 ∂P := by
          refine lintegral_mono fun ω => ?_
          exact indicator_le (fun _ _ => le_rfl) _ |>.trans (by simp)
      _ ≤ 1 := by simpa using prob_le_one
  have eE := (ENNReal.add_right_inj hfin).1 (eC.trans eD)
  have eF : ∫⁻ ω in {ω | T n ω ≤ t} \ {ω | T (n + 1) ω ≤ t}, B.indicator 1 (ξ t ω) ∂P =
      ∫⁻ ω in {ω | T n ω ≤ t} \ {ω | T (n + 1) ω ≤ t}, B.indicator (1 : E → ℝ≥0∞)
        (F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω)) ∂P := by
    refine setLIntegral_congr_fun_ae (MeasurableSet.diff (hle n) (hle (n + 1))) ?_
    filter_upwards [h.flow_between] with ω hω hω1
    have h1 : T n ω ≤ t := hω1.1
    have h2 : (t : ℝ≥0∞) < T (n + 1) ω := not_le.1 hω1.2
    rcases h1.lt_or_eq with h3 | h3
    · rw [hω n t h3 h2]
    · rw [h3]
      simp [F.flow_zero]
  rw [eF, eE, eA', eA, ← lintegral_add_left hmul]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_indicator_one hB, F.lintegral_transition hB1]
  simp_rw [lintegral_indicator_one hB]

private lemma measure_eval_mem (t : ℝ≥0) {B : Set E} (hB : MeasurableSet B) :
    P {ω | ξ t ω ∈ B} = ∫⁻ ω, F.transition (t, ξ 0 ω) B ∂P := by
  have hle : ∀ k, MeasurableSet {ω | T k ω ≤ t} := fun k =>
    measurableSet_le (h.measurable_time k) measurable_const
  -- the expected value given the first `n` jumps does not depend on `n`
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ≥0∞, ∀ n, a n = ∫⁻ ω in {ω | T n ω ≤ t},
      F.transition ((t : ℝ) - (T n ω).toReal, ξ (T n ω).toNNReal ω) B ∂P +
      P ({ω | ξ t ω ∈ B} \ {ω | T n ω ≤ t}) := ⟨_, fun _ => rfl⟩
  have hU : MeasurableSet {ω | ξ t ω ∈ B} := h.measurable_eval t hB
  have hstep : ∀ n, a n = a (n + 1) := by
    intro n
    have h1 : ∫⁻ ω in {ω | T n ω ≤ t} \ {ω | T (n + 1) ω ≤ t}, B.indicator 1 (ξ t ω) ∂P =
        P (({ω | ξ t ω ∈ B} \ {ω | T (n + 1) ω ≤ t}) ∩ {ω | T n ω ≤ t}) := by
      have h2 : ∀ ω, B.indicator (1 : E → ℝ≥0∞) (ξ t ω) =
          {ω | ξ t ω ∈ B}.indicator (1 : Ω → ℝ≥0∞) ω := fun ω => by
        by_cases hω : ξ t ω ∈ B <;> simp [hω]
      simp_rw [h2]
      rw [lintegral_indicator_one hU, Measure.restrict_apply hU]
      congr 1
      ext ω
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    have h3 : P (({ω | ξ t ω ∈ B} \ {ω | T (n + 1) ω ≤ t}) \ {ω | T n ω ≤ t}) =
        P ({ω | ξ t ω ∈ B} \ {ω | T n ω ≤ t}) := by
      refine measure_congr ?_
      filter_upwards [h.time_mono] with ω hω
      exact ⟨fun h4 => ⟨h4.1.1, h4.2⟩, fun h4 => ⟨⟨h4.1, fun h5 => h4.2 ((hω n).trans h5)⟩, h4.2⟩⟩
    rw [ha, ha, h.lintegral_transition_step n t hB, h1, ← h3,
      ← measure_inter_add_sdiff ({ω | ξ t ω ∈ B} \ {ω | T (n + 1) ω ≤ t}) (hle n)]
    ring
  have hconst : ∀ n, a n = a 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← hstep, ih]
  have h0 : a 0 = ∫⁻ ω, F.transition (t, ξ 0 ω) B ∂P := by
    have h1 : {ω | T 0 ω ≤ t} =ᵐ[P] univ := by
      filter_upwards [h.time_zero] with ω hω
      exact ⟨fun _ => mem_univ _, fun _ => by simp [hω]⟩
    have h2 : P ({ω | ξ t ω ∈ B} \ {ω | T 0 ω ≤ t}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h.time_zero] with ω hω h3
      exact h3.2 (by simp [hω])
    rw [ha, h2, add_zero, setLIntegral_congr h1, Measure.restrict_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [h.time_zero] with ω hω
    simp [hω]
  have hlim := h.tendsto_measure_time_le t
  rw [← h0]
  refine le_antisymm ?_ ?_
  · have h1 : ∀ n, P {ω | ξ t ω ∈ B} ≤ a 0 + P {ω | T n ω ≤ t} := fun n => by
      rw [← hconst n, ha]
      calc P {ω | ξ t ω ∈ B} ≤ P (({ω | ξ t ω ∈ B} \ {ω | T n ω ≤ t}) ∪ {ω | T n ω ≤ t}) := by
            refine measure_mono ?_
            rw [sdiff_union_self]
            exact subset_union_left
        _ ≤ P ({ω | ξ t ω ∈ B} \ {ω | T n ω ≤ t}) + P {ω | T n ω ≤ t} := measure_union_le _ _
        _ ≤ _ := by
            gcongr
            exact le_add_self
    have h2 := hlim.const_add (a 0)
    rw [add_zero] at h2
    exact ge_of_tendsto' h2 h1
  · have h1 : ∀ n, a 0 ≤ P {ω | T n ω ≤ t} + P {ω | ξ t ω ∈ B} := fun n => by
      rw [← hconst n, ha]
      refine add_le_add ?_ (measure_mono sdiff_subset)
      calc _ ≤ ∫⁻ _ in {ω | T n ω ≤ t}, 1 ∂P := lintegral_mono fun ω => prob_le_one
        _ = _ := by simp
    have h2 := hlim.add_const (P {ω | ξ t ω ∈ B})
    rw [zero_add] at h2
    exact ge_of_tendsto' h2 h1

/-- **One-time laws of a realization.** The law of a realization of a jump flow at time `t` is the
image of its initial law under the transition kernel of the jump flow at time `t`. In particular it
depends only on the jump flow and the initial law. -/
theorem map_eval_eq (t : ℝ≥0) : P.map (ξ t) = F.kernelAt t ∘ₘ P.map (ξ 0) := by
  ext B hB
  rw [Measure.map_apply (h.measurable_eval t) hB, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (h.measurable_eval 0)]
  exact h.measure_eval_mem t hB

omit [IsProbabilityMeasure P] in
/-- Between two jumps, the time of the first one included, the path follows the flow. -/
private lemma ae_eval_eq : ∀ᵐ ω ∂P, ∀ n, ∀ t : ℝ≥0, T n ω ≤ t → t < T (n + 1) ω →
    ξ t ω = F.flow ((t : ℝ) - (T n ω).toReal) (ξ (T n ω).toNNReal ω) := by
  filter_upwards [h.flow_between] with ω hω n t h1 h2
  rcases h1.lt_or_eq with h3 | h3
  · exact hω n t h3 h2
  · rw [h3]
    simp [F.flow_zero]

/-- **Invariant sets.** Let `S` be a set that is stable under the flow at nonnegative times and
under the jump map. If the initial state of a realization lies in `S` almost surely, then almost
surely the whole path lies in `S`. -/
theorem ae_mem_of_invariant {S : Set E} (hflow : ∀ z ∈ S, ∀ t, 0 ≤ t → F.flow t z ∈ S)
    (hjump : ∀ z ∈ S, F.jump z ∈ S) (h0 : ∀ᵐ ω ∂P, ξ 0 ω ∈ S) : ∀ᵐ ω ∂P, ∀ t, ξ t ω ∈ S := by
  filter_upwards [h0, h.time_zero, h.time_mono, h.jump_at, h.ae_eval_eq, h.ae_exists_between]
    with ω h1 h2 h3 h4 h5 h6 t
  have h7 : ∀ n, T n ω < ∞ → ξ (T n ω).toNNReal ω ∈ S := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa [h2] using h1
    | succ n ih =>
      intro h8
      rw [h4 n h8]
      exact hjump _ (hflow _ (ih ((h3 n).trans_lt h8)) _
        (sub_nonneg.2 (ENNReal.toReal_mono h8.ne (h3 n))))
  obtain ⟨n, h8, h9⟩ := h6 t
  rw [h5 n t h8 h9]
  exact hflow _ (h7 n (h8.trans_lt ENNReal.coe_lt_top)) _
    (sub_nonneg.2 (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top h8))

/-- **No jump without jump rate.** If almost surely the cumulative jump rate vanishes along the
orbit of the initial state, then almost surely no jump occurs. -/
theorem ae_time_eq_top (h0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F.hazard (ξ 0 ω) t = 0) :
    ∀ᵐ ω ∂P, ∀ n, 1 ≤ n → T n ω = ∞ := by
  have h1 : ∀ N : ℕ, ∀ᵐ ω ∂P, (N : ℝ≥0∞) < T 1 ω := by
    intro N
    have h2 := h.survival 0 N univ MeasurableSet.univ
    have h3 : ∀ᵐ ω ∂P, ω ∈ {ω | (T 0 ω, ξ (T 0 ω).toNNReal ω) ∈ univ ∧ T 0 ω < ∞} := by
      filter_upwards [h.time_zero] with ω hω
      exact ⟨mem_univ _, by simp [hω]⟩
    have h4 : ∫⁻ ω in {ω | (T 0 ω, ξ (T 0 ω).toNNReal ω) ∈ univ ∧ T 0 ω < ∞},
        ENNReal.ofReal (Real.exp (-F.hazard (ξ (T 0 ω).toNNReal ω) (N : ℝ≥0))) ∂P = 1 := by
      rw [Measure.restrict_eq_self_of_ae_mem h3, lintegral_congr_ae (g := fun _ => 1)]
      · simp
      · filter_upwards [h0, h.time_zero] with ω h5 h6
        have h7 := h5 N
        rw [NNReal.coe_natCast] at h7
        simp [h6, h7]
    have h7 : P {ω | T 0 ω + (N : ℝ≥0) < T (0 + 1) ω} = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [← h4, ← h2]
      exact measure_mono inter_subset_right
    have h8 : MeasurableSet {ω | T 0 ω + (N : ℝ≥0) < T (0 + 1) ω} :=
      measurableSet_lt ((h.measurable_time 0).add_const _) (h.measurable_time 1)
    have h9 := (prob_compl_eq_zero_iff h8).2 h7
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h9, h.time_zero] with ω h10 h11
    have h12 : T 0 ω + (N : ℝ≥0) < T (0 + 1) ω := by
      by_contra h13
      exact h10 h13
    simpa [h11] using h12
  filter_upwards [ae_all_iff.2 h1, h.time_mono] with ω h2 h3 n hn
  have h4 : T 1 ω = ∞ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge r
    refine le_trans ?_ (h2 N).le
    exact_mod_cast hN
  exact top_le_iff.1 (h4 ▸ monotone_nat_of_le_succ h3 hn)

/-- **Deterministic motion without jump rate.** If almost surely the cumulative jump rate vanishes
along the orbit of the initial state, then almost surely the path is this orbit. -/
theorem ae_eq_flow (h0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F.hazard (ξ 0 ω) t = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω = F.flow t (ξ 0 ω) := by
  filter_upwards [h.ae_time_eq_top h0, h.time_zero, h.ae_eval_eq] with ω h1 h2 h3 t
  have h4 := h3 0 t (by simp [h2]) (by rw [h1 (0 + 1) le_rfl]; exact ENNReal.coe_lt_top)
  rw [h4, h2]
  simp

end IsRealization

end ProbabilityTheory.JumpFlow
