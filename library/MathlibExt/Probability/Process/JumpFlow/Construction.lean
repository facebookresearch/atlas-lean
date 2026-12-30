/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.JumpFlow.Realization
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Probability.HasLawExists

/-!
# Existence of processes that realize a jump flow

## Main result

* `ProbabilityTheory.JumpFlow.exists_isRealization`: every jump flow and every initial law admit a
  realization.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.JumpFlow

universe u v

variable {E : Type v} [MeasurableSpace E] (F : JumpFlow E)

/-- The first time at which the cumulative jump rate along the orbit of `z` reaches the level `e`;
it is `∞` if the level is never reached. -/
private noncomputable def wait (z : E) (e : ℝ) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // e ≤ F.hazard z t}, ((t : ℝ≥0) : ℝ≥0∞)

private lemma lt_wait_iff (z : E) (e : ℝ) (t : ℝ≥0) :
    (t : ℝ≥0∞) < F.wait z e ↔ F.hazard z t < e := by
  constructor
  · intro h
    by_contra! h1
    exact absurd h (not_lt.2 (iInf_le_of_le ⟨t, h1⟩ le_rfl))
  · intro h
    have h1 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), F.hazard z s < e :=
      (F.continuous_hazard z).continuousAt.eventually_lt_const h
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 : F.hazard z (t + δ / 2) < e := h2 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have h4 : ((t + (δ / 2).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ F.wait z e := by
      refine le_iInf fun s => ENNReal.coe_le_coe.2 ?_
      by_contra! h5
      have h6 : (s.1 : ℝ) ≤ t + δ / 2 := by
        have := NNReal.coe_lt_coe.2 h5
        rw [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ).le] at this
        exact this.le
      exact absurd (s.2.trans (F.hazard_mono z h6)) (not_le.2 h3)
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ?_) h4
    simpa using hδ

private lemma wait_pos (z : E) {e : ℝ} (he : 0 < e) : 0 < F.wait z e := by
  have := (F.lt_wait_iff z e 0).2 (by simpa using he)
  simpa using this

private lemma measurable_wait_comp {α : Type*} [MeasurableSpace α] {f : α → E} {g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => F.wait (f a) (g a) := by
  refine measurable_of_Ioi fun a => ?_
  induction a with
  | top => simp
  | coe t =>
    have h : (fun a => F.wait (f a) (g a)) ⁻¹' Ioi (t : ℝ≥0∞) = {a | F.hazard (f a) t < g a} := by
      ext a
      exact F.lt_wait_iff _ _ _
    rw [h]
    exact measurableSet_lt (F.measurable_hazard_comp measurable_const hf) hg

/-- The jump times and post-jump states driven by a sequence of thresholds `e`: the state after the
`n`-th jump follows the flow until the cumulative rate reaches `e n`, and then jumps. -/
private noncomputable def chain (z : E) (e : ℕ → ℝ) : ℕ → ℝ≥0∞ × E
  | 0 => (0, z)
  | n + 1 => ((chain z e n).1 + F.wait (chain z e n).2 (e n),
      F.jump (F.flow (F.wait (chain z e n).2 (e n)).toReal (chain z e n).2))

private lemma chain_succ_fst (z : E) (e : ℕ → ℝ) (n : ℕ) :
    (F.chain z e (n + 1)).1 = (F.chain z e n).1 + F.wait (F.chain z e n).2 (e n) := rfl

private lemma chain_succ_snd (z : E) (e : ℕ → ℝ) (n : ℕ) : (F.chain z e (n + 1)).2 =
    F.jump (F.flow (F.wait (F.chain z e n).2 (e n)).toReal (F.chain z e n).2) := rfl

private lemma chain_mono (z : E) (e : ℕ → ℝ) : Monotone fun n => (F.chain z e n).1 :=
  monotone_nat_of_le_succ fun _ => le_self_add

private lemma chain_lt (z : E) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) {n : ℕ}
    (h : (F.chain z e n).1 < ∞) : (F.chain z e n).1 < (F.chain z e (n + 1)).1 := by
  rw [chain_succ_fst]
  exact ENNReal.lt_add_right h.ne (F.wait_pos _ (he n)).ne'

open Classical in
/-- The path with the jump times and post-jump states of `chain`; past an explosion it stays at the
given state `y`. -/
private noncomputable def path (y z : E) (e : ℕ → ℝ) (t : ℝ≥0) : E :=
  if h : ∃ n, (F.chain z e n).1 ≤ t ∧ t < (F.chain z e (n + 1)).1 then
    F.flow ((t : ℝ) - (F.chain z e (Nat.find h)).1.toReal) (F.chain z e (Nat.find h)).2
  else y

private lemma path_eq (y z : E) (e : ℕ → ℝ) {t : ℝ≥0} {n : ℕ} (h1 : (F.chain z e n).1 ≤ t)
    (h2 : t < (F.chain z e (n + 1)).1) :
    F.path y z e t = F.flow ((t : ℝ) - (F.chain z e n).1.toReal) (F.chain z e n).2 := by
  classical
  have h : ∃ n, (F.chain z e n).1 ≤ t ∧ t < (F.chain z e (n + 1)).1 := ⟨n, h1, h2⟩
  have h3 := Nat.find_spec h
  have h4 : Nat.find h = n := by
    rcases lt_trichotomy (Nat.find h) n with h5 | h5 | h5
    · exact absurd (h3.2.trans_le ((F.chain_mono z e) (Nat.succ_le_of_lt h5))) (not_lt.2 h1)
    · exact h5
    · exact absurd (h2.trans_le ((F.chain_mono z e) (Nat.succ_le_of_lt h5))) (not_lt.2 h3.1)
  rw [path, dite_eq_left h, h4]

private lemma path_zero (y z : E) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) : F.path y z e 0 = z := by
  have h0 : (F.chain z e 0).1 = 0 := rfl
  have h := F.path_eq y z e (t := 0) (n := 0) (by simp [h0]) (by
    have := F.chain_lt z he (n := 0) (by simp [h0])
    simpa [h0] using this)
  rw [h, h0]
  simp [F.flow_zero, chain]

private lemma path_chain (y z : E) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) {n : ℕ}
    (h : (F.chain z e n).1 < ∞) :
    F.path y z e (F.chain z e n).1.toNNReal = (F.chain z e n).2 := by
  have h1 : (((F.chain z e n).1.toNNReal : ℝ≥0) : ℝ≥0∞) = (F.chain z e n).1 :=
    ENNReal.coe_toNNReal h.ne
  rw [F.path_eq y z e h1.ge (h1.trans_lt (F.chain_lt z he h))]
  simp [F.flow_zero, ENNReal.coe_toNNReal_eq_toReal]

private lemma path_between (y z : E) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) {n : ℕ} {t : ℝ≥0}
    (h1 : (F.chain z e n).1 < t) (h2 : t < (F.chain z e (n + 1)).1) :
    F.path y z e t = F.flow ((t : ℝ) - (F.chain z e n).1.toReal)
      (F.path y z e (F.chain z e n).1.toNNReal) := by
  rw [F.path_eq y z e h1.le h2, F.path_chain y z he (h1.trans ENNReal.coe_lt_top)]

private lemma path_jump (y z : E) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) {n : ℕ}
    (h : (F.chain z e (n + 1)).1 < ∞) :
    F.path y z e (F.chain z e (n + 1)).1.toNNReal =
      F.jump (F.flow ((F.chain z e (n + 1)).1.toReal - (F.chain z e n).1.toReal)
        (F.path y z e (F.chain z e n).1.toNNReal)) := by
  have h1 : (F.chain z e n).1 < ∞ := (F.chain_mono z e n.le_succ).trans_lt h
  have h2 : F.wait (F.chain z e n).2 (e n) ≠ ∞ := by
    intro h3
    rw [chain_succ_fst, h3] at h
    simp at h
  rw [F.path_chain y z he h, F.path_chain y z he h1, chain_succ_snd, chain_succ_fst,
    ENNReal.toReal_add h1.ne h2, add_sub_cancel_left]

private lemma path_mem {S : Set E} (hflow : ∀ z ∈ S, ∀ t, 0 ≤ t → F.flow t z ∈ S)
    (hjump : ∀ z ∈ S, F.jump z ∈ S) {y z : E} (hy : y ∈ S) (hz : z ∈ S) (e : ℕ → ℝ) (t : ℝ≥0) :
    F.path y z e t ∈ S := by
  classical
  have h1 : ∀ n, (F.chain z e n).2 ∈ S := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih => exact hjump _ (hflow _ ih _ ENNReal.toReal_nonneg)
  by_cases h : ∃ n, (F.chain z e n).1 ≤ t ∧ t < (F.chain z e (n + 1)).1
  · obtain ⟨n, h2, h3⟩ := h
    rw [F.path_eq y z e h2 h3]
    refine hflow _ (h1 n) _ (sub_nonneg.2 ?_)
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top h2
  · rw [path, dite_eq_right h]
    exact hy

section Measurability

variable {Ω : Type*} {ζ : Ω → E} {ε : ℕ → Ω → ℝ}

private lemma measurable_chain {mΩ : MeasurableSpace Ω} (hζ : Measurable ζ) (n : ℕ)
    (hε : ∀ i < n, Measurable (ε i)) :
    Measurable fun ω => F.chain (ζ ω) (fun i => ε i ω) n := by
  induction n with
  | zero => exact measurable_const.prodMk hζ
  | succ n ih =>
    have h1 := ih fun i hi => hε i (hi.trans n.lt_succ_self)
    have h2 := hε n n.lt_succ_self
    have h3 : Measurable fun ω => F.wait (F.chain (ζ ω) (fun i => ε i ω) n).2 (ε n ω) :=
      F.measurable_wait_comp h1.snd h2
    exact (h1.fst.add h3).prodMk
      (F.measurable_jump_comp (F.measurable_flow_comp h3.ennreal_toReal h1.snd))

private lemma measurable_path [MeasurableSpace Ω] (y : E) (hζ : Measurable ζ)
    (hε : ∀ i, Measurable (ε i)) :
    Measurable fun p : ℝ≥0 × Ω => F.path y (ζ p.2) (fun i => ε i p.2) p.1 := by
  have hc : ∀ n, Measurable fun p : ℝ≥0 × Ω => F.chain (ζ p.2) (fun i => ε i p.2) n := fun n =>
    (F.measurable_chain hζ n fun i _ => hε i).comp measurable_snd
  have ht : Measurable fun p : ℝ≥0 × Ω => ((p.1 : ℝ≥0) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp measurable_fst
  have hA : ∀ n, MeasurableSet {p : ℝ≥0 × Ω | (F.chain (ζ p.2) (fun i => ε i p.2) n).1 ≤ p.1 ∧
      p.1 < (F.chain (ζ p.2) (fun i => ε i p.2) (n + 1)).1} := fun n =>
    (measurableSet_le (hc n).fst ht).inter (measurableSet_lt ht (hc (n + 1)).fst)
  have hf : ∀ n, Measurable fun p : ℝ≥0 × Ω => F.flow
      ((p.1 : ℝ) - (F.chain (ζ p.2) (fun i => ε i p.2) n).1.toReal)
      (F.chain (ζ p.2) (fun i => ε i p.2) n).2 := fun n =>
    F.measurable_flow_comp
      ((measurable_coe_nnreal_real.comp measurable_fst).sub (hc n).fst.ennreal_toReal) (hc n).snd
  intro B hB
  have h : (fun p : ℝ≥0 × Ω => F.path y (ζ p.2) (fun i => ε i p.2) p.1) ⁻¹' B =
      (⋃ n, {p : ℝ≥0 × Ω | (F.chain (ζ p.2) (fun i => ε i p.2) n).1 ≤ p.1 ∧
        p.1 < (F.chain (ζ p.2) (fun i => ε i p.2) (n + 1)).1} ∩ (fun p : ℝ≥0 × Ω => F.flow
        ((p.1 : ℝ) - (F.chain (ζ p.2) (fun i => ε i p.2) n).1.toReal)
        (F.chain (ζ p.2) (fun i => ε i p.2) n).2) ⁻¹' B) ∪
      ((⋃ n, {p : ℝ≥0 × Ω | (F.chain (ζ p.2) (fun i => ε i p.2) n).1 ≤ p.1 ∧
        p.1 < (F.chain (ζ p.2) (fun i => ε i p.2) (n + 1)).1})ᶜ ∩ {_p | y ∈ B}) := by
    classical
    ext p
    by_cases hp : ∃ n, (F.chain (ζ p.2) (fun i => ε i p.2) n).1 ≤ p.1 ∧
        p.1 < (F.chain (ζ p.2) (fun i => ε i p.2) (n + 1)).1
    · have h1 : p ∈ ⋃ n, {p : ℝ≥0 × Ω | (F.chain (ζ p.2) (fun i => ε i p.2) n).1 ≤ p.1 ∧
        p.1 < (F.chain (ζ p.2) (fun i => ε i p.2) (n + 1)).1} := mem_iUnion.2 hp
      constructor
      · intro h2
        obtain ⟨n, h3, h4⟩ := hp
        refine Or.inl (mem_iUnion.2 ⟨n, ⟨h3, h4⟩, ?_⟩)
        rw [mem_preimage, F.path_eq y _ _ h3 h4] at h2
        exact h2
      · rintro (h2 | h2)
        · obtain ⟨n, ⟨h3, h4⟩, h5⟩ := mem_iUnion.1 h2
          rw [mem_preimage, F.path_eq y _ _ h3 h4]
          exact h5
        · exact absurd h1 h2.1
    · have h1 : p ∉ ⋃ n, {p : ℝ≥0 × Ω | (F.chain (ζ p.2) (fun i => ε i p.2) n).1 ≤ p.1 ∧
        p.1 < (F.chain (ζ p.2) (fun i => ε i p.2) (n + 1)).1} := fun h2 => hp (mem_iUnion.1 h2)
      have h2 : F.path y (ζ p.2) (fun i => ε i p.2) p.1 = y := by
        rw [path, dite_eq_right hp]
      rw [mem_preimage, h2]
      constructor
      · exact fun h3 => Or.inr ⟨h1, h3⟩
      · rintro (h3 | h3)
        · obtain ⟨n, h4, _⟩ := mem_iUnion.1 h3
          exact absurd ⟨n, h4⟩ hp
        · exact h3.2
  rw [h]
  exact (MeasurableSet.iUnion fun n => (hA n).inter (hf n hB)).union
    ((MeasurableSet.iUnion hA).compl.inter (MeasurableSet.const _))

end Measurability

/-- Comparison of a quantity known from the past with an independent threshold. -/
private lemma measure_inter_lt_of_indep {Ω : Type*} {𝓖 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hle : 𝓖 ≤ mΩ) {A : Set Ω}
    (hA : MeasurableSet[𝓖] A) {Y : Ω → ℝ} (hY : Measurable[𝓖] Y) {e : Ω → ℝ} (he : Measurable e)
    (hind : Indep 𝓖 (MeasurableSpace.comap e inferInstance) P) :
    P (A ∩ {ω | Y ω < e ω}) = ∫⁻ ω in A, P {ω' | Y ω < e ω'} ∂P := by
  classical
  have hW : Measurable[𝓖] fun ω => ((if ω ∈ A then (1 : ℝ) else 0), Y ω) :=
    (Measurable.ite hA measurable_const measurable_const).prodMk hY
  have hW' : Measurable fun ω => ((if ω ∈ A then (1 : ℝ) else 0), Y ω) := hW.mono hle le_rfl
  have hI : IndepFun (fun ω => ((if ω ∈ A then (1 : ℝ) else 0), Y ω)) e P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hW.comap_le
  have hS : MeasurableSet {x : (ℝ × ℝ) × ℝ | x.1.1 = 1 ∧ x.1.2 < x.2} :=
    (measurableSet_eq_fun measurable_fst.fst measurable_const).inter
      (measurableSet_lt measurable_fst.snd measurable_snd)
  have h1 : P (A ∩ {ω | Y ω < e ω}) = (P.map fun ω => (((if ω ∈ A then (1 : ℝ) else 0), Y ω), e ω))
      {x : (ℝ × ℝ) × ℝ | x.1.1 = 1 ∧ x.1.2 < x.2} := by
    rw [Measure.map_apply (hW'.prodMk he) hS]
    congr 1
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [h1, hI.map_prod_eq_prod_map_map hW'.aemeasurable he.aemeasurable, Measure.prod_apply hS,
    lintegral_map (measurable_measure_prodMk_left hS) hW', ← lintegral_indicator (hle A hA)]
  refine lintegral_congr fun ω => ?_
  rw [Measure.map_apply he (measurable_prodMk_left hS)]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- A standard exponential threshold, replaced by `1` on the null set where it is not positive,
exceeds `a ≥ 0` with probability `exp (-a)`. -/
private lemma expMeasure_threshold {a : ℝ} (ha : 0 ≤ a) :
    expMeasure 1 {x | a < if 0 < x then x else 1} = ENNReal.ofReal (Real.exp (-a)) := by
  have hP : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h0 : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    have h1 : (expMeasure 1).real (Ioi 0) = 1 := by
      simpa using expMeasure_real_Ioi_of_nonneg one_pos le_rfl
    have h2 : expMeasure 1 (Ioi (0 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Ioi (0 : ℝ))), ← measureReal_def,
        h1, ENNReal.ofReal_one]
    exact (prob_compl_eq_zero_iff measurableSet_Ioi).2 h2
  have h1 : expMeasure 1 {x | a < if 0 < x then x else 1} = expMeasure 1 (Ioi a) := by
    refine measure_congr ?_
    filter_upwards [h0] with x hx
    simp [hx]
  rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Ioi a)), ← measureReal_def,
    expMeasure_real_Ioi_of_nonneg one_pos ha, one_mul]

/-- **Existence of realizations.** Let `μ₀` be a probability measure on the state space, and let `S`
be a set that has full measure and is stable under the flow at nonnegative times and under the jump
map. Then there is a probability space, in any universe above that of the state space, with a
realization of the jump flow that has initial law `μ₀` and whose path almost surely stays in `S`.
The histories of this realization increase and contain its initial state. -/
theorem exists_isRealization (μ₀ : Measure E) [IsProbabilityMeasure μ₀] {S : Set E}
    (hflow : ∀ z ∈ S, ∀ t, 0 ≤ t → F.flow t z ∈ S) (hjump : ∀ z ∈ S, F.jump z ∈ S)
    (hμ₀ : ∀ᵐ z ∂μ₀, z ∈ S) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω)
      (ξ : ℝ≥0 → Ω → E) (T : ℕ → Ω → ℝ≥0∞), IsProbabilityMeasure P ∧ F.IsRealization 𝓕 P ξ T ∧
      Monotone 𝓕 ∧ (∀ n, Measurable[𝓕 n] (ξ 0)) ∧ P.map (ξ 0) = μ₀ ∧
      ∀ᵐ ω ∂P, ∀ t, ξ t ω ∈ S := by
  obtain ⟨y, hy⟩ := hμ₀.exists
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hup : Measurable (ULift.up.{u} : E × ℝ → ULift.{u} (E × ℝ)) := measurable_up
  have hprob : IsProbabilityMeasure ((μ₀.prod (expMeasure 1)).map (ULift.up.{u})) :=
    (Measure.isProbabilityMeasure_map_iff hup.aemeasurable).2 inferInstance
  obtain ⟨Ω, mΩ, P, X, hX, hlaw, hind, hP⟩ :=
    exists_iid ℕ ((μ₀.prod (expMeasure 1)).map (ULift.up.{u}))
  have hdown : Measurable (ULift.down : ULift.{u} (E × ℝ) → E × ℝ) := measurable_down
  have hthr : Measurable fun x : ℝ => if 0 < x then x else 1 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  -- the initial state, the thresholds and the history
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω → E, ζ = fun ω => (X 0 ω).down.1 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → Ω → ℝ, ε = fun n ω =>
      if 0 < (X (n + 1) ω).down.2 then (X (n + 1) ω).down.2 else 1 := ⟨_, rfl⟩
  obtain ⟨𝓕, h𝓕⟩ : ∃ 𝓕 : ℕ → MeasurableSpace Ω, 𝓕 = fun n =>
      ⨆ i ∈ Iic n, MeasurableSpace.comap (X i) inferInstance := ⟨_, rfl⟩
  have h𝓕le : ∀ n, 𝓕 n ≤ mΩ := fun n => by
    rw [h𝓕]
    exact iSup₂_le fun i _ => (hX i).comap_le
  have hX𝓕 : ∀ i n, i ≤ n → Measurable[𝓕 n] (X i) := fun i n hi => by
    rw [h𝓕]
    exact Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)
  have hζ𝓕 : ∀ n, Measurable[𝓕 n] ζ := fun n => by
    rw [hζ]
    exact (hdown.comp (hX𝓕 0 n (Nat.zero_le n))).fst
  have hε𝓕 : ∀ i n, i < n → Measurable[𝓕 n] (ε i) := fun i n hi => by
    rw [hε]
    exact hthr.comp (hdown.comp (hX𝓕 (i + 1) n hi)).snd
  have hζm : Measurable ζ := (hζ𝓕 0).mono (h𝓕le 0) le_rfl
  have hεm : ∀ i, Measurable (ε i) := fun i => (hε𝓕 i (i + 1) i.lt_succ_self).mono (h𝓕le _) le_rfl
  have hεpos : ∀ ω n, 0 < ε n ω := fun ω n => by
    rw [hε]
    simp only
    split_ifs with h1
    · exact h1
    · exact one_pos
  have hchain : ∀ n, Measurable[𝓕 n] fun ω => F.chain (ζ ω) (fun i => ε i ω) n := fun n =>
    F.measurable_chain (mΩ := 𝓕 n) (hζ𝓕 n) n fun i hi => hε𝓕 i n hi
  have hind' : ∀ n, Indep (𝓕 n) (MeasurableSpace.comap (ε n) inferInstance) P := fun n => by
    have h1 := indep_iSup_of_disjoint (fun i => (hX i).comap_le) hind
      (S := Iic n) (T := {n + 1}) (by simp)
    rw [h𝓕]
    refine indep_of_indep_of_le_right h1 ?_
    have h2 : ε n = (fun x : ULift.{u} (E × ℝ) => if 0 < x.down.2 then x.down.2 else 1) ∘
        X (n + 1) := by
      rw [hε]
      rfl
    rw [h2, ← MeasurableSpace.comap_comp]
    refine le_trans (MeasurableSpace.comap_mono (hthr.comp hdown.snd).comap_le) ?_
    exact le_iSup₂_of_le (n + 1) rfl le_rfl
  have hεlaw : ∀ n a, 0 ≤ a → P {ω | a < ε n ω} = ENNReal.ofReal (Real.exp (-a)) := by
    intro n a ha
    have hm : MeasurableSet {x : ℝ | a < if 0 < x then x else 1} :=
      measurableSet_lt measurable_const hthr
    have h1 : {ω | a < ε n ω} = X (n + 1) ⁻¹'
        ((fun x : ULift.{u} (E × ℝ) => x.down.2) ⁻¹' {x : ℝ | a < if 0 < x then x else 1}) := by
      rw [hε]
      rfl
    rw [h1, ← Measure.map_apply (hX _) (hdown.snd hm), (hlaw (n + 1)).map_eq,
      Measure.map_apply hup (hdown.snd hm), ← expMeasure_threshold ha]
    have h2 : (ULift.up.{u} : E × ℝ → ULift.{u} (E × ℝ)) ⁻¹'
        ((fun x : ULift.{u} (E × ℝ) => x.down.2) ⁻¹' {x : ℝ | a < if 0 < x then x else 1}) =
        univ ×ˢ {x : ℝ | a < if 0 < x then x else 1} := by
      ext x
      simp
    rw [h2, Measure.prod_prod, measure_univ, one_mul]
  have hζlaw : P.map ζ = μ₀ := by
    have h1 : ζ = (fun x : ULift.{u} (E × ℝ) => x.down.1) ∘ X 0 := by
      rw [hζ]
      rfl
    rw [h1, ← Measure.map_map hdown.fst (hX 0), (hlaw 0).map_eq, Measure.map_map hdown.fst hup]
    change (μ₀.prod (expMeasure 1)).map Prod.fst = μ₀
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hstate : ∀ ω n, (F.chain (ζ ω) (fun i => ε i ω) n).1 < ∞ →
      F.path y (ζ ω) (fun i => ε i ω) (F.chain (ζ ω) (fun i => ε i ω) n).1.toNNReal =
        (F.chain (ζ ω) (fun i => ε i ω) n).2 := fun ω n h => F.path_chain y _ (hεpos ω) h
  have hinit : (fun ω => F.path y (ζ ω) (fun i => ε i ω) 0) = ζ := by
    ext ω
    exact F.path_zero y _ (hεpos ω)
  refine ⟨Ω, mΩ, P, 𝓕, fun t ω => F.path y (ζ ω) (fun i => ε i ω) t,
    fun n ω => (F.chain (ζ ω) (fun i => ε i ω) n).1, hP, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { measurable_path := F.measurable_path y hζm hεm
        history_le := h𝓕le
        history_time := fun n => (hchain n).fst
        history_state := fun n => ?_
        time_zero := ae_of_all _ fun ω => rfl
        time_mono := ae_of_all _ fun ω n => F.chain_mono _ _ n.le_succ
        time_lt := ae_of_all _ fun ω n h => F.chain_lt _ (hεpos ω) h
        flow_between := ae_of_all _ fun ω n t h1 h2 => F.path_between y _ (hεpos ω) h1 h2
        jump_at := ae_of_all _ fun ω n h => F.path_jump y _ (hεpos ω) h
        history_survival := fun n t A hA => ?_ }
    · have h1 : (fun ω => F.path y (ζ ω) (fun i => ε i ω)
          (F.chain (ζ ω) (fun i => ε i ω) n).1.toNNReal) = fun ω =>
          if (F.chain (ζ ω) (fun i => ε i ω) n).1 < ∞ then (F.chain (ζ ω) (fun i => ε i ω) n).2
          else ζ ω := by
        ext ω
        split_ifs with h2
        · exact hstate ω n h2
        · rw [not_lt_top_iff.1 h2, ENNReal.toNNReal_top, F.path_zero y _ (hεpos ω)]
      rw [h1]
      exact Measurable.ite ((hchain n).fst measurableSet_Iio) (hchain n).snd (hζ𝓕 n)
    · have h1 : A ∩ {ω | (F.chain (ζ ω) (fun i => ε i ω) n).1 + t <
          (F.chain (ζ ω) (fun i => ε i ω) (n + 1)).1} =
          (A ∩ {ω | (F.chain (ζ ω) (fun i => ε i ω) n).1 < ∞}) ∩
          {ω | F.hazard (F.chain (ζ ω) (fun i => ε i ω) n).2 t < ε n ω} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, chain_succ_fst, and_assoc]
        refine and_congr_right fun _ => ?_
        rw [← F.lt_wait_iff]
        constructor
        · intro h2
          have h3 : (F.chain (ζ ω) (fun i => ε i ω) n).1 < ∞ :=
            (le_self_add.trans_lt h2).trans_le le_top
          exact ⟨h3, (ENNReal.add_lt_add_iff_left h3.ne).1 h2⟩
        · rintro ⟨h2, h3⟩
          exact (ENNReal.add_lt_add_iff_left h2.ne).2 h3
      have hA' : MeasurableSet[𝓕 n] (A ∩ {ω | (F.chain (ζ ω) (fun i => ε i ω) n).1 < ∞}) :=
        @MeasurableSet.inter _ (𝓕 n) _ _ hA ((hchain n).fst measurableSet_Iio)
      have hY : Measurable[𝓕 n] fun ω => F.hazard (F.chain (ζ ω) (fun i => ε i ω) n).2 t :=
        F.measurable_hazard.comp ((hchain n).snd.prodMk measurable_const)
      rw [h1, measure_inter_lt_of_indep (h𝓕le n) hA' hY (hεm n) (hind' n)]
      refine setLIntegral_congr_fun (h𝓕le n _ hA') fun ω hω => ?_
      rw [hεlaw n _ (F.hazard_nonneg _ _), hstate ω n hω.2]
  · intro n k hnk
    rw [h𝓕]
    exact biSup_mono fun i hi => le_trans hi hnk
  · intro n
    exact (congrArg (fun f => Measurable[𝓕 n] f) hinit).mpr (hζ𝓕 n)
  · exact (congrArg (fun f => P.map f) hinit).trans hζlaw
  · have h1 : ∀ᵐ ω ∂P, ζ ω ∈ S := ae_of_ae_map hζm.aemeasurable (by rwa [hζlaw])
    filter_upwards [h1] with ω hω t
    exact F.path_mem hflow hjump hy hω _ t

end ProbabilityTheory.JumpFlow
