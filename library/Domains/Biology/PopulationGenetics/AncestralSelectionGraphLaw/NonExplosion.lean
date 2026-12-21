/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AncestralSelectionGraphLaw.Construction
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-explosion of the ancestral selection graph

Almost surely the line count of the jump chain is below the drift level infinitely often, and the
event times of the ancestral selection graph stream tend to infinity.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.AncestralSelectionGraph

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The states of the chain up to step `j` depend only on the selectors before `j`. -/
private lemma asgChainState_congr (n : ℕ) {F G : ℕ → ASGSelector} {j : ℕ}
    (h : ∀ i < j, F i = G i) : ∀ k ≤ j, asgChainState n F k = asgChainState n G k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < j := hk
    change asgUpdate _ (F k _) = asgUpdate _ (G k _)
    rw [ih hk'.le, h k hk']

/-- The line count grows by at most one per step. -/
private lemma card_asgChainState_le (n : ℕ) (F : ℕ → ASGSelector) :
    ∀ j, (asgChainState n F j).active.card ≤ n + j
  | 0 => by simp [asgChainState, asgInitial]
  | j + 1 => by
    change (asgUpdate _ _).active.card ≤ _
    have := card_asgChainState_le n F j
    have := card_asgUpdate_le (asgChainState n F j) (F j (asgChainState n F j))
    omega

/-- A coordinate of an i.i.d. sequence is independent of any event that depends only on the
earlier coordinates. -/
private lemma infinitePi_inter_eval {X : Type*} [MeasurableSpace X] (x₀ : X)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (j : ℕ) {D : Set (ℕ → X)} (hD : MeasurableSet D)
    (hdep : ∀ F G : ℕ → X, (∀ i < j, F i = G i) → F ∈ D → G ∈ D) {C : Set X}
    (hC : MeasurableSet C) :
    Measure.infinitePi (fun _ : ℕ => ρ) (D ∩ (fun F => F j) ⁻¹' C) =
      Measure.infinitePi (fun _ : ℕ => ρ) D * ρ C := by
  classical
  have hind : iIndepFun (fun i (F : ℕ → X) => F i) (Measure.infinitePi fun _ : ℕ => ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => id) (fun _ => measurable_id)
  have h2 := hind.indepFun_finset (Finset.range j) {j} (by simp)
    (fun i => measurable_pi_apply i)
  let ext : (Finset.range j → X) → (ℕ → X) := fun x i =>
    if h : i ∈ Finset.range j then x ⟨i, h⟩ else x₀
  have hext : Measurable ext := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ Finset.range j
    · simp only [ext, h, dite_true]
      exact measurable_pi_apply _
    · simp only [ext, h, dite_false]
      exact measurable_const
  have hD' : (fun F (i : Finset.range j) => F i) ⁻¹' (ext ⁻¹' D) = D := by
    ext F
    have hFG : ∀ i < j, ext (fun i : Finset.range j => F i) i = F i := fun i hi => by
      simp [ext, hi]
    exact ⟨fun h => hdep _ _ hFG h, fun h => hdep _ _ (fun i hi => (hFG i hi).symm) h⟩
  have hC' : (fun (F : ℕ → X) (i : ({j} : Finset ℕ)) => F i) ⁻¹'
      ((fun y : ({j} : Finset ℕ) → X => y ⟨j, Finset.mem_singleton_self j⟩) ⁻¹' C) =
        (fun F : ℕ → X => F j) ⁻¹' C := rfl
  have hmul := h2.measure_inter_preimage_eq_mul (ext ⁻¹' D)
    ((fun y : ({j} : Finset ℕ) → X => y ⟨j, Finset.mem_singleton_self j⟩) ⁻¹' C) (hext hD)
    (measurable_pi_apply _ hC)
  rw [hD', hC'] at hmul
  rw [hmul]
  congr 1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j).measure_preimage
    hC.nullMeasurableSet

/-- A set integral of a function of a countably valued random variable, as a sum. -/
private lemma setLIntegral_comp_countable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (μ : Measure Ω) (B : Set Ω) {f : Ω → α}
    (hf : Measurable f) (g : α → ℝ≥0∞) :
    ∫⁻ ω in B, g (f ω) ∂μ = ∑' a, g a * μ (B ∩ f ⁻¹' {a}) := by
  rw [← lintegral_map (measurable_of_countable g) hf, lintegral_countable']
  refine tsum_congr fun a => ?_
  rw [Measure.map_apply hf (measurableSet_singleton a),
    Measure.restrict_apply (hf (measurableSet_singleton a)), Set.inter_comm]

/-- On an event determined by the first `j` selectors, the line count after step `j` integrates
like its one-step expectation from the state at step `j`. -/
private lemma setLIntegral_card_succ (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1)
    (n j : ℕ) {B : Set (ℕ → ASGSelector)} (hB : MeasurableSet B)
    (hdep : ∀ F G : ℕ → ASGSelector, (∀ i < j, F i = G i) → F ∈ B → G ∈ B) :
    ∫⁻ F in B, ((asgChainState n F (j + 1)).active.card : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν) =
      ∫⁻ F in B, (∑' e, asgJumpPMF σ ϑ ν hν (asgChainState n F j) e *
          ((asgUpdate (asgChainState n F j) e).active.card : ℝ≥0∞))
        ∂(Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν) := by
  have hst := measurable_asgChainState n j
  have hf := hst.prodMk
    (measurable_asgChainKind n j : Measurable fun F => F j (asgChainState n F j))
  refine (setLIntegral_comp_countable _ B hf
    (fun p : ASGState × ASGChannel => ((asgUpdate p.1 p.2).active.card : ℝ≥0∞))).trans ?_
  refine Eq.trans ?_ (setLIntegral_comp_countable _ B hst
    (fun s => ∑' e, asgJumpPMF σ ϑ ν hν s e * ((asgUpdate s e).active.card : ℝ≥0∞))).symm
  have hterm : ∀ p : ASGState × ASGChannel,
      ((asgUpdate p.1 p.2).active.card : ℝ≥0∞) *
          (Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν)
            (B ∩ (fun F => (asgChainState n F j, F j (asgChainState n F j))) ⁻¹' {p}) =
        (Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν)
            (B ∩ (fun F => asgChainState n F j) ⁻¹' {p.1}) *
          (asgJumpPMF σ ϑ ν hν p.1 p.2 * ((asgUpdate p.1 p.2).active.card : ℝ≥0∞)) := by
    rintro ⟨s, e⟩
    have hset : B ∩ (fun F => (asgChainState n F j, F j (asgChainState n F j))) ⁻¹' {(s, e)} =
        (B ∩ (fun F => asgChainState n F j) ⁻¹' {s}) ∩
          (fun F => F j) ⁻¹' ((fun y : ASGSelector => y s) ⁻¹' {e}) := by
      ext F
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hB, h1, h2⟩
        subst h1
        exact ⟨⟨hB, rfl⟩, h2⟩
      · rintro ⟨⟨hB, h1⟩, h2⟩
        subst h1
        exact ⟨hB, rfl, h2⟩
    have hD : MeasurableSet (B ∩ (fun F => asgChainState n F j) ⁻¹' {s}) :=
      hB.inter (hst (measurableSet_singleton s))
    have hDdep : ∀ F G : ℕ → ASGSelector, (∀ i < j, F i = G i) →
        F ∈ B ∩ (fun F => asgChainState n F j) ⁻¹' {s} →
          G ∈ B ∩ (fun F => asgChainState n F j) ⁻¹' {s} := by
      intro F G h hF
      refine ⟨hdep F G h hF.1, ?_⟩
      have := hF.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at this ⊢
      rw [← asgChainState_congr n h j le_rfl, this]
    have hC : MeasurableSet ((fun y : ASGSelector => y s) ⁻¹' {e}) :=
      measurable_pi_apply s (measurableSet_singleton e)
    have hρ : asgSelectorMeasure σ ϑ ν hν ((fun y : ASGSelector => y s) ⁻¹' {e}) =
        asgJumpPMF σ ϑ ν hν s e := by
      rw [asgJumpPMF_apply]
      exact asgSelectorMeasure_eval σ ϑ ν hν s e
    rw [hset, infinitePi_inter_eval (fun _ => ASGChannel.idle) _ j hD hDdep hC, hρ]
    ring
  rw [tsum_congr hterm]
  rw [tsum_prod (f := fun s e => (Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν)
      (B ∩ (fun F => asgChainState n F j) ⁻¹' {s}) *
        (asgJumpPMF σ ϑ ν hν s e * ((asgUpdate s e).active.card : ℝ≥0∞)))]
  refine tsum_congr fun s => ?_
  rw [ENNReal.tsum_mul_left, mul_comm]

/-- **The line count returns below the drift level.** Let `σ, ϑ ≥ 0`, let `ν` be mutation
probabilities with `ν 0 + ν 1 = 1`, and let `n` be a sample size. Under the law of independent
selectors, almost surely, for every `j₀` there is a step `j ≥ j₀` at which the jump chain has fewer
than `asgDriftLevel σ ϑ` active lines.

Source: derived here. -/
theorem ae_frequently_card_lt (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) (n : ℕ) :
    ∀ᵐ F ∂(Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν),
      ∀ j₀ : ℕ, ∃ j ≥ j₀, (asgChainState n F j).active.card < asgDriftLevel σ ϑ := by
  rw [ae_all_iff]
  intro j₀
  set μ := Measure.infinitePi fun _ : ℕ => asgSelectorMeasure σ ϑ ν hν
  set L := asgDriftLevel σ ϑ
  -- `A j`: the line count stays at least `L` from step `j₀` through step `j`.
  set A : ℕ → Set (ℕ → ASGSelector) :=
    fun j => {F | ∀ i, j₀ ≤ i → i ≤ j → L ≤ (asgChainState n F i).active.card}
  have hAm : ∀ j, MeasurableSet (A j) := fun j => by
    have : A j = ⋂ i, ⋂ (_ : j₀ ≤ i), ⋂ (_ : i ≤ j),
        (fun F => asgChainState n F i) ⁻¹' {s | L ≤ s.active.card} := by
      ext
      simp [A]
    rw [this]
    exact .iInter fun i => .iInter fun _ => .iInter fun _ =>
      measurable_asgChainState n i MeasurableSet.of_discrete
  have hAdep : ∀ j, ∀ F G : ℕ → ASGSelector, (∀ i < j, F i = G i) → F ∈ A j → G ∈ A j := by
    intro j F G h hF i hi1 hi2
    rw [← asgChainState_congr n h i hi2]
    exact hF i hi1 hi2
  have hAanti : ∀ j, A (j + 1) ⊆ A j := fun j F hF i hi1 hi2 => hF i hi1 (hi2.trans j.le_succ)
  have hKm : ∀ j, Measurable fun F : ℕ → ASGSelector =>
      ((asgChainState n F j).active.card : ℝ≥0∞) :=
    fun j => (measurable_of_countable fun s : ASGState => (s.active.card : ℝ≥0∞)).comp
      (measurable_asgChainState n j)
  set a : ℕ → ℝ≥0∞ := fun j => ∫⁻ F in A j, ((asgChainState n F j).active.card : ℝ≥0∞) ∂μ
  have hstep : ∀ j, j₀ ≤ j → a (j + 1) + 3⁻¹ * μ (A j) ≤ a j := by
    intro j hj
    calc a (j + 1) + 3⁻¹ * μ (A j)
        ≤ ∫⁻ F in A j, ((asgChainState n F (j + 1)).active.card : ℝ≥0∞) ∂μ +
            3⁻¹ * μ (A j) := by
          gcongr
          exact lintegral_mono_set (hAanti j)
      _ = ∫⁻ F in A j, (∑' e, asgJumpPMF σ ϑ ν hν (asgChainState n F j) e *
            ((asgUpdate (asgChainState n F j) e).active.card : ℝ≥0∞) + 3⁻¹) ∂μ := by
          rw [setLIntegral_card_succ σ ϑ ν hν n j (hAm j) (hAdep j),
            lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ a j := setLIntegral_mono (hKm j) fun F hF =>
          asgJump_drift σ ϑ ν hν _ (hF j hj le_rfl)
  set p := μ {F | ∀ i, j₀ ≤ i → L ≤ (asgChainState n F i).active.card}
  have hpA : ∀ j, p ≤ μ (A j) := fun j => measure_mono fun F hF i hi1 _ => hF i hi1
  have hsum : ∀ m : ℕ, a (j₀ + m) + m * (3⁻¹ * p) ≤ a j₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc a (j₀ + m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * (3⁻¹ * p)
          = a (j₀ + m + 1) + 3⁻¹ * p + m * (3⁻¹ * p) := by
            push_cast
            ring
        _ ≤ a (j₀ + m + 1) + 3⁻¹ * μ (A (j₀ + m)) + m * (3⁻¹ * p) := by
            gcongr
            exact hpA _
        _ ≤ a (j₀ + m) + m * (3⁻¹ * p) := by
            gcongr
            exact hstep _ (Nat.le_add_right _ _)
        _ ≤ a j₀ := ih
  have ha_fin : a j₀ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ((n + j₀ : ℕ) : ℝ≥0∞) * μ (A j₀))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) ?_
    calc a j₀ ≤ ∫⁻ F in A j₀, ((n + j₀ : ℕ) : ℝ≥0∞) ∂μ :=
          lintegral_mono fun F => by exact_mod_cast card_asgChainState_le n F j₀
      _ = _ := setLIntegral_const _ _
  have hp0 : p = 0 := by
    by_contra hp0
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt (a := 3⁻¹ * p)
      (mul_ne_zero (by simp) hp0) ha_fin
    exact absurd (le_add_self.trans (hsum m)) (not_le.2 hm)
  rw [ae_iff]
  refine measure_mono_null (fun F hF => ?_) hp0
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hF ⊢
  exact hF

/-- For an infinite set `V` of indices, almost surely infinitely many clocks with index in `V`
exceed `1`. -/
private lemma ae_exists_one_lt {V : Set ℕ} (hV : V.Infinite) :
    ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)),
      ∀ N, ∃ j ≥ N, j ∈ V ∧ 1 < E j := by
  rw [ae_all_iff]
  intro N
  have hq : expMeasure (1 : ℝ) (Set.Iic 1) < 1 := by
    rw [expMeasure_one_Iic zero_le_one, ENNReal.ofReal_lt_one]
    have := Real.exp_pos (-1)
    linarith
  have hVN : (V \ Set.Iio N).Infinite := hV.sdiff (Set.finite_Iio N)
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    fun k => ?_) zero_le
  obtain ⟨T, hTV, hTk⟩ := hVN.exists_subset_card_eq k
  calc (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) {E | ¬∃ j ≥ N, j ∈ V ∧ 1 < E j}
      ≤ (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) (Set.pi T fun _ => Set.Iic 1) :=
        measure_mono fun E hE i hi => by
          simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hE
          exact hE i (not_lt.1 (hTV hi).2) (hTV hi).1
    _ = expMeasure (1 : ℝ) (Set.Iic 1) ^ k := by
        rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic, Finset.prod_const, hTk]

/-- If infinitely many clocks exceed `1` while the line count is below the drift level, then the
event times tend to infinity. -/
private lemma tendsto_asgChainTime_of_frequently (σ ϑ : ℝ≥0) (n : ℕ) (ω : ASGInput)
    (h : ∀ N, ∃ j ≥ N, (asgChainState n ω.1 j).active.card < asgDriftLevel σ ϑ ∧ 1 < ω.2 j) :
    Tendsto (asgChainTime σ ϑ n ω) atTop atTop := by
  set R : ℝ≥0 := 1 + asgTotalRate σ ϑ (asgDriftLevel σ ϑ)
  have hR : 0 < R := add_pos_of_pos_of_nonneg one_pos zero_le
  have hc : 0 < R⁻¹ := inv_pos.2 hR
  have hgood : ∀ j, (asgChainState n ω.1 j).active.card < asgDriftLevel σ ϑ → 1 < ω.2 j →
      R⁻¹ ≤ asgChainHolding σ ϑ n ω j := by
    intro j hjL hj1
    have hr : (0 : ℝ) < asgStepRate σ ϑ (asgChainState n ω.1 j) := by
      exact_mod_cast asgStepRate_pos σ ϑ (asgChainState n ω.1 j)
    have hrR : (asgStepRate σ ϑ (asgChainState n ω.1 j) : ℝ) ≤ R := by
      exact_mod_cast asgStepRate_le σ ϑ (asgChainState n ω.1 j) _ hjL.le
    unfold asgChainHolding
    rw [Real.le_toNNReal_iff_coe_le (div_nonneg (by linarith) hr.le), NNReal.coe_inv]
    calc (R : ℝ)⁻¹ ≤ (asgStepRate σ ϑ (asgChainState n ω.1 j) : ℝ)⁻¹ := inv_anti₀ hr hrR
      _ = 1 / (asgStepRate σ ϑ (asgChainState n ω.1 j) : ℝ) := (one_div _).symm
      _ ≤ ω.2 j / (asgStepRate σ ϑ (asgChainState n ω.1 j) : ℝ) :=
        div_le_div_of_nonneg_right hj1.le hr.le
  have hmono : Monotone (asgChainTime σ ϑ n ω) := fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have hgrow : ∀ m : ℕ, ∃ N, (m : ℝ≥0) * R⁻¹ ≤ asgChainTime σ ϑ n ω N := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨j, hj, hjL, hj1⟩ := h (N + 1)
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      refine ⟨k + 1, ?_⟩
      have hk : N ≤ k := by omega
      calc ((m + 1 : ℕ) : ℝ≥0) * R⁻¹ = m * R⁻¹ + R⁻¹ := by
            push_cast
            ring
        _ ≤ asgChainTime σ ϑ n ω k + asgChainHolding σ ϑ n ω (k + 1) :=
          add_le_add (hN.trans (hmono hk)) (hgood _ hjL hj1)
        _ = asgChainTime σ ϑ n ω (k + 1) := (Finset.sum_range_succ _ _).symm
  refine tendsto_atTop_atTop.2 fun b => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (b / R⁻¹)
  obtain ⟨N, hN⟩ := hgrow m
  refine ⟨N, fun a ha => ?_⟩
  calc b = b / R⁻¹ * R⁻¹ := (div_mul_cancel₀ b hc.ne').symm
    _ ≤ m * R⁻¹ := by gcongr
    _ ≤ _ := hN.trans (hmono ha)

/-- **The event times of the chain tend to infinity.** Let `σ, ϑ ≥ 0`, let `ν` be mutation
probabilities with `ν 0 + ν 1 = 1`, and let `n` be a sample size. Under the law of the inputs,
almost surely the event times of the chain tend to infinity, so finitely many events fall in every
bounded time interval.

Source: derived here, for the finiteness of the line count of the ancestral selection graph of
E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172 (2018),
156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
theorem ae_tendsto_asgChainTime (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) (n : ℕ) :
    ∀ᵐ ω ∂asgInputMeasure σ ϑ ν hν, Tendsto (asgChainTime σ ϑ n ω) atTop atTop := by
  set L := asgDriftLevel σ ϑ
  set G : Set ASGInput :=
    {ω | ∀ N, ∃ j ≥ N, (asgChainState n ω.1 j).active.card < L ∧ 1 < ω.2 j}
  have hG : MeasurableSet G := by
    have : G = ⋂ N, ⋃ j, ⋃ (_ : j ≥ N),
        ((fun ω : ASGInput => asgChainState n ω.1 j) ⁻¹' {s | s.active.card < L} ∩
          (fun ω : ASGInput => ω.2 j) ⁻¹' Set.Ioi 1) := by
      ext ω
      simp only [G, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.mem_Ioi, exists_prop]
    rw [this]
    refine .iInter fun N => .iUnion fun j => .iUnion fun _ => .inter ?_ ?_
    · exact ((measurable_asgChainState n j).comp measurable_fst) MeasurableSet.of_discrete
    · exact ((measurable_pi_apply j).comp measurable_snd) measurableSet_Ioi
  have hae : ∀ᵐ ω ∂asgInputMeasure σ ϑ ν hν, ω ∈ G := by
    unfold asgInputMeasure
    refine (Measure.ae_prod_iff_ae_ae hG).2 ?_
    filter_upwards [ae_frequently_card_lt σ ϑ ν hν n] with F hF
    have hV : {j | (asgChainState n F j).active.card < L}.Infinite :=
      Set.infinite_of_forall_exists_gt fun N => by
        obtain ⟨j, hj, hjL⟩ := hF (N + 1)
        exact ⟨j, hjL, hj⟩
    filter_upwards [ae_exists_one_lt hV] with E hE
    exact fun N => hE N
  filter_upwards [hae] with ω hω
  exact tendsto_asgChainTime_of_frequently σ ϑ n ω hω

end Domains.Biology.PopulationGenetics.AncestralSelectionGraph
