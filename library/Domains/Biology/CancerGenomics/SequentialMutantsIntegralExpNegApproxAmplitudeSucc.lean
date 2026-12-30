/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SequentialMutants

import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import Domains.Biology.Epidemiology.StochasticSIRChain
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Laplace recursion of the approximate amplitudes of sequential mutant populations

For the approximate model `approxMeasure p` of the sequential-mutation process of Nicholson, Cheek
and Antal, with rates such that `β_1 < α_1` and `ν_i > 0` for `1 ≤ i ≤ n`, this file proves that
`E e^{-θ V*_{n+1}} = E e^{-h_n(θ) V*_n}` for `n ≥ 1` and `θ ≥ 0`, where `V*_n` is
`approxAmplitude p n` and `h_n` is `laplaceStep p n`.

## Main results

* `WantedExt.Biology.CancerGenomics.SequentialMutantsWanted.integral_exp_neg_approxAmplitude_succ`:
  the Laplace recursion.

## Proof outline

The amplitude `V*_{n+1}` is a limit along all real times, so the proof first shows that, for almost
every seeding randomness of type `n + 1` and every parent amplitude `v > 0`, the normalised
population converges.

* A clone is studied along its jump chain, by induction on the first step. The function
  `e^{-2μt} (z² + κ z)` of the count `z` and the time `t` is a supermartingale, which bounds the
  supremum of the discounted clone in mean; for a supercritical clone the discounted count
  converges to a limit `W` of mean `1`, whose Laplace transform comes from the bounded martingale
  `u(t)^z`, with `u` a solution of the backward equation.
* Summation by parts turns the strong law of large numbers for the clones and for the exponential
  gaps into a bound for sums over the seeds that is uniform in the source and in the weights.
* If `λ_{n+1} < δ_n`, the clones are cut at their jump times, and the limit is
  `ν_n v / (δ_n - λ_{n+1})`. If `λ_{n+1} = δ_n`, each clone is replaced by its limit `W`, and the
  limit is `ν_n v / r_n`. If `δ_n < λ_{n+1}`, the limit is `∑ e^{-λ_{n+1} T_k} W_k` over the seed
  times `T_k`.
* In the last case the Laplace transform given `v` is computed by a renewal argument on the
  exponential gaps, and the substitution `u = λ_{n+1} τ` turns its exponent into `h_n(θ) v`.
* By induction, `V*_n` is almost surely positive and equal to a measurable function that does not
  depend on the seeding randomness of type `n + 1`; independence and Fubini's theorem conclude.

## References

* M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
  populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, Eqs. (1)–(3);
  Methods, Propositions 1–3, Lemmas 1 and 2, Corollaries 1 and 2, Theorem 1 and the scale
  parameter displayed before Eq. (17).
  <https://doi.org/10.1371/journal.pcbi.1011289>, PMCID PMC10359018.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open Domains.Biology.CancerGenomics.SequentialMutants

open scoped NNReal

namespace WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

section Auxiliary

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open MathlibExt.Biology.Epidemiology.StochasticSIR (seqTail infinitePi_map_head_tail)

open scoped ENNReal

/-- The law of the i.i.d. gaps of rate `1` between the seeds, a factor of `seedInputMeasure`. -/
local notation "gapM" => Measure.infinitePi fun _ : ℕ => expMeasure 1

/-! ### The jump chain and its jump times -/

section

section Generic

variable {S : Type*} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {q : S → ℝ} {P : S → PMF S}

private lemma measurable_chain_time (x : S) (n : ℕ) :
    Measurable fun ω : ℕ → (S → S) × ℝ => (ctmcJumpChain x ω n, JumpHold.jumpTime q x ω n) := by
  induction n with
  | zero => simp [ctmcJumpChain, JumpHold.jumpTime]
  | succ n ih =>
    have h1 : Measurable fun p : S × (ℕ → (S → S) × ℝ) => (p.2 n).1 p.1 :=
      measurable_from_prod_countable_right fun y =>
        (measurable_pi_apply y).comp (measurable_pi_apply n).fst
    have h2 : Measurable fun ω : ℕ → (S → S) × ℝ => (ω n).2 / q (ctmcJumpChain x ω n) :=
      (measurable_pi_apply n).snd.div ((Measurable.of_discrete (f := q)).comp ih.fst)
    have h3 := (h1.comp (ih.fst.prodMk measurable_id)).prodMk (ih.snd.add h2)
    simpa [ctmcJumpChain, JumpHold.jumpTime, sum_range_succ, JumpHold.holdingTime,
      Function.comp_def] using h3

private lemma measurable_apply_chain {β : Type*} [MeasurableSpace β] {Ψ : S → ℝ → β}
    (hΨ : ∀ x, Measurable (Ψ x)) :
    Measurable fun p : S × ℝ => Ψ p.1 p.2 :=
  measurable_from_prod_countable_right hΨ

omit [Countable S] [DiscreteMeasurableSpace S] in
private lemma measurable_shift : Measurable (ctmcShift (ι := S) 1) :=
  Measurable.of_eval fun j => measurable_pi_apply (1 + j)

omit [Countable S] [DiscreteMeasurableSpace S] in
private lemma lintegral_first {F : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (ω 0, ctmcShift 1 ω) ∂JumpHold.inputMeasure P =
      ∫⁻ s, ∫⁻ ω, F (s, ω) ∂JumpHold.inputMeasure P ∂JumpHold.stepMeasure P := by
  rw [← lintegral_prod _ hF.aemeasurable, ← JumpHold.inputMeasure_map_first,
    lintegral_map hF ((measurable_pi_apply 0).prodMk measurable_shift)]

private lemma lintegral_chain_succ {Ψ : S → ℝ → ℝ≥0∞} (hΨ : ∀ x, Measurable (Ψ x)) (n : ℕ) (x : S)
    (t : ℝ) :
    ∫⁻ ω, Ψ (ctmcJumpChain x ω (n + 1)) (t + JumpHold.jumpTime q x ω (n + 1))
      ∂JumpHold.inputMeasure P =
    ∫⁻ s, ∫⁻ ω, Ψ (ctmcJumpChain (s.1 x) ω n) (t + s.2 / q x + JumpHold.jumpTime q (s.1 x) ω n)
      ∂JumpHold.inputMeasure P ∂JumpHold.stepMeasure P := by
  have hm : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
      Ψ (ctmcJumpChain (p.1.1 x) p.2 n)
        (t + p.1.2 / q x + JumpHold.jumpTime q (p.1.1 x) p.2 n) := by
    have h0 : Measurable fun p : S × (ℕ → (S → S) × ℝ) =>
        (ctmcJumpChain p.1 p.2 n, JumpHold.jumpTime q p.1 p.2 n) :=
      measurable_from_prod_countable_right fun y => measurable_chain_time y n
    have h1 : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => (p.1.1 x, p.2) :=
      (((measurable_pi_apply x).comp measurable_fst).comp measurable_fst).prodMk measurable_snd
    have h2 := h0.comp h1
    exact (measurable_apply_chain hΨ).comp (h2.fst.prodMk
      ((measurable_const.add (measurable_fst.snd.div_const _)).add h2.snd))
  rw [← lintegral_first hm]
  refine lintegral_congr fun ω => ?_
  rw [JumpHold.ctmcJumpChain_succ_eq, JumpHold.jumpTime_succ_eq, add_assoc]

/-- If one step preserves the mean of `Ψ` from every state and time, then so do `n` steps. -/
private lemma lintegral_chain_eq {Ψ : S → ℝ → ℝ≥0∞} (hΨ : ∀ x, Measurable (Ψ x))
    (h : ∀ x t, ∫⁻ s, Ψ (s.1 x) (t + s.2 / q x) ∂JumpHold.stepMeasure P = Ψ x t) (n : ℕ) :
    ∀ x t, ∫⁻ ω, Ψ (ctmcJumpChain x ω n) (t + JumpHold.jumpTime q x ω n)
      ∂JumpHold.inputMeasure P = Ψ x t := by
  induction n with
  | zero => intro x t; simp [ctmcJumpChain, JumpHold.jumpTime]
  | succ n ih =>
    intro x t
    rw [lintegral_chain_succ hΨ]
    simp_rw [ih]
    exact h x t

omit [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma jumpTime_add (x : S) (ω : ℕ → (S → S) × ℝ) (m k : ℕ) :
    JumpHold.jumpTime q x ω (m + k) = JumpHold.jumpTime q x ω m +
      JumpHold.jumpTime q (ctmcJumpChain x ω m) (ctmcShift m ω) k := by
  simp only [JumpHold.jumpTime, sum_range_add, JumpHold.holdingTime, ctmcJumpChain_shift,
    ctmcShift]

/-- Markov property at the `m`-th jump. -/
private lemma lintegral_restart {H : S → ℝ → (ℕ → (S → S) × ℝ) → ℝ≥0∞}
    (hH : ∀ x, Measurable fun p : ℝ × (ℕ → (S → S) × ℝ) => H x p.1 p.2) (m : ℕ) : ∀ x t,
    ∫⁻ ω, H (ctmcJumpChain x ω m) (t + JumpHold.jumpTime q x ω m) (ctmcShift m ω)
        ∂JumpHold.inputMeasure P =
      ∫⁻ ω, ∫⁻ ω', H (ctmcJumpChain x ω m) (t + JumpHold.jumpTime q x ω m) ω'
        ∂JumpHold.inputMeasure P ∂JumpHold.inputMeasure P := by
  have hc : ∀ x, Measurable fun t => ∫⁻ ω', H x t ω' ∂JumpHold.inputMeasure P := fun x =>
    (hH x).lintegral_prod_right'
  induction m with
  | zero =>
    intro x t
    have h0 : ∀ ω : ℕ → (S → S) × ℝ, ctmcShift 0 ω = ω := fun ω => by
      funext j; simp [ctmcShift]
    simp [ctmcJumpChain, JumpHold.jumpTime, h0]
  | succ m ih =>
    intro x t
    rw [lintegral_chain_succ (Ψ := fun x t => ∫⁻ ω', H x t ω' ∂JumpHold.inputMeasure P) hc]
    have hA' : Measurable fun p : S × ℝ × (ℕ → (S → S) × ℝ) => H p.1 p.2.1 p.2.2 :=
      measurable_from_prod_countable_right hH
    have hshm : ∀ k, Measurable (ctmcShift (ι := S) k) := fun k =>
      Measurable.of_eval fun j => measurable_pi_apply (k + j)
    have hBm : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
        H (ctmcJumpChain (p.1.1 x) p.2 m)
          (t + p.1.2 / q x + JumpHold.jumpTime q (p.1.1 x) p.2 m) (ctmcShift m p.2) := by
      have h0 : Measurable fun p : S × (ℕ → (S → S) × ℝ) =>
          (ctmcJumpChain p.1 p.2 m, JumpHold.jumpTime q p.1 p.2 m) :=
        measurable_from_prod_countable_right fun y => measurable_chain_time y m
      have h1 : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => (p.1.1 x, p.2) :=
        (((measurable_pi_apply x).comp measurable_fst).comp measurable_fst).prodMk measurable_snd
      have h2 := h0.comp h1
      exact hA'.comp (h2.fst.prodMk (((measurable_const.add (measurable_fst.snd.div_const _)).add
        h2.snd).prodMk ((hshm m).comp measurable_snd)))
    have hset : ∀ ω, H (ctmcJumpChain x ω (m + 1)) (t + JumpHold.jumpTime q x ω (m + 1))
        (ctmcShift (m + 1) ω) = (fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
        H (ctmcJumpChain (p.1.1 x) p.2 m)
          (t + p.1.2 / q x + JumpHold.jumpTime q (p.1.1 x) p.2 m) (ctmcShift m p.2))
        (ω 0, ctmcShift 1 ω) := by
      intro ω
      have hs : ctmcShift m (ctmcShift 1 ω) = ctmcShift (m + 1) ω := by
        funext j; simp only [ctmcShift]; congr 1; omega
      simp only [hs]
      rw [JumpHold.ctmcJumpChain_succ_eq, JumpHold.jumpTime_succ_eq, add_assoc]
    refine (lintegral_congr hset).trans ?_
    rw [lintegral_first hBm]
    exact lintegral_congr fun s => ih (s.1 x) (t + s.2 / q x)

/-- Maximal inequality for nonnegative supermartingale functions of the chain. -/
private lemma measure_max_le {Ψ : S → ℝ → ℝ≥0∞} (hΨ : ∀ x, Measurable (Ψ x))
    (h : ∀ x t, ∫⁻ s, Ψ (s.1 x) (t + s.2 / q x) ∂JumpHold.stepMeasure P ≤ Ψ x t)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) (x : S) (t : ℝ) :
    JumpHold.inputMeasure P {ω | ∃ k, a ≤ Ψ (ctmcJumpChain x ω k)
      (t + JumpHold.jumpTime q x ω k)} ≤ Ψ x t / a := by
  have key : ∀ n x t, JumpHold.inputMeasure P {ω | ∃ k ≤ n, a ≤ Ψ (ctmcJumpChain x ω k)
      (t + JumpHold.jumpTime q x ω k)} ≤ Ψ x t / a := by
    intro n
    induction n with
    | zero =>
      intro x t
      by_cases hx : a ≤ Ψ x t
      · exact prob_le_one.trans
          ((ENNReal.le_div_iff_mul_le (.inl ha0) (.inl ha)).2 (by rwa [one_mul]))
      · have : {ω : ℕ → (S → S) × ℝ | ∃ k ≤ 0, a ≤ Ψ (ctmcJumpChain x ω k)
            (t + JumpHold.jumpTime q x ω k)} = ∅ := by
          ext ω
          simp [ctmcJumpChain, JumpHold.jumpTime, not_le.1 hx]
        rw [this, measure_empty]
        exact zero_le
    | succ n ih =>
      intro x t
      by_cases hx : a ≤ Ψ x t
      · exact prob_le_one.trans
          ((ENNReal.le_div_iff_mul_le (.inl ha0) (.inl ha)).2 (by rwa [one_mul]))
      · set B : Set (((S → S) × ℝ) × (ℕ → (S → S) × ℝ)) := {p | ∃ k ≤ n,
          a ≤ Ψ (ctmcJumpChain (p.1.1 x) p.2 k)
            (t + p.1.2 / q x + JumpHold.jumpTime q (p.1.1 x) p.2 k)} with hB
        have hBm : MeasurableSet B := by
          have : B = ⋃ k, ⋃ (_ : k ≤ n), {p | a ≤ Ψ (ctmcJumpChain (p.1.1 x) p.2 k)
            (t + p.1.2 / q x + JumpHold.jumpTime q (p.1.1 x) p.2 k)} := by
            ext p; simp [hB]
          rw [this]
          refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
            measurableSet_le measurable_const ?_
          have h0 : Measurable fun p : S × (ℕ → (S → S) × ℝ) =>
              (ctmcJumpChain p.1 p.2 k, JumpHold.jumpTime q p.1 p.2 k) :=
            measurable_from_prod_countable_right fun y => measurable_chain_time y k
          have h1 : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => (p.1.1 x, p.2) :=
            (((measurable_pi_apply x).comp measurable_fst).comp measurable_fst).prodMk
              measurable_snd
          have h2 := h0.comp h1
          exact (measurable_apply_chain hΨ).comp (h2.fst.prodMk
            ((measurable_const.add (measurable_fst.snd.div_const _)).add h2.snd))
        have hsub : {ω | ∃ k ≤ n + 1, a ≤ Ψ (ctmcJumpChain x ω k)
            (t + JumpHold.jumpTime q x ω k)} ⊆ (fun ω => (ω 0, ctmcShift 1 ω)) ⁻¹' B := by
          rintro ω ⟨k, hk, hak⟩
          rcases k with _ | k
          · exact absurd (by simpa [ctmcJumpChain, JumpHold.jumpTime] using hak) hx
          · refine ⟨k, by omega, ?_⟩
            rw [JumpHold.ctmcJumpChain_succ_eq, JumpHold.jumpTime_succ_eq, ← add_assoc] at hak
            exact hak
        refine (measure_mono hsub).trans ?_
        rw [← Measure.map_apply ((measurable_pi_apply 0).prodMk measurable_shift) hBm,
          JumpHold.inputMeasure_map_first, Measure.prod_apply hBm]
        calc _ ≤ ∫⁻ s, Ψ (s.1 x) (t + s.2 / q x) / a ∂JumpHold.stepMeasure P :=
              lintegral_mono fun s => ih (s.1 x) (t + s.2 / q x)
          _ = (∫⁻ s, Ψ (s.1 x) (t + s.2 / q x) ∂JumpHold.stepMeasure P) / a := by
              simp_rw [div_eq_mul_inv]
              rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 ha0)]
          _ ≤ _ := ENNReal.div_le_div_right (h x t) a
  have hU : {ω : ℕ → (S → S) × ℝ | ∃ k, a ≤ Ψ (ctmcJumpChain x ω k)
      (t + JumpHold.jumpTime q x ω k)} = ⋃ n, {ω | ∃ k ≤ n, a ≤ Ψ (ctmcJumpChain x ω k)
      (t + JumpHold.jumpTime q x ω k)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  rw [hU, Monotone.measure_iUnion]
  · exact iSup_le fun n => key n x t
  · exact fun i j hij ω ⟨k, hk, h⟩ => ⟨k, hk.trans hij, h⟩

end Generic

end

/-! ### One step of a linear birth–death clone -/

section

private abbrev St : Type := Fin 2 → ℕ

section BD

variable (b d : ℝ≥0)

private noncomputable abbrev bdq (z : St) : ℝ :=
  EventJumpHold.holdRate (eventRate (cloneRates b d) 1) z

private noncomputable abbrev bdP : St → PMF St :=
  EventJumpHold.jumpPMF (eventRate (cloneRates b d) 1) (eventSucc 1)
    (eventRate_nonneg (cloneRates b d) 1)

/-- The generator of a linear birth–death process with rates `b` and `d`, applied to a function `g`
of the count. -/
private noncomputable def gen (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  b * n * (g (n + 1) - g n) + d * n * (g (n - 1) - g n)

private lemma bdq_pos (z : St) : 0 < bdq b d z :=
  EventJumpHold.holdRate_pos _ (eventRate_nonneg _ _) z

private lemma totalRate_eq (z : St) :
    EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = (b + d) * (z 0 + z 1) := by
  simp only [EventJumpHold.totalRate, eventRate, cloneRates, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

private lemma integral_jump (g : ℕ → ℝ) (z : St) :
    ∫ y, g (y 1) ∂(bdP b d z).toMeasure = g (z 1) + gen b d g (z 1) / bdq b d z := by
  have ht := totalRate_eq b d z
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · rw [bdP, EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h, PMF.toMeasure_pure,
      integral_dirac]
    rw [h] at ht
    have hz : (b : ℝ) * z 1 = 0 ∧ (d : ℝ) * z 1 = 0 := by
      have h1 : 0 ≤ (b : ℝ) * z 1 := by positivity
      have h2 : 0 ≤ (d : ℝ) * z 1 := by positivity
      have h3 : 0 ≤ (b : ℝ) * z 0 := by positivity
      have h4 : 0 ≤ (d : ℝ) * z 0 := by positivity
      constructor <;> nlinarith
    simp [gen, hz.1, hz.2]
  · have hq : bdq b d z = EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z :=
      EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h
    have hj : bdP b d z = (EventJumpHold.eventPMF (eventRate (cloneRates b d) 1)
        (eventRate_nonneg _ _) z h).map (fun e => eventSucc 1 e z) := by
      simp only [bdP, EventJumpHold.jumpPMF, h, ↓reduceDIte]
    rw [hj, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      integral_map Measurable.of_discrete.aemeasurable
        (Measurable.of_discrete (f := fun y : St => g (y 1))).aestronglyMeasurable,
      PMF.integral_eq_sum]
    have hnn : ∀ e, 0 ≤ eventRate (cloneRates b d) 1 e z /
        EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z := fun e =>
      div_nonneg (eventRate_nonneg _ _ _ _)
        (Fintype.sum_nonneg fun e => eventRate_nonneg _ _ e z)
    simp only [EventJumpHold.eventPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn _),
      smul_eq_mul]
    rw [hq]
    rw [ht] at h ⊢
    simp only [eventRate, cloneRates, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fin.sum_univ_zero, eventSucc, gen]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (b + d) * (z 0 + z 1) := ⟨_, rfl⟩
    rw [← hD] at h ⊢
    simp
    field_simp
    rw [hD]
    ring

private lemma integrable_jump (g : ℕ → ℝ) (z : St) :
    Integrable (fun y : St => g (y 1)) (bdP b d z).toMeasure := by
  by_cases h : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · rw [bdP, EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h, PMF.toMeasure_pure]
    exact integrable_dirac (by simp)
  · have hj : bdP b d z = (EventJumpHold.eventPMF (eventRate (cloneRates b d) 1)
        (eventRate_nonneg _ _) z h).map (fun e => eventSucc 1 e z) := by
      simp only [bdP, EventJumpHold.jumpPMF, h, ↓reduceDIte]
    rw [hj, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    rw [integrable_map_measure
      (Measurable.of_discrete (f := fun y : St => g (y 1))).aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    exact Integrable.of_finite

private lemma map_fst_step (z : St) :
    (Measure.infinitePi fun x => (bdP b d x).toMeasure).map (fun ξ : St → St => ξ z) =
      (bdP b d z).toMeasure := Measure.infinitePi_map_eval _ z

private lemma integral_exp_mul_exp {a : ℝ} (ha : 0 ≤ a) :
    ∫ e, exp (-(a * e)) ∂expMeasure 1 = 1 / (1 + a) ∧
      Integrable (fun e => exp (-(a * e))) (expMeasure 1) := by
  have hneg : -(1 + a) < 0 := by linarith
  have hfun : (fun x : ℝ => 1 * exp (-(1 * x)) * exp (-(a * x))) =
      fun x => exp (-(1 + a) * x) := by
    funext x; rw [one_mul, one_mul, ← exp_add]; ring_nf
  constructor
  · rw [integral_expMeasure_eq_setIntegral one_pos, hfun, integral_exp_mul_Ioi hneg]
    have : 1 + a ≠ 0 := by linarith
    simp only [mul_zero, exp_zero]
    field_simp
  · rw [integrable_expMeasure_iff one_pos, hfun]
    exact integrableOn_exp_mul_Ioi hneg 0

/-- The mean of `e^{-c t} g(z 1)` after one step of the clone chain. -/
private lemma step_exp (g : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (z : St) (t : ℝ) :
    Integrable (fun s : (St → St) × ℝ => exp (-(c * (t + s.2 / bdq b d z))) * g (s.1 z 1))
        (JumpHold.stepMeasure (bdP b d)) ∧
      ∫ s, exp (-(c * (t + s.2 / bdq b d z))) * g (s.1 z 1)
          ∂JumpHold.stepMeasure (bdP b d) =
        exp (-(c * t)) * ((bdq b d z * g (z 1) + gen b d g (z 1)) / (bdq b d z + c)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hq := bdq_pos b d z
  have hfun : (fun s : (St → St) × ℝ => exp (-(c * (t + s.2 / bdq b d z))) * g (s.1 z 1)) =
      fun s => exp (-(c * t)) * (g (s.1 z 1) * exp (-(c / bdq b d z * s.2))) := by
    funext s
    rw [show -(c * (t + s.2 / bdq b d z)) = -(c * t) + -(c / bdq b d z * s.2) by ring, exp_add]
    ring
  obtain ⟨h1, h2⟩ := integral_exp_mul_exp (a := c / bdq b d z) (by positivity)
  have hm : AEStronglyMeasurable (fun y : St => g (y 1))
      ((Measure.infinitePi fun x => (bdP b d x).toMeasure).map (fun ξ : St → St => ξ z)) :=
    (Measurable.of_discrete (f := fun y : St => g (y 1))).aestronglyMeasurable
  have h3 : Integrable (fun ξ : St → St => g (ξ z 1))
      (Measure.infinitePi fun x => (bdP b d x).toMeasure) := by
    have := integrable_jump b d g z
    rw [← map_fst_step, integrable_map_measure hm (measurable_pi_apply z).aemeasurable] at this
    exact this
  have h4 : ∫ ξ : St → St, g (ξ z 1) ∂(Measure.infinitePi fun x => (bdP b d x).toMeasure) =
      g (z 1) + gen b d g (z 1) / bdq b d z := by
    rw [← integral_jump, ← map_fst_step, integral_map (measurable_pi_apply z).aemeasurable hm]
  rw [hfun]
  refine ⟨(h3.mul_prod h2).const_mul _, ?_⟩
  rw [integral_const_mul, JumpHold.stepMeasure,
    integral_prod_mul (fun ξ : St → St => g (ξ z 1)) fun e => exp (-(c / bdq b d z * e)), h1, h4]
  congr 1
  have : bdq b d z + c ≠ 0 := by positivity
  field_simp

private lemma hasDerivAt_pow_gen {u : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (-(b * (u t ^ 2 - u t) + d * (1 - u t))) t) (n : ℕ) :
    HasDerivAt (fun s => u s ^ n) (-(gen b d (fun m => u t ^ m) n)) t := by
  convert hu.pow n using 1
  rcases n with _ | n
  · simp [gen]
  · simp only [gen, Nat.add_sub_cancel]
    push_cast
    ring

/-- If `u` solves the backward equation, one step preserves the mean of `u(t)^{z 1}`. -/
private lemma step_pow {u : ℝ → ℝ} (h0 : ∀ t, 0 ≤ u t) (h1 : ∀ t, u t ≤ 1)
    (hu : ∀ t, HasDerivAt u (-(b * (u t ^ 2 - u t) + d * (1 - u t))) t) (z : St) (t : ℝ) :
    ∫⁻ s, ENNReal.ofReal (u (t + s.2 / bdq b d z) ^ (s.1 z 1))
      ∂JumpHold.stepMeasure (bdP b d) = ENNReal.ofReal (u t ^ (z 1)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hq := bdq_pos b d z
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have hm : Measurable fun s : (St → St) × ℝ =>
      ENNReal.ofReal (u (t + s.2 / bdq b d z) ^ (s.1 z 1)) := by
    have : Measurable fun p : ℕ × ℝ => u (t + p.2 / bdq b d z) ^ p.1 :=
      measurable_from_prod_countable_right fun n => by fun_prop
    have h2 : Measurable fun ξ : St → St => ξ z 1 :=
      (measurable_pi_apply 1).comp (measurable_pi_apply z)
    exact (this.comp ((h2.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  rw [JumpHold.stepMeasure, lintegral_prod_symm' _ hm]
  have hin : ∀ e : ℝ, ∫⁻ ξ : St → St, ENNReal.ofReal (u (t + e / bdq b d z) ^ (ξ z 1))
      ∂(Measure.infinitePi fun x => (bdP b d x).toMeasure) =
      ENNReal.ofReal (u (t + e / bdq b d z) ^ (z 1) +
        gen b d (fun m => u (t + e / bdq b d z) ^ m) (z 1) / bdq b d z) := by
    intro e
    have hmm : Measurable fun y : St => ENNReal.ofReal (u (t + e / bdq b d z) ^ (y 1)) :=
      Measurable.of_discrete
    rw [← integral_jump b d (fun m => u (t + e / bdq b d z) ^ m),
      ofReal_integral_eq_lintegral_ofReal (integrable_jump b d _ z)
        (ae_of_all _ fun y => pow_nonneg (h0 _) _), ← map_fst_step,
      lintegral_map hmm (measurable_pi_apply z)]
  refine (lintegral_congr hin).trans ?_
  set w : ℝ → ℝ := fun e => u (t + e / bdq b d z) ^ (z 1) with hw
  set w' : ℝ → ℝ := fun e => gen b d (fun m => u (t + e / bdq b d z) ^ m) (z 1) / bdq b d z
    with hw'
  have hwd : ∀ e, HasDerivAt w (-(w' e)) e := by
    intro e
    have h := (hasDerivAt_pow_gen b d (hu (t + e / bdq b d z)) (z 1)).comp e
      (((hasDerivAt_id e).div_const (bdq b d z)).const_add t)
    have h' : HasDerivAt w _ e := h
    refine h'.congr_deriv ?_
    change _ = -(gen b d (fun m => u (t + e / bdq b d z) ^ m) (z 1) / bdq b d z)
    ring
  have hnn : ∀ e, 0 ≤ w e + w' e := by
    intro e
    have := integral_jump b d (fun m => u (t + e / bdq b d z) ^ m) z
    change 0 ≤ u (t + e / bdq b d z) ^ (z 1) + _
    rw [← this]
    exact integral_nonneg fun y => pow_nonneg (h0 _) _
  have hF : ∀ e, HasDerivAt (fun e => -(exp (-e) * w e)) (exp (-e) * (w e + w' e)) e := by
    intro e
    convert (((hasDerivAt_neg e).exp.mul (hwd e)).neg) using 1
    ring
  have hlim : Tendsto (fun e => -(exp (-e) * w e)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (squeeze_zero (fun e => mul_nonneg (exp_pos _).le (pow_nonneg (h0 _) _))
      (fun e => mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ (h0 _) (h1 _)))
      (tendsto_exp_neg_atTop_nhds_zero))
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun e _ => hF e)
    (fun e _ => mul_nonneg (exp_pos _).le (hnn e)) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun e _ => hF e) hint hlim
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_expMeasure_iff one_pos).2 (by simpa using hint)) (ae_of_all _ hnn)]
  congr 1
  rw [integral_expMeasure_eq_setIntegral one_pos]
  simp only [one_mul]
  rw [hval]
  simp [hw]

end BD

end

/-! ### The embedded chain of a clone -/

section

variable (b d : ℝ≥0)

private noncomputable abbrev cM : Measure (Steps 1) := JumpHold.inputMeasure (bdP b d)

/-- The type-one count of a clone after `n` steps. -/
private def cY (ω : Steps 1) (n : ℕ) : ℕ := ctmcJumpChain (initialState 1) ω n 1

/-- The time of the `n`-th step of a clone. -/
private noncomputable def cT (ω : Steps 1) (n : ℕ) : ℝ := JumpHold.jumpTime (bdq b d)
    (initialState 1) ω n

private lemma measurable_cY (n : ℕ) : Measurable fun ω => cY ω n :=
  (measurable_pi_apply 1).comp
    (measurable_chain_time (q := fun _ : St => (1 : ℝ)) (initialState 1) n).fst

private lemma measurable_cT (n : ℕ) : Measurable fun ω => cT b d ω n :=
  (measurable_chain_time (q := bdq b d) (initialState 1) n).snd

private lemma support_jump {z y : St} (h : y ∈ (bdP b d z).support) :
    y 1 ≤ z 1 + 1 ∧ z 1 ≤ y 1 + 1 ∧ y 0 + y 1 ≤ z 0 + z 1 + 1 := by
  by_cases ht : EventJumpHold.totalRate (eventRate (cloneRates b d) 1) z = 0
  · rw [bdP, EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ ht,
      PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    omega
  · have hj : bdP b d z = (EventJumpHold.eventPMF (eventRate (cloneRates b d) 1)
        (eventRate_nonneg _ _) z ht).map (fun e => eventSucc 1 e z) := by
      simp only [bdP, EventJumpHold.jumpPMF, ht, ↓reduceDIte]
    rw [hj] at h
    obtain ⟨⟨k, i⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    fin_cases k <;> fin_cases i <;> simp [eventSucc] <;> omega

private lemma ae_cT_tendsto : ∀ᵐ ω ∂cM b d, Tendsto (cT b d ω) atTop atTop := by
  have hqle : ∀ z : St, bdq b d z ≤ (b + d) * (z 0 + z 1) + 1 := by
    intro z
    have h0 : (0 : ℝ) ≤ (b + d) * (z 0 + z 1) := by positivity
    unfold bdq EventJumpHold.holdRate
    rw [totalRate_eq]
    split_ifs <;> linarith
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := fun z : St => ((z 0 + z 1 + 1 : ℕ) : ℝ≥0))
    (c := b + d + 1) (bdq_pos b d) (by positivity) ?_ ?_ _
  · intro z
    have hs : ∀ᵐ y ∂(bdP b d z).toMeasure, y ∈ (bdP b d z).support := by
      rw [← (bdP b d z).restrict_toMeasure_support]
      exact ae_restrict_mem (bdP b d z).support_countable.measurableSet
    have hb : ∫⁻ y, (((y 0 + y 1 + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ∂(bdP b d z).toMeasure ≤
        ENNReal.ofReal ((z 0 + z 1 + 1 : ℕ) + 1) := by
      refine le_trans (lintegral_mono_ae
        (g := fun _ => ENNReal.ofReal ((z 0 + z 1 + 1 : ℕ) + 1)) ?_) (by simp)
      filter_upwards [hs] with y hy
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (support_jump b d hy).2.2
      push_cast
      exact_mod_cast (by omega : y 0 + y 1 + 1 ≤ z 0 + z 1 + 1 + 1)
    refine (mul_le_mul_right hb _).trans ?_
    rw [← ENNReal.ofReal_mul (bdq_pos b d z).le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (add_nonneg (bdq_pos b d z).le (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hqle z
    have h2 := NNReal.coe_nonneg b
    have h3 := NNReal.coe_nonneg d
    have h4 : (0 : ℝ) ≤ z 0 := by positivity
    have h5 : (0 : ℝ) ≤ z 1 := by positivity
    push_cast
    nlinarith
  · intro m
    refine ⟨(b + d) * m + 1, fun z hz => (hqle z).trans ?_⟩
    have : ((z 0 + z 1 + 1 : ℕ) : ℝ) < m := by exact_mod_cast hz
    push_cast at this
    have h2 : (0 : ℝ) ≤ b + d := by positivity
    nlinarith

private lemma ae_clock : ∀ᵐ ω ∂cM b d, ∀ k, 0 ≤ (ω k).2 := JumpHold.ae_clock_nonneg _

private lemma cT_zero (ω : Steps 1) : cT b d ω 0 = 0 := by simp [cT, JumpHold.jumpTime]
private lemma cY_zero (ω : Steps 1) : cY ω 0 = 1 := by simp [cY, ctmcJumpChain, initialState]

private lemma cT_mono {ω : Steps 1} (h : ∀ k, 0 ≤ (ω k).2) : Monotone (cT b d ω) :=
  monotone_nat_of_le_succ fun n => by
    simp only [cT, JumpHold.jumpTime, sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (h n) (bdq_pos b d _).le)

private lemma ae_cY_step : ∀ᵐ ω ∂cM b d, ∀ n, cY ω (n + 1) ≤ cY ω n + 1 ∧ cY ω n ≤ cY ω
    (n + 1) + 1 := by
  filter_upwards [JumpHold.ae_step_mem_support (bdP b d)] with ω h n
  exact ⟨(support_jump b d (h n _)).1, (support_jump b d (h n _)).2.1⟩

/-- The type-one count of a clone at a time between its steps `n` and `n + 1`. -/
private lemma cellCount_eq {ω : Steps 1} (h : ∀ k, 0 ≤ (ω k).2) {t : ℝ} {n : ℕ}
    (h1 : cT b d ω n ≤ t) (h2 : t < cT b d ω (n + 1)) :
    cellCount (cloneRates b d) 1 1 ω t = cY ω n := by
  unfold cellCount
  rw [dite_eq_left le_rfl]
  exact EventJumpHold.obs_path_eq_obs_chain_of_le_of_lt _ (eventRate_nonneg _ _)
    (fun z : St => z 1) _ ω h n t h1 h2

private lemma exists_index {ω : Steps 1} (ht : Tendsto (cT b d ω) atTop atTop) {t : ℝ}
    (h0 : 0 ≤ t) :
    ∃ n, cT b d ω n ≤ t ∧ t < cT b d ω (n + 1) := by
  classical
  have h : ∃ n, t < cT b d ω n := (ht.eventually_gt_atTop t).exists
  have h1 : Nat.find h ≠ 0 := by
    intro h2
    have := Nat.find_spec h
    rw [h2, cT_zero] at this
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1
  refine ⟨n, not_lt.1 (Nat.find_min h (by omega)), ?_⟩
  have := Nat.find_spec h
  rwa [hn] at this

private lemma gen_sq (κ : ℝ) (n : ℕ) : gen b d (fun m => (m : ℝ) ^ 2 + κ * m) n =
    2 * (b - d) * n ^ 2 + (b + d) * n + κ * (b - d) * n := by
  rcases n with _ | n
  · simp [gen]
  · simp only [gen, Nat.add_sub_cancel]
    push_cast
    ring

private lemma gen_id (n : ℕ) : gen b d (fun m => (m : ℝ)) n = (b - d) * n := by
  rcases n with _ | n
  · simp [gen]
  · simp only [gen, Nat.add_sub_cancel]
    push_cast
    ring

/-- The supremum over the steps of the count discounted at rate `μ`. -/
private noncomputable def cSup (μ : ℝ) (ω : Steps 1) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (exp (-(μ * cT b d ω n)) * cY ω n)

private lemma measurable_disc (μ : ℝ) (n : ℕ) :
    Measurable fun ω => exp (-(μ * cT b d ω n)) * (cY ω n : ℝ) := by
  have h1 := measurable_cT b d n
  have h2 : Measurable fun ω => (cY ω n : ℝ) := measurable_from_nat.comp (measurable_cY n)
  fun_prop

private lemma measurable_cSup (μ : ℝ) : Measurable (cSup b d μ) :=
  Measurable.iSup fun n => (measurable_disc b d μ n).ennreal_ofReal

private lemma measure_cSup_gt {μ : ℝ} (hμ : 0 < μ) (hle : (b : ℝ) - d ≤ μ) {y : ℝ} (hy : 0 < y) :
    cM b d {ω | ENNReal.ofReal y < cSup b d μ ω} ≤ ENNReal.ofReal ((1 + (b + d) / μ) / y ^ 2) := by
  set κ : ℝ := (b + d) / μ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Ψ : St → ℝ → ℝ≥0∞ := fun z t => ENNReal.ofReal (exp (-(2 * μ * t)) *
    ((z 1 : ℝ) ^ 2 + κ * z 1)) with hΨ
  have hm : ∀ z, Measurable (Ψ z) := fun z => by fun_prop
  have hstep : ∀ x t, ∫⁻ s, Ψ (s.1 x) (t + s.2 / bdq b d x) ∂JumpHold.stepMeasure (bdP b d) ≤
      Ψ x t := by
    intro x t
    obtain ⟨h1, h2⟩ := step_exp b d (fun m => (m : ℝ) ^ 2 + κ * m) (c := 2 * μ) (by positivity) x t
    simp only [hΨ]
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun s => by positivity), h2]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have hq := bdq_pos b d x
    rw [div_le_iff₀ (by positivity), gen_sq]
    have hκμ : κ * μ = b + d := by rw [hκ]; field_simp
    have hn : (0 : ℝ) ≤ x 1 := by positivity
    have h3 : κ * ((b : ℝ) - d) * x 1 ≤ κ * μ * x 1 := by gcongr
    have h4 : ((b : ℝ) - d) * (x 1 : ℝ) ^ 2 ≤ μ * (x 1 : ℝ) ^ 2 := by gcongr
    nlinarith
  have ha : (0 : ℝ) < y ^ 2 := by positivity
  have hmax := measure_max_le (q := bdq b d) (P := bdP b d) hm hstep
    (a := ENNReal.ofReal (y ^ 2)) (by simpa using hy.ne') ENNReal.ofReal_ne_top (initialState 1) 0
  refine (measure_mono ?_).trans (hmax.trans ?_)
  · intro ω hω
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show ENNReal.ofReal y < ⨆ n, _ from hω)
    refine ⟨n, ENNReal.ofReal_le_ofReal ?_⟩
    have hn' : y < exp (-(μ * cT b d ω n)) * cY ω n := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      hy.le).1 hn
    have h5 : y ^ 2 ≤ (exp (-(μ * cT b d ω n)) * cY ω n) ^ 2 := by gcongr
    refine h5.trans ?_
    have h6 : exp (-(2 * μ * (0 + cT b d ω n))) = exp (-(μ * cT b d ω n)) ^ 2 := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    change _ ≤ exp (-(2 * μ * (0 + cT b d ω n))) * ((cY ω n : ℝ) ^ 2 + κ * cY ω n)
    rw [h6, mul_pow]
    have : 0 ≤ κ * (cY ω n : ℝ) := by positivity
    gcongr
    linarith
  · simp only [hΨ]
    rw [← ENNReal.ofReal_div_of_pos ha]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp [initialState]

private lemma lintegral_cSup_lt_top {μ : ℝ} (hμ : 0 < μ) (hle : (b : ℝ) - d ≤ μ) :
    ∫⁻ ω, cSup b d μ ω ∂cM b d < ∞ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + (b + d) / μ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hpt : ∀ ω, cSup b d μ ω ≤ 1 + ∑' j : ℕ, (2 : ℝ≥0∞) ^ (j + 1) *
      {ω | ENNReal.ofReal ((2 : ℝ) ^ j) < cSup b d μ ω}.indicator 1 ω := by
    intro ω
    by_cases ht : cSup b d μ ω = ∞
    · have : ∑' j : ℕ, (2 : ℝ≥0∞) ^ (j + 1) *
          {ω | ENNReal.ofReal ((2 : ℝ) ^ j) < cSup b d μ ω}.indicator 1 ω = ∞ := by
        refine top_unique ?_
        rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
        refine tsum_le_tsum fun j => ?_
        rw [Set.indicator_of_mem (by simp [ht])]
        simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
      rw [this]; simp
    · by_cases h1 : cSup b d μ ω ≤ 1
      · exact h1.trans le_self_add
      · have h1' : 1 < (cSup b d μ ω).toReal := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_strict_mono ht (not_le.1 h1)
        obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (2 : ℝ) ^ j < (cSup b d μ ω).toReal ∧
            (cSup b d μ ω).toReal ≤ 2 ^ (j + 1) := by
          classical
          have hex : ∃ j : ℕ, (cSup b d μ ω).toReal ≤ 2 ^ (j + 1) := by
            obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (cSup b d μ ω).toReal one_lt_two
            exact ⟨j, hj.le.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
          refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
          rcases h : Nat.find hex with _ | i
          · simpa using h1'
          · exact not_le.1 (Nat.find_min hex (by omega : i < Nat.find hex))
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (le_tsum _ j)
        rw [Set.indicator_of_mem]
        · rw [← ENNReal.ofReal_toReal ht]
          refine (ENNReal.ofReal_le_ofReal hj2).trans ?_
          simp [ENNReal.ofReal_pow]
        · exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht).2 hj1
  have hms : ∀ j : ℕ, MeasurableSet {ω | ENNReal.ofReal ((2 : ℝ) ^ j) < cSup b d μ ω} :=
    fun j => measurableSet_lt measurable_const (measurable_cSup b d μ)
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum fun j =>
    ((measurable_one.indicator (hms j)).const_mul _).aemeasurable]
  have hj : ∀ j : ℕ, ∫⁻ ω, (2 : ℝ≥0∞) ^ (j + 1) *
      {ω | ENNReal.ofReal ((2 : ℝ) ^ j) < cSup b d μ ω}.indicator 1 ω ∂cM b d ≤
      ENNReal.ofReal (2 * C) * (2 : ℝ≥0∞)⁻¹ ^ j := by
    intro j
    rw [lintegral_const_mul _ (measurable_one.indicator (hms j)), lintegral_indicator_one (hms j)]
    refine (mul_le_mul_right (measure_cSup_gt b d hμ hle (by positivity)) _).trans (le_of_eq ?_)
    rw [← hC]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_pow]
    field_simp
    ring
  refine ENNReal.add_lt_top.2 ⟨by simp, (tsum_le_tsum hj).trans_lt ?_⟩
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

end

/-! ### Convergence of the discounted clone -/

section

variable (b d : ℝ≥0)

/-- The supremum of the discounted count as a real number (`0` when it is infinite). -/
private noncomputable def cBd (μ : ℝ) (ω : Steps 1) : ℝ := (cSup b d μ ω).toReal

private lemma measurable_cBd (μ : ℝ) : Measurable (cBd b d μ) :=
    (measurable_cSup b d μ).ennreal_toReal

private lemma cBd_nonneg (μ : ℝ) (ω : Steps 1) : 0 ≤ cBd b d μ ω := ENNReal.toReal_nonneg

variable {b d}

private lemma integrable_cBd {μ : ℝ} (hμ : 0 < μ) (hle : (b : ℝ) - d ≤ μ) :
    Integrable (cBd b d μ) (cM b d) :=
  integrable_toReal_of_lintegral_ne_top (measurable_cSup b d μ).aemeasurable
    (lintegral_cSup_lt_top b d hμ hle).ne

private lemma ae_le_cBd {μ : ℝ} (hμ : 0 < μ) (hle : (b : ℝ) - d ≤ μ) :
    ∀ᵐ ω ∂cM b d, ∀ n, exp (-(μ * cT b d ω n)) * cY ω n ≤ cBd b d μ ω := by
  filter_upwards [ae_lt_top (measurable_cSup b d μ) (lintegral_cSup_lt_top b d hμ hle).ne]
    with ω hω n
  refine (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 ?_
  exact le_iSup (fun n => ENNReal.ofReal (exp (-(μ * cT b d ω n)) * cY ω n)) n

/-- If `g` is an eigenfunction of the generator with eigenvalue `c`, then `e^{-c t} g` keeps its
mean along the chain. -/
private lemma lintegral_exp_chain {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n, gen b d g n = c * g n) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (-(c * cT b d ω n)) * g (cY ω n)) ∂cM b d =
      ENNReal.ofReal (g 1) := by
  have := lintegral_chain_eq (q := bdq b d) (P := bdP b d)
    (Ψ := fun z t => ENNReal.ofReal (exp (-(c * t)) * g (z 1))) (fun z => by fun_prop) ?_ n
    (initialState 1) 0
  · refine (lintegral_congr fun ω => ?_).trans (this.trans ?_)
    · simp [cT, cY]
    · simp [initialState]
  · intro x t
    obtain ⟨h1, h2⟩ := step_exp b d g hc x t
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun s =>
      mul_nonneg (exp_pos _).le (hg _)), h2, h]
    have hq := bdq_pos b d x
    congr 2
    have : bdq b d x + c ≠ 0 := by positivity
    field_simp

section Super

variable (hL : 0 < (b : ℝ) - d)

include hL in
private lemma measure_osc_le {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    cM b d {ω | ∃ k, ε ≤ |exp (-((b - d) * cT b d ω (m + k))) * cY ω (m + k) -
        exp (-((b - d) * cT b d ω m)) * cY ω m|} ≤
      (∫⁻ ω, ENNReal.ofReal ((b + d) / (b - d) * (exp (-(2 * (b - d) * cT b d ω m)) * cY ω m))
        ∂cM b d) / ENNReal.ofReal (ε ^ 2) := by
  set l : ℝ := b - d with hl
  set κ : ℝ := (b + d) / l with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκl : κ * l = b + d := by rw [hκ]; field_simp
  set G : ℝ → St → ℝ → ℝ := fun a z t => (exp (-(l * t)) * z 1 - a) ^ 2 +
    κ * (exp (-(2 * l * t)) * z 1) with hG
  have hG0 : ∀ a z t, 0 ≤ G a z t := fun a z t => by positivity
  have hstep : ∀ a x t, ∫⁻ s, ENNReal.ofReal (G a (s.1 x) (t + s.2 / bdq b d x))
      ∂JumpHold.stepMeasure (bdP b d) = ENNReal.ofReal (G a x t) := by
    intro a x t
    obtain ⟨h1, h2⟩ := step_exp b d (fun m => (m : ℝ) ^ 2 + κ * m) (c := 2 * l) (by positivity) x t
    obtain ⟨h3, h4⟩ := step_exp b d (fun m => (m : ℝ)) (c := l) (by positivity) x t
    have hfun : ∀ z t, G a z t = exp (-(2 * l * t)) * ((z 1 : ℝ) ^ 2 + κ * z 1) -
        2 * a * (exp (-(l * t)) * z 1) + a ^ 2 := by
      intro z t
      have h6 : exp (-(2 * l * t)) = exp (-(l * t)) ^ 2 := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      simp only [hG, h6]
      ring
    have hq := bdq_pos b d x
    rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun s => hG0 _ _ _)]
    · congr 1
      simp_rw [hfun]
      rw [integral_add (h1.sub' (h3.const_mul _)) (integrable_const _),
        integral_sub h1 (h3.const_mul _), integral_const_mul, h2, h4, gen_sq, gen_id]
      simp only [integral_const, probReal_univ, one_smul]
      have e1 : bdq b d x + 2 * l ≠ 0 := by positivity
      have e2 : bdq b d x + l ≠ 0 := by positivity
      rw [← hl]
      have e3 : (bdq b d x * ((x 1 : ℝ) ^ 2 + κ * x 1) + (2 * l * (x 1 : ℝ) ^ 2 +
          (b + d) * x 1 + κ * l * x 1)) / (bdq b d x + 2 * l) = (x 1 : ℝ) ^ 2 + κ * x 1 := by
        rw [div_eq_iff e1, ← hκl]; ring
      have e4 : (bdq b d x * (x 1 : ℝ) + l * x 1) / (bdq b d x + l) = x 1 := by
        rw [div_eq_iff e2]; ring
      rw [e3, e4]
    · simp_rw [hfun]
      exact (h1.sub' (h3.const_mul _)).add (integrable_const _)
  -- the event started from an arbitrary state and time
  set H : St → ℝ → Steps 1 → ℝ≥0∞ := fun x t ω =>
    {ω | ∃ k, ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (G (exp (-(l * t)) * x 1)
      (ctmcJumpChain x ω k) (t + JumpHold.jumpTime (bdq b d) x ω k))}.indicator 1 ω with hH
  have hHm : ∀ x, Measurable fun p : ℝ × Steps 1 => H x p.1 p.2 := by
    intro x
    have hS : MeasurableSet {p : ℝ × Steps 1 | ∃ k, ENNReal.ofReal (ε ^ 2) ≤
        ENNReal.ofReal (G (exp (-(l * p.1)) * x 1)
      (ctmcJumpChain x p.2 k) (p.1 + JumpHold.jumpTime (bdq b d) x p.2 k))} := by
      rw [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun k => measurableSet_le measurable_const ?_
      have h1 : Measurable fun p : ℝ × Steps 1 =>
          (ctmcJumpChain x p.2 k, JumpHold.jumpTime (bdq b d) x p.2 k) :=
        (measurable_chain_time (q := bdq b d) x k).comp measurable_snd
      have h2 : Measurable fun p : ℝ × Steps 1 => ((ctmcJumpChain x p.2 k 1 : ℕ) : ℝ) :=
        measurable_from_nat.comp ((measurable_pi_apply 1).comp h1.fst)
      have h3 : Measurable fun p : ℝ × Steps 1 => JumpHold.jumpTime (bdq b d) x p.2 k := h1.snd
      simp only [hG]
      fun_prop
    exact (measurable_one.indicator hS)
  have hHle : ∀ x t, ∫⁻ ω, H x t ω ∂cM b d ≤
      ENNReal.ofReal (κ * (exp (-(2 * l * t)) * x 1)) / ENNReal.ofReal (ε ^ 2) := by
    intro x t
    have hm := measure_max_le (q := bdq b d) (P := bdP b d)
      (Ψ := fun z s => ENNReal.ofReal (G (exp (-(l * t)) * x 1) z s))
      (fun z => by simp only [hG]; fun_prop)
      (fun z s => (hstep _ z s).le) (a := ENNReal.ofReal (ε ^ 2)) (by simpa using hε.ne')
      ENNReal.ofReal_ne_top x t
    refine (lintegral_indicator_one_le _).trans (hm.trans (le_of_eq ?_))
    simp [hG]
  have hmain := lintegral_restart (q := bdq b d) (P := bdP b d) hHm m (initialState 1) 0
  have hEm : MeasurableSet {ω : Steps 1 | ∃ k, ε ≤ |exp (-(l * cT b d ω (m + k))) *
      (cY ω (m + k) : ℝ) - exp (-(l * cT b d ω m)) * cY ω m|} := by
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun k => measurableSet_le measurable_const ?_
    exact continuous_abs.measurable.comp
      ((measurable_disc b d l (m + k)).sub (measurable_disc b d l m))
  rw [← lintegral_indicator_one hEm]
  calc _ ≤ ∫⁻ ω, H (ctmcJumpChain (initialState 1) ω m)
        (0 + JumpHold.jumpTime (bdq b d) (initialState 1) ω m) (ctmcShift m ω) ∂cM b d := by
        refine lintegral_mono fun ω => ?_
        simp only [hH]
        by_cases hω : ω ∈ {ω : Steps 1 | ∃ k, ε ≤ |exp (-(l * cT b d ω (m + k))) *
          (cY ω (m + k) : ℝ) - exp (-(l * cT b d ω m)) * cY ω m|}
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem]
          · rfl
          · obtain ⟨k, hk⟩ := hω
            refine ⟨k, ENNReal.ofReal_le_ofReal ?_⟩
            rw [ctmcJumpChain_shift, zero_add, ← jumpTime_add]
            have h1 : ε ^ 2 ≤ (exp (-(l * cT b d ω (m + k))) * (cY ω (m + k) : ℝ) -
                exp (-(l * cT b d ω m)) * cY ω m) ^ 2 := by
              rw [← sq_abs (exp (-(l * cT b d ω (m + k))) * (cY ω (m + k) : ℝ) - _)]
              gcongr
            refine h1.trans (le_add_of_nonneg_right (by positivity))
        · rw [Set.indicator_of_notMem hω]
          exact zero_le
    _ ≤ ∫⁻ ω, ENNReal.ofReal (κ * (exp (-(2 * l * cT b d ω m)) * cY ω m)) /
          ENNReal.ofReal (ε ^ 2) ∂cM b d := by
        rw [hmain]
        refine lintegral_mono fun ω => (hHle _ _).trans (le_of_eq ?_)
        simp [cT, cY]
    _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by simpa using hε.ne'))]

include hL in
private lemma ae_tendsto_lim : ∀ᵐ ω ∂cM b d, ∃ w : ℝ,
    Tendsto (fun n => exp (-((b - d) * cT b d ω n)) * (cY ω n : ℝ)) atTop (𝓝 w) := by
  set l : ℝ := b - d with hl
  have hbd := ae_le_cBd (b := b) (d := d) hL le_rfl
  have hT := ae_cT_tendsto b d
  have hc := ae_clock b d
  have h0 : Tendsto (fun m => ∫⁻ ω, ENNReal.ofReal ((b + d) / l *
      (exp (-(2 * l * cT b d ω m)) * cY ω m)) ∂cM b d) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := cM b d)
      (F := fun m ω => ENNReal.ofReal ((b + d) / l * (exp (-(2 * l * cT b d ω m)) * cY ω m)))
      (f := fun _ => 0) (fun ω => ENNReal.ofReal ((b + d) / l * cBd b d l ω))
      (fun m => (((measurable_disc b d (2 * l) m).const_mul _).ennreal_ofReal).aemeasurable)
      ?_ ?_ ?_
    · simpa using this
    · intro m
      filter_upwards [hbd, hc] with ω h1 h2
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((le_trans ?_ (h1 m)))
        (by positivity))
      have h3 : 0 ≤ cT b d ω m := by
        rw [← cT_zero b d ω]; exact cT_mono b d h2 (Nat.zero_le _)
      gcongr
      nlinarith [mul_nonneg hL.le h3]
    · exact (((integrable_cBd hL le_rfl).const_mul _).lintegral_lt_top).ne
    · filter_upwards [hbd, hT] with ω h1 h2
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h3 : Tendsto (fun m => exp (-(l * cT b d ω m)) * cBd b d l ω) atTop (𝓝 0) := by
        have := (tendsto_exp_neg_atTop_nhds_zero.comp (h2.const_mul_atTop hL)).mul_const
          (cBd b d l ω)
        simpa [Function.comp_def] using this
      have h4 : Tendsto (fun m => exp (-(2 * l * cT b d ω m)) * (cY ω m : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero (fun m => by positivity) (fun m => ?_) h3
        rw [show -(2 * l * cT b d ω m) = -(l * cT b d ω m) + -(l * cT b d ω m) by ring, exp_add,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1 m) (exp_pos _).le
      simpa using h4.const_mul ((b + d) / l)
  have hbad : ∀ j : ℕ, cM b d {ω | ∀ m, ∃ k, 1 / ((j : ℝ) + 1) ≤
      |exp (-(l * cT b d ω (m + k))) * cY ω (m + k) - exp (-(l * cT b d ω m)) * cY ω m|} = 0 := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h1 := ENNReal.Tendsto.div_const h0 (b := ENNReal.ofReal ((1 / ((j : ℝ) + 1)) ^ 2))
      (Or.inr (by simpa using (by positivity : (0 : ℝ) < (j : ℝ) + 1).ne'))
    rw [ENNReal.zero_div] at h1
    refine le_antisymm (ge_of_tendsto' h1 fun m => ?_) zero_le
    refine (measure_mono ?_).trans (measure_osc_le hL hj m)
    intro ω hω
    exact hω m
  filter_upwards [ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (hbad j)] with ω hω
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have := hω j
  simp only [not_forall, not_exists, not_le] at this
  obtain ⟨m, hm⟩ := this
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq]
  exact (hm k).trans hj

end Super

end

/-! ### The law of the limit and the mean occupation -/

section

variable (b d : ℝ≥0)

/-- The limit of the count discounted at the net growth rate `b - d`. -/
private noncomputable def cW (ω : Steps 1) : ℝ :=
  limUnder atTop fun n => exp (-(((b : ℝ) - d) * cT b d ω n)) * (cY ω n : ℝ)

private lemma measurable_cW : Measurable (cW b d) :=
  (StronglyMeasurable.limUnder fun n =>
    (measurable_disc b d ((b : ℝ) - d) n).stronglyMeasurable).measurable

variable {b d}

private lemma measurable_u {u : ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    Measurable fun ω => u (cT b d ω n) ^ cY ω n := by
  have : Measurable fun p : ℕ × ℝ => u p.2 ^ p.1 :=
    measurable_from_prod_countable_right fun n => by fun_prop
  exact this.comp ((measurable_cY n).prodMk (measurable_cT b d n))

private lemma tendsto_pow_exp {x : ℕ → ℝ} {y : ℕ → ℕ} {w : ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hw : Tendsto (fun n => x n * y n) atTop (𝓝 w)) :
    Tendsto (fun n => (1 - x n) ^ y n) atTop (𝓝 (exp (-w))) := by
  have h1 : Tendsto (fun n => exp (-(x n * y n))) atTop (𝓝 (exp (-w))) :=
    (continuous_exp.tendsto _).comp hw.neg
  have h2 : Tendsto (fun n => exp (-(x n * y n / (1 - x n)))) atTop (𝓝 (exp (-w))) := by
    have : Tendsto (fun n => x n * y n / (1 - x n)) atTop (𝓝 (w / (1 - 0))) :=
      hw.div (tendsto_const_nhds.sub hx) (by norm_num)
    rw [sub_zero, div_one] at this
    exact (continuous_exp.tendsto _).comp this.neg
  have hev : ∀ᶠ n in atTop, x n < 1 := hx.eventually_lt_const one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [hev] with n hn
    have hp : 0 < 1 - x n := by linarith
    have h3 : exp (-(x n / (1 - x n))) ≤ 1 - x n := by
      rw [← le_log_iff_exp_le hp]
      refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos hp)
      field_simp
      ring
    calc _ = exp (-(x n / (1 - x n))) ^ y n := by
          rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := by gcongr
  · filter_upwards [hev] with n hn
    calc _ ≤ exp (-(x n)) ^ y n := by
          have := one_sub_le_exp_neg (x n)
          have hp : 0 ≤ 1 - x n := by linarith
          gcongr
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring

section Super

variable (hL : 0 < (b : ℝ) - d)
include hL

private lemma ae_tendsto_cW : ∀ᵐ ω ∂cM b d,
    Tendsto (fun n => exp (-(((b : ℝ) - d) * cT b d ω n)) * (cY ω n : ℝ)) atTop (𝓝 (cW b d ω)) := by
  filter_upwards [ae_tendsto_lim hL] with ω h
  exact tendsto_nhds_limUnder h

private lemma ae_cW_nonneg : ∀ᵐ ω ∂cM b d, 0 ≤ cW b d ω := by
  filter_upwards [ae_tendsto_cW hL] with ω h
  exact ge_of_tendsto' h fun n => by positivity

private lemma ae_cW_le : ∀ᵐ ω ∂cM b d, cW b d ω ≤ cBd b d ((b : ℝ) - d) ω := by
  filter_upwards [ae_tendsto_cW hL, ae_le_cBd hL le_rfl] with ω h h1
  exact le_of_tendsto' h h1

private lemma integrable_cW : Integrable (cW b d) (cM b d) := by
  refine (integrable_cBd hL le_rfl).mono' (measurable_cW b d).aestronglyMeasurable ?_
  filter_upwards [ae_cW_nonneg hL, ae_cW_le hL] with ω h1 h2
  rwa [Real.norm_of_nonneg h1]

private lemma integral_cW : ∫ ω, cW b d ω ∂cM b d = 1 := by
  have h1 : ∀ n, ∫ ω, exp (-(((b : ℝ) - d) * cT b d ω n)) * (cY ω n : ℝ) ∂cM b d = 1 := by
    intro n
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
      (measurable_disc b d _ n).aestronglyMeasurable,
      lintegral_exp_chain (g := fun m => (m : ℝ)) (fun m => by positivity) hL.le
        (fun m => gen_id b d m)]
    simp
  have h2 := tendsto_integral_of_dominated_convergence (cBd b d ((b : ℝ) - d))
    (fun n => (measurable_disc b d ((b : ℝ) - d) n).aestronglyMeasurable)
    (integrable_cBd hL le_rfl) (fun n => by
      filter_upwards [ae_le_cBd hL le_rfl] with ω h
      rw [Real.norm_of_nonneg (by positivity)]
      exact h n) (ae_tendsto_cW hL)
  simp_rw [h1] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2 |>.symm

private lemma integral_exp_cW {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * cW b d ω)) ∂cM b d =
      1 - ((b : ℝ) - d) * θ / (((b : ℝ) - d) + b * θ) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (b : ℝ) - d := ⟨_, rfl⟩
  have hd : (d : ℝ) = b - l := by rw [hl]; ring
  have hlb : l ≤ b := by rw [hl]; simp
  have hb0 : (0 : ℝ) ≤ b := b.2
  rw [← hl] at hL ⊢
  set y : ℝ → ℝ := fun t => θ * exp (-(l * t)) with hy
  have hy0 : ∀ t, 0 ≤ y t := fun t => by positivity
  have hden : ∀ t, 0 < l + b * y t := fun t => by have := hy0 t; positivity
  set x : ℝ → ℝ := fun t => l * y t / (l + b * y t) with hx
  set u : ℝ → ℝ := fun t => 1 - x t with hu
  have hx0 : ∀ t, 0 ≤ x t := fun t => div_nonneg (mul_nonneg hL.le (hy0 t)) (hden t).le
  have hx1 : ∀ t, x t ≤ 1 := fun t => by
    rw [hx, div_le_one (hden t)]
    have := mul_le_mul_of_nonneg_right hlb (hy0 t)
    linarith
  have hyd : ∀ t, HasDerivAt y (-(l * y t)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul l).neg.exp).const_mul θ
    refine this.congr_deriv ?_
    simp only [hy, id, Pi.neg_apply]
    ring
  clear_value y
  have hud : ∀ t, HasDerivAt u (-(b * (u t ^ 2 - u t) + d * (1 - u t))) t := by
    intro t
    have h1 := (((hyd t).const_mul l).div (((hyd t).const_mul (b : ℝ)).const_add l)
      (hden t).ne').const_sub 1
    refine h1.congr_deriv ?_
    have hne := (hden t).ne'
    simp only [hu, hx, hd]
    obtain ⟨D, hD⟩ : ∃ D, D = l + b * y t := ⟨_, rfl⟩
    rw [← hD] at hne ⊢
    field_simp
    rw [hD]
    ring
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hud t).continuousAt
  have h2 : ∀ n, ∫ ω, u (cT b d ω n) ^ cY ω n ∂cM b d = u 0 := by
    intro n
    have h0 : ∀ t, 0 ≤ u t := fun t => sub_nonneg.2 (hx1 t)
    have h3 := lintegral_chain_eq (q := bdq b d) (P := bdP b d)
      (Ψ := fun z t => ENNReal.ofReal (u t ^ (z 1))) (fun z => by fun_prop)
      (fun z t => step_pow b d h0 (fun t => sub_le_self _ (hx0 t)) hud z t) n (initialState 1) 0
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => pow_nonneg (h0 _) _)
      (measurable_u huc n).aestronglyMeasurable]
    have h4 : ∫⁻ ω, ENNReal.ofReal (u (cT b d ω n) ^ cY ω n) ∂cM b d =
        ENNReal.ofReal (u 0) := by
      refine (lintegral_congr fun ω => ?_).trans (h3.trans ?_)
      · simp [cT, cY]
      · simp [initialState]
    rw [h4, ENNReal.toReal_ofReal (h0 _)]
  have h5 := tendsto_integral_of_dominated_convergence (μ := cM b d)
    (F := fun n ω => u (cT b d ω n) ^ cY ω n) (f := fun ω => exp (-(θ * cW b d ω)))
    (fun _ => 1) (fun n => (measurable_u huc n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => by
      have h0 : 0 ≤ u (cT b d ω n) := sub_nonneg.2 (hx1 _)
      rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_one₀ h0 (sub_le_self _ (hx0 _))) ?_
  · simp_rw [h2] at h5
    rw [← tendsto_nhds_unique tendsto_const_nhds h5]
    simp [hu, hx, hy]
  · filter_upwards [ae_tendsto_cW (by rwa [← hl]), ae_cT_tendsto b d] with ω h6 h7
    rw [← hl] at h6
    have h8 : Tendsto (fun n => exp (-(l * cT b d ω n))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (h7.const_mul_atTop hL)
    have h9 : Tendsto (fun n => y (cT b d ω n)) atTop (𝓝 0) := by
      simpa [hy] using h8.const_mul θ
    have h10 : Tendsto (fun n => l / (l + b * y (cT b d ω n))) atTop (𝓝 1) := by
      have : Tendsto (fun n => l / (l + b * y (cT b d ω n))) atTop (𝓝 (l / (l + b * 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add (h9.const_mul _)) (by simpa using hL.ne')
      simpa [hL.ne'] using this
    refine tendsto_pow_exp ?_ ?_
    · have := h9.mul h10
      rw [zero_mul] at this
      refine this.congr fun n => ?_
      simp only [hx]
      ring
    · have := (h6.const_mul θ).mul h10
      rw [mul_one] at this
      refine this.congr fun n => ?_
      simp only [hx, hy]
      ring

end Super

section Sub

variable {δ : ℝ} (hδ : 0 < δ) (hlt : (b : ℝ) - d < δ)

private lemma lintegral_one_step {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hδ : 0 ≤ δ)
    (i : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (-(δ * cT b d ω (i + 1))) * (f (cY ω i) * g (cY ω (i + 1))))
        ∂cM b d =
      ∫⁻ ω, ENNReal.ofReal (exp (-(δ * cT b d ω i)) * f (cY ω i) *
        ((bdq b d (ctmcJumpChain (initialState 1) ω i) * g (cY ω i) + gen b d g (cY ω i)) /
          (bdq b d (ctmcJumpChain (initialState 1) ω i) + δ))) ∂cM b d := by
  have hm : ∀ x : St, Measurable fun p : ℝ × Steps 1 =>
      ENNReal.ofReal (exp (-(δ * (p.1 + (p.2 0).2 / bdq b d x))) *
        (f (x 1) * g ((p.2 0).1 x 1))) := by
    intro x
    have h1 : Measurable fun p : ℝ × Steps 1 => (p.2 0).2 :=
      (((measurable_pi_apply 0).comp measurable_snd).snd)
    have h2 : Measurable fun p : ℝ × Steps 1 => g ((p.2 0).1 x 1) :=
      (measurable_from_nat (f := g)).comp ((measurable_pi_apply 1).comp
        ((measurable_pi_apply x).comp (((measurable_pi_apply 0).comp measurable_snd).fst)))
    fun_prop
  have h := lintegral_restart (q := bdq b d) (P := bdP b d)
    (H := fun x t ω => ENNReal.ofReal (exp (-(δ * (t + (ω 0).2 / bdq b d x))) *
        (f (x 1) * g ((ω 0).1 x 1)))) hm i (initialState 1) 0
  refine Eq.trans (lintegral_congr fun ω => ?_) (h.trans (lintegral_congr fun ω => ?_))
  · simp only [cT, cY, JumpHold.jumpTime, sum_range_succ, JumpHold.holdingTime, ctmcShift,
      ctmcJumpChain, zero_add, add_zero]
  · set z := ctmcJumpChain (initialState 1) ω i with hz
    obtain ⟨h1, h2⟩ := step_exp b d g hδ z (cT b d ω i)
    have h3 : ∫⁻ ω' : Steps 1, ENNReal.ofReal (exp (-(δ * (cT b d ω i +
        (ω' 0).2 / bdq b d z))) * (f (z 1) * g ((ω' 0).1 z 1))) ∂cM b d =
        ∫⁻ s, ENNReal.ofReal (f (z 1) * (exp (-(δ * (cT b d ω i + s.2 / bdq b d z))) *
          g (s.1 z 1))) ∂JumpHold.stepMeasure (bdP b d) := by
      have h4 : (cM b d).map (fun ω' => ω' 0) = JumpHold.stepMeasure (bdP b d) :=
        Measure.infinitePi_map_eval _ 0
      have h5 : Measurable fun s : (St → St) × ℝ => ENNReal.ofReal (f (z 1) *
          (exp (-(δ * (cT b d ω i + s.2 / bdq b d z))) * g (s.1 z 1))) := by
        have h2 : Measurable fun s : (St → St) × ℝ => g (s.1 z 1) :=
          (measurable_from_nat (f := g)).comp ((measurable_pi_apply 1).comp
            ((measurable_pi_apply z).comp measurable_fst))
        fun_prop
      rw [← h4, lintegral_map h5 (measurable_pi_apply 0)]
      exact lintegral_congr fun ω' => by congr 1; ring
    have h6 : cY ω i = z 1 := rfl
    rw [zero_add]
    refine h3.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (h1.const_mul _) (ae_of_all _ fun s =>
      mul_nonneg (hf _) (mul_nonneg (exp_pos _).le (hg _))), integral_const_mul, h2, h6]
    congr 1
    ring

/-- Integrability of the discounted count at step `i`, and the identity between its mean decrease
over one holding time and its mean decrease over one step. -/
private lemma integral_occupation (hδ : 0 < δ) (hlt : (b : ℝ) - d < δ) (i : ℕ) :
    Integrable (fun ω => (cY ω i : ℝ) * exp (-(δ * cT b d ω i))) (cM b d) ∧
    Integrable (fun ω => (cY ω i : ℝ) * exp (-(δ * cT b d ω (i + 1)))) (cM b d) ∧
    (δ - (b - d)) * (∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) ∂cM b d -
        ∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω (i + 1))) ∂cM b d) =
      δ * (∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) ∂cM b d -
        ∫ ω, (cY ω (i + 1) : ℝ) * exp (-(δ * cT b d ω (i + 1))) ∂cM b d) := by
  have hI : ∀ i, Integrable (fun ω => (cY ω i : ℝ) * exp (-(δ * cT b d ω i))) (cM b d) := by
    intro i
    refine (integrable_cBd hδ hlt.le).mono' ?_ ?_
    · simpa [mul_comm] using (measurable_disc b d δ i).aestronglyMeasurable
    · filter_upwards [ae_le_cBd hδ hlt.le] with ω h
      rw [Real.norm_of_nonneg (by positivity), mul_comm]
      exact h i
  have hmy : ∀ i, Measurable fun ω => (cY ω i : ℝ) := fun i =>
    measurable_from_nat.comp (measurable_cY i)
  have hmt := measurable_cT b d
  have hI2 : Integrable (fun ω => (cY ω i : ℝ) * exp (-(δ * cT b d ω (i + 1)))) (cM b d) := by
    refine (hI i).mono' (by have := hmy i; have := hmt (i + 1); fun_prop) ?_
    filter_upwards [ae_clock b d] with ω h
    rw [Real.norm_of_nonneg (by positivity)]
    have := cT_mono b d h (Nat.le_succ i)
    gcongr
  refine ⟨hI i, hI2, ?_⟩
  set Q : Steps 1 → ℝ := fun ω => bdq b d (ctmcJumpChain (initialState 1) ω i) with hQ
  have hQ0 : ∀ ω, 0 < Q ω := fun ω => bdq_pos b d _
  have hQm : Measurable Q := (Measurable.of_discrete (f := bdq b d)).comp
    (measurable_chain_time (q := bdq b d) (initialState 1) i).fst
  set R : Steps 1 → ℝ := fun ω => (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) / (Q ω + δ) with hR
  have hR0 : ∀ ω, 0 ≤ R ω := fun ω => by have := hQ0 ω; positivity
  have hRm : Measurable R := by have := hmy i; have := hmt i; fun_prop
  have hRI : Integrable (fun ω => (Q ω + δ) * R ω) (cM b d) := by
    refine (hI i).congr (ae_of_all _ fun ω => ?_)
    have := hQ0 ω
    simp only [hR]
    field_simp
  have hRi : Integrable R (cM b d) := by
    refine (hRI.const_mul δ⁻¹).mono' hRm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hR0 ω), ← div_eq_inv_mul, le_div_iff₀ hδ]
    nlinarith [mul_nonneg (hQ0 ω).le (hR0 ω)]
  have hQR : Integrable (fun ω => Q ω * R ω) (cM b d) :=
    (hRI.sub (hRi.const_mul δ)).congr (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)
  have e0 : ∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) ∂cM b d =
      ∫ ω, Q ω * R ω ∂cM b d + δ * ∫ ω, R ω ∂cM b d := by
    rw [← integral_const_mul, ← integral_add hQR (hRi.const_mul δ)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := hQ0 ω
    simp only [hR]
    field_simp
  have e1 : ∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω (i + 1))) ∂cM b d =
      ∫ ω, Q ω * R ω ∂cM b d := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
      hI2.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => mul_nonneg (hQ0 ω).le (hR0 ω)) hQR.aestronglyMeasurable]
    congr 1
    have := lintegral_one_step (b := b) (d := d) (f := fun m => (m : ℝ)) (g := fun _ => 1)
      (fun m => by positivity) (fun _ => zero_le_one) hδ.le i
    refine Eq.trans (lintegral_congr fun ω => ?_) (this.trans (lintegral_congr fun ω => ?_))
    · congr 1; ring
    · congr 1
      simp only [gen, sub_self, mul_zero, add_zero, mul_one, hR, hQ]
      ring
  have e2 : ∫ ω, (cY ω (i + 1) : ℝ) * exp (-(δ * cT b d ω (i + 1))) ∂cM b d =
      ∫ ω, Q ω * R ω ∂cM b d + (b - d) * ∫ ω, R ω ∂cM b d := by
    have hadd : ∫ ω, Q ω * R ω ∂cM b d + (b - d) * ∫ ω, R ω ∂cM b d =
        ∫ ω, (Q ω * R ω + (b - d) * R ω) ∂cM b d := by
      rw [← integral_const_mul, ← integral_add hQR (hRi.const_mul _)]
    have hval : ∀ ω, Q ω * R ω + (b - d) * R ω = exp (-(δ * cT b d ω i)) *
        ((Q ω * cY ω i + (b - d) * cY ω i) / (Q ω + δ)) := fun ω => by
      simp only [hR]; ring
    have hnn : ∀ ω, 0 ≤ Q ω * R ω + (b - d) * R ω := by
      intro ω
      obtain ⟨-, h2⟩ := step_exp b d (fun m => (m : ℝ)) hδ.le
        (ctmcJumpChain (initialState 1) ω i) (cT b d ω i)
      rw [hval]
      rw [gen_id] at h2
      refine le_of_le_of_eq ?_ h2
      exact integral_nonneg fun s => by positivity
    rw [hadd, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
      (hI (i + 1)).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ hnn) (hQR.add (hRi.const_mul _)).aestronglyMeasurable]
    congr 1
    have := lintegral_one_step (b := b) (d := d) (f := fun _ => 1) (g := fun m => (m : ℝ))
      (fun _ => zero_le_one) (fun m => by positivity) hδ.le i
    refine Eq.trans (lintegral_congr fun ω => ?_) (this.trans (lintegral_congr fun ω => ?_))
    · congr 1; ring
    · rw [hval, gen_id, mul_one]
  rw [e0, e1, e2]
  ring

/-- For a discount rate `δ > 0` above the net growth rate,
  the mean discounted count tends to `0`. -/
private lemma tendsto_integral_disc (hδ : 0 < δ) (hlt : (b : ℝ) - d < δ) :
    Tendsto (fun i => ∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) ∂cM b d) atTop (𝓝 0) := by
  obtain ⟨μ, hμ1, hμ2⟩ := exists_between (max_lt hδ hlt)
  have hμ0 : 0 < μ := (le_max_left _ _).trans_lt hμ1
  have hμl : (b : ℝ) - d ≤ μ := (le_max_right _ _).trans hμ1.le
  have h := tendsto_integral_of_dominated_convergence (μ := cM b d)
    (F := fun i ω => (cY ω i : ℝ) * exp (-(δ * cT b d ω i))) (f := fun _ => 0) (cBd b d δ)
    (fun i => (integral_occupation hδ hlt i).1.aestronglyMeasurable) (integrable_cBd hδ hlt.le)
    (fun i => by
      filter_upwards [ae_le_cBd hδ hlt.le] with ω h
      rw [Real.norm_of_nonneg (by positivity), mul_comm]
      exact h i) ?_
  · simpa using h
  · filter_upwards [ae_le_cBd hμ0 hμl, ae_cT_tendsto b d] with ω h1 h2
    have h3 : Tendsto (fun i => exp (-((δ - μ) * cT b d ω i)) * cBd b d μ ω) atTop (𝓝 0) := by
      have := (tendsto_exp_neg_atTop_nhds_zero.comp
        (h2.const_mul_atTop (sub_pos.2 hμ2))).mul_const (cBd b d μ ω)
      simpa [Function.comp_def] using this
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) h3
    rw [show -(δ * cT b d ω i) = -((δ - μ) * cT b d ω i) + -(μ * cT b d ω i) by ring, exp_add,
      mul_left_comm, mul_comm (cY ω i : ℝ)]
    exact mul_le_mul_of_nonneg_left (h1 i) (exp_pos _).le

end Sub

end

/-! ### A pathwise strong law along the seeds -/

section

/-- The averages of the sequence `x` converge to `m`. -/
private def Avg (x : ℕ → ℝ) (m : ℝ) : Prop := Tendsto (fun n : ℕ => (∑ i ∈ range n, x i) / n) atTop
    (𝓝 m)

private lemma Avg.bound {x : ℕ → ℝ} {m : ℝ} (h : Avg x m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |∑ i ∈ range n, x i - n * m| ≤ ε * n + C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
  refine ⟨∑ k ∈ range (N + 1), |∑ i ∈ range k, x i - k * m|,
    sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
  rcases lt_or_ge n (N + 1) with hn | hn
  · refine (single_le_sum (f := fun k : ℕ => |∑ i ∈ range k, x i - k * m|)
      (fun _ _ => abs_nonneg _) (mem_range.2 hn)).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 := (hN n (by omega)).le
    rw [Real.dist_eq] at h1
    have h2 : ∑ i ∈ range n, x i - n * m = ((∑ i ∈ range n, x i) / n - m) * n := by
      field_simp
    rw [h2, abs_mul, abs_of_pos hn0]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => abs_nonneg _)
    gcongr

private lemma abel_le {w x : ℕ → ℝ} (hw : Antitone w) (h0 : ∀ n, 0 ≤ w n) {C : ℝ}
    (hx : ∀ n, ∑ i ∈ range n, x i ≤ C) (n : ℕ) : ∑ k ∈ range n, w k * x k ≤ C * w 0 := by
  have key : ∀ n, ∑ k ∈ range n, w k * x k =
      ∑ k ∈ range n, (w k - w (k + 1)) * ∑ i ∈ range (k + 1), x i +
        w n * ∑ i ∈ range n, x i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ (fun k => (w k - w (k + 1)) * _), sum_range_succ x]
      ring
  rw [key]
  calc _ ≤ ∑ k ∈ range n, (w k - w (k + 1)) * C + w n * C := by
        gcongr with k _
        · exact sub_nonneg.2 (hw (Nat.le_succ k))
        · exact hx _
        · exact h0 n
        · exact hx n
    _ = C * w 0 := by rw [← sum_mul, sum_range_sub']; ring

private lemma Avg.weighted {x : ℕ → ℝ} {m : ℝ} (h : Avg x m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ w : ℕ → ℝ, Antitone w → (∀ n, 0 ≤ w n) → ∀ n : ℕ,
      |∑ k ∈ range n, w k * x k - m * ∑ k ∈ range n, w k| ≤
        ε * ∑ k ∈ range n, w k + C * w 0 := by
  obtain ⟨C, hC, hb⟩ := h.bound hε
  refine ⟨C, hC, fun w hw h0 n => ?_⟩
  have h1 := abel_le (x := fun k => x k - m - ε) hw h0 (C := C) (fun n => by
    have := (abs_le.1 (hb n)).2
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith) n
  have h2 := abel_le (x := fun k => m - x k - ε) hw h0 (C := C) (fun n => by
    have := (abs_le.1 (hb n)).1
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith) n
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h1 h2
  rw [abs_le]
  constructor <;> nlinarith

/-- The times `T` are the seed times of a continuous source `f`, nonnegative on `[0, ∞)`, with
gaps `e`: `∫_0^{T k} f = e 0 + ⋯ + e k`. -/
private structure Seeds (f : ℝ → ℝ) (e : ℕ → ℝ) (T : ℕ → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ s, 0 ≤ s → 0 ≤ f s
  mono : Monotone T
  T_nonneg : ∀ k, 0 ≤ T k
  val : ∀ k, ∫ s in (0)..T k, f s = ∑ i ∈ range (k + 1), e i

private lemma Seeds.compare {f : ℝ → ℝ} {e T : ℕ → ℝ} (h : Seeds f e T) {ψ : ℝ → ℝ}
    (hψ : AntitoneOn ψ (Set.Ici 0)) (h0 : ∀ s, 0 ≤ s → 0 ≤ ψ s) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ s, t < s → ψ s = 0) {n : ℕ} (hn : ∀ k, n ≤ k → t < T k) :
    ∑ k ∈ range n, ψ (T k) * e k ≤ ∫ s in (0)..t, ψ s * f s ∧
      ∫ s in (0)..t, ψ s * f s ≤
        ∑ k ∈ range (n + 1), (if k = 0 then ψ 0 else ψ (T (k - 1))) * e k := by
  have hint : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun s => ψ s * f s) volume a b := by
    intro a b ha hb
    refine IntervalIntegrable.mul_continuousOn (AntitoneOn.intervalIntegrable
      (hψ.mono fun s hs => ?_)) h.cont.continuousOn
    exact (le_min ha hb).trans hs.1
  have hfi : ∀ a b, IntervalIntegrable f volume a b := fun a b => h.cont.intervalIntegrable a b
  have hgap : ∀ a b, 0 ≤ a → a ≤ b → ψ b * ∫ s in a..b, f s ≤ ∫ s in a..b, ψ s * f s ∧
      ∫ s in a..b, ψ s * f s ≤ ψ a * ∫ s in a..b, f s := by
    intro a b ha hab
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    constructor
    · refine intervalIntegral.integral_mono_on hab ((hfi a b).const_mul _)
        (hint a b ha (ha.trans hab)) fun s hs => ?_
      have hs0 : 0 ≤ s := ha.trans hs.1
      exact mul_le_mul_of_nonneg_right (hψ hs0 (ha.trans hab) hs.2) (h.nonneg s hs0)
    · refine intervalIntegral.integral_mono_on hab (hint a b ha (ha.trans hab))
        ((hfi a b).const_mul _) fun s hs => ?_
      have hs0 : 0 ≤ s := ha.trans hs.1
      exact mul_le_mul_of_nonneg_right (hψ ha hs0 hs.1) (h.nonneg s hs0)
  have he0 : ∫ s in (0)..T 0, f s = e 0 := by rw [h.val]; simp
  have hes : ∀ k, ∫ s in T k..T (k + 1), f s = e (k + 1) := by
    intro k
    rw [← intervalIntegral.integral_interval_sub_left (hfi 0 _) (hfi 0 _), h.val, h.val,
      sum_range_succ _ (k + 1)]
    ring
  have hlow : ∀ n, ∑ k ∈ range (n + 1), ψ (T k) * e k ≤ ∫ s in (0)..T n, ψ s * f s := by
    intro n
    induction n with
    | zero => simpa [he0] using (hgap 0 (T 0) le_rfl (h.T_nonneg 0)).1
    | succ n ih =>
      rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (T n) le_rfl (h.T_nonneg n)) (hint _ _ (h.T_nonneg n) (h.T_nonneg (n + 1)))]
      have := (hgap (T n) (T (n + 1)) (h.T_nonneg n) (h.mono (Nat.le_succ n))).1
      rw [hes] at this
      exact add_le_add ih this
  have hup : ∀ n, ∫ s in (0)..T n, ψ s * f s ≤
      ∑ k ∈ range (n + 1), (if k = 0 then ψ 0 else ψ (T (k - 1))) * e k := by
    intro n
    induction n with
    | zero => simpa [he0] using (hgap 0 (T 0) le_rfl (h.T_nonneg 0)).2
    | succ n ih =>
      rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (T n) le_rfl (h.T_nonneg n)) (hint _ _ (h.T_nonneg n) (h.T_nonneg (n + 1)))]
      have := (hgap (T n) (T (n + 1)) (h.T_nonneg n) (h.mono (Nat.le_succ n))).2
      rw [hes] at this
      simpa using add_le_add ih this
  have hcmp : ∀ a, 0 ≤ a → ∫ s in (0)..a, ψ s * f s ≤ ∫ s in (0)..t, ψ s * f s := by
    intro a ha
    rcases le_total a t with hat | hat
    · refine intervalIntegral.integral_mono_interval le_rfl ha hat ?_ (hint 0 t le_rfl ht)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (h0 s hs.1.le) (h.nonneg s hs.1.le)
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t le_rfl ht)
        (hint t a ht ha)]
      have : ∫ s in t..a, ψ s * f s = 0 := by
        rw [intervalIntegral.integral_of_le hat]
        refine (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans (integral_zero _ _)
        simp [hz s hs.1]
      rw [this, add_zero]
  constructor
  · rcases n with _ | n
    · simpa using hcmp 0 le_rfl
    · exact (hlow n).trans (hcmp _ (h.T_nonneg n))
  · refine le_trans ?_ (hup n)
    refine intervalIntegral.integral_mono_interval le_rfl ht (hn n le_rfl).le ?_
      (hint 0 _ le_rfl (h.T_nonneg n))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (h0 s hs.1.le) (h.nonneg s hs.1.le)

/-- If the averages of `e` and `x` converge to `1` and `m`, then `∑ ψ(T k) x k` over the seeds up to
time `t` is close to `m ∫_0^t ψ f`, uniformly in the source `f` and the antitone weight `ψ`. -/
private lemma seeds_lln {e x : ℕ → ℝ} {m : ℝ} (he : Avg e 1) (hx : Avg x m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (T : ℕ → ℝ), Seeds f e T → ∀ ψ : ℝ → ℝ,
      AntitoneOn ψ (Set.Ici 0) → (∀ s, 0 ≤ s → 0 ≤ ψ s) → ∀ t, 0 ≤ t → (∀ s, t < s → ψ s = 0) →
      ∀ n : ℕ, (∀ k, n ≤ k → t < T k) →
        |∑ k ∈ range n, ψ (T k) * x k - m * ∫ s in (0)..t, ψ s * f s| ≤
          ε * (∫ s in (0)..t, ψ s * f s) + C * ψ 0 := by
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 2 * η * (1 + |m|) ≤ ε := by
    refine ⟨min (1 / 2) (ε / (2 * (1 + |m|))), by positivity, min_le_left _ _, ?_⟩
    have h1 : 0 < 1 + |m| := by positivity
    calc _ ≤ 2 * (ε / (2 * (1 + |m|))) * (1 + |m|) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  obtain ⟨C₁, hC₁, h1⟩ := he.weighted hη0
  obtain ⟨C₂, hC₂, h2⟩ := hx.weighted hη0
  refine ⟨2 * η * C₁ + C₂ + |m| * (2 * C₁ + 2), by positivity,
    fun f T h ψ hψ h0 t ht hz n hn => ?_⟩
  obtain ⟨hl, hu⟩ := h.compare hψ h0 ht hz hn
  set I := ∫ s in (0)..t, ψ s * f s with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht fun s hs =>
    mul_nonneg (h0 s hs.1) (h.nonneg s hs.1)
  have hψ0 := h0 0 le_rfl
  have hwa : Antitone fun k => ψ (T k) := fun i j hij =>
    hψ (h.T_nonneg i) (h.T_nonneg j) (h.mono hij)
  have hw0 : ∀ k, 0 ≤ ψ (T k) := fun k => h0 _ (h.T_nonneg k)
  have hψT : ψ (T 0) ≤ ψ 0 := hψ (Set.mem_Ici.2 le_rfl) (h.T_nonneg 0) (h.T_nonneg 0)
  set P := ∑ k ∈ range n, ψ (T k) with hP
  have hP0 : 0 ≤ P := sum_nonneg fun k _ => hw0 k
  have a1 := (abs_le.1 (h1 _ hwa hw0 n)).1
  have hwa' : Antitone fun k => if k = 0 then ψ 0 else ψ (T (k - 1)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rcases k with _ | k
    · simpa using hψT
    · simpa using hwa (Nat.le_succ k)
  have a2 := (abs_le.1 (h1 _ hwa' (fun k => by split_ifs <;> [exact hψ0; exact hw0 _]) (n + 1))).2
  have hsum : ∑ k ∈ range (n + 1), (if k = 0 then ψ 0 else ψ (T (k - 1))) = ψ 0 + P := by
    rw [sum_range_succ', add_comm]
    simp [hP]
  rw [hsum] at a2
  simp only [↓reduceIte] at a2
  have a3 := abs_le.1 (h2 _ hwa hw0 n)
  rw [← hP] at a1 a3
  have hC1T : C₁ * ψ (T 0) ≤ C₁ * ψ 0 := by gcongr
  have hC2T : C₂ * ψ (T 0) ≤ C₂ * ψ 0 := by gcongr
  -- `P` is close to `I`
  have b1 : (1 - η) * P ≤ I + C₁ * ψ 0 := by linarith
  have b2 : I ≤ (1 + η) * (ψ 0 + P) + C₁ * ψ 0 := by linarith
  have b3 : P ≤ 2 * I + 2 * C₁ * ψ 0 := by nlinarith
  have b4 : P - I ≤ 2 * η * I + (2 * C₁ + 2) * ψ 0 := by
    have : η * P ≤ η * (2 * I + 2 * C₁ * ψ 0) := by gcongr
    have h5 : η * (2 * C₁ * ψ 0) ≤ 1 / 2 * (2 * C₁ * ψ 0) := by gcongr
    nlinarith
  have b5 : I - P ≤ 2 * η * I + (2 * C₁ + 2) * ψ 0 := by
    have : η * P ≤ η * (2 * I + 2 * C₁ * ψ 0) := by gcongr
    have h5 : η * (2 * C₁ * ψ 0) ≤ 1 / 2 * (2 * C₁ * ψ 0) := by gcongr
    have h6 : η * ψ 0 ≤ 1 / 2 * ψ 0 := by gcongr
    nlinarith
  have b6 : |P - I| ≤ 2 * η * I + (2 * C₁ + 2) * ψ 0 := abs_le.2 ⟨by linarith, b4⟩
  have b7 : |m * (P - I)| ≤ |m| * (2 * η * I + (2 * C₁ + 2) * ψ 0) := by
    rw [abs_mul]; gcongr
  have b8 : |∑ k ∈ range n, ψ (T k) * x k - m * P| ≤ η * P + C₂ * ψ 0 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have b9 : η * P ≤ η * (2 * I + 2 * C₁ * ψ 0) := by gcongr
  have hfin : 2 * η * (1 + |m|) * I ≤ ε * I := by gcongr
  calc _ = |(∑ k ∈ range n, ψ (T k) * x k - m * P) + m * (P - I)| := by congr 1; ring
    _ ≤ (η * P + C₂ * ψ 0) + |m| * (2 * η * I + (2 * C₁ + 2) * ψ 0) :=
        (abs_add_le _ _).trans (add_le_add b8 b7)
    _ ≤ _ := by linarith

/-- The integral of `s ^ m e^{δ s}` over `[0, t]` is asymptotic to `t ^ m e^{δ t} / δ`. -/
private lemma tendsto_growth {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Tendsto (fun t : ℝ => (∫ s in (0)..t, s ^ m * exp (δ * s)) / (t ^ m * exp (δ * t))) atTop
      (𝓝 (1 / δ)) := by
  induction m with
  | zero =>
    have h1 : ∀ t : ℝ, (∫ s in (0)..t, s ^ 0 * exp (δ * s)) / (t ^ 0 * exp (δ * t)) =
        1 / δ - 1 / δ * exp (-(δ * t)) := by
      intro t
      have h2 : ∫ s in (0)..t, exp (δ * s) = (exp (δ * t) - 1) / δ := by
        rw [intervalIntegral.integral_comp_mul_left (fun x => exp x) hδ.ne', integral_exp]
        simp [div_eq_inv_mul]
      simp only [pow_zero, one_mul]
      rw [h2, exp_neg]
      field_simp
    simp_rw [h1]
    have h3 : Tendsto (fun t => exp (-(δ * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
    simpa using (h3.const_mul (1 / δ)).const_sub (1 / δ)
  | succ m ih =>
    have h1 : ∀ t : ℝ, ∫ s in (0)..t, s ^ (m + 1) * exp (δ * s) =
        t ^ (m + 1) * exp (δ * t) / δ - (m + 1) / δ * ∫ s in (0)..t, s ^ m * exp (δ * s) := by
      intro t
      have hd : ∀ s : ℝ, HasDerivAt (fun s => s ^ (m + 1) * exp (δ * s) / δ)
          (s ^ (m + 1) * exp (δ * s) + (m + 1) / δ * (s ^ m * exp (δ * s))) s := by
        intro s
        have h2 := (((hasDerivAt_pow (m + 1) s).mul
          (((hasDerivAt_id s).const_mul δ).exp)).div_const δ)
        refine h2.congr_deriv ?_
        simp only [id]
        push_cast
        field_simp
        ring
      have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => hd s) (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul] at h3
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        zero_mul, zero_div, sub_zero] at h3
      linarith
    have h4 : Tendsto (fun t : ℝ => 1 / δ - (m + 1) / δ * ((∫ s in (0)..t, s ^ m * exp (δ * s)) /
        (t ^ m * exp (δ * t)) * t⁻¹)) atTop (𝓝 (1 / δ - (m + 1) / δ * (1 / δ * 0))) :=
      ((ih.mul tendsto_inv_atTop_zero).const_mul _).const_sub _
    simp only [mul_zero, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have := ht.ne'
    rw [h1]
    generalize (∫ s in (0)..t, s ^ m * exp (δ * s)) = J
    simp only [pow_succ]
    field_simp

end

/-! ### Averages over the clones, seed times and clone paths -/

section

variable {b d : ℝ≥0}

private lemma ae_avg_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX : Measurable X) (hi : Integrable X μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ), Avg (fun k => X (ω k)) (∫ a, X a ∂μ) := by
  have hmap : ∀ k, (Measure.infinitePi fun _ : ℕ => μ).map (fun ω => ω k) = μ := fun k =>
    Measure.infinitePi_map_eval _ k
  have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ => μ)
    (fun k ω => X (ω k)) ?_ ?_ ?_
  · have h0 : ∫ ω, X (ω 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫ a, X a ∂μ := by
      conv_rhs => rw [← hmap 0]
      rw [integral_map (measurable_pi_apply 0).aemeasurable hX.aestronglyMeasurable]
    rw [← h0]
    exact h
  · have := hi
    rw [← hmap 0] at this
    exact (integrable_map_measure hX.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).1
      this
  · intro i j hij
    exact (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => X) fun _ => hX).indepFun hij
  · intro i
    refine ⟨(hX.comp (measurable_pi_apply i)).aemeasurable,
      (hX.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Measure.map (X ∘ fun ω : ℕ → α => ω i) _ = Measure.map (X ∘ fun ω : ℕ → α => ω 0) _
    rw [← Measure.map_map hX (measurable_pi_apply i), ← Measure.map_map hX (measurable_pi_apply 0),
      hmap, hmap]

variable (b d) in
/-- The averages of an integrable function over the clones converge almost surely to its mean. -/
private lemma ae_avg_clone {X : Steps 1 → ℝ} (hX : Measurable X) (hi : Integrable X (cM b d)) :
    ∀ᵐ η ∂seedInputMeasure b d, Avg (fun k => X (η.2 k)) (∫ ω, X ω ∂cM b d) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold seedInputMeasure
  exact Measure.quasiMeasurePreserving_snd.ae (ae_avg_infinitePi (cM b d) hX hi)

variable (b d) in
private lemma ae_forall_clone {A : Steps 1 → Prop} (hA : ∀ᵐ ω ∂cM b d, A ω) :
    ∀ᵐ η ∂seedInputMeasure b d, ∀ k, A (η.2 k) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold seedInputMeasure
  refine Measure.quasiMeasurePreserving_snd.ae
    (p := fun Y : ℕ → Steps 1 => ∀ k, A (Y k)) (ae_all_iff.2 fun k => ?_)
  have h : (Measure.infinitePi fun _ : ℕ => cM b d).map (fun ω => ω k) = cM b d :=
    Measure.infinitePi_map_eval _ k
  rw [← h] at hA
  exact ae_of_ae_map (measurable_pi_apply k).aemeasurable hA

variable (b d) in
private lemma ae_avg_gap : ∀ᵐ η ∂seedInputMeasure b d, Avg η.1 1 ∧ ∀ k, 0 ≤ η.1 k := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold seedInputMeasure
  refine Measure.quasiMeasurePreserving_fst.ae
    (p := fun e : ℕ → ℝ => Avg e 1 ∧ ∀ k, 0 ≤ e k) ?_
  have h1 := ae_avg_infinitePi (expMeasure 1) measurable_id (integrable_id_expMeasure one_pos)
  simp only [id, integral_id_expMeasure one_pos, inv_one] at h1
  have h0 : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    simpa using (isMittagLeffler_expMeasure one_pos).1
  have h2 : ∀ᵐ e ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1), ∀ k, 0 ≤ e k := by
    refine ae_all_iff.2 fun k => ?_
    have h : (Measure.infinitePi fun _ : ℕ => expMeasure 1).map (fun ω => ω k) = expMeasure 1 :=
      Measure.infinitePi_map_eval _ k
    rw [← h] at h0
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h0
  filter_upwards [h1, h2] with e h1 h2 using ⟨h1, h2⟩

/-! #### seed times -/

/-- The source `K s ^ m e^{δ s}`. -/
private noncomputable def src (K δ : ℝ) (m : ℕ) (s : ℝ) : ℝ := K * s ^ m * exp (δ * s)

private lemma continuous_src (K δ : ℝ) (m : ℕ) : Continuous (src K δ m) := by unfold src; fun_prop

private lemma integral_src (K δ : ℝ) (m : ℕ) (t : ℝ) :
    ∫ s in (0)..t, src K δ m s = K * ∫ s in (0)..t, s ^ m * exp (δ * s) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => by simp only [src]; ring

private lemma tendsto_src {K δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Tendsto (fun t : ℝ => (∫ s in (0)..t, src K δ m s) / (t ^ m * exp (δ * t))) atTop
      (𝓝 (K / δ)) := by
  have := (tendsto_growth hδ m).const_mul K
  rw [mul_one_div] at this
  refine this.congr fun t => ?_
  rw [integral_src, mul_div_assoc]

private lemma tendsto_norm_atTop {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Tendsto (fun t : ℝ => t ^ m * exp (δ * t)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ))
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ ht)

section SeedTime

variable {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (m : ℕ)
include hK hδ

omit hδ in
private lemma src_strictMonoOn : StrictMonoOn (fun t => ∫ s in (0)..t, src K δ m s) (Set.Ici 0) :=
    by
  intro a ha b' hb hab
  have hi : ∀ a b, IntervalIntegrable (src K δ m) volume a b := fun a b =>
    (continuous_src K δ m).intervalIntegrable a b
  have h1 : 0 < ∫ s in a..b', src K δ m s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi a b') (fun s hs => ?_) hab
    have : 0 < s := (Set.mem_Ici.1 ha).trans_lt hs.1
    unfold src
    positivity
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b')
  change ∫ s in (0)..a, src K δ m s < ∫ s in (0)..b', src K δ m s
  linarith

private lemma src_tendsto_atTop : Tendsto (fun t => ∫ s in (0)..t, src K δ m s) atTop atTop := by
  have h := (tendsto_src (K := K) hδ m).pos_mul_atTop (by positivity) (tendsto_norm_atTop hδ m)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : t ^ m * exp (δ * t) ≠ 0 := by positivity
  field_simp

private lemma exists_src_eq {S : ℝ} (hS : 0 ≤ S) : ∃ τ, 0 ≤ τ ∧ ∫ s in (0)..τ, src K δ m s = S := by
  obtain ⟨t, ht0, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((src_tendsto_atTop hK hδ m).eventually_ge_atTop S)).exists
  have hc : Continuous fun t => ∫ s in (0)..t, src K δ m s :=
    intervalIntegral.continuous_primitive (fun a b =>
      (continuous_src K δ m).intervalIntegrable a b) 0
  obtain ⟨τ, hτ, h⟩ := intermediate_value_Icc ht0 hc.continuousOn
    (show S ∈ Set.Icc _ _ from ⟨by simpa using hS, ht⟩)
  exact ⟨τ, hτ.1, h⟩

private lemma seedTime_spec {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (k : ℕ) :
    0 ≤ seedTime (src K δ m) e k ∧
      ∫ s in (0)..seedTime (src K δ m) e k, src K δ m s = ∑ i ∈ range (k + 1), e i := by
  obtain ⟨τ, hτ, h⟩ := exists_src_eq hK hδ m (sum_nonneg fun i (_ : i ∈ range (k + 1)) => he i)
  have hset : {t | 0 ≤ t ∧ PoissonProcess.arrivalTime (fun j (e' : ℕ → ℝ) => e' j) (k + 1) e ≤
      ∫ s in (0)..t, src K δ m s} = Set.Ici τ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, PoissonProcess.arrivalTime]
    rw [← h]
    constructor
    · rintro ⟨h1, h2⟩
      exact ((src_strictMonoOn (δ := δ) hK m).le_iff_le hτ h1).1 h2
    · exact fun h1 => ⟨hτ.trans h1,
        ((src_strictMonoOn (δ := δ) hK m).le_iff_le hτ (hτ.trans h1)).2 h1⟩
  rw [seedTime, hset, csInf_Ici]
  exact ⟨hτ, h⟩

private lemma seeds_src {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) :
    Seeds (src K δ m) e (seedTime (src K δ m) e) where
  cont := continuous_src K δ m
  nonneg s hs := by unfold src; positivity
  mono := monotone_nat_of_le_succ fun k => by
    obtain ⟨h1, h2⟩ := seedTime_spec hK hδ m he k
    obtain ⟨h3, h4⟩ := seedTime_spec hK hδ m he (k + 1)
    refine ((src_strictMonoOn (δ := δ) hK m).le_iff_le h1 h3).1 ?_
    simp only [h2, h4]
    rw [sum_range_succ _ (k + 1)]
    exact le_add_of_nonneg_right (he _)
  T_nonneg k := (seedTime_spec hK hδ m he k).1
  val k := (seedTime_spec hK hδ m he k).2

private lemma arrival_le_iff {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    PoissonProcess.arrivalTime (fun j (e' : ℕ → ℝ) => e' j) (k + 1) e ≤
      ∫ s in (0)..t, src K δ m s ↔ seedTime (src K δ m) e k ≤ t := by
  obtain ⟨h1, h2⟩ := seedTime_spec hK hδ m he k
  rw [show PoissonProcess.arrivalTime (fun j (e' : ℕ → ℝ) => e' j) (k + 1) e =
    ∑ i ∈ range (k + 1), e i from rfl, ← h2]
  exact (src_strictMonoOn (δ := δ) hK m).le_iff_le h1 ht

private lemma seedTime_tendsto {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (ha : Avg e 1) :
    Tendsto (seedTime (src K δ m) e) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => ∑ i ∈ range n, e i) atTop atTop := by
    have h := Tendsto.pos_mul_atTop one_pos ha (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  refine tendsto_atTop.2 fun a => ?_
  have h1 := (tendsto_add_atTop_iff_nat 1).2 hs
  filter_upwards [h1.eventually_ge_atTop (∫ s in (0)..max a 0, src K δ m s)] with k hk
  obtain ⟨h2, h3⟩ := seedTime_spec hK hδ m he k
  refine (le_max_left a 0).trans ?_
  refine ((src_strictMonoOn (δ := δ) hK m).le_iff_le (le_max_right a 0) h2).1 ?_
  simp only [h3]
  exact hk

end SeedTime

/-! #### a single clone in continuous time -/

private lemma path_le {μ : ℝ} (hμ : 0 ≤ μ) {ω : Steps 1} (h1 : ∀ k, 0 ≤ (ω k).2)
    (h2 : Tendsto (cT b d ω) atTop atTop)
    (h3 : ∀ n, exp (-(μ * cT b d ω n)) * cY ω n ≤ cBd b d μ ω) {a : ℝ} (ha : 0 ≤ a) :
    exp (-(μ * a)) * cellCount (cloneRates b d) 1 1 ω a ≤ cBd b d μ ω := by
  obtain ⟨n, hn1, hn2⟩ := exists_index b d h2 ha
  rw [cellCount_eq b d h1 hn1 hn2]
  refine le_trans ?_ (h3 n)
  gcongr

private lemma path_tendsto (hL : 0 < (b : ℝ) - d) {ω : Steps 1} {w : ℝ} (h1 : ∀ k, 0 ≤ (ω k).2)
    (h2 : Tendsto (cT b d ω) atTop atTop)
    (h3 : ∀ n, cY ω (n + 1) ≤ cY ω n + 1 ∧ cY ω n ≤ cY ω (n + 1) + 1)
    (h4 : Tendsto (fun n => exp (-(((b : ℝ) - d) * cT b d ω n)) * (cY ω n : ℝ)) atTop (𝓝 w)) :
    Tendsto (fun a => exp (-(((b : ℝ) - d) * a)) *
      (cellCount (cloneRates b d) 1 1 ω a : ℝ)) atTop (𝓝 w) := by
  set l : ℝ := b - d with hl
  have h5 : Tendsto (fun n => exp (-(l * cT b d ω n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (h2.const_mul_atTop hL)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h6 := Metric.tendsto_atTop.1 h4 (ε / 2) (by positivity)
  have h7 := Metric.tendsto_atTop.1 h5 (ε / 2) (by positivity)
  obtain ⟨N1, hN1⟩ := h6
  obtain ⟨N2, hN2⟩ := h7
  refine ⟨max 0 (cT b d ω (max N1 N2 + 1)), fun a ha => ?_⟩
  have ha0 : 0 ≤ a := (le_max_left _ _).trans ha
  obtain ⟨n, hn1, hn2⟩ := exists_index b d h2 ha0
  have hn : max N1 N2 ≤ n := by
    by_contra hcon
    have := cT_mono b d h1 (show n + 1 ≤ max N1 N2 + 1 by omega)
    have := (le_max_right 0 _).trans ha
    linarith
  rw [cellCount_eq b d h1 hn1 hn2, Real.dist_eq]
  have e1 := hN1 n ((le_max_left _ _).trans hn)
  have e2 := hN1 (n + 1) ((le_max_left _ _).trans (hn.trans (Nat.le_succ n)))
  have e3 := hN2 (n + 1) ((le_max_right _ _).trans (hn.trans (Nat.le_succ n)))
  rw [Real.dist_eq, abs_lt] at e1 e2
  rw [Real.dist_eq, sub_zero, abs_of_pos (exp_pos _)] at e3
  have g1 : exp (-(l * a)) * (cY ω n : ℝ) ≤ exp (-(l * cT b d ω n)) * cY ω n := by gcongr
  have g2 : exp (-(l * cT b d ω (n + 1))) * (cY ω n : ℝ) ≤ exp (-(l * a)) * cY ω n := by gcongr
  have g3 : exp (-(l * cT b d ω (n + 1))) * (cY ω (n + 1) : ℝ) ≤
      exp (-(l * cT b d ω (n + 1))) * (cY ω n + 1) := by
    gcongr
    exact_mod_cast (h3 n).1
  rw [abs_lt]
  constructor <;> nlinarith

end

/-! ### Limits of seeded sums -/

section

variable {b d : ℝ≥0}

/-- The sum of `g k` over the seeds `k` with `T k ≤ t`. -/
private noncomputable def seedSum (T : ℕ → ℝ) (t : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑' k, if T k ≤ t then g k else 0

section Det

variable {K δ : ℝ} {m : ℕ} {e : ℕ → ℝ} {T : ℕ → ℝ}

private lemma seedSum_eq (hT : Tendsto T atTop atTop) (t : ℝ) :
    ∃ n, (∀ k, n ≤ k → t < T k) ∧ ∀ g : ℕ → ℝ,
      seedSum T t g = ∑ k ∈ range n, if T k ≤ t then g k else 0 := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hT.eventually_gt_atTop t)
  refine ⟨n, hn, fun g => tsum_eq_sum fun k hk => ?_⟩
  rw [ite_eq_right (not_le.2 (hn k (by simpa using hk)))]

private lemma seedSum_sub (hT : Tendsto T atTop atTop) (t : ℝ) (g g' : ℕ → ℝ) :
    seedSum T t (fun k => g k - g' k) = seedSum T t g - seedSum T t g' := by
  obtain ⟨n, -, hn⟩ := seedSum_eq hT t
  rw [hn, hn, hn, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

private lemma seedSum_mul (hT : Tendsto T atTop atTop) (t c : ℝ) (g : ℕ → ℝ) :
    seedSum T t (fun k => c * g k) = c * seedSum T t g := by
  obtain ⟨n, -, hn⟩ := seedSum_eq hT t
  rw [hn, hn, mul_sum]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

private lemma seedSum_sum (hT : Tendsto T atTop atTop) (t : ℝ) (I : ℕ) (g : ℕ → ℕ → ℝ) :
    seedSum T t (fun k => ∑ i ∈ range I, g i k) = ∑ i ∈ range I, seedSum T t (g i) := by
  obtain ⟨n, -, hn⟩ := seedSum_eq hT t
  simp_rw [hn]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The bound of `seeds_lln` for sums over the seeds up to time `t`. -/
private lemma seedSum_lln {x : ℕ → ℝ} {M : ℝ} (he : Avg e 1) (hx : Avg x M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (T : ℕ → ℝ), Seeds f e T → Tendsto T atTop atTop → ∀ ψ : ℝ → ℝ,
      AntitoneOn ψ (Set.Ici 0) → (∀ s, 0 ≤ s → 0 ≤ ψ s) → ∀ t, 0 ≤ t →
        |seedSum T t (fun k => ψ (T k) * x k) - M * ∫ s in (0)..t, ψ s * f s| ≤
          ε * (∫ s in (0)..t, ψ s * f s) + C * ψ 0 := by
  obtain ⟨C, hC, h⟩ := seeds_lln he hx hε
  refine ⟨C, hC, fun f T hs hT ψ hψ h0 t ht => ?_⟩
  obtain ⟨n, hn, hsum⟩ := seedSum_eq hT t
  have := h f T hs (fun s => if s ≤ t then ψ s else 0) ?_ ?_ t ht ?_ n hn
  · have hI : ∫ s in (0)..t, (if s ≤ t then ψ s else 0) * f s = ∫ s in (0)..t, ψ s * f s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      simp [hs.2]
    rw [hI] at this
    simp only [ht, ↓reduceIte] at this
    rw [hsum]
    refine le_of_eq_of_le ?_ this
    congr 2
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  · intro a ha b' hb hab
    by_cases h1 : b' ≤ t
    · simp only [h1, hab.trans h1, ↓reduceIte]
      exact hψ ha hb hab
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact h0 a ha
      · exact le_rfl
  · intro s hs
    split_ifs
    · exact h0 s hs
    · exact le_rfl
  · intro s hs
    simp [not_le.2 hs]

private lemma tendsto_shift_norm (a : ℝ) :
    Tendsto (fun t : ℝ => ((t - a) ^ m * exp (δ * (t - a))) / (t ^ m * exp (δ * t))) atTop
      (𝓝 (exp (-(δ * a)))) := by
  have h1 : Tendsto (fun t : ℝ => (1 - a * t⁻¹) ^ m * exp (-(δ * a))) atTop
      (𝓝 ((1 - a * 0) ^ m * exp (-(δ * a)))) :=
    (((tendsto_inv_atTop_zero.const_mul a).const_sub 1).pow m).mul_const _
  simp only [mul_zero, sub_zero, one_pow, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 : 1 - a * t⁻¹ = (t - a) / t := by field_simp
  rw [h2, div_pow, show δ * (t - a) = δ * t + -(δ * a) by ring, exp_add]
  have := ht.ne'
  field_simp

/-- The limit of a weighted sum over the seeds, divided by a normalisation `D` that tends to `∞`. -/
private lemma tendsto_seedSum {f : ℝ → ℝ} (he : Avg e 1) (hs : Seeds f e T)
    (hT : Tendsto T atTop atTop) {x : ℕ → ℝ} {M : ℝ} (hx : Avg x M) {ψ : ℝ → ℝ}
    (hψ : AntitoneOn ψ (Set.Ici 0)) (hψ0 : ∀ s, 0 ≤ s → 0 ≤ ψ s) {D : ℝ → ℝ} {c : ℝ}
    (hD : Tendsto D atTop atTop)
    (hJ : Tendsto (fun t => (∫ s in (0)..t, ψ s * f s) / D t) atTop (𝓝 c)) :
    Tendsto (fun t => seedSum T t (fun k => ψ (T k) * x k) / D t) atTop (𝓝 (M * c)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ : ∃ A, A = |c| + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨C, hC, hb⟩ := seedSum_lln he hx (ε := ε / (4 * A)) (by positivity)
  obtain ⟨N1, h1⟩ := Metric.tendsto_atTop.1 (hJ.const_mul M) (ε / 4) (by positivity)
  obtain ⟨N2, h2⟩ := Metric.tendsto_atTop.1 hJ 1 one_pos
  have hC' : 0 ≤ C * ψ 0 := mul_nonneg hC (hψ0 0 le_rfl)
  obtain ⟨N3, h3⟩ := eventually_atTop.1 (hD.eventually_ge_atTop (4 * (C * ψ 0 + 1) / ε))
  refine ⟨max (max N1 N2) (max N3 0), fun t ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨⟨ht1, ht2⟩, ht3, ht4⟩ := ht
  have h4 := hb f T hs hT ψ hψ hψ0 t ht4
  have h1 := h1 t ht1
  have h2 := h2 t ht2
  have h3 := h3 t ht3
  have hD0 : 0 < D t := lt_of_lt_of_le (by positivity) h3
  generalize D t = D at *
  generalize (∫ s in (0)..t, ψ s * f s) = J at *
  generalize seedSum T t (fun k => ψ (T k) * x k) = Z at *
  rw [Real.dist_eq] at h1 h2 ⊢
  have h5 : J / D ≤ A := by
    have := (abs_lt.1 h2).2
    have := le_abs_self c
    linarith
  have h6 : Z / D - M * c = (Z - M * J) / D + (M * (J / D) - M * c) := by ring
  rw [h6]
  have h7 : |(Z - M * J) / D| ≤ ε / (4 * A) * (J / D) + C * ψ 0 / D := by
    rw [abs_div, abs_of_pos hD0, ← mul_div_assoc, ← add_div]
    gcongr
  have h8 : ε / (4 * A) * (J / D) ≤ ε / 4 := by
    calc _ ≤ ε / (4 * A) * A := by gcongr
      _ = ε / 4 := by field_simp
  have h9 : C * ψ 0 / D < ε / 4 := by
    rw [div_lt_iff₀ hD0]
    rw [div_le_iff₀ hε] at h3
    linarith
  linarith [abs_add_le ((Z - M * J) / D) (M * (J / D) - M * c)]

private lemma antitoneOn_exp_neg {μ : ℝ} (hμ : 0 ≤ μ) :
    AntitoneOn (fun s : ℝ => exp (-(μ * s))) (Set.Ici 0) := fun a _ b _ hab => by
  change exp (-(μ * b)) ≤ exp (-(μ * a))
  gcongr

/-- The limit of a sum over the seeds with weights `e^{μ (t - T k)}` for a rate `0 ≤ μ < δ`. -/
private lemma tendsto_seedSum_exp {μ : ℝ} (hμ : 0 ≤ μ) (hμδ : μ < δ) (he : Avg e 1)
    (hs : Seeds (src K δ m) e T) (hT : Tendsto T atTop atTop) {x : ℕ → ℝ} {M : ℝ}
    (hx : Avg x M) :
    Tendsto (fun t => seedSum T t (fun k => exp (μ * (t - T k)) * x k) / (t ^ m * exp (δ * t)))
      atTop (𝓝 (M * (K / (δ - μ)))) := by
  have hδμ : 0 < δ - μ := sub_pos.2 hμδ
  have h := tendsto_seedSum he hs hT hx (antitoneOn_exp_neg hμ) (fun s _ => (exp_pos _).le)
    (D := fun t => t ^ m * exp ((δ - μ) * t)) (c := K / (δ - μ)) (tendsto_norm_atTop hδμ m) ?_
  · refine h.congr fun t => ?_
    have h1 : seedSum T t (fun k => exp (μ * (t - T k)) * x k) =
        exp (μ * t) * seedSum T t (fun k => exp (-(μ * T k)) * x k) := by
      rw [← seedSum_mul hT]
      congr 1
      funext k
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
    rw [h1, show δ * t = (δ - μ) * t + μ * t by ring, exp_add]
    have := (exp_pos (μ * t)).ne'
    rw [mul_comm (exp (μ * t)), ← mul_assoc, mul_div_mul_right _ _ this]
  · refine (tendsto_src (K := K) hδμ m).congr fun t => ?_
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [src]
    rw [show (δ - μ) * s = -(μ * s) + δ * s by ring, exp_add]
    ring

/-- The limit of a sum over the seeds up to time `t - a`. -/
private lemma tendsto_seedSum_shift (hδ : 0 < δ) (he : Avg e 1)
    (hs : Seeds (src K δ m) e T) (hT : Tendsto T atTop atTop) {x : ℕ → ℝ} {M : ℝ} (hx : Avg x M)
    (a : ℝ) :
    Tendsto (fun t => seedSum T (t - a) x / (t ^ m * exp (δ * t))) atTop
      (𝓝 (M * (K / δ) * exp (-(δ * a)))) := by
  have h0 := tendsto_seedSum_exp le_rfl hδ he hs hT hx
  simp only [zero_mul, exp_zero, one_mul, sub_zero] at h0
  have h1 := (h0.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)).mul
    (tendsto_shift_norm (m := m) (δ := δ) a)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop 0] with t ht ht0
  simp only [Function.comp, id, ← sub_eq_add_neg]
  have h2 : (t - a) ^ m * exp (δ * (t - a)) ≠ 0 := by
    have : 0 < t - a := by linarith
    positivity
  field_simp

/-- A function has the limit `L` if, for every `ε > 0`, it is close to a function with a limit near
`L`, up to an error whose limit is at most `ε`. -/
private lemma tendsto_of_approx {F : ℝ → ℝ} {L : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ (u v : ℝ → ℝ) (a r : ℝ),
    Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 r) ∧ |a - L| ≤ ε ∧ r ≤ ε ∧
      ∀ᶠ t in atTop, |F t - u t| ≤ v t) : Tendsto F atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨u, v, a, r, hu, hv, ha, hr, hF⟩ := h (ε / 5) (by positivity)
  filter_upwards [hF, Metric.tendsto_nhds.1 hu (ε / 5) (by positivity),
    Metric.tendsto_nhds.1 hv (ε / 5) (by positivity)] with t h1 h2 h3
  rw [Real.dist_eq] at h2 h3 ⊢
  have h4 := abs_lt.1 h3
  have h5 := abs_add_le (F t - u t) ((u t - a) + (a - L))
  have h6 := abs_add_le (u t - a) (a - L)
  rw [show F t - u t + ((u t - a) + (a - L)) = F t - L by ring] at h5
  linarith

/-- The limit of the seeded sum when the discounted clones `e^{-δ a} y k a` converge at the growth
rate `δ` of the source. -/
private lemma tendsto_critical (hδ : 0 < δ) (he : Avg e 1) (hs : Seeds (src K δ m) e T)
    (hT : Tendsto T atTop atTop) (hK : 0 < K) {y : ℕ → ℝ → ℝ} {W M : ℕ → ℝ} {EM : ℝ}
    (hW : Avg W 1) (hM : Avg M EM)
    (hyM : ∀ k a, 0 ≤ a → |exp (-(δ * a)) * y k a - W k| ≤ M k)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ) (D : ℕ → ℝ) (ED : ℝ), 0 ≤ J ∧ Avg D ED ∧ ED ≤ ε ∧
      (∀ k, 0 ≤ D k) ∧ ∀ k a, J ≤ a → |exp (-(δ * a)) * y k a - W k| ≤ D k) :
    Tendsto (fun t => seedSum T t (fun k => y k (t - T k)) / (t ^ (m + 1) * exp (δ * t))) atTop
      (𝓝 (K / (m + 1))) := by
  have hM0 : ∀ k, 0 ≤ M k := fun k => (abs_nonneg _).trans (hyM k 0 le_rfl)
  have hD : Tendsto (fun t : ℝ => t ^ (m + 1)) atTop atTop := tendsto_pow_atTop (by omega)
  have hJ : Tendsto (fun t => (∫ s in (0)..t, exp (-(δ * s)) * src K δ m s) / t ^ (m + 1)) atTop
      (𝓝 (K / (m + 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 : ∫ s in (0)..t, exp (-(δ * s)) * src K δ m s = K * ∫ s in (0)..t, s ^ m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [src, exp_neg]
      field_simp
    rw [h1, integral_pow]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      sub_zero]
    field_simp
  have key : ∀ {x : ℕ → ℝ} {E : ℝ}, Avg x E → Tendsto (fun t =>
      seedSum T t (fun k => exp (-(δ * T k)) * x k) / t ^ (m + 1)) atTop
      (𝓝 (E * (K / (m + 1)))) := fun hx =>
    tendsto_seedSum he hs hT hx (antitoneOn_exp_neg hδ.le) (fun s _ => (exp_pos _).le) hD hJ
  have hexp : ∀ t : ℝ, seedSum T t (fun k => y k (t - T k)) / (t ^ (m + 1) * exp (δ * t)) =
      seedSum T t (fun k => exp (-(δ * T k)) * (exp (-(δ * (t - T k))) * y k (t - T k))) /
        t ^ (m + 1) := by
    intro t
    have h1 : seedSum T t (fun k => exp (-(δ * T k)) *
        (exp (-(δ * (t - T k))) * y k (t - T k))) =
        exp (-(δ * t)) * seedSum T t (fun k => y k (t - T k)) := by
      rw [← seedSum_mul hT]
      congr 1
      funext k
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
    rw [h1, exp_neg, div_mul_eq_div_div, inv_mul_eq_div, div_right_comm]
  refine tendsto_of_approx fun ε hε => ?_
  have hKm : 0 < K / ((m : ℝ) + 1) := by positivity
  obtain ⟨J, D, ED, hJ0, hDa, hED, hD0, hyD⟩ := happ (ε / (K / (m + 1))) (by positivity)
  have hw : Tendsto (fun t => seedSum T (t - J) (fun k => exp (-(δ * T k)) * M k) /
      t ^ (m + 1)) atTop (𝓝 (EM * (K / (m + 1)))) := by
    have h1 := ((key hM).comp (tendsto_atTop_add_const_right _ (-J) tendsto_id)).mul
      (tendsto_shift_norm (m := m + 1) (δ := 0) J)
    simp only [zero_mul, exp_zero, mul_one, neg_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop J] with t ht
    simp only [Function.comp, id, ← sub_eq_add_neg]
    have : 0 < t - J := by linarith
    field_simp
  refine ⟨_, _, _, _, key hW, (key hDa).add ((key hM).sub hw), by simpa using hε.le, ?_, ?_⟩
  · rw [sub_self, add_zero]
    calc _ ≤ ε / (K / (m + 1)) * (K / (m + 1)) := by gcongr
      _ = ε := by field_simp
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have htp : 0 < t ^ (m + 1) := by positivity
    rw [hexp, ← sub_div, ← seedSum_sub hT, ← sub_div, ← add_div, abs_div, abs_of_pos htp]
    refine div_le_div_of_nonneg_right ?_ htp.le
    obtain ⟨n, hn, hsum⟩ := seedSum_eq hT t
    have hsum' : seedSum T (t - J) (fun k => exp (-(δ * T k)) * M k) =
        ∑ k ∈ range n, if T k ≤ t - J then exp (-(δ * T k)) * M k else 0 := by
      refine tsum_eq_sum fun k hk => ?_
      have := hn k (by simpa using hk)
      rw [ite_eq_right (by linarith)]
    rw [hsum, hsum, hsum, hsum', ← sum_sub_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    have hE := (exp_pos (-(δ * T k))).le
    by_cases h1 : T k ≤ t
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, ← mul_sub, abs_mul, abs_of_nonneg hE]
      by_cases h2 : T k ≤ t - J
      · rw [ite_eq_left h2, sub_self, add_zero]
        exact mul_le_mul_of_nonneg_left (hyD k _ (by linarith)) hE
      · rw [ite_eq_right h2, sub_zero]
        exact (mul_le_mul_of_nonneg_left (hyM k _ (by linarith)) hE).trans
          (le_add_of_nonneg_left (mul_nonneg hE (hD0 k)))
    · have h2 : ¬ T k ≤ t - J := by linarith
      simp [h1, h2]

/-- The limit of the seeded sum when the discounted clones `e^{-l a} y k a` converge to `W k` for a
rate `l` above the growth rate `δ` of the source. -/
private lemma tendsto_supercritical {l : ℝ} (hδ : 0 < δ) (hl : δ < l) (he : Avg e 1)
    (hs : Seeds (src K δ m) e T) (hT : Tendsto T atTop atTop) (hK : 0 < K) {y : ℕ → ℝ → ℝ}
    {W M : ℕ → ℝ} {EM : ℝ} (hM : Avg M EM) (hy0 : ∀ k a, 0 ≤ y k a)
    (hyM : ∀ k a, 0 ≤ a → exp (-(l * a)) * y k a ≤ M k)
    (hyW : ∀ k, Tendsto (fun a => exp (-(l * a)) * y k a) atTop (𝓝 (W k))) :
    Summable (fun k => exp (-(l * T k)) * M k) ∧
    Tendsto (fun t => seedSum T t (fun k => y k (t - T k)) / exp (l * t)) atTop
      (𝓝 (∑' k, exp (-(l * T k)) * W k)) := by
  have hM0 : ∀ k, 0 ≤ M k := fun k =>
    (mul_nonneg (exp_pos _).le (hy0 k 0)).trans (hyM k 0 le_rfl)
  have hl0 : 0 < l := hδ.trans hl
  have hsm : Summable (fun k => exp (-(l * T k)) * M k) := by
    obtain ⟨C, hC, hb⟩ := seedSum_lln he hM one_pos
    have hint : IntegrableOn (fun s : ℝ => s ^ (((m : ℝ) + 1) - 1) * exp (-((l - δ) * s)))
        (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (sub_pos.2 hl)
    set R := ∫ s in Set.Ioi 0, s ^ (((m : ℝ) + 1) - 1) * exp (-((l - δ) * s)) with hR
    have hle : ∀ t, 0 ≤ t → ∫ s in (0)..t, exp (-(l * s)) * src K δ m s ≤ K * R := by
      intro t ht
      have h1 : ∫ s in (0)..t, exp (-(l * s)) * src K δ m s =
          K * ∫ s in Set.Ioc 0 t, s ^ (((m : ℝ) + 1) - 1) * exp (-((l - δ) * s)) := by
        rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        simp only [src, add_sub_cancel_right, rpow_natCast]
        rw [show -((l - δ) * s) = -(l * s) + δ * s by ring, exp_add]
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_
        (ae_of_all _ fun s hs => Set.Ioc_subset_Ioi_self hs)) hK.le
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (rpow_nonneg (Set.mem_Ioi.1 hs).le _) (exp_pos _).le
    have hI0 : ∀ t, 0 ≤ t → 0 ≤ ∫ s in (0)..t, exp (-(l * s)) * src K δ m s := fun t ht =>
      intervalIntegral.integral_nonneg ht fun s hs' =>
        mul_nonneg (exp_pos _).le (hs.nonneg s hs'.1)
    refine summable_of_sum_range_le (c := (|EM| + 1) * (K * R) + C)
      (fun k => mul_nonneg (exp_pos _).le (hM0 k)) fun n => ?_
    set t := T n with ht
    have ht0 : 0 ≤ t := hs.T_nonneg n
    have h1 := (abs_le.1 (hb _ T hs hT _ (antitoneOn_exp_neg hl0.le)
      (fun s _ => (exp_pos _).le) t ht0)).2
    simp only [mul_zero, neg_zero, exp_zero, mul_one, one_mul] at h1
    obtain ⟨n', hn', hsum⟩ := seedSum_eq hT t
    have h2 : ∑ k ∈ range n, exp (-(l * T k)) * M k ≤
        seedSum T t (fun k => exp (-(l * T k)) * M k) := by
      rw [hsum]
      have h3 : n ≤ n' := by
        by_contra hcon
        exact lt_irrefl _ (hn' n (by omega))
      calc _ = ∑ k ∈ range n, if T k ≤ t then exp (-(l * T k)) * M k else 0 :=
            sum_congr rfl fun k hk => by
              rw [ite_eq_left (hs.mono (mem_range.1 hk).le)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono h3) fun k _ _ => by
            split_ifs
            · exact mul_nonneg (exp_pos _).le (hM0 k)
            · exact le_rfl
    have h4 := hI0 t ht0
    have h5 := hle t ht0
    have h6 : EM * ∫ s in (0)..t, exp (-(l * s)) * src K δ m s ≤
        |EM| * ∫ s in (0)..t, exp (-(l * s)) * src K δ m s := by
      gcongr
      exact le_abs_self EM
    have h7 : (|EM| + 1) * ∫ s in (0)..t, exp (-(l * s)) * src K δ m s ≤
        (|EM| + 1) * (K * R) := by gcongr
    linarith
  refine ⟨hsm, ?_⟩
  have h1 : ∀ t : ℝ, seedSum T t (fun k => y k (t - T k)) / exp (l * t) =
      ∑' k, if T k ≤ t then exp (-(l * T k)) * (exp (-(l * (t - T k))) * y k (t - T k)) else 0 := by
    intro t
    rw [div_eq_inv_mul, ← exp_neg, ← seedSum_mul hT]
    refine tsum_congr fun k => ?_
    split_ifs
    · rw [← mul_assoc, ← exp_add, show -(l * T k) + -(l * (t - T k)) = -(l * t) by ring]
    · rfl
  simp_rw [h1]
  refine tendsto_tsum_of_dominated_convergence hsm (fun k => ?_)
    (Eventually.of_forall fun t k => ?_)
  · have h2 := ((hyW k).comp (tendsto_atTop_add_const_right _ (-T k) tendsto_id)).const_mul
      (exp (-(l * T k)))
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (T k)] with t ht
    simp [ht, sub_eq_add_neg]
  · split_ifs with h
    · rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (hy0 _ _)))]
      exact mul_le_mul_of_nonneg_left (hyM k _ (by linarith)) (exp_pos _).le
    · rw [norm_zero]
      exact mul_nonneg (exp_pos _).le (hM0 k)

end Det

end

/-! ### Clones that grow slower than the source -/

section

variable {b d : ℝ≥0}

private lemma seedSum_eq_le {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (t : ℝ) :
    ∃ n, ∀ s, s ≤ t → ∀ g : ℕ → ℝ,
      seedSum T s g = ∑ k ∈ range n, if T k ≤ s then g k else 0 := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hT.eventually_gt_atTop t)
  refine ⟨n, fun s hs g => tsum_eq_sum fun k hk => ?_⟩
  rw [ite_eq_right (not_le.2 (hs.trans_lt (hn k (by simpa using hk))))]

/-- The limit of the sum of `X` over the clones whose seed time plus delay `τ` is at most `t`. -/
private lemma ae_delay {δ : ℝ} (hδ : 0 < δ) {X τ : Steps 1 → ℝ} (hXm : Measurable X)
    (hτm : Measurable τ)
    (hX0 : ∀ᵐ ω ∂cM b d, 0 ≤ X ω) (hτ0 : ∀ᵐ ω ∂cM b d, 0 ≤ τ ω) (hi : Integrable X (cM b d)) :
    ∀ᵐ η ∂seedInputMeasure b d, ∀ K : ℝ, 0 < K → ∀ m : ℕ,
      Tendsto (fun t => seedSum (seedTime (src K δ m) η.1) t (fun k =>
        if seedTime (src K δ m) η.1 k + τ (η.2 k) ≤ t then X (η.2 k) else 0) /
          (t ^ m * exp (δ * t))) atTop (𝓝 (K / δ * ∫ ω, X ω * exp (-(δ * τ ω)) ∂cM b d)) := by
  set q : ℕ → Steps 1 → ℕ := fun p ω => ⌊((p : ℝ) + 1) * τ ω⌋₊ with hq
  have hqm : ∀ p, Measurable (q p) := fun p => Nat.measurable_floor.comp (hτm.const_mul _)
  set x : ℕ → ℕ → Steps 1 → ℝ := fun p j => {ω | q p ω = j}.indicator X with hx
  set x' : ℕ → ℕ → Steps 1 → ℝ := fun p J => {ω | J ≤ q p ω}.indicator X with hx'
  have hsm : ∀ p j, MeasurableSet {ω | q p ω = j} := fun p j =>
    hqm p (measurableSet_singleton j)
  have hsm' : ∀ p j, MeasurableSet {ω | j ≤ q p ω} := fun p j =>
    measurableSet_le measurable_const (hqm p)
  have hxi : ∀ p j, Integrable (x p j) (cM b d) := fun p j => hi.indicator (hsm p j)
  have hxi' : ∀ p j, Integrable (x' p j) (cM b d) := fun p j => hi.indicator (hsm' p j)
  have h1 : ∀ᵐ η ∂seedInputMeasure b d, ∀ p j,
      Avg (fun k => x p j (η.2 k)) (∫ ω, x p j ω ∂cM b d) :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun j =>
      ae_avg_clone b d (hXm.indicator (hsm p j)) (hxi p j)
  have h2 : ∀ᵐ η ∂seedInputMeasure b d, ∀ p j,
      Avg (fun k => x' p j (η.2 k)) (∫ ω, x' p j ω ∂cM b d) :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun j =>
      ae_avg_clone b d (hXm.indicator (hsm' p j)) (hxi' p j)
  filter_upwards [h1, h2, ae_avg_gap b d, ae_forall_clone b d hX0, ae_forall_clone b d hτ0]
    with η h1 h2 h3 h4 h5 K hK m
  set T := seedTime (src K δ m) η.1 with hTdef
  have hs : Seeds (src K δ m) η.1 T := seeds_src hK hδ m h3.2
  have hT : Tendsto T atTop atTop := seedTime_tendsto hK hδ m h3.2 h3.1
  set EX := ∫ ω, X ω ∂cM b d with hEX
  have hEX0 : 0 ≤ EX := integral_nonneg_of_ae hX0
  refine tendsto_of_approx fun ε hε => ?_
  have hκ : 0 < K / δ := by positivity
  -- choice of the grid
  obtain ⟨p, hp⟩ : ∃ p : ℕ, K / δ * EX * (1 - exp (-(δ * (1 / ((p : ℝ) + 1))))) ≤ ε / 2 := by
    have h6 : Tendsto (fun p : ℕ => K / δ * EX * (1 - exp (-(δ * (1 / ((p : ℝ) + 1)))))) atTop
        (𝓝 (K / δ * EX * (1 - exp (-(δ * 0))))) :=
      (((continuous_exp.tendsto _).comp
        ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ).neg)).const_sub 1).const_mul _
    simp only [mul_zero, neg_zero, exp_zero, sub_self] at h6
    exact (h6.eventually_le_const (by positivity)).exists
  set h := 1 / ((p : ℝ) + 1) with hh
  have hh0 : 0 < h := by positivity
  have hph : ((p : ℝ) + 1) * h = 1 := by rw [hh]; field_simp
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, K / δ * EX * exp (-(δ * (J * h))) ≤ ε / 2 := by
    have h7 : Tendsto (fun J : ℕ => K / δ * EX * exp (-(δ * (J * h)))) atTop
        (𝓝 (K / δ * EX * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const
        hh0).const_mul_atTop hδ)).const_mul _
    rw [mul_zero] at h7
    exact (h7.eventually_le_const (by positivity)).exists
  have hqprop : ∀ ω, 0 ≤ τ ω → (q p ω : ℝ) * h ≤ τ ω ∧ τ ω < ((q p ω : ℝ) + 1) * h := by
    intro ω hω
    have h8 := Nat.floor_le (show 0 ≤ ((p : ℝ) + 1) * τ ω by positivity)
    have h9 := Nat.lt_floor_add_one (((p : ℝ) + 1) * τ ω)
    have h10 : τ ω = ((p : ℝ) + 1) * τ ω * h := by
      rw [mul_right_comm, hph, one_mul]
    constructor
    · rw [h10]; exact mul_le_mul_of_nonneg_right h8 hh0.le
    · rw [h10]; exact mul_lt_mul_of_pos_right h9 hh0
  have hsh := fun j (a : ℝ) => tendsto_seedSum_shift hδ h3.1 hs hT (h1 p j) a
  have hsh' := tendsto_seedSum_shift hδ h3.1 hs hT (h2 p J) (J * h)
  refine ⟨_, _, _, _, tendsto_finsetSum (range J) fun j _ => hsh j (j * h),
    (tendsto_finsetSum (range J) fun j _ => (hsh j (j * h)).sub (hsh j ((j + 1 : ℝ) * h))).add
      hsh', ?_, ?_, ?_⟩
  · have e1 : ∑ j ∈ range J, (∫ ω, x p j ω ∂cM b d) * (K / δ) * exp (-(δ * (j * h))) =
        K / δ * ∫ ω, ∑ j ∈ range J, x p j ω * exp (-(δ * (j * h))) ∂cM b d := by
      rw [integral_finsetSum _ fun j _ => (hxi p j).mul_const _, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_mul_const]
      ring
    have hIe : Integrable (fun ω => X ω * exp (-(δ * τ ω))) (cM b d) := by
      refine hi.mono' (by fun_prop) ?_
      filter_upwards [hX0, hτ0] with ω g1 g2
      rw [Real.norm_of_nonneg (mul_nonneg g1 (exp_pos _).le)]
      exact mul_le_of_le_one_right g1 (exp_le_one_iff.2 (by nlinarith))
    have hIs : Integrable (fun ω => ∑ j ∈ range J, x p j ω * exp (-(δ * (j * h)))) (cM b d) :=
      integrable_finsetSum _ fun j _ => (hxi p j).mul_const _
    rw [e1, ← mul_sub, ← integral_sub hIs hIe, abs_mul, abs_of_pos hκ]
    have e2 : |∫ ω, (∑ j ∈ range J, x p j ω * exp (-(δ * (j * h))) - X ω * exp (-(δ * τ ω)))
        ∂cM b d| ≤ ∫ ω, X ω * ((1 - exp (-(δ * h))) + exp (-(δ * (J * h)))) ∂cM b d := by
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hIs.sub hIe).abs
        (hi.mul_const _) ?_)
      filter_upwards [hX0, hτ0] with ω g1 g2
      obtain ⟨g3, g4⟩ := hqprop ω g2
      have g5 : ∑ j ∈ range J, x p j ω * exp (-(δ * (j * h))) =
          if q p ω < J then X ω * exp (-(δ * (q p ω * h))) else 0 := by
        split_ifs with hc
        · rw [sum_eq_single_of_mem (q p ω) (mem_range.2 hc)]
          · simp [hx]
          · intro j _ hj
            simp [hx, Ne.symm hj]
        · refine sum_eq_zero fun j hj => ?_
          have : q p ω ≠ j := by have := mem_range.1 hj; omega
          simp [hx, this]
      rw [g5]
      have g6 : 0 ≤ 1 - exp (-(δ * h)) := by
        rw [sub_nonneg, exp_le_one_iff]; nlinarith
      split_ifs with hc
      · have g7 : exp (-(δ * τ ω)) ≤ exp (-(δ * (q p ω * h))) := by gcongr
        have g8 : exp (-(δ * (q p ω * h))) - exp (-(δ * τ ω)) ≤ 1 - exp (-(δ * h)) := by
          have g9 : exp (-(δ * (q p ω * h))) * exp (-(δ * h)) ≤ exp (-(δ * τ ω)) := by
            rw [← exp_add]
            gcongr
            nlinarith
          have g10 : exp (-(δ * (q p ω * h))) ≤ 1 := exp_le_one_iff.2 (by
            have : 0 ≤ (q p ω : ℝ) * h := by positivity
            nlinarith)
          nlinarith
        rw [← mul_sub, abs_mul, abs_of_nonneg g1, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (g8.trans (le_add_of_nonneg_right (exp_pos _).le)) g1
      · rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg g1 (exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_left g6)) g1
        have g11 : (J : ℝ) * h ≤ τ ω := by
          refine le_trans ?_ g3
          have : (J : ℝ) ≤ q p ω := by exact_mod_cast not_lt.1 hc
          gcongr
        gcongr
    rw [integral_mul_const] at e2
    calc _ ≤ K / δ * (EX * ((1 - exp (-(δ * h))) + exp (-(δ * (J * h))))) := by gcongr
      _ = K / δ * EX * (1 - exp (-(δ * h))) + K / δ * EX * exp (-(δ * (J * h))) := by ring
      _ ≤ ε := by linarith
  · have e0 : ∀ p j, 0 ≤ ∫ ω, x p j ω ∂cM b d := fun p j => integral_nonneg_of_ae (by
      filter_upwards [hX0] with ω g1
      exact Set.indicator_apply_nonneg fun _ => g1)
    have g6 : 0 ≤ 1 - exp (-(δ * h)) := by
      rw [sub_nonneg, exp_le_one_iff]; nlinarith
    have e1 : ∑ j ∈ range J, ∫ ω, x p j ω ∂cM b d ≤ EX := by
      rw [← integral_finsetSum _ fun j _ => hxi p j]
      refine integral_mono_ae (integrable_finsetSum _ fun j _ => hxi p j) hi ?_
      filter_upwards [hX0] with ω g1
      by_cases hc : q p ω < J
      · rw [sum_eq_single_of_mem (q p ω) (mem_range.2 hc)]
        · simp [hx]
        · intro j _ hj
          simp [hx, Ne.symm hj]
      · rw [sum_eq_zero fun j hj => ?_]
        · exact g1
        · have : q p ω ≠ j := by have := mem_range.1 hj; omega
          simp [hx, this]
    have e2 : ∫ ω, x' p J ω ∂cM b d ≤ EX := by
      refine integral_mono_ae (hxi' p J) hi ?_
      filter_upwards [hX0] with ω g1
      exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => g1
    have e3 : ∑ j ∈ range J, ((∫ ω, x p j ω ∂cM b d) * (K / δ) * exp (-(δ * (j * h))) -
        (∫ ω, x p j ω ∂cM b d) * (K / δ) * exp (-(δ * ((j + 1 : ℝ) * h)))) ≤
        K / δ * EX * (1 - exp (-(δ * h))) := by
      calc _ ≤ ∑ j ∈ range J, (∫ ω, x p j ω ∂cM b d) * (K / δ * (1 - exp (-(δ * h)))) := by
            refine sum_le_sum fun j _ => ?_
            have g7 : exp (-(δ * ((j + 1 : ℝ) * h))) = exp (-(δ * (j * h))) * exp (-(δ * h)) := by
              rw [← exp_add]; congr 1; ring
            have g8 : exp (-(δ * ((j : ℝ) * h))) ≤ 1 := exp_le_one_iff.2 (by
              have : 0 ≤ (j : ℝ) * h := by positivity
              nlinarith)
            rw [g7]
            have g9 : 0 ≤ (∫ ω, x p j ω ∂cM b d) * (K / δ) * (1 - exp (-(δ * h))) :=
              mul_nonneg (mul_nonneg (e0 p j) hκ.le) g6
            nlinarith [mul_le_mul_of_nonneg_left g8 g9]
        _ ≤ _ := by
            rw [← sum_mul]
            calc _ ≤ EX * (K / δ * (1 - exp (-(δ * h)))) :=
                  mul_le_mul_of_nonneg_right e1 (mul_nonneg hκ.le g6)
              _ = _ := by ring
    have e4 : (∫ ω, x' p J ω ∂cM b d) * (K / δ) * exp (-(δ * (J * h))) ≤
        K / δ * EX * exp (-(δ * (J * h))) := by
      rw [mul_comm (K / δ) EX]
      gcongr
    linarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hN : 0 < t ^ m * exp (δ * t) := by positivity
    obtain ⟨n, hn⟩ := seedSum_eq_le hT t
    have hjh : ∀ j : ℕ, t - j * h ≤ t := fun j => by
      have : 0 ≤ (j : ℝ) * h := by positivity
      linarith
    have hjh' : ∀ j : ℕ, t - (j + 1 : ℝ) * h ≤ t := fun j => by
      have : 0 ≤ ((j : ℝ) + 1) * h := by positivity
      linarith
    simp only [hn t le_rfl, hn _ (hjh _), hn _ (hjh' _)]
    simp only [← sum_div, ← sub_div, ← add_div]
    rw [abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ?_ hN.le
    simp only [← sum_sub_distrib]
    rw [sum_comm (s := range J), sum_comm (s := range J), ← sum_sub_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    set ω := η.2 k with hω
    have g1 := h4 k
    have g2 := h5 k
    rw [← hω] at g1 g2
    obtain ⟨g3, g4⟩ := hqprop ω g2
    by_cases hc : q p ω < J
    · have s1 : ∑ j ∈ range J, (if T k ≤ t - j * h then x p j ω else 0) =
          if T k ≤ t - q p ω * h then X ω else 0 := by
        rw [sum_eq_single_of_mem (q p ω) (mem_range.2 hc)]
        · simp [hx]
        · intro j _ hj
          simp [hx, Ne.symm hj]
      have s2 : ∑ j ∈ range J, ((if T k ≤ t - j * h then x p j ω else 0) -
          if T k ≤ t - (j + 1 : ℝ) * h then x p j ω else 0) =
          (if T k ≤ t - q p ω * h then X ω else 0) -
            if T k ≤ t - (q p ω + 1 : ℝ) * h then X ω else 0 := by
        rw [sum_eq_single_of_mem (q p ω) (mem_range.2 hc)]
        · simp [hx]
        · intro j _ hj
          simp [hx, Ne.symm hj]
      have s3 : x' p J ω = 0 := by simp [hx', not_le.2 hc]
      rw [s1, s2, s3]
      by_cases c3 : T k + τ ω ≤ t
      · have c1 : T k ≤ t - q p ω * h := by linarith
        have c4 : T k ≤ t := by linarith
        simp only [c1, c3, c4, ↓reduceIte, sub_self, abs_zero, add_zero, ite_self]
        split_ifs <;> simp [g1]
      · have c2 : ¬ T k ≤ t - (q p ω + 1 : ℝ) * h := by
          intro hcon
          exact c3 (by linarith)
        by_cases c1 : T k ≤ t - q p ω * h
        · simp [c1, c2, c3, abs_of_nonneg g1]
        · simp [c1, c2, c3]
    · have s1 : ∑ j ∈ range J, (if T k ≤ t - j * h then x p j ω else 0) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have : q p ω ≠ j := by have := mem_range.1 hj; omega
        simp [hx, this]
      have s2 : ∑ j ∈ range J, ((if T k ≤ t - j * h then x p j ω else 0) -
          if T k ≤ t - (j + 1 : ℝ) * h then x p j ω else 0) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have : q p ω ≠ j := by have := mem_range.1 hj; omega
        simp [hx, this]
      have s3 : x' p J ω = X ω := by simp [hx', not_lt.1 hc]
      rw [s1, s2, s3, sub_zero, zero_add]
      have g11 : (J : ℝ) * h ≤ τ ω := by
        refine le_trans ?_ g3
        have : (J : ℝ) ≤ q p ω := by exact_mod_cast not_lt.1 hc
        gcongr
      by_cases c3 : T k + τ ω ≤ t
      · have c1 : T k ≤ t - J * h := by linarith
        have c4 : T k ≤ t := by linarith
        simp [c1, c3, c4, abs_of_nonneg g1]
      · simp only [c3, ↓reduceIte, ite_self, abs_zero]
        split_ifs
        · exact g1
        · exact le_rfl

private lemma cY_le_succ {ω : Steps 1}
    (h : ∀ n, cY ω (n + 1) ≤ cY ω n + 1 ∧ cY ω n ≤ cY ω (n + 1) + 1) (i : ℕ) : cY ω i ≤ i + 1 := by
  induction i with
  | zero => simp [cY_zero]
  | succ i ih => have := (h i).1; omega

/-- A clone path is the sum of its first `I` holding intervals,
  up to an exponentially small error. -/
private lemma path_decomp {ω : Steps 1} (h1 : ∀ k, 0 ≤ (ω k).2)
    (h2 : Tendsto (cT b d ω) atTop atTop)
    {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : μ < μ')
    (h3 : ∀ n, exp (-(μ * cT b d ω n)) * cY ω n ≤ cBd b d μ ω) (I : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    |(cellCount (cloneRates b d) 1 1 ω a : ℝ) - ∑ i ∈ range I,
        ((if cT b d ω i ≤ a then (cY ω i : ℝ) else 0) -
          if cT b d ω (i + 1) ≤ a then (cY ω i : ℝ) else 0)| ≤
      exp (μ' * a) * (cBd b d μ ω * exp (-((μ' - μ) * cT b d ω I))) := by
  obtain ⟨n, hn1, hn2⟩ := exists_index b d h2 ha
  have hmono := cT_mono b d h1
  have hterm : ∀ i, ((if cT b d ω i ≤ a then (cY ω i : ℝ) else 0) -
      if cT b d ω (i + 1) ≤ a then (cY ω i : ℝ) else 0) = if i = n then (cY ω n : ℝ) else 0 := by
    intro i
    rcases lt_trichotomy i n with h | h | h
    · have c1 : cT b d ω i ≤ a := (hmono h.le).trans hn1
      have c2 : cT b d ω (i + 1) ≤ a := (hmono (by omega)).trans hn1
      simp [c1, c2, h.ne]
    · subst h
      simp [hn1, hn2]
    · have c1 : ¬ cT b d ω i ≤ a := not_le.2 (hn2.trans_le (hmono (by omega)))
      have c2 : ¬ cT b d ω (i + 1) ≤ a := not_le.2 (hn2.trans_le (hmono (by omega)))
      simp [c1, c2, h.ne']
  simp_rw [hterm]
  have hB := cBd_nonneg b d μ ω
  rw [sum_ite_eq', cellCount_eq b d h1 hn1 hn2]
  split_ifs with hc
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_zero, abs_of_nonneg (by positivity)]
    have h4 : cT b d ω I ≤ a := (hmono (by simpa using hc)).trans hn1
    have h5 := h3 n
    have h6 : (cY ω n : ℝ) ≤ exp (μ * cT b d ω n) * cBd b d μ ω := by
      calc (cY ω n : ℝ) = exp (μ * cT b d ω n) * (exp (-(μ * cT b d ω n)) * cY ω n) := by
            rw [← mul_assoc, ← exp_add]; simp
        _ ≤ _ := by gcongr
    refine h6.trans ?_
    have h7 : exp (μ * cT b d ω n) ≤ exp (μ' * a) * exp (-((μ' - μ) * cT b d ω I)) := by
      rw [← exp_add]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hn1 hμ.le,
        mul_le_mul_of_nonneg_left h4 (sub_pos.2 hμ').le]
    calc _ ≤ exp (μ' * a) * exp (-((μ' - μ) * cT b d ω I)) * cBd b d μ ω := by gcongr
      _ = _ := by ring

/-- The almost sure limit of the seeded population when the net growth rate `b - d` of the clones is
below the growth rate `δ` of the source. -/
private lemma ae_subcritical {δ : ℝ} (hδ : 0 < δ) (hlt : (b : ℝ) - d < δ) :
    ∀ᵐ η ∂seedInputMeasure b d, ∀ K : ℝ, 0 < K → ∀ m : ℕ,
      Tendsto (fun t => seedSum (seedTime (src K δ m) η.1) t (fun k =>
        (cellCount (cloneRates b d) 1 1 (η.2 k) (t - seedTime (src K δ m) η.1 k) : ℝ)) /
          (t ^ m * exp (δ * t))) atTop (𝓝 (K / (δ - (b - d)))) := by
  obtain ⟨μ, hμ1, hμ2⟩ := exists_between (max_lt hδ hlt)
  have hμ0 : 0 < μ := (le_max_left _ _).trans_lt hμ1
  have hμl : (b : ℝ) - d ≤ μ := (le_max_right _ _).trans hμ1.le
  obtain ⟨μ', hμ'1, hμ'2⟩ := exists_between hμ2
  have hYi : ∀ i, Integrable (fun ω => (cY ω i : ℝ)) (cM b d) := fun i => by
    refine (integrable_const ((i : ℝ) + 1)).mono'
      (measurable_from_nat.comp (measurable_cY i)).aestronglyMeasurable ?_
    filter_upwards [ae_cY_step b d] with ω h
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast cY_le_succ h i
  have hT0 : ∀ i, ∀ᵐ ω ∂cM b d, 0 ≤ cT b d ω i := fun i => by
    filter_upwards [ae_clock b d] with ω h
    rw [← cT_zero b d ω]
    exact cT_mono b d h (Nat.zero_le i)
  have hYm : ∀ i, Measurable fun ω => (cY ω i : ℝ) := fun i =>
    measurable_from_nat.comp (measurable_cY i)
  have hY0 : ∀ i, ∀ᵐ ω ∂cM b d, (0 : ℝ) ≤ (cY ω i : ℝ) := fun i =>
    ae_of_all _ fun ω => by positivity
  have d1 := ae_all_iff.2 fun i =>
    ae_delay hδ (hYm i) (measurable_cT b d i) (hY0 i) (hT0 i) (hYi i)
  have d2 := ae_all_iff.2 fun i =>
    ae_delay hδ (hYm i) (measurable_cT b d (i + 1)) (hY0 i) (hT0 (i + 1)) (hYi i)
  set R : ℕ → Steps 1 → ℝ := fun I ω => cBd b d μ ω * exp (-((μ' - μ) * cT b d ω I)) with hR
  have hRm : ∀ I, Measurable (R I) := fun I => by
    have := measurable_cBd b d μ
    have := measurable_cT b d I
    fun_prop
  have hRle : ∀ I, ∀ᵐ ω ∂cM b d, ‖R I ω‖ ≤ cBd b d μ ω := fun I => by
    filter_upwards [hT0 I] with ω h
    have hB := cBd_nonneg b d μ ω
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hB (exp_le_one_iff.2 (by nlinarith))
  have hRi : ∀ I, Integrable (R I) (cM b d) := fun I =>
    (integrable_cBd hμ0 hμl).mono' (hRm I).aestronglyMeasurable (hRle I)
  have hR0 : Tendsto (fun I => ∫ ω, R I ω ∂cM b d) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := cM b d) (F := R) (f := fun _ => 0)
      (cBd b d μ) (fun I => (hRm I).aestronglyMeasurable) (integrable_cBd hμ0 hμl) hRle ?_
    · simpa using h
    · filter_upwards [ae_cT_tendsto b d] with ω h
      have := (tendsto_exp_neg_atTop_nhds_zero.comp
        (h.const_mul_atTop (sub_pos.2 hμ'1))).const_mul (cBd b d μ ω)
      simpa [Function.comp_def] using this
  have d3 := ae_all_iff.2 fun I => ae_avg_clone b d (hRm I) (hRi I)
  filter_upwards [d1, d2, d3, ae_avg_gap b d, ae_forall_clone b d (ae_clock b d),
    ae_forall_clone b d (ae_cT_tendsto b d), ae_forall_clone b d (ae_le_cBd hμ0 hμl)]
    with η d1 d2 d3 h3 h4 h5 h6 K hK m
  set T := seedTime (src K δ m) η.1 with hTdef
  have hs : Seeds (src K δ m) η.1 T := seeds_src hK hδ m h3.2
  have hT : Tendsto T atTop atTop := seedTime_tendsto hK hδ m h3.2 h3.1
  set B : ℕ → ℝ := fun i => ∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) ∂cM b d with hB
  have hB0 : B 0 = 1 := by simp [hB, cY_zero, cT_zero]
  have hdl : 0 < δ - (b - d) := sub_pos.2 hlt
  have hlimB : Tendsto (fun I => K / (δ - (b - d)) * (1 - B I)) atTop
      (𝓝 (K / (δ - (b - d)))) := by
    simpa using ((tendsto_integral_disc hδ hlt).const_sub 1).const_mul (K / (δ - (b - d)))
  refine tendsto_of_approx fun ε hε => ?_
  have hδμ : 0 < δ - μ' := sub_pos.2 hμ'2
  have hR1 : Tendsto (fun I => (∫ ω, R I ω ∂cM b d) * (K / (δ - μ'))) atTop (𝓝 0) := by
    simpa using hR0.mul_const (K / (δ - μ'))
  obtain ⟨I, hI1, hI2⟩ := ((hR1.eventually_le_const hε).and
    (Metric.tendsto_nhds.1 hlimB ε hε)).exists
  have hu : Tendsto (fun t => ∑ i ∈ range I,
      (seedSum T t (fun k => if T k + cT b d (η.2 k) i ≤ t then (cY (η.2 k) i : ℝ) else 0) /
          (t ^ m * exp (δ * t)) -
        seedSum T t (fun k => if T k + cT b d (η.2 k) (i + 1) ≤ t then (cY (η.2 k) i : ℝ) else 0) /
          (t ^ m * exp (δ * t)))) atTop _ :=
    tendsto_finsetSum (range I) fun i _ => (d1 i K hK m).sub (d2 i K hK m)
  have hv := tendsto_seedSum_exp (hμ0.trans hμ'1).le hμ'2 h3.1 hs hT (d3 I)
  refine ⟨_, _, _, _, hu, hv, ?_, hI1, ?_⟩
  · have hval : ∑ i ∈ range I, (K / δ * ∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) ∂cM b d -
        K / δ * ∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω (i + 1))) ∂cM b d) =
        K / (δ - (b - d)) * (1 - B I) := by
      rw [← hB0, ← sum_range_sub', mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have h7 := (integral_occupation hδ hlt i).2.2
      change K / δ * _ - K / δ * _ = K / (δ - (b - d)) *
        (∫ ω, (cY ω i : ℝ) * exp (-(δ * cT b d ω i)) ∂cM b d -
          ∫ ω, (cY ω (i + 1) : ℝ) * exp (-(δ * cT b d ω (i + 1))) ∂cM b d)
      rw [← mul_sub, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hδ.ne' hdl.ne']
      linear_combination K * h7
    rw [hval]
    exact (le_of_lt (by rwa [Real.dist_eq] at hI2))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hN : 0 < t ^ m * exp (δ * t) := by positivity
    simp only [← sub_div, ← sum_div]
    rw [abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ?_ hN.le
    simp only [← seedSum_sub hT]
    rw [← seedSum_sum hT, ← seedSum_sub hT]
    obtain ⟨n, hn⟩ := seedSum_eq_le hT t
    rw [hn t le_rfl, hn t le_rfl]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    by_cases h8 : T k ≤ t
    · simp only [h8, ↓reduceIte]
      have h9 := path_decomp (h4 k) (h5 k) hμ0 hμ'1 (h6 k) I (a := t - T k) (by linarith)
      refine le_trans (le_of_eq ?_) h9
      simp only [le_sub_iff_add_le, add_comm]
    · simp [h8]

end

/-! ### The Laplace functional of the seeds -/

section

private instance isProbabilityMeasure_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos

/-- If `G' = (1 - g) G`, then `g G` averaged over one exponential gap from `x` is `G x`. -/
private lemma renewal_step {g G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hd : ∀ x, HasDerivAt G ((1 - g x) * G x) x) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (g (x + y) * G (x + y)) ∂expMeasure 1 = ENNReal.ofReal (G x) := by
  have hF : ∀ y, HasDerivAt (fun y => -(exp (-y) * G (x + y)))
      (exp (-y) * (g (x + y) * G (x + y))) y := by
    intro y
    have h1 := (hd (x + y)).comp_const_add x y
    convert (((hasDerivAt_neg y).exp.mul h1).neg) using 1
    ring
  have hlim : Tendsto (fun y => -(exp (-y) * G (x + y))) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact Tendsto.neg (squeeze_zero (fun y => mul_nonneg (exp_pos _).le (hG0 _))
      (fun y => mul_le_of_le_one_right (exp_pos _).le (hG1 _)) tendsto_exp_neg_atTop_nhds_zero)
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun y _ => hF y)
    (fun y _ => mul_nonneg (exp_pos _).le (mul_nonneg (hg0 _) (hG0 _))) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => hF y) hint hlim
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_expMeasure_iff one_pos).2 (by simpa using hint))
    (ae_of_all _ fun y => mul_nonneg (hg0 _) (hG0 _))]
  congr 1
  rw [integral_expMeasure_eq_setIntegral one_pos]
  simp only [one_mul]
  rw [hval]
  simp

private lemma renewal_iterate {g G : ℝ → ℝ} (hgm : Measurable g) (hGc : Continuous G)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hd : ∀ x, HasDerivAt G ((1 - g x) * G x) x) (n : ℕ) : ∀ x : ℝ,
    ∫⁻ e, ENNReal.ofReal ((∏ k ∈ range n, g (x + ∑ i ∈ range (k + 1), e i)) *
      G (x + ∑ i ∈ range n, e i)) ∂gapM = ENNReal.ofReal (G x) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    have hm : Measurable fun p : ℝ × (ℕ → ℝ) => ENNReal.ofReal (g (x + p.1) *
        ((∏ k ∈ range n, g (x + p.1 + ∑ i ∈ range (k + 1), p.2 i)) *
          G (x + p.1 + ∑ i ∈ range n, p.2 i))) := by
      have h1 : ∀ n : ℕ, Measurable fun p : ℝ × (ℕ → ℝ) => x + p.1 + ∑ i ∈ range n, p.2 i :=
        fun n => by fun_prop
      have h2 : Measurable fun p : ℝ × (ℕ → ℝ) => ∏ k ∈ range n,
          g (x + p.1 + ∑ i ∈ range (k + 1), p.2 i) :=
        Finset.measurable_fun_prod _ fun k _ => hgm.comp (h1 (k + 1))
      have h3 := hGc.measurable.comp (h1 n)
      exact ((hgm.comp (by fun_prop)).mul (h2.mul h3)).ennreal_ofReal
    have hpt : ∀ e : ℕ → ℝ, ENNReal.ofReal ((∏ k ∈ range (n + 1),
        g (x + ∑ i ∈ range (k + 1), e i)) * G (x + ∑ i ∈ range (n + 1), e i)) =
        (fun p : ℝ × (ℕ → ℝ) => ENNReal.ofReal (g (x + p.1) *
        ((∏ k ∈ range n, g (x + p.1 + ∑ i ∈ range (k + 1), p.2 i)) *
          G (x + p.1 + ∑ i ∈ range n, p.2 i)))) (e 0, seqTail e) := by
      intro e
      have h4 : ∀ k : ℕ, ∑ i ∈ range (k + 1), e i = e 0 + ∑ i ∈ range k, seqTail e i := by
        intro k
        rw [sum_range_succ', add_comm]
        rfl
      simp only [prod_range_succ' _ n, h4, add_assoc]
      simp only [range_zero, sum_empty, add_zero]
      congr 1
      ring
    have hmt : Measurable (seqTail : (ℕ → ℝ) → ℕ → ℝ) :=
      Measurable.of_eval fun n => measurable_pi_apply (n + 1)
    rw [lintegral_congr hpt, ← lintegral_map hm ((measurable_pi_apply 0).prodMk hmt),
      infinitePi_map_head_tail, lintegral_prod _ hm.aemeasurable]
    calc _ = ∫⁻ y, ENNReal.ofReal (g (x + y) * G (x + y)) ∂expMeasure 1 := by
          refine lintegral_congr fun y => ?_
          simp_rw [ENNReal.ofReal_mul (hg0 (x + y))]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih (x + y)]
      _ = _ := renewal_step hG0 hG1 hg0 hd x

/-- The mean of `∏ g(S k)` over the first `n` arrival times tends to `G 0`, where `G' =
  (1 - g) G` and
`G` tends to `1` at infinity. -/
private lemma tendsto_integral_prod {g G : ℝ → ℝ} (hgm : Measurable g) (hGc : Continuous G)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hd : ∀ x, HasDerivAt G ((1 - g x) * G x) x)
    (hlim : Tendsto G atTop (𝓝 1)) :
    Tendsto (fun n => ∫ e, ∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i) ∂gapM) atTop
      (𝓝 (G 0)) := by
  have hpm : ∀ n, Measurable fun e : ℕ → ℝ => ∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i) :=
    fun n => Finset.measurable_fun_prod _ fun k _ => hgm.comp (by fun_prop)
  have hp0 : ∀ n (e : ℕ → ℝ), 0 ≤ ∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i) :=
    fun n e => prod_nonneg fun _ _ => hg0 _
  have hp1 : ∀ n (e : ℕ → ℝ), ∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i) ≤ 1 :=
    fun n e => prod_le_one₀ (fun _ _ => hg0 _) fun _ _ => hg1 _
  have hGm : ∀ n, Measurable fun e : ℕ → ℝ => G (∑ i ∈ range n, e i) :=
    fun n => hGc.measurable.comp (by fun_prop)
  have hbd : ∀ {f : (ℕ → ℝ) → ℝ}, Measurable f → (∀ e, 0 ≤ f e) → (∀ e, f e ≤ 1) →
      Integrable f gapM := fun hf h0 h1 =>
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun e => by
      rw [Real.norm_of_nonneg (h0 e)]; exact h1 e)
  have h1 : ∀ n, ∫ e, (∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i)) *
      G (∑ i ∈ range n, e i) ∂gapM = G 0 := by
    intro n
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun e => mul_nonneg (hp0 n e) (hG0 _))
      ((hpm n).mul (hGm n)).aestronglyMeasurable]
    have := renewal_iterate hgm hGc hG0 hG1 hg0 hd n 0
    simp only [zero_add] at this
    rw [this, ENNReal.toReal_ofReal (hG0 0)]
  have hsum : ∀ᵐ e ∂gapM, Tendsto (fun n => ∑ i ∈ range n, e i) atTop atTop := by
    have h := ae_avg_infinitePi (expMeasure 1) measurable_id (integrable_id_expMeasure one_pos)
    simp only [id, integral_id_expMeasure one_pos, inv_one] at h
    filter_upwards [h] with e he
    have h2 := Tendsto.pos_mul_atTop one_pos he (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 : Tendsto (fun n => ∫ e, (1 - G (∑ i ∈ range n, e i)) ∂gapM) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := gapM)
      (F := fun n e => 1 - G (∑ i ∈ range n, e i)) (f := fun _ => 0) (fun _ => 1)
      (fun n => (measurable_const.sub (hGm n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun e => by
        rw [Real.norm_of_nonneg (sub_nonneg.2 (hG1 _))]
        linarith [hG0 (∑ i ∈ range n, e i)]) ?_
    · simpa using this
    · filter_upwards [hsum] with e he
      simpa using (hlim.comp he).const_sub 1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2
  have hi1 := hbd (hpm n) (hp0 n) (hp1 n)
  have hi2 := hbd ((hpm n).mul (hGm n)) (fun e => mul_nonneg (hp0 n e) (hG0 _))
    (fun e => (mul_le_of_le_one_left (hG0 _) (hp1 n e)).trans (hG1 _))
  rw [Real.dist_eq, ← h1 n]
  rw [← integral_sub (f := fun e : ℕ → ℝ => ∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i))
    (g := fun e : ℕ → ℝ => (∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i)) *
      G (∑ i ∈ range n, e i)) hi1 hi2]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi1.sub hi2).abs
    (hbd (measurable_const.sub (hGm n)) (fun e => sub_nonneg.2 (hG1 _))
      (fun e => sub_le_self _ (hG0 _))) fun e => ?_)
  rw [← mul_one_sub, abs_mul, abs_of_nonneg (hp0 n e), abs_of_nonneg (sub_nonneg.2 (hG1 _))]
  exact mul_le_of_le_one_left (sub_nonneg.2 (hG1 _)) (hp1 n e)

end

/-! ### Clones that grow faster than the source -/

section

variable {b d : ℝ≥0}

/-- The inverse of the integrated source: the first time `t ≥ 0` with `s ≤ ∫_0^t src N δ m`. -/
private noncomputable def invL (N δ : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ s ≤ ∫ u in (0)..t, src N δ m u}

section Inv

variable {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) (m : ℕ)
include hN hδ

private lemma invL_spec {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ invL N δ m s ∧ ∫ u in (0)..invL N δ m s, src N δ m u = s := by
  obtain ⟨τ, hτ, h⟩ := exists_src_eq hN hδ m hs
  have hset : {t | 0 ≤ t ∧ s ≤ ∫ u in (0)..t, src N δ m u} = Set.Ici τ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [← h]
    constructor
    · rintro ⟨h1, h2⟩
      exact ((src_strictMonoOn (δ := δ) hN m).le_iff_le hτ h1).1 h2
    · exact fun h1 => ⟨hτ.trans h1,
        ((src_strictMonoOn (δ := δ) hN m).le_iff_le hτ (hτ.trans h1)).2 h1⟩
  rw [invL, hset, csInf_Ici]
  exact ⟨hτ, h⟩

private lemma invL_mono : Monotone (invL N δ m) := by
  intro s s' h
  refine csInf_le_csInf ⟨0, fun t ht => ht.1⟩ ?_ fun t ht => ⟨ht.1, h.trans ht.2⟩
  obtain ⟨t, h1, h2⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((src_tendsto_atTop hN hδ m).eventually_ge_atTop s')).exists
  exact ⟨t, h1, h2⟩

omit hN hδ in
private lemma invL_nonneg (s : ℝ) : 0 ≤ invL N δ m s := Real.sInf_nonneg fun _ h => h.1

private lemma invL_src {τ : ℝ} (hτ : 0 ≤ τ) : invL N δ m (∫ u in (0)..τ, src N δ m u) = τ := by
  have h0 : 0 ≤ ∫ u in (0)..τ, src N δ m u := by
    have := (src_strictMonoOn (δ := δ) hN m).monotoneOn (Set.mem_Ici.2 le_rfl) hτ hτ
    simpa using this
  obtain ⟨h1, h2⟩ := invL_spec hN hδ m h0
  exact (src_strictMonoOn (δ := δ) hN m).injOn h1 hτ h2

private lemma continuous_invL : Continuous (invL N δ m) := by
  have h : Continuous fun s => (⟨invL N δ m s, invL_nonneg m s⟩ : Set.Ici (0 : ℝ)) :=
    Monotone.continuous_of_surjective (fun s s' h => invL_mono hN hδ m h) fun τ =>
      ⟨∫ u in (0)..(τ : ℝ), src N δ m u, Subtype.ext (invL_src hN hδ m τ.2)⟩
  exact continuous_subtype_val.comp h

omit hN hδ in
private lemma seedTime_eq_invL {v : ℝ} (hv : 0 < v) (e : ℕ → ℝ) (k : ℕ) :
    seedTime (src (N * v) δ m) e k = invL N δ m ((∑ i ∈ range (k + 1), e i) / v) := by
  unfold seedTime invL
  congr 1
  ext t
  have h1 : ∫ s in (0)..t, src (N * v) δ m s = v * ∫ s in (0)..t, src N δ m s := by
    rw [integral_src, integral_src]; ring
  simp only [Set.mem_ofPred_eq, h1, div_le_iff₀' hv, PoissonProcess.arrivalTime]

end Inv

/-- The limit amplitude `∑ e^{-(b - d) T k} W k` of the seeded population when the clones grow
  faster
than the source, as a function of the parent amplitude and the seeding randomness. -/
private noncomputable def ampl (b d : ℝ≥0) (N δ : ℝ) (m : ℕ) (q : ℝ × SeedInput) : ℝ :=
  limUnder atTop fun n => ∑ k ∈ range n,
    exp (-(((b : ℝ) - d) * invL N δ m ((∑ i ∈ range (k + 1), q.2.1 i) / q.1))) * cW b d (q.2.2 k)

section Super

variable {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) (m : ℕ)

private lemma measurable_partial (hN : 0 < N) (hδ : 0 < δ) (n : ℕ) :
    Measurable fun q : ℝ × SeedInput => ∑ k ∈ range n,
      exp (-(((b : ℝ) - d) * invL N δ m ((∑ i ∈ range (k + 1), q.2.1 i) / q.1))) *
        cW b d (q.2.2 k) := by
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have h1 : Measurable fun q : ℝ × SeedInput => (∑ i ∈ range (k + 1), q.2.1 i) / q.1 := by
    fun_prop
  have h2 := (continuous_invL hN hδ m).measurable.comp h1
  have h3 : Measurable fun q : ℝ × SeedInput => cW b d (q.2.2 k) :=
    (measurable_cW b d).comp ((measurable_pi_apply k).comp measurable_snd.snd)
  exact ((h2.const_mul _).neg.exp).mul h3

private lemma measurable_ampl (hN : 0 < N) (hδ : 0 < δ) : Measurable (ampl b d N δ m) :=
  (StronglyMeasurable.limUnder fun n =>
    (measurable_partial (b := b) (d := d) m hN hδ n).stronglyMeasurable).measurable

/-- The almost sure limit of the seeded population, for every parent amplitude `v > 0`, when the net
growth rate `b - d` of the clones is above the growth rate `δ` of the source. -/
private lemma ae_supercritical (hN : 0 < N) (hδ : 0 < δ) (hl : δ < (b : ℝ) - d) :
    ∀ᵐ η ∂seedInputMeasure b d, ∀ v : ℝ, 0 < v →
      Tendsto (fun t => seedSum (seedTime (src (N * v) δ m) η.1) t (fun k =>
        (cellCount (cloneRates b d) 1 1 (η.2 k) (t - seedTime (src (N * v) δ m) η.1 k) : ℝ)) /
          exp (((b : ℝ) - d) * t)) atTop (𝓝 (ampl b d N δ m (v, η))) ∧
      Tendsto (fun n => ∑ k ∈ range n,
        exp (-(((b : ℝ) - d) * invL N δ m ((∑ i ∈ range (k + 1), η.1 i) / v))) *
          cW b d (η.2 k)) atTop (𝓝 (ampl b d N δ m (v, η))) ∧
      0 < ampl b d N δ m (v, η) := by
  have hL : 0 < (b : ℝ) - d := hδ.trans hl
  filter_upwards [ae_avg_clone b d (measurable_cBd b d _) (integrable_cBd hL le_rfl),
    ae_avg_clone b d (measurable_cW b d) (integrable_cW hL), ae_avg_gap b d,
    ae_forall_clone b d (ae_clock b d), ae_forall_clone b d (ae_cT_tendsto b d),
    ae_forall_clone b d (ae_cY_step b d), ae_forall_clone b d (ae_le_cBd hL le_rfl),
    ae_forall_clone b d (ae_tendsto_cW hL), ae_forall_clone b d (ae_cW_nonneg hL),
    ae_forall_clone b d (ae_cW_le hL)] with η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 v hv
  have hK : 0 < N * v := mul_pos hN hv
  have hs := seeds_src hK hδ m h3.2
  have hT := seedTime_tendsto hK hδ m h3.2 h3.1
  obtain ⟨hsm, hlim⟩ := tendsto_supercritical hδ hl h3.1 hs hT hK
    (y := fun k a => (cellCount (cloneRates b d) 1 1 (η.2 k) a : ℝ)) (W := fun k => cW b d (η.2 k))
    h1 (fun k a => by positivity)
    (fun k a ha => path_le hL.le (h4 k) (h5 k) (h7 k) ha)
    (fun k => path_tendsto hL (h4 k) (h5 k) (h6 k) (h8 k))
  have hsW : Summable fun k => exp (-(((b : ℝ) - d) * seedTime (src (N * v) δ m) η.1 k)) *
      cW b d (η.2 k) :=
    hsm.of_nonneg_of_le (fun k => mul_nonneg (exp_pos _).le (h9 k)) fun k =>
      mul_le_mul_of_nonneg_left (h10 k) (exp_pos _).le
  have hp := hsW.hasSum.tendsto_sum_nat
  simp only [seedTime_eq_invL m hv] at hp hsW
  have ha : ampl b d N δ m (v, η) = ∑' k, exp (-(((b : ℝ) - d) *
      invL N δ m ((∑ i ∈ range (k + 1), η.1 i) / v))) * cW b d (η.2 k) := hp.limUnder_eq
  refine ⟨?_, by rw [ha]; exact hp, ?_⟩
  · rw [ha]
    simp only [seedTime_eq_invL m hv] at hlim ⊢
    exact hlim
  · rw [ha]
    rw [integral_cW hL] at h2
    obtain ⟨k, hk⟩ : ∃ k, 0 < cW b d (η.2 k) := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have h11 : ∀ k, cW b d (η.2 k) = 0 := fun k => le_antisymm (hcon k) (h9 k)
      have h12 : Tendsto (fun n : ℕ => (∑ i ∈ range n, cW b d (η.2 i)) / (n : ℝ)) atTop (𝓝 0) := by
        simp [h11]
      exact zero_ne_one (tendsto_nhds_unique h12 h2)
    exact hsW.tsum_pos (fun k => mul_nonneg (exp_pos _).le (h9 k)) k
      (mul_pos (exp_pos _) hk)

/-- The integrand of the exponent of the Laplace transform of `ampl`. -/
private noncomputable def expo (b d : ℝ≥0) (N δ : ℝ) (m : ℕ) (θ τ : ℝ) : ℝ :=
  ((b : ℝ) - d) * (θ * exp (-(((b : ℝ) - d) * τ))) /
    (((b : ℝ) - d) + b * (θ * exp (-(((b : ℝ) - d) * τ)))) * src N δ m τ

private lemma integral_exp_ampl (hN : 0 < N) (hδ : 0 < δ) (hl : δ < (b : ℝ) - d) {θ : ℝ}
    (hθ : 0 ≤ θ)
    {v : ℝ} (hv : 0 < v) :
    ∫ η, exp (-(θ * ampl b d N δ m (v, η))) ∂seedInputMeasure b d =
      exp (-(v * ∫ τ in Set.Ioi 0, expo b d N δ m θ τ)) := by
  have hL : 0 < (b : ℝ) - d := hδ.trans hl
  obtain ⟨l, hle⟩ : ∃ l : ℝ, l = (b : ℝ) - d := ⟨_, rfl⟩
  have hb0 : (0 : ℝ) ≤ b := b.2
  have hlb : l ≤ b := by rw [hle]; simp
  -- one minus the Laplace transform of a clone
  set φ : ℝ → ℝ := fun y => l * y / (l + b * y) with hφ
  have hl0 : 0 < l := by rw [hle]; exact hL
  have hden : ∀ y, 0 ≤ y → 0 < l + b * y := fun y hy => by positivity
  have hφ0 : ∀ y, 0 ≤ y → 0 ≤ φ y := fun y hy => div_nonneg (by positivity) (hden y hy).le
  have hφ1 : ∀ y, 0 ≤ y → φ y ≤ 1 := fun y hy => by
    rw [hφ, div_le_one (hden y hy)]
    have := mul_le_mul_of_nonneg_right hlb hy
    linarith
  set c : ℝ → ℝ := fun s => θ * exp (-(l * invL N δ m (s / v))) with hc
  have hc0 : ∀ s, 0 ≤ c s := fun s => by positivity
  have hcc : Continuous c := by
    have := (continuous_invL hN hδ m).comp (continuous_id.div_const v)
    exact continuous_const.mul ((continuous_const.mul this).neg.rexp)
  set g : ℝ → ℝ := fun s => 1 - φ (c s) with hg
  have hgc : Continuous fun s => φ (c s) :=
    (continuous_const.mul hcc).div (continuous_const.add (continuous_const.mul hcc))
      fun s => (hden _ (hc0 s)).ne'
  have hg0 : ∀ s, 0 ≤ g s := fun s => sub_nonneg.2 (hφ1 _ (hc0 s))
  have hg1 : ∀ s, g s ≤ 1 := fun s => sub_le_self _ (hφ0 _ (hc0 s))
  -- finite products
  have hprod : ∀ n, ∫ η, exp (-(θ * ∑ k ∈ range n,
      exp (-(l * invL N δ m ((∑ i ∈ range (k + 1), η.1 i) / v))) * cW b d (η.2 k)))
      ∂seedInputMeasure b d = ∫ e, ∏ k ∈ range n, g (∑ i ∈ range (k + 1), e i) ∂gapM := by
    intro n
    have hm := measurable_partial (b := b) (d := d) m hN hδ n
    rw [← hle] at hm
    have hm' : Measurable fun η : SeedInput => exp (-(θ * ∑ k ∈ range n,
        exp (-(l * invL N δ m ((∑ i ∈ range (k + 1), η.1 i) / v))) * cW b d (η.2 k))) :=
      ((hm.comp (measurable_const.prodMk measurable_id)).const_mul θ).neg.exp
    have hint : Integrable (fun η : SeedInput => exp (-(θ * ∑ k ∈ range n,
        exp (-(l * invL N δ m ((∑ i ∈ range (k + 1), η.1 i) / v))) * cW b d (η.2 k))))
        (seedInputMeasure b d) := by
      refine (integrable_const (1 : ℝ)).mono' hm'.aestronglyMeasurable ?_
      filter_upwards [ae_forall_clone b d (ae_cW_nonneg hL)] with η h
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hθ (sum_nonneg fun k _ => mul_nonneg (exp_pos _).le (h k))
    have hsplit : seedInputMeasure b d = (gapM).prod (Measure.infinitePi fun _ : ℕ => cM b d) := rfl
    rw [hsplit] at hint ⊢
    rw [integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    have hpt : ∀ Y : ℕ → Steps 1, exp (-(θ * ∑ k ∈ range n,
        exp (-(l * invL N δ m ((∑ i ∈ range (k + 1), e i) / v))) * cW b d (Y k))) =
        ∏ k : Fin n, exp (-(c (∑ i ∈ range ((k : ℕ) + 1), e i) * cW b d (Y k))) := by
      intro Y
      rw [mul_sum, ← sum_neg_distrib, exp_sum, ← Fin.prod_univ_eq_prod_range
        (fun k => exp (-(θ * (exp (-(l * invL N δ m ((∑ i ∈ range (k + 1), e i) / v))) *
          cW b d (Y k))))) n]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [hc, mul_assoc]
    dsimp only
    simp_rw [hpt]
    have hind : iIndepFun (fun (k : Fin n) (Y : ℕ → Steps 1) =>
        exp (-(c (∑ i ∈ range ((k : ℕ) + 1), e i) * cW b d (Y k))))
        (Measure.infinitePi fun _ : ℕ => cM b d) :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => cM b d)
        (X := fun k ω => exp (-(c (∑ i ∈ range (k + 1), e i) * cW b d ω)))
        fun k => ((measurable_cW b d).const_mul _).neg.exp).precomp Fin.val_injective
    rw [hind.integral_fun_prod_eq_prod_integral fun k =>
      ((((measurable_cW b d).comp (measurable_pi_apply (k : ℕ))).const_mul
        _).neg.exp).aestronglyMeasurable, ← Fin.prod_univ_eq_prod_range
        (fun k => g (∑ i ∈ range (k + 1), e i)) n]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hmap : (Measure.infinitePi fun _ : ℕ => cM b d).map (fun ω => ω (k : ℕ)) = cM b d :=
      Measure.infinitePi_map_eval _ (k : ℕ)
    have h1 := integral_exp_cW hL (hc0 (∑ i ∈ range ((k : ℕ) + 1), e i))
    rw [← hle] at h1
    rw [← hmap, integral_map (measurable_pi_apply (k : ℕ)).aemeasurable
      (((measurable_cW b d).const_mul _).neg.exp).aestronglyMeasurable] at h1
    exact h1
  -- the exponent
  set ψ : ℝ → ℝ := fun s => φ (c s) with hψ
  set Λ : ℝ → ℝ := fun t => ∫ s in (0)..t, src (N * v) δ m s with hΛ
  have hK : 0 < N * v := mul_pos hN hv
  have hΛv : ∀ t, Λ t / v = ∫ s in (0)..t, src N δ m s := fun t => by
    simp only [hΛ]
    rw [integral_src, integral_src]
    field_simp
  have hsub : ∀ t, 0 ≤ t → ∫ s in (0)..Λ t, ψ s = v * ∫ τ in (0)..t, expo b d N δ m θ τ := by
    intro t ht
    have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := t) (f := Λ)
      (f' := src (N * v) δ m) (g := ψ)
      (fun x _ => intervalIntegral.integral_hasDerivAt_right
        ((continuous_src _ _ _).intervalIntegrable _ _)
        ((continuous_src _ _ _).stronglyMeasurableAtFilter _ _)
        (continuous_src _ _ _).continuousAt) (continuous_src _ _ _).continuousOn hgc
    have h2 : Λ 0 = 0 := by simp [hΛ]
    rw [h2] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le ht] at hτ
    simp only [Function.comp, hψ, hφ, hc, hΛv, invL_src hN hδ m hτ.1]
    simp only [expo, src, ← hle]
    ring
  have hexpo0 : ∀ τ, 0 < τ → 0 ≤ expo b d N δ m θ τ := fun τ hτ => by
    unfold expo src
    rw [← hle]
    have : 0 ≤ θ * exp (-(l * τ)) := by positivity
    have := hden _ this
    positivity
  have hexpoI : IntegrableOn (expo b d N δ m θ) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ => s ^ (((m : ℝ) + 1) - 1) * exp (-((l - δ) * s)))
        (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (sub_pos.2 (by rw [hle]; exact hl))
    refine (h1.const_mul (N * θ)).mono' ?_ ?_
    · have : Continuous fun τ => θ * exp (-(l * τ)) := by fun_prop
      refine Continuous.aestronglyMeasurable ?_
      unfold expo
      rw [← hle]
      exact ((continuous_const.mul this).div (continuous_const.add (continuous_const.mul this))
        fun τ => (hden _ (by positivity)).ne').mul (continuous_src _ _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 < τ := hτ
      rw [Real.norm_of_nonneg (hexpo0 τ hτ0)]
      unfold expo
      rw [← hle]
      have hy : 0 ≤ θ * exp (-(l * τ)) := by positivity
      have h2 : l * (θ * exp (-(l * τ))) / (l + b * (θ * exp (-(l * τ)))) ≤
          θ * exp (-(l * τ)) := by
        rw [div_le_iff₀ (hden _ hy)]
        nlinarith [mul_nonneg hb0 (mul_nonneg hy hy)]
      calc _ ≤ θ * exp (-(l * τ)) * src N δ m τ :=
            mul_le_mul_of_nonneg_right h2 (by unfold src; positivity)
        _ = _ := by
            simp only [src, add_sub_cancel_right, rpow_natCast]
            rw [show -((l - δ) * τ) = -(l * τ) + δ * τ by ring, exp_add]
            ring
  set C : ℝ := v * ∫ τ in Set.Ioi 0, expo b d N δ m θ τ with hC
  have hΛt : Tendsto Λ atTop atTop := src_tendsto_atTop hK hδ m
  have hψi : ∀ a b, IntervalIntegrable ψ volume a b := fun a b => hgc.intervalIntegrable a b
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => hφ0 _ (hc0 s)
  have hmono : Monotone fun x => ∫ s in (0)..x, ψ s := by
    intro x y hxy
    have := intervalIntegral.integral_add_adjacent_intervals (hψi 0 x) (hψi x y)
    have h2 : 0 ≤ ∫ s in x..y, ψ s := intervalIntegral.integral_nonneg hxy fun s _ => hψ0 s
    change ∫ s in (0)..x, ψ s ≤ ∫ s in (0)..y, ψ s
    linarith
  have hlimΛ : Tendsto (fun t => ∫ s in (0)..Λ t, ψ s) atTop (𝓝 C) := by
    have h1 := (intervalIntegral_tendsto_integral_Ioi 0 hexpoI tendsto_id).const_mul v
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hsub t ht).symm
  have hlimψ : Tendsto (fun x => ∫ s in (0)..x, ψ s) atTop (𝓝 C) :=
    (tendsto_iff_tendsto_subseq_of_monotone hmono hΛt).2 hlimΛ
  have hleC : ∀ x, ∫ s in (0)..x, ψ s ≤ C := fun x => hmono.ge_of_tendsto hlimψ x
  set G : ℝ → ℝ := fun x => exp (-(C - ∫ s in (0)..x, ψ s)) with hG
  have hGd : ∀ x, HasDerivAt G ((1 - g x) * G x) x := by
    intro x
    have h1 : HasDerivAt (fun x => ∫ s in (0)..x, ψ s) (ψ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hψi _ _)
        (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
    refine ((h1.const_sub C).neg.exp).congr_deriv ?_
    simp only [hg, hG, hψ, Pi.neg_apply]
    ring
  have hfin := tendsto_integral_prod (g := g) (G := G) (hgc.measurable.const_sub 1)
    (continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt) (fun x => (exp_pos _).le)
    (fun x => exp_le_one_iff.2 (neg_nonpos.2 (sub_nonneg.2 (hleC x)))) hg0 hg1 hGd (by
      have := ((continuous_exp.tendsto _).comp (hlimψ.const_sub C).neg)
      simpa [Function.comp_def, hG] using this)
  simp_rw [← hprod] at hfin
  have hG0 : G 0 = exp (-C) := by simp [hG]
  rw [hG0] at hfin
  refine tendsto_nhds_unique ?_ hfin
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const _) (fun n => ?_) ?_
  · have hm := measurable_partial (b := b) (d := d) m hN hδ n
    rw [← hle] at hm
    exact (((hm.comp (measurable_const.prodMk measurable_id)).const_mul
      θ).neg.exp).aestronglyMeasurable
  · filter_upwards [ae_forall_clone b d (ae_cW_nonneg hL)] with η h
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hθ (sum_nonneg fun k _ => mul_nonneg (exp_pos _).le (h k))
  · filter_upwards [ae_supercritical (b := b) (d := d) m hN hδ hl] with η h
    have h1 := (h v hv).2.1
    rw [← hle] at h1
    exact (continuous_exp.tendsto _).comp (h1.const_mul θ).neg

end Super

end

/-! ### One step of the approximate model -/

section

private lemma seededClones_eq {b d : ℝ≥0} {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (m : ℕ)
    {η : SeedInput}
    (he : ∀ k, 0 ≤ η.1 k) {t : ℝ} (ht : 0 ≤ t) :
    seededClones (src K δ m) b d η t = seedSum (seedTime (src K δ m) η.1) t (fun k =>
      (cellCount (cloneRates b d) 1 1 (η.2 k) (t - seedTime (src K δ m) η.1 k) : ℝ)) := by
  unfold seededClones seedSum
  refine tsum_congr fun k => ?_
  simp only [arrival_le_iff hK hδ m he k ht]

/-- The almost sure limit of the seeded population when the net growth rate `b - d` of the clones is
the growth rate of the source. -/
private lemma ae_critical {b d : ℝ≥0} (hL : 0 < (b : ℝ) - d) :
    ∀ᵐ η ∂seedInputMeasure b d, ∀ K : ℝ, 0 < K → ∀ m : ℕ,
      Tendsto (fun t => seedSum (seedTime (src K ((b : ℝ) - d) m) η.1) t (fun k =>
        (cellCount (cloneRates b d) 1 1 (η.2 k)
          (t - seedTime (src K ((b : ℝ) - d) m) η.1 k) : ℝ)) /
          (t ^ (m + 1) * exp (((b : ℝ) - d) * t))) atTop (𝓝 (K / (m + 1))) := by
  obtain ⟨l, hle⟩ : ∃ l : ℝ, l = (b : ℝ) - d := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hle]; exact hL
  set N : ℕ → Steps 1 → ℝ := fun i ω => exp (-(l * cT b d ω i)) * (cY ω i : ℝ) with hNdef
  set z : ℕ → Steps 1 → ℝ := fun i ω => |N i ω - cW b d ω| + |N (i + 1) ω - cW b d ω| +
    exp (-(l * cT b d ω (i + 1))) with hz
  set D : ℕ → Steps 1 → ℝ := fun J ω => ⨆ i, if (J : ℝ) < cT b d ω (i + 1) then z i ω else 0
    with hD
  have hNm : ∀ i, Measurable (N i) := fun i => measurable_disc b d l i
  have hWm := measurable_cW b d
  have hzm : ∀ i, Measurable (z i) := fun i =>
    ((continuous_abs.measurable.comp ((hNm i).sub hWm)).add
      (continuous_abs.measurable.comp ((hNm (i + 1)).sub hWm))).add
      ((measurable_cT b d (i + 1)).const_mul l).neg.exp
  have hDm : ∀ J, Measurable (D J) := fun J => Measurable.iSup fun i =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_cT b d (i + 1))) (hzm i)
      measurable_const
  have hz0 : ∀ i ω, 0 ≤ z i ω := fun i ω => by positivity
  have hzle : ∀ᵐ ω ∂cM b d, ∀ i, z i ω ≤ 2 * cBd b d l ω + 1 := by
    filter_upwards [ae_le_cBd (b := b) (d := d) hl0 hle.ge, ae_cW_nonneg hL, ae_cW_le hL,
      ae_clock b d] with ω h1 h2 h3 h4 i
    rw [← hle] at h3
    have g1 : ∀ i, |N i ω - cW b d ω| ≤ cBd b d l ω := fun i => by
      have h5 : 0 ≤ N i ω := by simp only [hNdef]; positivity
      have h6 := h1 i
      rw [abs_le]
      constructor <;> linarith
    have g2 : exp (-(l * cT b d ω (i + 1))) ≤ 1 := by
      have : 0 ≤ cT b d ω (i + 1) := by
        rw [← cT_zero b d ω]; exact cT_mono b d h4 (Nat.zero_le _)
      exact exp_le_one_iff.2 (by nlinarith)
    linarith [g1 i, g1 (i + 1)]
  have hterm : ∀ᵐ ω ∂cM b d, ∀ J i : ℕ, (if (J : ℝ) < cT b d ω (i + 1) then z i ω else 0) ≤
      2 * cBd b d l ω + 1 := by
    filter_upwards [hzle] with ω h J i
    split_ifs
    · exact h i
    · have := cBd_nonneg b d l ω
      linarith
  have hD0 : ∀ J ω, 0 ≤ D J ω := fun J ω => Real.iSup_nonneg fun i => by
    split_ifs
    · exact hz0 i ω
    · exact le_rfl
  have hDle : ∀ J, ∀ᵐ ω ∂cM b d, ‖D J ω‖ ≤ 2 * cBd b d l ω + 1 := fun J => by
    filter_upwards [hterm] with ω h
    rw [Real.norm_of_nonneg (hD0 J ω)]
    exact ciSup_le (h J)
  have hBi : Integrable (fun ω => 2 * cBd b d l ω + 1) (cM b d) :=
    ((integrable_cBd hl0 hle.ge).const_mul 2).add (integrable_const 1)
  have hDi : ∀ J, Integrable (D J) (cM b d) := fun J =>
    hBi.mono' (hDm J).aestronglyMeasurable (hDle J)
  have hDlim : Tendsto (fun J => ∫ ω, D J ω ∂cM b d) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := cM b d) (F := D) (f := fun _ => 0)
      _ (fun J => (hDm J).aestronglyMeasurable) hBi hDle ?_
    · simpa using h
    · filter_upwards [ae_tendsto_cW hL, ae_cT_tendsto b d, ae_clock b d] with ω h1 h2 h3
      rw [← hle] at h1
      have hzt : Tendsto (fun i => z i ω) atTop (𝓝 0) := by
        have e1 : Tendsto (fun i => |N i ω - cW b d ω|) atTop (𝓝 0) := by
          simpa using (h1.sub_const (cW b d ω)).abs
        have e2 := (tendsto_add_atTop_iff_nat 1).2 e1
        have e3 : Tendsto (fun i => exp (-(l * cT b d ω (i + 1)))) atTop (𝓝 0) :=
          (tendsto_add_atTop_iff_nat 1).2
            (tendsto_exp_neg_atTop_nhds_zero.comp (h2.const_mul_atTop hl0))
        simpa using (e1.add e2).add e3
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨I, hI⟩ := eventually_atTop.1 (hzt.eventually_le_const (half_pos hε))
      refine ⟨⌈cT b d ω I⌉₊, fun J hJ => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 J ω)]
      refine lt_of_le_of_lt (ciSup_le fun i => ?_) (half_lt_self hε)
      split_ifs with hc
      · refine hI i ?_
        by_contra hcon
        have g1 := cT_mono b d h3 (show i + 1 ≤ I by omega)
        have g2 := (Nat.le_ceil (cT b d ω I)).trans (Nat.cast_le.2 hJ)
        linarith
      · exact (half_pos hε).le
  filter_upwards [ae_avg_clone b d (measurable_cW b d) (integrable_cW hL),
    ae_avg_clone b d (measurable_cBd b d l) (integrable_cBd hl0 hle.ge),
    ae_all_iff.2 fun J => ae_avg_clone b d (hDm J) (hDi J), ae_avg_gap b d,
    ae_forall_clone b d (ae_clock b d), ae_forall_clone b d (ae_cT_tendsto b d),
    ae_forall_clone b d (ae_cY_step b d),
    ae_forall_clone b d (ae_le_cBd (b := b) (d := d) hl0 hle.ge),
    ae_forall_clone b d (ae_cW_nonneg hL), ae_forall_clone b d (ae_cW_le hL),
    ae_forall_clone b d hterm] with η h1 h2 h2' h3 h4 h5 h6 h7 h9 h10 h11 K hK m
  rw [integral_cW hL] at h1
  rw [← hle] at h10 ⊢
  refine tendsto_critical hl0 h3.1 (seeds_src hK hl0 m h3.2) (seedTime_tendsto hK hl0 m h3.2 h3.1)
    hK (y := fun k a => (cellCount (cloneRates b d) 1 1 (η.2 k) a : ℝ)) h1 h2 (fun k a ha => ?_)
    fun ε hε => ?_
  · have g1 := path_le hl0.le (h4 k) (h5 k) (h7 k) ha
    have g2 : 0 ≤ exp (-(l * a)) * (cellCount (cloneRates b d) 1 1 (η.2 k) a : ℝ) := by positivity
    have g3 := h9 k
    have g4 := h10 k
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨J, hJ⟩ := (hDlim.eventually_le_const hε).exists
    refine ⟨J, fun k => D J (η.2 k), _, by positivity, h2' J, hJ, fun k => hD0 J _,
      fun k a ha => ?_⟩
    have ha0 : 0 ≤ a := (Nat.cast_nonneg J).trans ha
    obtain ⟨n, hn1, hn2⟩ := exists_index b d (h5 k) ha0
    rw [cellCount_eq b d (h4 k) hn1 hn2]
    have g0 : z n (η.2 k) ≤ D J (η.2 k) := by
      have := le_ciSup (f := fun i => if (J : ℝ) < cT b d (η.2 k) (i + 1) then z i (η.2 k) else 0)
        ⟨_, by rintro _ ⟨i, rfl⟩; exact h11 k J i⟩ n
      simp only [ha.trans_lt hn2, ↓reduceIte] at this
      exact this
    refine le_trans ?_ g0
    set ω := η.2 k with hω
    have g1 : exp (-(l * a)) * (cY ω n : ℝ) ≤ N n ω := by simp only [hNdef]; gcongr
    have g2 : exp (-(l * cT b d ω (n + 1))) * (cY ω n : ℝ) ≤ exp (-(l * a)) * cY ω n := by gcongr
    have g3 : N (n + 1) ω ≤ exp (-(l * cT b d ω (n + 1))) * (cY ω n + 1) := by
      simp only [hNdef]
      gcongr
      exact_mod_cast (h6 k n).1
    have g4 := le_abs_self (N n ω - cW b d ω)
    have g5 := neg_abs_le (N (n + 1) ω - cW b d ω)
    have g6 := abs_nonneg (N n ω - cW b d ω)
    have g7 := abs_nonneg (N (n + 1) ω - cW b d ω)
    have g8 := (exp_pos (-(l * cT b d ω (n + 1)))).le
    simp only [hz]
    rw [abs_le]
    constructor <;> linarith

/-- One step of the approximate model: a measurable function `F` of the parent amplitude and the
seeding randomness is almost surely the positive limit of the normalised population, and its
Laplace transform given the parent amplitude `v` is `e^{-h_n(θ) v}`. -/
private lemma exists_step (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ) (hn : 1 ≤ n) (hν : 0 < p.ν n) :
    ∃ F : ℝ × SeedInput → ℝ, Measurable F ∧
      (∀ᵐ η ∂seedInputMeasure (p.α (n + 1)) (p.β (n + 1)), ∀ v : ℝ, 0 < v →
        Tendsto (fun t : ℝ => seededClones (seedRate p n v) (p.α (n + 1)) (p.β (n + 1)) η t /
          (t ^ (maxCount p (n + 1) - 1) * exp (runMax p (n + 1) * t))) atTop (𝓝 (F (v, η))) ∧
        0 < F (v, η)) ∧
      ∀ θ : ℝ, 0 ≤ θ → ∀ v : ℝ, 0 < v →
        ∫ η, exp (-(θ * F (v, η))) ∂seedInputMeasure (p.α (n + 1)) (p.β (n + 1)) =
          exp (-(laplaceStep p n θ * v)) := by
  have hδ : 0 < runMax p n := runMax_pos p h1 n
  have hN : (0 : ℝ) < p.ν n := by exact_mod_cast hν
  have hr := maxCount_pos p hn
  have hsrc : ∀ v, seedRate p n v = src (p.ν n * v) (runMax p n) (maxCount p n - 1) := fun v => rfl
  have hnr : netRate p (n + 1) = (p.α (n + 1) : ℝ) - p.β (n + 1) := rfl
  rcases lt_trichotomy (netRate p (n + 1)) (runMax p n) with hlt | heq | hgt
  · have hd : 0 < runMax p n - netRate p (n + 1) := sub_pos.2 hlt
    have hR : runMax p (n + 1) = runMax p n := max_eq_left hlt.le
    refine ⟨fun q => p.ν n * q.1 / (runMax p n - netRate p (n + 1)), by fun_prop, ?_, ?_⟩
    · filter_upwards [ae_subcritical (b := p.α (n + 1)) (d := p.β (n + 1)) hδ hlt,
        ae_avg_gap (p.α (n + 1)) (p.β (n + 1))] with η h2 h3 v hv
      have hK := mul_pos hN hv
      refine ⟨?_, div_pos hK hd⟩
      rw [maxCount_succ_of_lt p hlt, hR, hsrc]
      refine (h2 _ hK (maxCount p n - 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [seededClones_eq hK hδ _ h3.2 ht]
    · intro θ _ v _
      dsimp only
      rw [integral_const, probReal_univ, one_smul, laplaceStep, ite_eq_left hlt]
      congr 1
      ring
  · have hlt : ¬ netRate p (n + 1) < runMax p n := heq.not_lt
    have hR : runMax p (n + 1) = runMax p n := max_eq_left heq.le
    have hr' : (0 : ℝ) < maxCount p n := by exact_mod_cast hr
    refine ⟨fun q => p.ν n * q.1 / maxCount p n, by fun_prop, ?_, ?_⟩
    · have hL : 0 < (p.α (n + 1) : ℝ) - p.β (n + 1) := by rw [← hnr, heq]; exact hδ
      filter_upwards [ae_critical (b := p.α (n + 1)) (d := p.β (n + 1)) hL,
        ae_avg_gap (p.α (n + 1)) (p.β (n + 1))] with η h2 h3 v hv
      have hK := mul_pos hN hv
      refine ⟨?_, div_pos hK hr'⟩
      obtain ⟨m, hm⟩ : ∃ m, maxCount p n = m + 1 := ⟨maxCount p n - 1, by omega⟩
      rw [maxCount_succ_of_eq p heq, hR, hsrc, hm]
      simp only [Nat.add_sub_cancel]
      have h4 := h2 _ hK m
      rw [← hnr, heq] at h4
      push_cast
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [seededClones_eq hK hδ _ h3.2 ht]
    · intro θ _ v _
      dsimp only
      rw [integral_const, probReal_univ, one_smul, laplaceStep, ite_eq_right hlt, ite_eq_left heq]
      congr 1
      ring
  · have hlt : ¬ netRate p (n + 1) < runMax p n := not_lt.2 hgt.le
    have hR : runMax p (n + 1) = netRate p (n + 1) := max_eq_right hgt.le
    refine ⟨ampl (p.α (n + 1)) (p.β (n + 1)) (p.ν n) (runMax p n) (maxCount p n - 1),
      measurable_ampl _ hN hδ, ?_, ?_⟩
    · filter_upwards [ae_supercritical (b := p.α (n + 1)) (d := p.β (n + 1)) (maxCount p n - 1)
        hN hδ hgt, ae_avg_gap (p.α (n + 1)) (p.β (n + 1))] with η h2 h3 v hv
      obtain ⟨h4, -, h5⟩ := h2 v hv
      have hK := mul_pos hN hv
      refine ⟨?_, h5⟩
      rw [maxCount_succ_of_gt p hgt, hR, hsrc]
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [seededClones_eq hK hδ _ h3.2 ht]
      simp [hnr]
    · intro θ hθ v hv
      rw [integral_exp_ampl _ hN hδ hgt hθ hv, laplaceStep, ite_eq_right hlt,
        ite_eq_right hgt.ne', mul_comm v]
      congr 3
      obtain ⟨m, hm⟩ : ∃ m, maxCount p n = m + 1 := ⟨maxCount p n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, lerchPhi]
      have hl : 0 < netRate p (n + 1) := hδ.trans hgt
      obtain ⟨l, hle⟩ : ∃ l, l = netRate p (n + 1) := ⟨_, rfl⟩
      have hG : Gamma ((m + 1 : ℕ) : ℝ) = m.factorial := by
        push_cast; exact Gamma_nat_eq_factorial m
      have hsubst := integral_comp_mul_left_Ioi (fun u : ℝ =>
        u ^ (((m + 1 : ℕ) : ℝ) - 1) * exp (-((1 - runMax p n / netRate p (n + 1)) * u)) /
          (1 - -(θ * p.α (n + 1) / netRate p (n + 1)) * exp (-u))) 0 hl
      rw [mul_zero] at hsubst
      rw [hG]
      rw [← hle] at hl hsubst ⊢
      have hint : ∫ u in Set.Ioi 0, u ^ (((m + 1 : ℕ) : ℝ) - 1) *
          exp (-((1 - runMax p n / l) * u)) / (1 - -(θ * p.α (n + 1) / l) * exp (-u)) =
          l * ∫ x in Set.Ioi 0, (l * x) ^ (((m + 1 : ℕ) : ℝ) - 1) *
            exp (-((1 - runMax p n / l) * (l * x))) /
              (1 - -(θ * p.α (n + 1) / l) * exp (-(l * x))) := by
        rw [hsubst, smul_eq_mul, mul_inv_cancel_left₀ hl.ne']
      rw [hint, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      have hτ0 : 0 < τ := hτ
      have hα : (0 : ℝ) ≤ p.α (n + 1) := NNReal.coe_nonneg _
      have hy : 0 < l + p.α (n + 1) * (θ * exp (-(l * τ))) := by positivity
      have hy' : (1 - -(θ * p.α (n + 1) / l) * exp (-(l * τ))) =
          (l + p.α (n + 1) * (θ * exp (-(l * τ)))) / l := by
        field_simp
        ring
      have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have he : exp (-((1 - runMax p n / l) * (l * τ))) =
          exp (-(l * τ)) * exp (runMax p n * τ) := by
        rw [← exp_add]; congr 1; field_simp; ring
      simp only [expo, src]
      rw [← hnr, ← hle, hy', he, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, rpow_natCast,
        mul_pow]
      have hl0 := hl.ne'
      have hy0 := hy.ne'
      field_simp
      ring

end

/-! ### Measurable versions and independence -/

section

private lemma isProb_approx (p : Rates) (h1 : p.β 1 < p.α 1) : IsProbabilityMeasure
    (approxMeasure p) := by
  have hl1 := netRate_one_pos p h1
  have := isProbabilityMeasure_expMeasure (div_pos hl1 (alpha_pos_of_netRate_pos p hl1))
  unfold approxMeasure
  infer_instance

private lemma ae_pos_first (p : Rates) (h1 : p.β 1 < p.α 1) : ∀ᵐ ω ∂approxMeasure p, 0 < ω.1 := by
  have hl1 := netRate_one_pos p h1
  have hr := div_pos hl1 (alpha_pos_of_netRate_pos p hl1)
  have := isProbabilityMeasure_expMeasure hr
  unfold approxMeasure
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun x : ℝ => 0 < x) ?_
  rw [ae_iff]
  have hset : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext x; simp
  rw [hset, ← ofReal_cdf, cdf_expMeasure_eq hr]
  simp

private lemma ae_snd (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ) {A : SeedInput → Prop}
    (hA : ∀ᵐ η ∂seedInputMeasure (p.α (n + 1)) (p.β (n + 1)), A η) :
    ∀ᵐ ω ∂approxMeasure p, A (ω.2 n) := by
  have hl1 := netRate_one_pos p h1
  have := isProbabilityMeasure_expMeasure (div_pos hl1 (alpha_pos_of_netRate_pos p hl1))
  unfold approxMeasure
  refine Measure.quasiMeasurePreserving_snd.ae (p := fun Y : ℕ → SeedInput => A (Y n)) ?_
  have h : (Measure.infinitePi fun n : ℕ => seedInputMeasure (p.α (n + 1)) (p.β (n + 1))).map
      (fun ω => ω n) = seedInputMeasure (p.α (n + 1)) (p.β (n + 1)) :=
    Measure.infinitePi_map_eval _ n
  rw [← h] at hA
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hA

private lemma approxAmplitude_succ (p : Rates) {n : ℕ} (hn : 1 ≤ n) (ω : ApproxInput) :
    approxAmplitude p (n + 1) ω = limUnder atTop fun t : ℝ =>
      seededClones (seedRate p n (approxAmplitude p n ω)) (p.α (n + 1)) (p.β (n + 1)) (ω.2 n) t /
        (t ^ (maxCount p (n + 1) - 1) * exp (runMax p (n + 1) * t)) := by
  rw [approxAmplitude, ite_eq_right (by omega)]

/-- A measurable version of the amplitude `V*_n`, almost surely positive,
  that depends only on `V*_1`
and on the seeding randomness of the types `2, …, n`. -/
private lemma exists_version (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ) (hn : 1 ≤ n)
    (hν : ∀ i, 1 ≤ i → i < n → 0 < p.ν i) :
    ∃ U : ApproxInput → ℝ, Measurable U ∧
      (∀ ω ω' : ApproxInput, ω.1 = ω'.1 → (∀ j < n, ω.2 j = ω'.2 j) → U ω = U ω') ∧
      ∀ᵐ ω ∂approxMeasure p, approxAmplitude p n ω = U ω ∧ 0 < U ω := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun ω => ω.1, measurable_fst, fun ω ω' h _ => h, ?_⟩
    filter_upwards [ae_pos_first p h1] with ω h
    exact ⟨by simp [approxAmplitude], h⟩
  | succ n hn ih =>
    obtain ⟨U, hU, hUd, hUa⟩ := ih fun i hi hin => hν i hi (by omega)
    obtain ⟨F, hF, hFa, -⟩ := exists_step p h1 n hn (hν n hn (by omega))
    refine ⟨fun ω => F (U ω, ω.2 n), hF.comp (hU.prodMk ((measurable_pi_apply n).comp
      measurable_snd)), fun ω ω' h h' => ?_, ?_⟩
    · dsimp only
      rw [hUd ω ω' h fun j hj => h' j (by omega), h' n (by omega)]
    · filter_upwards [hUa, ae_snd p h1 n hFa] with ω h2 h3
      obtain ⟨h4, h5⟩ := h3 _ h2.2
      refine ⟨?_, h5⟩
      rw [approxAmplitude_succ p hn, h2.1]
      exact h4.limUnder_eq

/-- The amplitude of type `n` and the seeding randomness of type `n + 1` are independent. -/
private lemma map_version (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ) {U : ApproxInput → ℝ}
    (hU : Measurable U)
    (hUd : ∀ ω ω' : ApproxInput, ω.1 = ω'.1 → (∀ j < n, ω.2 j = ω'.2 j) → U ω = U ω') :
    (approxMeasure p).map (fun ω => (U ω, ω.2 n)) =
      ((approxMeasure p).map U).prod (seedInputMeasure (p.α (n + 1)) (p.β (n + 1))) := by
  have hl1 := netRate_one_pos p h1
  have := isProbabilityMeasure_expMeasure (div_pos hl1 (alpha_pos_of_netRate_pos p hl1))
  have hP := isProb_approx p h1
  set Q : ℕ → Measure SeedInput := fun n => seedInputMeasure (p.α (n + 1)) (p.β (n + 1)) with hQ
  have hpair : Measurable fun ω : ApproxInput => (U ω, ω.2 n) :=
    hU.prodMk ((measurable_pi_apply n).comp measurable_snd)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hpair (hA.prod hB), Measure.map_apply hU hA]
  have hset : (fun ω : ApproxInput => (U ω, ω.2 n)) ⁻¹' A ×ˢ B =
      U ⁻¹' A ∩ {ω | ω.2 n ∈ B} := by ext ω; simp
  have hAm : MeasurableSet (U ⁻¹' A) := hU hA
  have hBm : MeasurableSet {ω : ApproxInput | ω.2 n ∈ B} :=
    ((measurable_pi_apply n).comp measurable_snd) hB
  rw [hset]
  unfold approxMeasure
  rw [Measure.prod_apply (hAm.inter hBm), Measure.prod_apply hAm,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hAm)]
  refine lintegral_congr fun a => ?_
  -- independence of the coordinates below `n` and of coordinate `n`
  let S : Finset ℕ := range n
  let ext : (S → SeedInput) → ℕ → SeedInput := fun y j =>
    if h : j ∈ S then y ⟨j, h⟩ else (fun _ => 0, fun _ _ => (id, 0))
  have hext : Measurable ext := Measurable.of_eval fun j => by
    by_cases h : j ∈ S
    · simpa [ext, h] using measurable_pi_apply (⟨j, h⟩ : S)
    · simp [ext, h]
  have hind := (iIndepFun_infinitePi (P := Q) (X := fun _ x => x)
    fun _ => measurable_id).indepFun_finset S {n} (by simp [S]) fun i => measurable_pi_apply i
  have hψm : Measurable fun y : ({n} : Finset ℕ) → SeedInput => y ⟨n, by simp⟩ :=
    measurable_pi_apply _
  have hind2 := hind.comp (φ := fun y => U (a, ext y))
    (ψ := fun y : ({n} : Finset ℕ) → SeedInput => y ⟨n, by simp⟩)
    (hU.comp (measurable_const.prodMk hext)) hψm
  have h2 := hind2.measure_inter_preimage_eq_mul A B hA hB
  have hUe : ∀ Y : ℕ → SeedInput, U (a, ext fun i : S => Y i) = U (a, Y) := fun Y =>
    hUd _ _ rfl fun j hj => by simp [ext, S, hj]
  have hA' : ((fun y => U (a, ext y)) ∘ fun (Y : ℕ → SeedInput) (i : S) => Y i) ⁻¹' A =
      Prod.mk a ⁻¹' (U ⁻¹' A) := by
    ext Y
    simp only [Set.mem_preimage, Function.comp, hUe]
  have hB' : ((fun y : ({n} : Finset ℕ) → SeedInput => y ⟨n, by simp⟩) ∘
      fun (Y : ℕ → SeedInput) (i : ({n} : Finset ℕ)) => Y i) ⁻¹' B = (fun Y => Y n) ⁻¹' B := rfl
  rw [hA', hB', ← Measure.map_apply (measurable_pi_apply n) hB,
    Measure.infinitePi_map_eval] at h2
  exact h2

end

end Auxiliary

/-! ### The Laplace recursion -/

/-- **Laplace recursion of the approximate amplitudes.** For rates with `β_1 < α_1`, `n ≥ 1`,
`ν_i > 0` for `1 ≤ i ≤ n` and `θ ≥ 0`, `E e^{-θ V*_{n+1}} = E e^{-h_n(θ) V*_n}` under
`approxMeasure p`, with `h_n = laplaceStep p n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Corollary 2. -/
public theorem integral_exp_neg_approxAmplitude_succ (p : Rates) (h1 : p.β 1 < p.α 1)
    (n : ℕ) (hn : 1 ≤ n) (hν : ∀ i, 1 ≤ i → i ≤ n → 0 < p.ν i) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * approxAmplitude p (n + 1) ω)) ∂approxMeasure p =
      ∫ ω, exp (-(laplaceStep p n θ * approxAmplitude p n ω)) ∂approxMeasure p := by
  have hP := isProb_approx p h1
  obtain ⟨U, hU, hUd, hUa⟩ := exists_version p h1 n hn fun i hi hin => hν i hi hin.le
  obtain ⟨F, hF, hFa, hFl⟩ := exists_step p h1 n hn (hν n hn le_rfl)
  have hpair : Measurable fun ω : ApproxInput => (U ω, ω.2 n) :=
    hU.prodMk ((measurable_pi_apply n).comp measurable_snd)
  have hfm : Measurable fun q : ℝ × SeedInput => exp (-(θ * F q)) := (hF.const_mul θ).neg.exp
  have hgood := ae_snd p h1 n hFa
  have hint : Integrable (fun q : ℝ × SeedInput => exp (-(θ * F q)))
      ((approxMeasure p).map fun ω => (U ω, ω.2 n)) := by
    refine (integrable_map_measure hfm.aestronglyMeasurable hpair.aemeasurable).2 ?_
    refine (integrable_const (1 : ℝ)).mono' (hfm.comp hpair).aestronglyMeasurable ?_
    filter_upwards [hUa, hgood] with ω h2 h3
    rw [Function.comp, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hθ (h3 _ h2.2).2.le
  have hleft : ∫ ω, exp (-(θ * approxAmplitude p (n + 1) ω)) ∂approxMeasure p =
      ∫ ω, exp (-(θ * F (U ω, ω.2 n))) ∂approxMeasure p := by
    refine integral_congr_ae ?_
    filter_upwards [hUa, hgood] with ω h2 h3
    rw [approxAmplitude_succ p hn, h2.1, (h3 _ h2.2).1.limUnder_eq]
  rw [hleft, ← integral_map (φ := fun ω : ApproxInput => (U ω, ω.2 n)) hpair.aemeasurable
    (f := fun q => exp (-(θ * F q))) hfm.aestronglyMeasurable]
  rw [map_version p h1 n hU hUd] at hint ⊢
  rw [integral_prod _ hint, integral_map hU.aemeasurable
    hint.aestronglyMeasurable.integral_prod_right']
  refine integral_congr_ae ?_
  filter_upwards [hUa] with ω h2
  rw [h2.1]
  exact hFl θ hθ _ h2.2

end WantedExt.Biology.CancerGenomics.SequentialMutantsWanted
