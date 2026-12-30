/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MinimalCTMC
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path

/-!
# Non-explosion of minimal chains with bounded exit rates

Conditional on the jump trajectory, realize each finite holding time by scaling an independent
unit-rate exponential clock. A uniform upper bound on the rates then gives a common lower bound
on the holding times in terms of these clocks, including at absorbing states.
-/

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

-- The jump-choice coordinate is unused; the clock-divergence theorem accepts paired steps.
private abbrev Step := (Unit → Unit) × ℝ

private noncomputable def stepLaw : Measure Step :=
  (Measure.dirac id).prod (expMeasure 1)

private local instance expOneProb : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private local instance stepProb : IsProbabilityMeasure stepLaw := by
  unfold stepLaw
  infer_instance

private lemma stepLaw_snd : stepLaw.map Prod.snd = expMeasure 1 := by
  simp [stepLaw]

private noncomputable def hold (r : ℝ≥0) (z : Step) : ℝ≥0∞ :=
  if r = 0 then ∞ else ENNReal.ofReal (z.2 / r)

private lemma measurable_hold : Measurable fun p : ℝ≥0 × Step => hold p.1 p.2 := by
  unfold hold
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const (by fun_prop)

private lemma map_hold (r : ℝ≥0) : stepLaw.map (hold r) = minimalCTMCHoldingMeasure r := by
  by_cases hr : r = 0
  · subst r
    rw [show hold 0 = fun _ => ∞ from funext fun z => by simp [hold]]
    delta minimalCTMCHoldingMeasure
    simp [Measure.map_const]
  have hpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hscale : (expMeasure 1).map (fun x : ℝ => (r : ℝ)⁻¹ * x) = expMeasure r := by
    change (gammaMeasure 1 1).map _ = gammaMeasure 1 _
    simpa only [one_div, inv_inv] using
      gammaMeasure_map_const_mul one_pos one_pos (inv_pos.mpr hpos)
  delta minimalCTMCHoldingMeasure
  rw [ite_eq_right hr, ← hscale, Measure.map_map (by fun_prop) (by fun_prop),
    ← stepLaw_snd, Measure.map_map (by fun_prop) measurable_snd]
  congr 1
  funext z
  simp [hold, hr, div_eq_inv_mul]

-- It suffices to compare prefix boxes: pad unused coordinates of a finite box with the whole space.
private lemma ext_prefix {P R : Measure (ℕ → ℝ≥0∞)} [IsFiniteMeasure P]
    (h : ∀ (n : ℕ) (B : ℕ → Set ℝ≥0∞), (∀ k, MeasurableSet (B k)) →
      P {x | ∀ k : Fin n, x k ∈ B k} = R {x | ∀ k : Fin n, x k ∈ B k}) : P = R := by
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (by simp)) ?_ ?_
  · rintro _ ⟨s, B, hB, rfl⟩
    let n := s.sup id + 1
    let D (k : ℕ) := if k ∈ s then B k else univ
    have hD (k : ℕ) : MeasurableSet (D k) := by
      by_cases hk : k ∈ s
      · simpa [D, hk] using hB k (mem_univ k)
      · simp [D, hk]
    have hbox : (s : Set ℕ).pi B = {x | ∀ k : Fin n, x k ∈ D k} := by
      ext x
      constructor
      · intro hx k
        by_cases hk : (k : ℕ) ∈ s
        · simpa [D, hk] using hx k hk
        · simp [D, hk]
      · intro hx k hk
        have hkn : k < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
        have hmem : k ∈ s := hk
        simpa [D, hmem] using hx ⟨k, hkn⟩
    rw [hbox, h n D hD]
  · simpa using h 0 (fun _ => univ) (fun _ => .univ)

private noncomputable abbrev clocks := Measure.infinitePi fun _ : ℕ => stepLaw

private lemma hold_prefix (r : ℕ → ℝ≥0) (n : ℕ) (B : ℕ → Set ℝ≥0∞)
    (hB : ∀ k, MeasurableSet (B k)) :
    clocks {z | ∀ k : Fin n, hold (r k) (z k) ∈ B k} =
      ∏ k : Fin n, minimalCTMCHoldingMeasure (r k) (B k) := by
  have hm (k : ℕ) : Measurable (hold (r k)) :=
    measurable_hold.comp (measurable_const.prodMk measurable_id)
  have hevent : {z | ∀ k : Fin n, hold (r k) (z k) ∈ B k} =
      ((range n : Finset ℕ) : Set ℕ).pi (fun k => hold (r k) ⁻¹' B k) := by
    ext z
    simp [Set.mem_pi, Fin.forall_iff]
  rw [hevent, Measure.infinitePi_pi _ (fun k _ => hm k (hB k)),
    Fin.prod_univ_eq_prod_range (fun k => minimalCTMCHoldingMeasure (r k) (B k))]
  exact prod_congr rfl fun k _ => by rw [← map_hold, Measure.map_apply (hm k) (hB k)]

private noncomputable def scaled {I : Type*} (q : I → ℝ≥0) (p : (ℕ → I) × (ℕ → Step))
    (k : ℕ) : ℝ≥0∞ :=
  hold (q (p.1 k)) (p.2 k)

private lemma measurable_scaled {I : Type*} [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (q : I → ℝ≥0) : Measurable (scaled q) := by
  have hq : Measurable q := .of_discrete
  exact Measurable.of_eval fun k => measurable_hold.comp
    ((hq.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk
      ((measurable_pi_apply k).comp measurable_snd))

-- Identify the clock marginal, without assuming unconditional independence under the input law.
private lemma clock_marginal {I : Type*} [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {Q : I → I → ℝ} {q : I → ℝ≥0} {ρ : ProbabilityMeasure I}
    {μ : Measure ((ℕ → I) × (ℕ → ℝ≥0∞))} (hμ : HasMinimalCTMCInputLaw Q q ρ μ) :
    μ.map Prod.snd = ((μ.map Prod.fst).prod clocks).map (scaled q) := by
  let prob : IsProbabilityMeasure μ := hμ.1
  apply ext_prefix
  intro n B hB
  have hbox : MeasurableSet {x : ℕ → ℝ≥0∞ | ∀ k : Fin n, x k ∈ B k} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun k => measurable_pi_apply (k : ℕ) (hB k)
  rw [Measure.map_apply measurable_snd hbox, Measure.map_apply (measurable_scaled q) hbox,
    Measure.prod_apply ((measurable_scaled q) hbox)]
  have hprefix := hμ.2.2 n (fun k => B k) (fun k => hB k) univ MeasurableSet.univ
  simp only [Set.mem_univ, true_and, Measure.restrict_univ] at hprefix
  refine hprefix.trans (lintegral_congr fun y => ?_)
  exact (hold_prefix (fun k => q (y k)) n B hB).symm

private lemma scaled_sum_unbounded {I : Type*} {q : I → ℝ≥0} {M : ℝ}
    (hM : 0 < M) (hr : ∀ j, (q j : ℝ) ≤ M) (y : ℕ → I) (z : ℕ → Step)
    (hz : Tendsto (fun n => ∑ k ∈ range n, (z k).2) atTop atTop) :
    (⨆ n, ∑ k ∈ range n, scaled q (y, z) k) = ∞ := by
  apply top_unique
  refine le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp (hz.atTop_div_const hM)) fun n => ?_
  change ENNReal.ofReal ((∑ k ∈ range n, (z k).2) / M) ≤ _
  rw [sum_div]
  refine (le_sum_of_subadditive ENNReal.ofReal (by simp) (fun _ _ => ENNReal.ofReal_add_le)
    (range n) (fun k => (z k).2 / M)).trans ?_
  refine (sum_le_sum fun k _ => ?_).trans (le_iSup (fun n => ∑ k ∈ range n, scaled q (y, z) k) n)
  by_cases hzero : q (y k) = 0
  · simp [scaled, hold, hzero]
  by_cases hpos : 0 ≤ (z k).2
  · exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hpos
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hzero)) (hr (y k)))).trans_eq
      (by simp [scaled, hold, hzero])
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hM.le)]
    exact bot_le

open scoped Classical in
/-- **Bounded exit rates prevent explosion.** Let $Q$ be a stable conservative rate matrix on a
nonempty countable discrete state space. If the exit rates $q_j=-Q_{jj}$ have a common finite
upper bound, then the minimal chain started at any state $i$ has infinite explosion time with
probability one: $\mathbb P_i(\zeta=\infty)=1$. A state with zero exit rate is absorbing.

Source: [F. M. Spieksma, *Kolmogorov forward equation and explosiveness in countable state
Markov processes* (§2, Assumption 2.1 and Lemma 2.2(i), manuscript of
10 January 2012)][spieksma2016kolmogorov]. -/
public theorem minimalCTMCExplosionTime_eq_top_of_bounded_exitRates {I : Type*} [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (Q : I → I → ℝ) (q : I → ℝ≥0)
    (hQ : (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ (∀ i, (q i : ℝ) = -Q i i) ∧
      ∀ i, HasSum (fun j => if j = i then 0 else Q i j) (q i : ℝ))
    (hb : BddAbove (Set.range fun j => -Q j j)) (i : I)
    (μ : Measure ((ℕ → I) × (ℕ → ℝ≥0∞)))
    (hμ : HasMinimalCTMCInputLaw Q q ⟨Measure.dirac i, inferInstance⟩ μ) :
    μ {ω | minimalCTMCExplosionTime ω = ∞} = 1 := by
  obtain ⟨C, hC⟩ := hb
  have hM : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hr (j : I) : (q j : ℝ) ≤ max C 1 :=
    (hQ.2.1 j).le.trans ((hC ⟨j, rfl⟩).trans (le_max_left _ _))
  let good : Set (ℕ → ℝ≥0∞) := {x | (⨆ n, ∑ k ∈ range n, x k) = ∞}
  have hg : MeasurableSet good := measurableSet_eq_fun (.iSup fun n => by fun_prop) measurable_const
  let prob : IsProbabilityMeasure μ := hμ.1
  change μ (Prod.snd ⁻¹' good) = 1
  rw [← Measure.map_apply measurable_snd hg, clock_marginal hμ,
    Measure.map_apply (measurable_scaled q) hg]
  let fstProb : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 prob
  apply (prob_compl_eq_zero_iff ((measurable_scaled q) hg)).mp
  apply ae_iff.mp
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_tendsto_sum_clock_infinitePi stepLaw stepLaw_snd)] with p hp
  exact scaled_sum_unbounded hM hr p.1 p.2 hp

end ProbabilityTheory
