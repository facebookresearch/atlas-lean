/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
public import Domains.Biology.PopulationGenetics.Diffusion.SelectionTimes
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Process.HittingTime
import Mathlib.Topology.Order.Compact

/-!
# Mean absorption time under selection

For any solution of the Wright–Fisher martingale problem with genic selection `σ` and
almost surely constant initial frequency `p` under a probability measure, the time to loss
or fixation is integrable with mean `selectionMeanAbsorptionTime σ p`.
-/

public section

namespace MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped NNReal ENNReal
open Metric
open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

-- Interior regularity: the derivative of the Green integral is differentiable, and the
-- backward equation expresses its derivative in terms of continuous functions.
private theorem contDiffOn_time (σ : ℝ) :
    ContDiffOn ℝ 2 (selectionMeanAbsorptionTime σ) (Ioo 0 1) := by
  let T := selectionMeanAbsorptionTime σ
  let g : ℝ → ℝ := fun _ => 1
  let A := fun q => ∫ x in (0 : ℝ)..q, greenLeft σ g x
  let B := fun q => ∫ x in q..(1 : ℝ), greenRight σ g x
  let c := fun q => kimuraSlope σ * Real.exp (-2 * σ * q)
  have hd : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt T (-2 * c q * A q + 2 * c q * B q) q := by
    intro q hq
    unfold T selectionMeanAbsorptionTime
    simpa only [A, B, c, g, mul_one] using
      hasDerivAt_integral_selectionGreen σ (g := g) continuous_const hq
  have hd' : DifferentiableOn ℝ (deriv T) (Ioo 0 1) := by
    have hA : DifferentiableOn ℝ A (Ioo 0 1) := fun q hq =>
      (hasDerivAt_integral_greenLeft σ (g := g) continuous_const hq).differentiableAt
        |>.differentiableWithinAt
    have hB : DifferentiableOn ℝ B (Ioo 0 1) := fun q hq =>
      (hasDerivAt_integral_greenRight σ (g := g) continuous_const hq).differentiableAt
        |>.differentiableWithinAt
    have hc : DifferentiableOn ℝ c (Ioo 0 1) := by unfold c; fun_prop
    exact (((hc.const_mul (-2)).mul hA).add ((hc.const_mul 2).mul hB)).congr
      fun q hq => (hd q hq).deriv
  have hdd : ContinuousOn (deriv (deriv T)) (Ioo 0 1) := by
    have hc : ContinuousOn (fun q => (-1 - σ * q * (1 - q) * deriv T q) / (q * (1 - q) / 2))
        (Ioo 0 1) := by
      refine ContinuousOn.div ?_ (by fun_prop) (fun q hq => ?_)
      · exact continuousOn_const.sub ((by fun_prop : ContinuousOn
          (fun q => σ * q * (1 - q)) (Ioo 0 1)).mul hd'.continuousOn)
      · exact (div_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) zero_lt_two).ne'
    refine hc.congr fun q hq => (eq_div_iff
      (div_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) zero_lt_two).ne').2 ?_
    have h : generator σ T q = -1 := generator_selectionMeanAbsorptionTime σ hq
    rw [generator] at h
    linarith
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).2
    ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).2
        ⟨hd', by simp, contDiffOn_zero.2 hdd⟩⟩

-- A global test function agreeing with the mean time near the smaller closed interval.
private theorem exists_test (σ : ℝ) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ x ∈ Icc e (1 - e),
      f x = selectionMeanAbsorptionTime σ x ∧ generator σ f x = -1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - e / 2, 1 / 2 - e / 4, by linarith, by linarith⟩
  let T := selectionMeanAbsorptionTime σ
  refine ⟨fun x => b x * T x, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact (b.contDiffAt (n := 2)).mul
        ((contDiffOn_time σ).contDiffAt (Ioo_mem_nhds hx.1 hx.2))
    · have hdist : b.rOut < dist x (1 / 2) := by
        rw [Real.dist_eq, lt_abs]
        change 1 / 2 - e / 4 < x - 1 / 2 ∨ 1 / 2 - e / 4 < -(x - 1 / 2)
        simp only [mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with hx | hx <;> [right; left] <;> linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        hdist] with y hy
      exact (congrArg (· * T y) (b.zero_of_le_dist (le_of_lt hy))).trans (zero_mul _)
  · have hb : x ∈ Metric.ball (1 / 2 : ℝ) b.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -(1 / 2 - e / 2) < _ ∧ _ < 1 / 2 - e / 2
      constructor <;> linarith [hx.1, hx.2]
    have h : (fun y => b y * T y) =ᶠ[𝓝 x] T := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hb] with y hy using
        (congrArg (· * T y) hy).trans (one_mul _)
    refine ⟨h.eq_of_nhds, ?_⟩
    rw [generator, h.deriv.deriv_eq, h.deriv_eq, ← generator]
    exact generator_selectionMeanAbsorptionTime σ ⟨he.trans_le hx.1, by linarith [hx.2]⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {σ p : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

-- For a path on nonnegative time the hitting set is just the preimage of the closed set.
private theorem mem_at_first_hit {ω : Ω} {C : Set ℝ} (hu : Continuous fun i => X i ω)
    (hC : IsClosed C) (h : hittingAfter X C 0 ω ≠ ⊤) : X (hittingAfter X C 0 ω).untopA ω ∈ C := by
  unfold hittingAfter at h ⊢
  split
  · rename_i hasHit
    simp only [zero_le, true_and, WithTop.untopA, WithTop.untopD_coe] at hasHit ⊢
    exact (hC.preimage hu).csInf_mem hasHit (OrderBot.bddBelow _)
  · rename_i noHit
    exact (h (ite_eq_right noHit)).elim

-- The infimum of the distances on [0, t] is measurable at t, and compactness makes
-- it a minimum. Its zero set is exactly the event that a hit has occurred by t.
private theorem stopping_first_hit (hX : IsWrightFisherSolution σ ℱ μ X) {C : Set ℝ}
    (hC : IsClosed C) : IsStoppingTime ℱ (hittingAfter X C 0) := by
  intro t
  let d := fun s : Icc (0 : ℝ≥0) t => fun ω => infEDist (X s ω) C
  have hd (ω : Ω) : Continuous fun s => d s ω :=
    continuous_infEDist.comp ((hX.2.1 ω).comp continuous_subtype_val)
  have hm : Measurable[ℱ t] (⨅ s, d s) := by
    let _ := ℱ t
    exact measurable_iInf_of_upperSemicontinuous (f := d)
      (fun s => ((hX.2.2.1.adapted s.val).mono (ℱ.mono s.property.2) le_rfl).infEDist)
      fun ω => (hd ω).upperSemicontinuous
  convert hm (measurableSet_singleton (0 : ℝ≥0∞)) using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, iInf_apply]
  constructor
  · intro h
    have htop := ne_top_of_le_ne_top WithTop.coe_ne_top h
    have hle : (hittingAfter X C 0 ω).untopA ≤ t := by
      rw [← WithTop.coe_le_coe, WithTop.untopA_eq_untop htop, WithTop.coe_untop]
      exact h
    apply le_antisymm _ bot_le
    exact iInf_le_of_le ⟨_, zero_le, hle⟩
      (infEDist_zero_of_mem (mem_at_first_hit (hX.2.1 ω) hC htop)).le
  · intro h
    obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMinOn
      ⟨⟨0, le_rfl, zero_le⟩, mem_univ _⟩ (hd ω).continuousOn
    have hz : d s ω = 0 := le_antisymm
      ((le_iInf (fun j => hs (mem_univ j))).trans h.le) bot_le
    have hc : X s ω ∈ C := hC.closure_eq ▸ mem_closure_iff_infEDist_zero.2 hz
    exact (hittingAfter_le_of_mem s.property.1 hc).trans (mod_cast s.property.2)

private noncomputable def margin (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private noncomputable def exit (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  min (hittingAfter X (Ioo (margin n) (1 - margin n))ᶜ 0 ω) (n : ℝ≥0)

private theorem exit_le (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : exit X n ω ≤ (n : ℝ≥0) :=
  min_le_right _ _

private theorem coe_exit (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ((exit X n ω).untopA : WithTop ℝ≥0) = exit X n ω := by
  rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top (exit_le X n ω)),
    WithTop.coe_untop]

private theorem mono_exit (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone fun n => (exit X n ω).untopA := by
  intro i j hij
  rw [← WithTop.coe_le_coe, coe_exit, coe_exit]
  have he : margin j ≤ margin i := one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) _)
  exact min_le_min (hittingAfter_apply_anti X 0 ω
    (compl_subset_compl.mpr (Ioo_subset_Ioo he (sub_le_sub_left he 1)))) (by exact_mod_cast hij)

private theorem tendsto_exit (hX : IsWrightFisherSolution σ ℱ μ X) {ω : Ω}
    (hit : ∃ t, X t ω = 0 ∨ X t ω = 1) :
    Tendsto (fun n => (exit X n ω).untopA) atTop (𝓝 (absorptionTime X ω)) ∧
      (X (absorptionTime X ω) ω = 0 ∨ X (absorptionTime X ω) ω = 1) := by
  have hc : IsClosed {t | X t ω = 0 ∨ X t ω = 1} :=
    (isClosed_eq (hX.2.1 ω) continuous_const).union (isClosed_eq (hX.2.1 ω) continuous_const)
  have hτ : X (absorptionTime X ω) ω = 0 ∨ X (absorptionTime X ω) ω = 1 :=
    hc.csInf_mem hit (OrderBot.bddBelow _)
  have hle : ∀ n, (exit X n ω).untopA ≤ absorptionTime X ω := by
    intro n
    rw [← WithTop.coe_le_coe, coe_exit]
    refine (min_le_left _ _).trans (hittingAfter_le_of_mem zero_le ?_)
    have he : 0 < margin n := by unfold margin; positivity
    intro h
    rcases hτ with hτ | hτ <;> linarith [h.1, h.2]
  let t := ⨆ n, (exit X n ω).untopA
  have ht : t ≤ absorptionTime X ω := ciSup_le hle
  have hl : Tendsto (fun n => (exit X n ω).untopA) atTop (𝓝 t) :=
    tendsto_atTop_ciSup (mono_exit X ω) ⟨_, forall_mem_range.2 hle⟩
  suffices h : absorptionTime X ω ≤ t from ⟨(le_antisymm ht h) ▸ hl, hτ⟩
  by_contra! h
  have hne : ¬(X t ω = 0 ∨ X t ω = 1) := fun hx =>
    h.not_ge (csInf_le (OrderBot.bddBelow {s | X s ω = 0 ∨ X s ω = 1}) hx)
  have hpos : 0 < X t ω := (hX.1 t ω).1.lt_of_ne fun he => hne (.inl he.symm)
  have hlt : X t ω < 1 := (hX.1 t ω).2.lt_of_ne fun he => hne (.inr he)
  have hm : Tendsto margin atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx := (hX.2.1 ω).continuousAt.tendsto.comp hl
  have hright : X t ω < 1 - 0 := by simpa
  obtain ⟨n, hn, hlower, hupper⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (absorptionTime X ω))).and
    ((hm.eventually_lt hx hpos).and (hx.eventually_lt (hm.const_sub 1) hright))).exists
  have he : exit X n ω < (n : ℝ≥0) := by
    rw [← coe_exit, WithTop.coe_lt_coe]
    exact (hle n).trans_lt hn
  have heq : exit X n ω = hittingAfter X (Ioo (margin n) (1 - margin n))ᶜ 0 ω :=
    min_eq_left (lt_of_not_ge fun hge => he.not_ge (le_min hge le_rfl)).le
  have hmem := mem_at_first_hit (X := X) (hX.2.1 ω)
    (isOpen_Ioo (a := margin n) (b := 1 - margin n)).isClosed_compl
    (heq ▸ ne_top_of_le_ne_top WithTop.coe_ne_top (exit_le X n ω))
  rw [← heq] at hmem
  exact hmem ⟨hlower, hupper⟩

-- Before a positive exit the path lies in the open interval; continuity includes the
-- exit point in the closed interval. An immediate exit needs no restriction on X₀.
private theorem stopped_identity (hX : IsWrightFisherSolution σ ℱ μ X) (n : ℕ)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (margin n) (1 - margin n),
      f x = selectionMeanAbsorptionTime σ x ∧ generator σ f x = -1) (ω : Ω) :
    let t := (exit X n ω).untopA
    f (X t ω) - f (X 0 ω) - (∫ r in (0 : ℝ)..(t : ℝ), generator σ f (X r.toNNReal ω)) =
      selectionMeanAbsorptionTime σ (X t ω) - selectionMeanAbsorptionTime σ (X 0 ω) + t := by
  intro t
  rcases (zero_le (a := t)).eq_or_lt with ht | ht
  · simp [← ht]
  have hsub : Iio t ⊆ (fun s => X s ω) ⁻¹' Icc (margin n) (1 - margin n) := by
    intro s hs
    have h : (s : WithTop ℝ≥0) < exit X n ω := by
      rw [← coe_exit, WithTop.coe_lt_coe]
      exact hs
    exact Ioo_subset_Icc_self (not_not.mp (notMem_of_lt_hittingAfter
      (h.trans_le (min_le_left _ _)) zero_le))
  have hclosed := closure_minimal hsub (isClosed_Icc.preimage (hX.2.1 ω))
  rw [closure_Iio' (a := t) ⟨0, ht⟩] at hclosed
  have hm : ∀ s ≤ t, X s ω ∈ Icc (margin n) (1 - margin n) := fun _ hs => hclosed hs
  have hi : (∫ r in (0 : ℝ)..(t : ℝ), generator σ f (X r.toNNReal ω)) =
      ∫ _ in (0 : ℝ)..(t : ℝ), (-1 : ℝ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hr
    exact (hf _ (hm _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2
  rw [hi, (hf _ (hm t le_rfl)).1, (hf _ (hm 0 zero_le)).1]
  simp

variable [IsProbabilityMeasure μ]

private theorem integral_exit (hX : IsWrightFisherSolution σ ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (n : ℕ) :
    Integrable (fun ω => ((exit X n ω).untopA : ℝ)) μ ∧
      Integrable (fun ω => selectionMeanAbsorptionTime σ (stoppedValue X (exit X n) ω)) μ ∧
      ∫ ω, ((exit X n ω).untopA : ℝ) ∂μ = selectionMeanAbsorptionTime σ p -
        ∫ ω, selectionMeanAbsorptionTime σ (stoppedValue X (exit X n) ω) ∂μ := by
  have he : IsStoppingTime ℱ (exit X n) :=
    (stopping_first_hit hX isOpen_Ioo.isClosed_compl).min_const n
  have hi : Integrable (fun ω => ((exit X n ω).untopA : ℝ)) μ := by
    refine Integrable.of_bound he.measurable'.untopA.coe_nnreal_real.aestronglyMeasurable
      (n : ℝ≥0) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe, ← WithTop.coe_le_coe,
      coe_exit]
    exact exit_le X n ω
  obtain ⟨f, hf, htest⟩ := exists_test σ (e := margin n) (by unfold margin; positivity)
    (by unfold margin; rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  let M := fun (t : ℝ≥0) ω => f (X t ω) - f (X 0 ω) -
    ∫ r in (0 : ℝ)..(t : ℝ), generator σ f (X r.toNNReal ω)
  have hM : Martingale M ℱ μ := hX.2.2.2 f hf
  have hcont : ∀ ω, Continuous fun t => M t ω := by
    intro ω
    have hg : Continuous fun r : ℝ => generator σ f (X r.toNNReal ω) :=
      (continuous_generator σ hf).comp ((hX.2.1 ω).comp continuous_real_toNNReal)
    exact ((hf.continuous.comp (hX.2.1 ω)).sub continuous_const).sub
      ((intervalIntegral.continuous_primitive (μ := volume)
        (fun a b => hg.intervalIntegrable a b) 0).comp NNReal.continuous_coe)
  have hstop := stoppedValue_ae_eq_condExp_of_le_of_continuous hM hcont he
    (isStoppingTime_const ℱ (n : ℝ≥0)) (exit_le X n) (n := n) (fun _ => le_rfl)
  rw [stoppedValue_const] at hstop
  have hs : Integrable (stoppedValue M (exit X n)) μ := integrable_condExp.congr hstop.symm
  have hzero : ∫ ω, stoppedValue M (exit X n) ω ∂μ = 0 := by
    rw [integral_congr_ae hstop, integral_condExp he.measurableSpace_le]
    simpa only [setIntegral_univ, M, NNReal.coe_zero, intervalIntegral.integral_same,
      sub_self, integral_zero] using
      (hM.setIntegral_eq (zero_le (a := (n : ℝ≥0))) MeasurableSet.univ).symm
  let T := selectionMeanAbsorptionTime σ
  have heq : (fun ω => T (stoppedValue X (exit X n) ω)) =ᵐ[μ]
      fun ω => stoppedValue M (exit X n) ω - ((exit X n ω).untopA : ℝ) + T p := by
    filter_upwards [h0] with ω hω
    simp only [stoppedValue, M, stopped_identity hX n htest, hω, T]
    ring
  refine ⟨hi, ((hs.sub hi).add (integrable_const _)).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add (hs.sub' hi) (integrable_const _),
    integral_sub hs hi, hzero, integral_const, probReal_univ, one_smul]
  unfold T
  ring

/-- **Mean absorption time under selection, process form.** For real `σ` and `p`, if `X`
solves the Wright–Fisher martingale problem with selection coefficient `σ` under a probability
measure `μ` and `X 0 = p` almost surely, its time to loss or fixation is integrable with mean
`selectionMeanAbsorptionTime σ p` in units of `2N` generations. The initial frequency lies in
`[0, 1]`, with mean time zero at either endpoint.

Source: [R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed.
(§7.6, Theorem 7.12 with `f = 1`; §7.7, (7.37); §7.8, (7.43) and (7.48))][durrett2008dna]
(not read; unverified). -/
theorem integral_absorptionTime_selection (hX : IsWrightFisherSolution σ ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) :
    Integrable (fun ω => (absorptionTime X ω : ℝ)) μ ∧
      ∫ ω, (absorptionTime X ω : ℝ) ∂μ = selectionMeanAbsorptionTime σ p := by
  let T := selectionMeanAbsorptionTime σ
  let t := fun n ω => ((exit X n ω).untopA : ℝ)
  let τ := fun ω => (absorptionTime X ω : ℝ)
  have hc := continuousOn_selectionMeanAbsorptionTime σ
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => t n ω) atTop (𝓝 (τ ω)) ∧
      Tendsto (fun n => T (stoppedValue X (exit X n) ω)) atTop (𝓝 0) := by
    filter_upwards [ae_exists_absorbed hX] with ω ⟨s, hs⟩
    obtain ⟨hl, hb⟩ := tendsto_exit hX (ω := ω) ⟨s, hs.imp (· s le_rfl) (· s le_rfl)⟩
    refine ⟨NNReal.continuous_coe.continuousAt.tendsto.comp hl, ?_⟩
    have hz : T (X (absorptionTime X ω) ω) = 0 := by
      rcases hb with hb | hb <;> rw [hb]
      · exact selectionMeanAbsorptionTime_left σ
      · exact selectionMeanAbsorptionTime_right σ
    rw [← hz]
    exact (hc _ (hX.1 _ ω)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(hX.2.1 ω).continuousAt.tendsto.comp hl, Eventually.of_forall fun n => hX.1 _ ω⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hT : Tendsto (fun n => ∫ ω, T (stoppedValue X (exit X n) ω) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => C)
      (F := fun n ω => T (stoppedValue X (exit X n) ω)) (f := fun _ => 0)
      (fun n => (integral_exit hX h0 n).2.1.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => hC _ (hX.1 _ ω)) (hlim.mono fun _ h => h.2)
  have hmean : Tendsto (fun n => ∫ ω, t n ω ∂μ) atTop (𝓝 (T p)) := by
    simpa only [sub_zero] using (hT.const_sub (T p)).congr
      (fun n => (integral_exit hX h0 n).2.2.symm)
  have hi : ∀ n, Integrable (t n) μ := fun n => (integral_exit hX h0 n).1
  have hm : ∀ᵐ ω ∂μ, Monotone fun n => t n ω := ae_of_all _ fun ω _ _ h =>
    NNReal.coe_le_coe.mpr (mono_exit X ω h)
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => t n ω) atTop (𝓝 (τ ω)) := hlim.mono fun _ h => h.1
  have hτ : Integrable τ μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) ht,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => NNReal.coe_nonneg _)).2 ?_⟩
    have hl := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (f := fun n ω => ENNReal.ofReal (t n ω)) (F := fun ω => ENNReal.ofReal (τ ω))
      (fun n => (hi n).aemeasurable.ennreal_ofReal)
      (hm.mono fun _ h _ _ hij => ENNReal.ofReal_le_ofReal (h hij))
      (ht.mono fun _ h => ENNReal.tendsto_ofReal h)
    have heq := tendsto_nhds_unique hl ((ENNReal.tendsto_ofReal hmean).congr fun n =>
      ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => NNReal.coe_nonneg _))
    exact heq.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hτ, tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hi hτ hm ht) hmean⟩

end MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
