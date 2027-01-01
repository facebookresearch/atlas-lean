/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Reach
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Stationary laws on an exact face

Transport preserves the common part of two stationary laws. If they differ, the two
remaining parts are nonzero disjoint stationary measures. Both must visit the same small
ball, contradicting local comparison of their transition laws.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}

/-- A one-sided bound on the differences of integrals of continuous `[0,1]`-valued
payoffs against two probability laws also bounds their differences on Borel sets. -/
public theorem set_bound {μ ν : Measure State} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (h : ∀ f : State → ℝ, Continuous f → (∀ z, f z ∈ Icc 0 1) →
      (∫ z, f z ∂μ) - (∫ z, f z ∂ν) ≤ C) {A : Set State} (ha : MeasurableSet A) :
    μ.real A - ν.real A ≤ C := by
  by_contra! hlt
  let δ := (μ.real A - ν.real A - C) / 3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨K, hk, ck, ek⟩ := ha.exists_isCompact_sdiff_lt (measure_ne_top μ A)
    (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨L, hl, cl, el⟩ := ha.compl.exists_isCompact_sdiff_lt (measure_ne_top ν Aᶜ)
    (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨f, fl, fk, hf⟩ := exists_continuous_zero_one_of_isClosed cl.isClosed ck.isClosed
    (disjoint_compl_left.mono hl hk)
  have int (ρ : Measure State) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf z).1]; exact (hf z).2)
  have bm : μ.real K ≤ ∫ z, f z ∂μ := by
    rw [← integral_indicator_one ck.measurableSet]
    refine integral_mono ((integrable_const _).indicator ck.measurableSet) (int _) ?_
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, fk hz]
    rw [indicator_of_notMem hz]
    exact (hf z).1
  have bn : (∫ z, f z ∂ν) ≤ ν.real Lᶜ := by
    rw [← integral_indicator_one cl.measurableSet.compl]
    refine integral_mono (int _) ((integrable_const _).indicator cl.measurableSet.compl) ?_
    intro z
    by_cases hz : z ∈ L
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hz), fl hz]; exact le_rfl
    rw [indicator_of_mem (mem_compl hz)]
    exact (hf z).2
  have ek' : μ.real (A \ K) < δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hd.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr ek
  have el' : ν.real (Aᶜ \ L) < δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hd.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr el
  rw [measureReal_sdiff hk ck.measurableSet] at ek'
  rw [measureReal_sdiff hl cl.measurableSet, measureReal_compl ha] at el'
  rw [measureReal_compl cl.measurableSet] at bn
  unfold δ at ek' el'
  linarith [h _ f.continuous hf]

/-- A measure invariant under all transitions, not necessarily normalized. -/
@[expose] public def Stationary (P : Kernel State Trajectory) (μ : Measure State) : Prop :=
  ∀ t, transition P t ∘ₘ μ = μ

variable {μ ν : Measure State} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
private theorem common [IsMarkovKernel P] (hm : Stationary P μ) (hn : Stationary P ν) :
    Stationary P (μ ⊓ ν) := by
  have : IsFiniteMeasure (μ ⊓ ν) := ⟨(inf_le_left (a := μ) (b := ν) univ).trans_lt
    (measure_lt_top _ _)⟩
  intro t
  have mono {ξ ρ : Measure State} [IsFiniteMeasure ξ] (hle : ξ ≤ ρ) :
      transition P t ∘ₘ ξ ≤ transition P t ∘ₘ ρ := by
    calc
      _ ≤ transition P t ∘ₘ (ρ - ξ) + transition P t ∘ₘ ξ := Measure.le_add_left le_rfl
      _ = _ := by rw [← Measure.comp_add, Measure.sub_add_cancel_of_le hle]
  apply Measure.eq_of_le_of_measure_univ_eq _ Measure.comp_apply_univ
  exact le_inf ((mono (show μ ⊓ ν ≤ μ from inf_le_left)).trans_eq (hm t))
    ((mono (show μ ⊓ ν ≤ ν from inf_le_right)).trans_eq (hn t))

omit [IsFiniteMeasure ν] in
private theorem remainder [IsMarkovKernel P] (hm : Stationary P μ) (hn : Stationary P ν) :
    Stationary P (μ - μ ⊓ ν) := by
  have : IsFiniteMeasure (μ ⊓ ν) := ⟨((show μ ⊓ ν ≤ μ from inf_le_left) univ).trans_lt
    (measure_lt_top _ _)⟩
  intro t
  have e := Measure.sub_add_cancel_of_le (show μ ⊓ ν ≤ μ from inf_le_left)
  have a : transition P t ∘ₘ (μ - μ ⊓ ν) + μ ⊓ ν = μ := by
    have h := congrArg (fun ρ => transition P t ∘ₘ ρ) e
    rwa [Measure.comp_add, common hm hn t, hm t] at h
  exact (Measure.add_sub_cancel (μ := transition P t ∘ₘ (μ - μ ⊓ ν)) (ν := μ ⊓ ν)).symm.trans
    (congrArg (· - μ ⊓ ν) a)

private theorem disjoint_parts (μ ν : Measure State) [IsFiniteMeasure μ] :
    (μ - μ ⊓ ν).MutuallySingular (ν - μ ⊓ ν) := by
  have : IsFiniteMeasure (μ ⊓ ν) := ⟨((show μ ⊓ ν ≤ μ from inf_le_left) univ).trans_lt
    (measure_lt_top _ _)⟩
  apply Measure.mutuallySingular_of_disjoint
  intro ρ h₁ h₂
  change ρ ≤ 0
  apply Measure.le_of_add_le_add_left (μ := μ ⊓ ν)
  rw [add_zero, add_comm]
  exact le_inf ((add_le_add_left h₁ _).trans_eq (Measure.sub_add_cancel_of_le inf_le_left))
    ((add_le_add_left h₂ _).trans_eq (Measure.sub_add_cancel_of_le inf_le_right))

omit [IsFiniteMeasure μ] in
/-- Every nonzero stationary measure concentrated on a nonempty exact face of a
Kolmogorov diffusion under the standing assumptions assigns positive mass to the preimage
of every open ball of positive radius in the active log coordinates. -/
public theorem Stationary.support [Nonempty S] (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (hm : Stationary P μ) (hμ : μ ≠ 0)
    (hf : ∀ᵐ x ∂μ, x ∈ Face.states S) (v : S → ℝ) {r : ℝ} (hr : 0 < r) :
    μ (Face.chart S ⁻¹' ball v r) ≠ 0 := by
  intro he
  have : NeBot (ae μ) := ae_neBot.mpr hμ
  have h (n : ℕ) : ∀ᵐ x ∂μ, x ∉ Face.box S n := by
    obtain ⟨t, _, p, hp', ht⟩ := Face.reach hd hp (S := S) (R := (n : ℝ)) (by positivity) v hr
    have he' := measure_eq_zero_iff_ae_notMem.mp he
    rw [← hm t] at he'
    filter_upwards [Measure.ae_ae_of_ae_comp he'] with x hx hbox
    have hb := hp'.trans_le (ht x hbox)
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr hx, ENNReal.toReal_zero] at hb
    exact lt_irrefl _ hb
  obtain ⟨x, hx, hb⟩ := (hf.and (ae_all_iff.mpr h)).exists
  obtain ⟨n, hn⟩ := exists_nat_gt ‖Face.chart S x‖
  exact hb n ⟨Face.chart S x, by simpa using hn.le, Face.point_logs hx⟩

private theorem not_singular [Nonempty S] (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (hm : Stationary P μ) (hn : Stationary P ν)
    (hμ : μ ≠ 0) (hν : ν ≠ 0) (hf : ∀ᵐ x ∂μ, x ∈ Face.states S)
    (hg : ∀ᵐ x ∂ν, x ∈ Face.states S) : ¬μ.MutuallySingular ν := by
  have := hp.probability
  rintro ⟨A, ha, em, en⟩
  obtain ⟨t, _, r, hr, h⟩ := Face.local_overlap (S := S) hd hp 0 (show (0 : ℝ) < 1 / 2 by norm_num)
  have pick {ρ : Measure State} [IsFiniteMeasure ρ] (hs : Stationary P ρ) (hnz : ρ ≠ 0)
      (hc : ∀ᵐ x ∂ρ, x ∈ Face.states S) {B : Set State} (hb : ρ B = 0) :
      ∃ x ∈ Face.states S, Face.chart S x ∈ ball 0 r ∧ transition P t x B = 0 := by
    have e := measure_eq_zero_iff_ae_notMem.mp hb
    rw [← hs t] at e
    have he := Measure.ae_ae_of_ae_comp e
    have p := frequently_ae_mem_iff.mpr (hs.support hd hp hnz hc 0 hr)
    obtain ⟨x, hx, hx', hz⟩ := (p.and_eventually (hc.and he)).exists
    exact ⟨x, hx', hx, measure_eq_zero_iff_ae_notMem.mpr hz⟩
  obtain ⟨x, hx, bx, ex⟩ := pick hm hμ hf em
  obtain ⟨y, hy, by', ey⟩ := pick hn hν hg en
  have he := set_bound (μ := transition P t y) (ν := transition P t x) (C := 1 / 2) (by
    intro f cf bf
    have e (z) (hz : z ∈ Face.states S) : (∫ w, f w ∂transition P t z) =
        ∫ ω, (f ∘ Face.point S) (Face.chart S (ω t)) ∂P z := by
      rw [integral_transition _ _ _ cf.measurable]
      apply integral_congr_ae
      filter_upwards [Face.paths hp hz] with ω hω
      exact congrArg f (Face.point_logs (hω t)).symm
    rw [e x hx, e y hy]
    exact (le_abs_self _).trans (h y hy by' x hx bx _ (cf.comp (Face.lip_point S).continuous)
      (fun z => (abs_of_nonneg (bf _).1).trans_le (bf _).2))) ha
  have hey := (mem_ae_iff_prob_eq_one ha).mp (show A ∈ ae (transition P t y) from ey)
  rw [measureReal_def, measureReal_def, ex, hey] at he
  norm_num at he

/-- Any two invariant probability laws supported on the same nonempty exact face are
equal, under the standing assumptions and the Kolmogorov diffusion hypotheses. -/
public theorem invariant_unique [Nonempty S] (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) {π ρ : ProbabilityMeasure State}
    (hπ : IsInvariant P π) (hρ : IsInvariant P ρ)
    (hf : ∀ᵐ x ∂(π : Measure State), x ∈ Face.states S)
    (hg : ∀ᵐ x ∂(ρ : Measure State), x ∈ Face.states S) : π = ρ := by
  have := hp.probability
  by_contra e
  have nz {π ρ : ProbabilityMeasure State} (he : π ≠ ρ) :
      (π : Measure State) - ((π : Measure State) ⊓ (ρ : Measure State)) ≠ 0 := by
    intro hz
    have : IsFiniteMeasure ((π : Measure State) ⊓ (ρ : Measure State)) :=
      ⟨((show (π : Measure State) ⊓ (ρ : Measure State) ≤ (π : Measure State) from
        inf_le_left) univ).trans_lt (measure_lt_top _ _)⟩
    have h := Measure.sub_add_cancel_of_le
      (show (π : Measure State) ⊓ (ρ : Measure State) ≤ (π : Measure State) from inf_le_left)
    rw [hz, zero_add] at h
    apply he
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.eq_of_le_of_measure_univ_eq (h.symm.trans_le inf_le_right) (by simp)
  have hr := remainder (μ := π) (ν := ρ) (P := P) hπ hρ
  have hr' := remainder (μ := ρ) (ν := π) (P := P) hρ hπ
  rw [inf_comm] at hr'
  have hne := nz (Ne.symm e)
  rw [inf_comm] at hne
  exact not_singular hd hp hr hr' (nz e) hne (ae_mono Measure.sub_le hf)
    (ae_mono Measure.sub_le hg) (disjoint_parts _ _)

end WantedExt.Biology.StochasticRockPaperScissorsWanted
