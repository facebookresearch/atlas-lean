/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extinction times of pruned Crump–Mode–Jagers processes

Addresses are lists with the most recent child index first. The unpruned birth time at each
address depends only on earlier generations. The lifetime at that address may be dependent
on the individual's own contact process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Pruned
namespace CMJ

/-- A life history consists of a nonnegative infectious period and a sequence of contact ages.
An unused index has age `∞`. Different indices can have the same age. -/
abbrev History := ℝ≥0 × (ℕ → ℝ≥0∞)

/-- Birth times in the unpruned process. The initial individual `[]` is born at zero.
The child `j :: a` is born at contact `j` of `a` if that contact occurs during its life,
including the endpoint. An absent individual has birth time `∞`. -/
noncomputable def birthTime (z : List ℕ → History) : List ℕ → ℝ≥0∞
  | [] => 0
  | j :: a => birthTime z a + if (z a).2 j ≤ (z a).1 then (z a).2 j else ∞

/-- Retain the root. Retain a child exactly when its parent is retained, the contact occurs
within the parent's life, and the child's mark exceeds the immune fraction at birth. Thus
removing a birth removes all its descendants. -/
def retained (z : List ℕ → History) (u : List ℕ → ℝ) (α : ℝ≥0 → Icc (0 : ℝ) 1) : List ℕ → Prop
  | [] => True
  | j :: a => retained z u α a ∧ (z a).2 j ≤ (z a).1 ∧
      (α (birthTime z (j :: a)).toNNReal).val < u (j :: a)

/-- The infimum of times with no retained individual alive. An individual is alive from
birth up to but not including death. The result is `∞` if there is no finite zero time. -/
noncomputable def extinctionTime (z : List ℕ → History) (u : List ℕ → ℝ)
    (α : ℝ≥0 → Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  sInf {t | ∀ a, retained z u α a → birthTime z a ≤ t → birthTime z a + (z a).1 ≤ t}

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → List ℕ → History}

private lemma measurable_birthTime (hm : ∀ a, Measurable fun ω => X ω a) (a : List ℕ) :
    Measurable (fun ω => birthTime (X ω) a) := by
  induction a with
  | nil => simp only [birthTime]; exact measurable_const
  | cons j a ih =>
    simp only [birthTime]
    have hj := (measurable_pi_apply j).comp (hm a).snd
    exact ih.add (hj.ite (measurableSet_le hj (hm a).fst.coe_nnreal_ennreal) measurable_const)

private lemma birthTime_congr {z z' : List ℕ → History} (a : List ℕ)
    (h : ∀ b : List ℕ, b.length < a.length → z b = z' b) : birthTime z a = birthTime z' a := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    have ha : a.length < (j :: a).length := Nat.lt_succ_self _
    rw [birthTime, birthTime, ih (fun b hb => h b (hb.trans ha)), h a ha]

variable {μ : Measure Ω}

private lemma birthTime_indep_lifetime (hm : ∀ a, Measurable fun ω => X ω a)
    (hi : iIndepFun (fun a ω => X ω a) μ) (a : List ℕ) :
    IndepFun (fun ω => birthTime (X ω) a) (fun ω => (X ω a).1) μ := by
  let S := {b : List ℕ | b.length < a.length}
  let T : Set (List ℕ) := {a}
  let extend (y : S → History) (b : List ℕ) : History :=
    if h : b.length < a.length then y ⟨b, h⟩ else 0
  have he (b : List ℕ) : Measurable fun y => extend y b := by
    by_cases h : b.length < a.length
    · simp only [extend, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [extend, dite_eq_right h]
      exact measurable_const
  have hd : Disjoint S T := by simp [S, T]
  have h := (hi.indepFun_set S T hd hm).comp (measurable_birthTime he a)
    (show Measurable (fun y : T → History => (y ⟨a, rfl⟩).1) from
      (measurable_pi_apply _).fst)
  refine h.congr (ae_of_all μ fun ω => birthTime_congr a ?_) (EventuallyEq.rfl)
  intro b hb
  simp [extend, hb]

-- Exclude deaths at t simultaneously for all potential individuals, before pruning.
private lemma death_ne [IsProbabilityMeasure μ] (hm : ∀ a, Measurable fun ω => X ω a)
    (hi : iIndepFun (fun a ω => X ω a) μ) (hn : ∀ a s, μ {ω | (X ω a).1 = s} = 0)
    (t : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ a, birthTime (X ω) a + (X ω a).1 ≠ (t : ℝ≥0∞) := by
  refine ae_all_iff.mpr fun a => ?_
  let A := {p : ℝ≥0∞ × ℝ≥0 | p.1 + (p.2 : ℝ≥0∞) = t}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd.coe_nnreal_ennreal) measurable_const
  have hb := measurable_birthTime hm a
  have hl := (hm a).fst
  rw [ae_iff]
  simp only [not_not]
  change μ ((fun ω => (birthTime (X ω) a, (X ω a).1)) ⁻¹' A) = 0
  rw [← Measure.map_apply (hb.prodMk hl) hA,
    (birthTime_indep_lifetime hm hi a).map_prod_eq_prod_map_map hb.aemeasurable hl.aemeasurable,
    Measure.prod_apply hA]
  have hz (x : ℝ≥0∞) : μ.map (fun ω => (X ω a).1) (Prod.mk x ⁻¹' A) = 0 := by
    have hm' : MeasurableSet (Prod.mk x ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hl hm']
    refine measure_mono_null ?_ (hn a (t - x.toNNReal))
    intro ω hw
    change x + ((X ω a).1 : ℝ≥0∞) = t at hw
    have hx : x ≠ ∞ := by rintro rfl; simp at hw
    have h := congrArg ENNReal.toNNReal hw
    rw [ENNReal.toNNReal_add hx ENNReal.coe_ne_top, ENNReal.toNNReal_coe,
      ENNReal.toNNReal_coe] at h
    change (X ω a).1 = t - x.toNNReal
    rw [← h, add_tsub_cancel_left]
  simp [hz]

-- At a zero time even a retained descendant must already be dead: each birth occurs
-- by the death of the preceding generation.
private lemma extinctionTime_le_iff (z : List ℕ → History) (u : List ℕ → ℝ)
    (α : ℝ≥0 → Icc (0 : ℝ) 1) (t : ℝ≥0∞) :
    extinctionTime z u α ≤ t ↔ ∀ a, retained z u α a → birthTime z a + (z a).1 ≤ t := by
  constructor
  · intro ht a ha
    refine le_trans (le_sInf ?_) ht
    intro s hs
    induction a with
    | nil => exact hs [] ha (by simp [birthTime])
    | cons j a ih =>
      apply hs _ ha
      rw [retained] at ha
      rw [birthTime, ite_eq_left ha.2.1]
      exact (add_le_add le_rfl ha.2.1).trans (ih ha.1)
  · exact fun h => sInf_le fun a ha _ => h a ha

/-- Measurable life histories, marks and vaccination schedule give a measurable, possibly
infinite extinction time. No independence or non-explosion is required here. -/
theorem measurable_extinctionTime (hm : ∀ a, Measurable fun ω => X ω a)
    {u : Ω → List ℕ → ℝ} (hu : ∀ a, Measurable fun ω => u ω a)
    {α : ℝ≥0 → Icc (0 : ℝ) 1} (hα : Measurable α) :
    Measurable (fun ω => extinctionTime (X ω) (u ω) α) := by
  have hr (a : List ℕ) : MeasurableSet {ω | retained (X ω) (u ω) α a} := by
    induction a with
    | nil => simp [retained]
    | cons j a ih =>
      simp only [retained, ofPred_and]
      have hj := (measurable_pi_apply j).comp (hm a).snd
      have hb := (measurable_birthTime hm (j :: a)).ennreal_toNNReal
      exact ih.inter ((measurableSet_le hj (hm a).fst.coe_nnreal_ennreal).inter
        (measurableSet_lt (measurable_subtype_coe.comp (hα.comp hb)) (hu _)))
  apply measurable_of_Iic
  intro t
  simp only [preimage, mem_Iic, extinctionTime_le_iff, ofPred_forall]
  exact MeasurableSet.iInter fun a => (hr a).imp (measurableSet_le
    ((measurable_birthTime hm a).add (hm a).fst.coe_nnreal_ennreal) measurable_const)

private lemma eventually_same_deaths (z : List ℕ → History) (t : ℝ≥0)
    (hf : {a | birthTime z a ≤ ((t + 1 : ℝ≥0) : ℝ≥0∞)}.Finite)
    (hn : ∀ a, birthTime z a + (z a).1 ≠ (t : ℝ≥0∞)) :
    ∀ᶠ s : ℝ≥0 in 𝓝 t, ∀ a, birthTime z a + (z a).1 ≤ (s : ℝ≥0∞) ↔
      birthTime z a + (z a).1 ≤ (t : ℝ≥0∞) := by
  have h : ∀ᶠ s : ℝ≥0 in 𝓝 t, ∀ a ∈ {a | birthTime z a ≤ ((t + 1 : ℝ≥0) : ℝ≥0∞)},
      birthTime z a + (z a).1 ≤ (s : ℝ≥0∞) ↔ birthTime z a + (z a).1 ≤ (t : ℝ≥0∞) := by
    refine (eventually_all_finite hf).mpr fun a _ => ?_
    rcases (hn a).lt_or_gt with hlt | hgt
    · filter_upwards [ENNReal.continuous_coe.continuousAt.eventually (Ioi_mem_nhds hlt)]
        with s hs using iff_of_true (le_of_lt hs) hlt.le
    · filter_upwards [ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds hgt)]
        with s hs using iff_of_false (not_le_of_gt hs) hgt.not_ge
  have ht : t < t + 1 := lt_add_one _
  filter_upwards [h, Iio_mem_nhds ht] with s hs hst a
  have hbirth : birthTime z a ≤ birthTime z a + (z a).1 := le_self_add
  constructor
  · intro ha
    exact (hs a (hbirth.trans (ha.trans (ENNReal.coe_le_coe.mpr (le_of_lt hst))))).mp ha
  · intro ha
    exact (hs a (hbirth.trans (ha.trans (ENNReal.coe_le_coe.mpr ht.le)))).mpr ha

end CMJ

open CMJ

/-- **Continuity of the extinction-time distribution.** Start a Crump–Mode–Jagers process
from one individual. Suppose the measurable life histories are independent, every infectious
period has an atomless law, and almost surely only finitely many births occur up to each finite
time. For every vaccination schedule the probability of extinction by time `t` is continuous
in finite nonnegative `t`, even when survival forever has positive probability.

The usual vaccination model takes i.i.d. uniform marks on $[0,1]$ independent of the histories.
A contact at time $s$ of a retained individual then fails to produce a child with probability
$\alpha(s)$. Pruning a birth also removes its descendants.
The result derived here allows arbitrary marks and does not require identically distributed
histories. For measurable marks and schedule the events are measurable by
`CMJ.measurable_extinctionTime`. Otherwise `μ` denotes outer measure.

Source: Frank Ball, Miguel González, Rodrigo Martínez, Maroussia Slavtchova-Bojkova,
*Stochastic monotonicity and continuity properties of functions defined on Crump-Mode-Jagers
branching processes, with application to vaccination in epidemic modelling*, Bernoulli 20(4)
(2014), 2076–2101, https://doi.org/10.3150/13-bej551, arXiv version (2014),
https://doi.org/10.48550/arXiv.1410.6020 (Section 2, model and coupling construction,
Theorem 3.5) (not read; unverified). -/
theorem continuousExtinction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → List ℕ → History}
    (hm : ∀ a, Measurable fun ω => X ω a) (hi : iIndepFun (fun a ω => X ω a) μ)
    (hn : ∀ a s, μ {ω | (X ω a).1 = s} = 0)
    (hf : ∀ t : ℝ≥0, ∀ᵐ ω ∂μ, {a | birthTime (X ω) a ≤ (t : ℝ≥0∞)}.Finite)
    (u : Ω → List ℕ → ℝ) (α : ℝ≥0 → Icc (0 : ℝ) 1) :
    Continuous fun t : ℝ≥0 => μ {ω | extinctionTime (X ω) (u ω) α ≤ (t : ℝ≥0∞)} := by
  rw [continuous_iff_continuousAt]
  intro t
  let A (s : ℝ≥0) := {ω | extinctionTime (X ω) (u ω) α ≤ (s : ℝ≥0∞)}
  let D (a : List ℕ) (s : ℝ≥0) := {ω | birthTime (X ω) a + (X ω a).1 ≤ (s : ℝ≥0∞)}
  let bad (s : ℝ≥0) := {ω | ∀ a, ω ∈ D a s ↔ ω ∈ D a t}ᶜ
  have hD (a : List ℕ) (s : ℝ≥0) : MeasurableSet (D a s) :=
    measurableSet_le ((measurable_birthTime hm a).add (hm a).fst.coe_nnreal_ennreal)
      measurable_const
  have hb : Tendsto (fun s => μ (bad s)) (𝓝 t) (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty
    · intro s
      apply MeasurableSet.compl
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun a => (hD a s).iff (hD a t)
    · filter_upwards [hf (t + 1), death_ne hm hi hn t] with ω hfin hne
      filter_upwards [eventually_same_deaths (X ω) t hfin hne] with s hs
      exact iff_of_false (fun h => h hs) (notMem_empty _)
  have agree (s : ℝ≥0) (ω : Ω) (h : ω ∉ bad s) : ω ∈ A s ↔ ω ∈ A t := by
    have hd : ∀ a, ω ∈ D a s ↔ ω ∈ D a t := not_not.mp h
    simp only [A, mem_ofPred_eq, extinctionTime_le_iff]
    exact forall_congr' fun a => imp_congr_right fun _ => hd a
  have upper (s : ℝ≥0) : μ (A s) ≤ μ (A t) + μ (bad s) := by
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    exact fun ω h => or_iff_not_imp_right.mpr fun he => (agree s ω he).mp h
  have lower (s : ℝ≥0) : μ (A t) ≤ μ (A s) + μ (bad s) := by
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    exact fun ω h => or_iff_not_imp_right.mpr fun he => (agree s ω he).mpr h
  have hlim (c : ℝ≥0∞) : Tendsto (fun s => c + μ (bad s)) (𝓝 t) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add hb
  change Tendsto (fun s => μ (A s)) (𝓝 t) (𝓝 (μ (A t)))
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun r hr => ?_⟩
  · filter_upwards [(hlim l).eventually (Iio_mem_nhds hl)] with s hs
    exact lt_of_not_ge fun h => (not_lt_of_ge ((lower s).trans (add_le_add h le_rfl))) hs
  · filter_upwards [(hlim _).eventually (Iio_mem_nhds hr)] with s hs
    exact (upper s).trans_lt hs

end Pruned
