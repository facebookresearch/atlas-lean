/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Kernel.MeasurableLIntegral
import MathlibExt.Probability.SkorokhodRepresentation

/-!
# Waiting for mutations in the slow regime

Compare one step of the waiting time with the previous time plus an independent exponential
clock. Write `D = √d L / (2 α)` for the time to fill the torus. A potential mutation between
`σ_k + 2D` and `t - D` suffices for `σ_{k+1} ≤ t`; conversely, that inequality requires one
between `max 0 (σ_k - D)` and `t + D`. The slack handles the infimum in `firstTime` without
assuming that positive volume is attained at that time.

The next process is independent of `σ_k`. Integrating its void probabilities over the two
windows bounds the cdf of `σ_{k+1}` between translates by `±3D` of the cdf of the comparison
sum. After scaling, the error tends to zero. Passing to quantiles avoids identifying a joint
law of the actual interarrival times and treats finite and infinite limiting rates together.

## References

* [B. Chao and J. Schweinsberg, *A spatial mutation model with increasing mutation rates*
  (arXiv:2108.09590v1, Sections 2.1, 3 and 3.1)][chao2021spatial]
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open Domains.Biology.CancerGenomics.SpatialMutationModel
open MathlibExt.Probability.PoissonPointProcess

namespace WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {L a c : ℝ} {η : Ω → Measure (SpaceTime d)}

/-! ### Observing a finite time window -/

private def window (H : ℝ) (m : Measure (SpaceTime d)) :=
  m.restrict {p | p.2 ≤ H}

private lemma window_meas (H : ℝ) : Measurable (window (d := d) H) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [window, Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter (measurableSet_le measurable_snd measurable_const))

private lemma cube_meas (d : ℕ) (L : ℝ) : MeasurableSet (cube d L) :=
  (measurableSet_pi (countable_univ : (univ : Set (Fin d)).Countable)).2
    (.inl fun _ _ => measurableSet_Ico)

private lemma cube_volume (d : ℕ) (hL : 0 < L) :
    volume (cube d L) = ENNReal.ofReal (L ^ d) := by
  rw [cube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico, ENNReal.ofReal_pow hL.le]

private lemma window_mass (d : ℕ) (hL : 0 < L) (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (horizonIntensity d L c t).real (cube d L ×ˢ Icc s t) = c * L ^ d * max (t - s) 0 := by
  have hi : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs
  rw [measureReal_def, horizonIntensity, Measure.coe_nnreal_smul_apply, Measure.prod_prod,
    cube, Measure.pi_pi, Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hi]
  simp [Measure.restrict_apply, Real.volume_Ico, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le, Real.coe_toNNReal _ hc.le,
    ENNReal.toReal_ofReal', mul_assoc]

private lemma void_real (ν : Measure (SpaceTime d)) [IsFiniteMeasure ν]
    {B : Set (SpaceTime d)} (hB : MeasurableSet B) :
    (poissonPointProcess ν).real {m | m B = 0} = Real.exp (-ν.real B) := by
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext; simp
  change (poissonPointProcess ν).real ((fun m => m B) ⁻¹' {0}) = _
  rw [measureReal_def, ← Measure.map_apply (Measure.measurable_coe hB) (measurableSet_singleton _),
    map_apply_eq_poissonMeasure _ hB, Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    hpre, ← measureReal_def, poissonMeasure_real_singleton]
  simp [measureReal_def]
  rfl

-- For a non-a.e.-measurable function, `Measure.map` may be a Dirac measure. On every
-- positive window the void probability is strictly between zero and one, excluding this case.
private lemma window_ae (hL : 0 < L) (hc : 0 < c) (h : IsMutationProcess P L c η) (H : ℝ) :
    AEMeasurable (fun ω => window H (η ω)) P := by
  let t := max H 1
  have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm : AEMeasurable (fun ω => window t (η ω)) P := by
    by_contra hn
    have hmap := h t
    change P.map (fun ω => window t (η ω)) = _ at hmap
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hn (NeZero.ne P)] at hmap
    have hv := void_real (horizonIntensity d L c t)
      ((cube_meas d L).prod (measurableSet_Icc (a := 0) (b := t)))
    have hlt : 0 < (horizonIntensity d L c t).real (cube d L ×ˢ Icc 0 t) := by
      rw [window_mass d hL hc le_rfl t, sub_zero, max_eq_left ht.le]; positivity
    have hlt' := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlt)
    rw [← hmap, measureReal_def, Measure.dirac_apply' _ (measurableSet_eq_fun
      (Measure.measurable_coe ((cube_meas d L).prod measurableSet_Icc)) measurable_const)] at hv
    simp only [indicator] at hv
    split at hv
    · simp only [Pi.one_apply, ENNReal.toReal_one] at hv
      exact hlt'.ne hv.symm
    · simp only [ENNReal.toReal_zero] at hv
      exact (Real.exp_pos _).ne hv
  have he : (fun ω => window H (η ω)) = window H ∘ fun ω => window t (η ω) := by
    funext ω
    have hsub : {p : SpaceTime d | p.2 ≤ H} ⊆ {p | p.2 ≤ t} :=
      fun p hp => (show p.2 ≤ H from hp).trans (le_max_left H 1)
    simp only [Function.comp_apply, window, Measure.restrict_restrict
      (measurableSet_le measurable_snd measurable_const), inter_eq_self_of_subset_left hsub]
  rw [he]
  exact (window_meas H).comp_aemeasurable hm

-- Only the finite case matters on a bounded window. Clipping gives an everywhere defined
-- kernel whose sections can be evaluated at measurable sets depending on the sample.
private def clip (m : Measure (SpaceTime d)) : Measure (SpaceTime d) := by
  classical
  exact if IsFiniteMeasure m then m else 0

private lemma clip_meas : Measurable (clip (d := d)) := by
  classical
  exact Measurable.ite FiniteMeasure.measurableSet_isFiniteMeasure measurable_id measurable_const

private lemma clip_finite (m : Measure (SpaceTime d)) : IsFiniteMeasure (clip m) := by
  unfold clip
  split
  · assumption
  · infer_instance

private lemma clip_count {n : ℕ} (x : Fin n → SpaceTime d) :
    clip (countingMeasure x) = countingMeasure x := by
  unfold clip
  exact ite_eq_left (by unfold countingMeasure; infer_instance)

private lemma ae_count {ν : Measure (SpaceTime d)} [IsFiniteMeasure ν]
    {p : Measure (SpaceTime d) → Prop} (hp : MeasurableSet {m | p m})
    (h : ∀ n (x : Fin n → SpaceTime d), p (countingMeasure x)) :
    ∀ᵐ m ∂poissonPointProcess ν, p m := by
  rw [poissonPointProcess, Measure.ae_sum_iff]
  intro n
  refine Measure.ae_smul_measure ?_ _
  exact (ae_map_iff (measurable_countingMeasure n).aemeasurable hp).2
    (Eventually.of_forall (h n))

private lemma window_finite (hL : 0 < L) (hc : 0 < c) (h : IsMutationProcess P L c η) (H : ℝ) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (window H (η ω)) := by
  apply ae_of_ae_map (window_ae hL hc h H)
  change ∀ᵐ m ∂P.map (fun ω => (η ω).restrict {p | p.2 ≤ H}), IsFiniteMeasure m
  rw [h H]
  exact ae_count FiniteMeasure.measurableSet_isFiniteMeasure
    (fun _ _ => by unfold countingMeasure; infer_instance)

private lemma mem_window {m : Measure (SpaceTime d)} {H : ℝ} {p : SpaceTime d}
    (hp : p.2 ≤ H) : p ∈ atoms (window H m) ↔ p ∈ atoms m := by
  have hs : {p} ⊆ {x : SpaceTime d | x.2 ≤ H} := singleton_subset_iff.mpr hp
  simp only [atoms, window, mem_ofPred_eq, Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_self_of_subset_left hs]

-- An uncountable existential over points is not directly a measurable operation. Instead,
-- test whether the set of qualifying atoms has positive mass. Evaluate sections twice:
-- first for the singleton mass at a varying point, then for the set of qualifying atoms.
private lemma measurable_hit {B : Type*} [MeasurableSpace B] {m : B → Measure (SpaceTime d)}
    (hm : Measurable m) (hfin : ∀ x, IsFiniteMeasure (m x)) {f : B → SpaceTime d → Prop}
    (hf : MeasurableSet {z : B × SpaceTime d | f z.1 z.2}) :
    MeasurableSet {b | ∃ p ∈ atoms (m b), f b p} := by
  let K : Kernel B (SpaceTime d) := ⟨m, hm⟩
  let K' : Kernel (B × SpaceTime d) (SpaceTime d) := ⟨fun z => m z.1, hm.comp measurable_fst⟩
  have hs : Measurable fun z : B × SpaceTime d => m z.1 {z.2} :=
    Kernel.measurable_kernel_prodMk_left_of_finite (κ := K')
      (t := {z | z.2 = z.1.2}) (measurableSet_eq_fun measurable_snd measurable_fst.snd)
      (fun z => hfin z.1)
  let A := {z : B × SpaceTime d | m z.1 {z.2} ≠ 0 ∧ f z.1 z.2}
  have hA : MeasurableSet A := (measurableSet_eq_fun hs measurable_const).compl.inter hf
  have he : {b | ∃ p ∈ atoms (m b), f b p} = {b | K b (Prod.mk b ⁻¹' A) ≠ 0} := by
    ext b
    constructor
    · rintro ⟨p, hp, hfp⟩ hn
      exact hp (measure_mono_null (singleton_subset_iff.mpr (show p ∈ Prod.mk b ⁻¹' A from
        ⟨hp, hfp⟩)) hn)
    · intro hn
      obtain ⟨p, hp⟩ := nonempty_of_measure_ne_zero hn
      exact ⟨p, hp.1, hp.2⟩
  rw [he]
  exact (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := K) hA hfin) measurable_const).compl

private lemma dist_cont (L : ℝ) :
    Continuous fun z : (Fin d → ℝ) × (Fin d → ℝ) => torusDist L z.1 z.2 := by
  simp_rw [torusDist_eq]
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => ?_)
  exact ((AddCircle.continuous_mk' L).comp (by fun_prop :
    Continuous fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 i - z.2 i)).norm.pow 2

private lemma region_meas {B : Type*} [MeasurableSpace B] (L a : ℝ)
    (m : ℕ → B → Measure (SpaceTime d)) (hm : ∀ i, Measurable (m i))
    (hfin : ∀ i b, IsFiniteMeasure (m i b)) (k : ℕ) :
    MeasurableSet {z : B × SpaceTime d | z.2.1 ∈
      typeAtLeast L a (fun i => atoms (m i z.1)) k z.2.2} := by
  induction k with
  | zero => exact measurable_snd.fst (cube_meas d L)
  | succ k ih =>
    simp only [typeAtLeast, mem_ofPred_eq]
    rw [ofPred_and]
    refine (measurable_snd.fst (cube_meas d L)).inter ?_
    refine measurable_hit (m := fun z : B × SpaceTime d => m (k + 1) z.1)
      ((hm _).comp measurable_fst) (fun z => hfin _ z.1)
      (f := fun z p => p.2 ≤ z.2.2 ∧ p.1 ∈ typeAtLeast L a (fun i => atoms (m i z.1)) k p.2 ∧
        torusDist L z.2.1 p.1 ≤ a * (z.2.2 - p.2)) ?_
    exact (measurableSet_le measurable_snd.snd measurable_fst.snd.snd).inter
      (((measurable_fst.fst.prodMk measurable_snd) ih).inter
        (measurableSet_le ((dist_cont L).measurable.comp
          (measurable_fst.snd.fst.prodMk measurable_snd.fst))
          (measurable_const.mul (measurable_fst.snd.snd.sub measurable_snd.snd))))

/-! ### An independent observation interval -/

private def hit (L s t : ℝ) (m : Measure (SpaceTime d)) : Prop :=
  ∃ p ∈ atoms m, p ∈ cube d L ×ˢ Icc s t

private lemma hit_meas (d : ℕ) (L t : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    MeasurableSet {z : ℝ × Measure (SpaceTime d) | hit L (g z.1) t (clip z.2)} := by
  refine measurable_hit (m := fun z : ℝ × Measure (SpaceTime d) => clip z.2)
    (clip_meas.comp measurable_snd) (fun z => clip_finite z.2)
    (f := fun z p => p ∈ cube d L ×ˢ Icc (g z.1) t) ?_
  exact (measurable_snd.fst (cube_meas d L)).inter
    ((measurableSet_le (hg.comp measurable_fst.fst) measurable_snd.snd).inter
      (measurableSet_le measurable_snd.snd measurable_const))

private lemma hit_real (hL : 0 < L) (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (poissonPointProcess (horizonIntensity d L c t)).real
      {m | hit L s t (clip m)} = 1 - Real.exp (-(c * L ^ d * max (t - s) 0)) := by
  let B := cube d L ×ˢ Icc s t
  have hB : MeasurableSet B := (cube_meas d L).prod measurableSet_Icc
  have hA : MeasurableSet {m : Measure (SpaceTime d) | hit L s t (clip m)} :=
    measurable_hit clip_meas clip_finite (f := fun _ p => p ∈ B) (measurable_snd hB)
  have hC : MeasurableSet {m : Measure (SpaceTime d) | m B = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const
  let ν := horizonIntensity d L c t
  have he : {m | hit L s t (clip m)} =ᵐ[poissonPointProcess ν] {m | m B = 0}ᶜ := by
    refine ae_count (ν := ν) (p := fun m => hit L s t (clip m) ↔ m B ≠ 0) ?_ ?_
    · simp_rw [← eq_iff_iff]
      exact measurableSet_eq_fun (measurableSet_setOfPred.mp hA)
        (measurableSet_setOfPred.mp hC.compl)
    intro n x
    rw [clip_count]
    constructor
    · rintro ⟨p, hp, hpB⟩ hz
      exact hp (measure_mono_null (singleton_subset_iff.mpr hpB) hz)
    · intro hn
      rw [countingMeasure_apply x hB] at hn
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      refine ⟨x i, ?_, by_contradiction fun h => hi (indicator_of_notMem h _)⟩
      change countingMeasure x {x i} ≠ 0
      rw [countingMeasure_apply _ (measurableSet_singleton _)]
      apply lt_of_lt_of_le _ (Finset.single_le_sum
        (f := fun j => ({x i} : Set (SpaceTime d)).indicator (1 : SpaceTime d → ℝ≥0∞) (x j))
        (fun _ _ => bot_le) (Finset.mem_univ i)) |>.ne'
      simp
  rw [measureReal_def, measure_congr he, ← measureReal_def, probReal_compl_eq_one_sub hC,
    void_real ν hB, window_mass d hL hc hs t]

private lemma hit_window_ae (hL : 0 < L) (hc : 0 < c) (h : IsMutationProcess P L c η)
    (s : Ω → ℝ) (t : ℝ) :
    {ω | hit L (s ω) t (η ω)} =ᵐ[P] {ω | hit L (s ω) t (clip (window t (η ω)))} := by
  filter_upwards [window_finite hL hc h t] with ω hω
  simp only [clip, ite_eq_left hω]
  exact ⟨fun ⟨p, hp, hB⟩ => ⟨p, (mem_window hB.2.2).2 hp, hB⟩,
    fun ⟨p, hp, hB⟩ => ⟨p, (mem_window hB.2.2).1 hp, hB⟩⟩

private lemma ae_late (hL : 0 < L) (hc : 0 < c) (h : IsMutationProcess P L c η) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, ∃ p ∈ atoms (η ω), p.1 ∈ cube d L ∧ s ≤ p.2 := by
  suffices ∀ n : ℕ, ∀ᵐ ω ∂P, ∃ p ∈ atoms (η ω), p.1 ∈ cube d L ∧ (n : ℝ) ≤ p.2 by
    filter_upwards [ae_all_iff.2 this] with ω hω s
    obtain ⟨p, hp, hx, ht⟩ := hω ⌈s⌉₊
    exact ⟨p, hp, hx, (Nat.le_ceil s).trans ht⟩
  intro n
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have hlim : Tendsto (fun u : ℝ => Real.exp (-(c * L ^ d * u))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  let t := (n : ℝ) + u
  let A := {m : Measure (SpaceTime d) | hit L n t (clip m)}
  have hA : MeasurableSet A := measurable_hit clip_meas clip_finite
    (f := fun _ p => p ∈ cube d L ×ˢ Icc (n : ℝ) t)
    (measurable_snd ((cube_meas d L).prod measurableSet_Icc))
  have hsub : {ω | ¬∃ p ∈ atoms (η ω), p.1 ∈ cube d L ∧ (n : ℝ) ≤ p.2} ⊆
      {ω | hit L n t (η ω)}ᶜ := by
    rintro ω hn ⟨p, hp, hB⟩
    exact hn ⟨p, hp, hB.1, hB.2.1⟩
  refine (measureReal_mono hsub).trans ?_
  have he : {ω | hit L n t (η ω)}ᶜ =ᵐ[P] (fun ω => window t (η ω)) ⁻¹' Aᶜ := by
    filter_upwards [hit_window_ae hL hc h (fun _ => n) t] with ω hω
    exact not_congr hω
  have hp : P.map (fun ω => window t (η ω)) = _ := h t
  rw [measureReal_def, measure_congr he, ← Measure.map_apply_of_aemeasurable
    (window_ae hL hc h t) hA.compl, hp, ← measureReal_def, probReal_compl_eq_one_sub hA,
    show A = {m | hit L n t (clip m)} from rfl, hit_real hL hc (Nat.cast_nonneg _) t]
  simp [t, max_eq_left hu]

private lemma ae_time_pos (hL : 0 < L) (hc : 0 < c) (h : IsMutationProcess P L c η) :
    ∀ᵐ ω ∂P, ∀ p ∈ atoms (η ω), 0 < p.2 := by
  let ν := horizonIntensity d L c 0
  have hz : ν.real univ = 0 := by
    simp [ν, horizonIntensity, measureReal_def]
  have hv := void_real ν MeasurableSet.univ
  rw [hz, neg_zero, Real.exp_zero] at hv
  have he : ∀ᵐ m ∂poissonPointProcess ν, m univ = 0 := by
    rw [ae_iff_prob_eq_one (measurableSet_setOfPred.mp
      (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const))]
    simpa using (ofReal_measureReal (μ := poissonPointProcess ν)
      (s := {m | m univ = 0}) (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal hv)
  have hp : P.map (fun ω => window 0 (η ω)) = poissonPointProcess ν := h 0
  rw [← hp] at he
  filter_upwards [ae_of_ae_map (window_ae hL hc h 0) he] with ω hω p hp'
  by_contra! hle
  exact (mem_window hle).2 hp' (measure_mono_null (subset_univ _) hω)

private lemma hit_probability (hL : 0 < L) (hc : 0 < c) (h : IsMutationProcess P L c η)
    {X : Ω → ℝ} (hX : AEMeasurable X P) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (t : ℝ) (hi : IndepFun X (fun ω => window t (η ω)) P) :
    P {ω | hit L (g (X ω)) t (η ω)} =
      ((P.map X).prod (expMeasure 1)) {z | g z.1 + z.2 / (c * L ^ d) ≤ t} := by
  let ν := horizonIntensity d L c t
  let A := {z : ℝ × Measure (SpaceTime d) | hit L (g z.1) t (clip z.2)}
  let B := {z : ℝ × ℝ | g z.1 + z.2 / (c * L ^ d) ≤ t}
  have hA : MeasurableSet A := hit_meas d L t hg
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hwin := window_ae hL hc h t
  have he : P.map (fun ω => window t (η ω)) = poissonPointProcess ν := h t
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hX hwin).mp hi
  rw [measure_congr (hit_window_ae hL hc h (fun ω => g (X ω)) t)]
  change P ((fun ω => (X ω, window t (η ω))) ⁻¹' A) = _
  have hE : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← Measure.map_apply_of_aemeasurable (hX.prodMk hwin) hA, hm, he, Measure.prod_apply hA,
    Measure.prod_apply hB]
  refine lintegral_congr fun x => ?_
  have hr : 0 < c * L ^ d := by positivity
  have hset : Prod.mk x ⁻¹' B = Iic (c * L ^ d * (t - g x)) := by
    ext y
    change g x + y / (c * L ^ d) ≤ t ↔ y ≤ _
    rw [← le_sub_iff_add_le', div_le_iff₀ hr, mul_comm (t - g x)]
  rw [hset, ← ofReal_cdf, cdf_expMeasure_eq one_pos, one_mul,
    ← ofReal_measureReal (measure_ne_top (poissonPointProcess ν) _)]
  change ENNReal.ofReal ((poissonPointProcess (horizonIntensity d L c t)).real
    {m | hit L (g x) t (clip m)}) = _
  rw [hit_real hL hc (hg0 x)]
  rcases le_total 0 (t - g x) with hle | hle
  · rw [max_eq_left hle, ite_eq_left (mul_nonneg hr.le hle)]
  · rw [max_eq_right hle]
    split
    · have hz := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hr.le hle) (by assumption)
      simp [hz]
    · simp

/-! ### The first time as a function of the first `k` processes -/

private def reached (L a : ℝ) (pts : ℕ → Set (SpaceTime d)) (k : ℕ) : Prop :=
  {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L a pts k t)}.Nonempty

private lemma pos_cube (d : ℕ) (hL : 0 < L) : 0 < volume (cube d L) := by
  rw [cube_volume d hL]
  positivity

private lemma nonneg_time {pts : ℕ → Set (SpaceTime d)} {k : ℕ} (hr : reached L a pts k) :
    0 ≤ firstTime L a pts k := le_csInf hr (fun _ ht => ht.1.le)

private lemma first_zero (hL : 0 < L) (a : ℝ) (pts : ℕ → Set (SpaceTime d)) :
    firstTime L a pts 0 = 0 := by
  simp only [firstTime, typeAtLeast, pos_cube d hL, and_true]
  exact csInf_Ioi

private lemma fill (hL : 0 < L) (ha : 0 < a) {pts : ℕ → Set (SpaceTime d)} {k : ℕ}
    {s t : ℝ} {y : Fin d → ℝ} (hy : y ∈ typeAtLeast L a pts k s)
    (ht : s + √d * L / (2 * a) ≤ t) : typeAtLeast L a pts k t = cube d L := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨-, p, hp, hps, hpk, -⟩ := hy
    exact typeAtLeast_eq_cube hL ha hp hpk ((add_le_add_left hps _).trans ht)

private lemma reached_all (hL : 0 < L) (ha : 0 < a) {pts : ℕ → Set (SpaceTime d)}
    (hlate : ∀ i, 1 ≤ i → ∀ s : ℝ, ∃ p ∈ pts i, p.1 ∈ cube d L ∧ s ≤ p.2) (k : ℕ) :
    reached L a pts k := by
  induction k with
  | zero => exact ⟨1, one_pos, pos_cube d hL⟩
  | succ k ih =>
    let D := √d * L / (2 * a)
    have hD : 0 ≤ D := by unfold D; positivity
    obtain ⟨s, hs, hv⟩ := ih
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hv.ne'
    obtain ⟨p, hp, hx, ht⟩ := hlate (k + 1) (by omega) (s + D)
    have hpk : p.1 ∈ typeAtLeast L a pts k p.2 := by rw [fill hL ha hy ht]; exact hx
    refine ⟨p.2 + D, by linarith, ?_⟩
    rw [typeAtLeast_eq_cube hL ha hp hpk le_rfl]
    exact pos_cube d hL

-- Store only countably many restrictions, with coordinate `i` representing type `i + 1`.
-- The recursion for `typeAtLeast` never consults `past` at type zero.
private abbrev History (d k : ℕ) := (Finset.range k) → ℚ → Measure (SpaceTime d)

private def past {k : ℕ} (q : ℚ) (i : ℕ) (m : History d k) : Measure (SpaceTime d) :=
  if hi : i - 1 ∈ Finset.range k then clip (m ⟨i - 1, hi⟩ q) else 0

-- Monotonicity in time lets us recover the infimum of the times of positive volume as
-- the supremum of zero and the rational times of zero volume once the type is reached.
private def readTime (L a : ℝ) (k : ℕ) (m : History d k) : ℝ := by
  classical
  exact ⨆ q : ℚ, if 0 < volume (typeAtLeast L a (fun i => atoms (past q i m)) k q)
    then 0 else (q : ℝ)

private lemma readTime_meas (L a : ℝ) (k : ℕ) : Measurable (readTime (d := d) L a k) := by
  classical
  unfold readTime
  apply Measurable.iSup
  intro q
  have hm : ∀ i, Measurable (past (d := d) (k := k) q i) := by
    intro i
    unfold past
    by_cases hi : i - 1 ∈ Finset.range k
    · simp only [dite_eq_left hi]
      exact clip_meas.comp ((measurable_pi_apply q).comp (measurable_pi_apply _))
    · simp only [dite_eq_right hi]
      exact measurable_const
  have hf : ∀ i (m : History d k), IsFiniteMeasure (past q i m) := by
    intro i m
    unfold past
    split
    · exact clip_finite _
    · infer_instance
  have hu : MeasurableSet {z : History d k × (Fin d → ℝ) |
      z.2 ∈ typeAtLeast L a (fun i => atoms (past q i z.1)) k q} :=
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      (region_meas L a (past q) hm hf k)
  exact Measurable.ite (measurableSet_lt measurable_const
    (measurable_measure_prodMk_left hu)) measurable_const measurable_const

private lemma readTime_eq {k : ℕ} {m : History d k} {M : ℕ → Measure (SpaceTime d)}
    (ha : 0 < a) (hr : reached L a (fun i => atoms (M i)) k)
    (h : ∀ (i : Finset.range k) (q : ℚ), m i q = window q (M (i + 1)))
    (hf : ∀ (i : Finset.range k) (q : ℚ), IsFiniteMeasure (m i q)) :
    readTime L a k m = firstTime L a (fun i => atoms (M i)) k := by
  classical
  let pts := fun i => atoms (M i)
  have he (q : ℚ) (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ≤ q) :
      typeAtLeast L a (fun i => atoms (past q i m)) j t = typeAtLeast L a pts j t := by
    induction j generalizing t with
    | zero => rfl
    | succ j ih =>
      have hj' : j ∈ Finset.range k := Finset.mem_range.mpr hj
      have hp : past q (j + 1) m = window q (M (j + 1)) := by
        simp only [past, Nat.add_sub_cancel, dite_eq_left hj', clip, ite_eq_left (hf _ q)]
        exact h ⟨j, hj'⟩ q
      ext x
      simp only [typeAtLeast, mem_ofPred_eq, hp]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨p, hp', hpt, hpm, hd⟩
        exact ⟨p, (mem_window (hpt.trans ht)).mp hp', hpt,
          (ih (by omega) _ (hpt.trans ht)) ▸ hpm, hd⟩
      · rintro ⟨p, hp', hpt, hpm, hd⟩
        exact ⟨p, (mem_window (hpt.trans ht)).mpr hp', hpt,
          (ih (by omega) _ (hpt.trans ht)).symm ▸ hpm, hd⟩
  unfold readTime
  simp_rw [fun q => he q k le_rfl q le_rfl]
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro q
    split
    · exact nonneg_time hr
    · rename_i hn
      apply le_csInf hr
      intro s hs
      by_contra! hsq
      exact hn (hs.2.trans_le (measure_mono (typeAtLeast_mono ha.le k hsq.le)))
  · intro w hw
    obtain ⟨q, hwq, hq⟩ := exists_rat_btwn hw
    refine ⟨q, ?_⟩
    split
    · rename_i hv
      by_contra! hn
      exact hq.not_ge (csInf_le ⟨0, fun t ht => ht.1.le⟩ ⟨hn.trans_lt hwq, hv⟩)
    · exact hwq

-- The hypothesis gives the laws of restrictions, not measurability of the unbounded
-- process. Append the particular horizon `t` to the rational ones before using independence.
private lemma observation {F : ℕ → Ω → Measure (SpaceTime d)} {r : ℕ → ℝ}
    (hL : 0 < L) (ha : 0 < a) (hr : ∀ i, 1 ≤ i → 0 < r i)
    (hp : ∀ i, 1 ≤ i → IsMutationProcess P L (r i) (F i))
    (hi : iIndepFun (fun i => F (i + 1)) P) (k : ℕ) (t : ℝ) :
    let X := fun ω => firstTime L a (fun i => atoms (F i ω)) k
    AEMeasurable X P ∧ IndepFun X (fun ω => window t (F (k + 1) ω)) P ∧
    ∀ᵐ ω ∂P, ∀ j, reached L a (fun i => atoms (F i ω)) j := by
  have hrch : ∀ᵐ ω ∂P, ∀ j, reached L a (fun i => atoms (F i ω)) j := by
    filter_upwards [ae_all_iff.2 (fun i => ae_late hL (hr (i + 1) (by omega))
      (hp (i + 1) (by omega)))] with ω hω j
    apply reached_all hL ha _ j
    rintro (_ | i) hi'
    · omega
    · exact hω i
  let G := fun m : Measure (SpaceTime d) => ((fun q : ℚ => window q m), window t m)
  have hG : Measurable G := by
    exact (Measurable.of_eval (fun q : ℚ => window_meas (d := d) q)).prodMk (window_meas t)
  let Y := fun (i : ℕ) ω => G (F (i + 1) ω)
  have hY : ∀ i, AEMeasurable (Y i) P := by
    intro i
    have hw := window_ae hL (hr (i + 1) (by omega)) (hp (i + 1) (by omega))
    exact (AEMeasurable.of_eval (fun q : ℚ => hw q)).prodMk (hw t)
  have hiY : iIndepFun Y P := hi.comp (fun _ => G) (fun _ => hG)
  have hs := hiY.indepFun_finset₀ (Finset.range k) {k} (by simp) hY
  let H : Ω → History d k := fun ω i => (Y i ω).1
  have hm : AEMeasurable H P := AEMeasurable.of_eval (fun i => (hY i).fst)
  have he : readTime L a k ∘ H =ᵐ[P] fun ω => firstTime L a (fun i => atoms (F i ω)) k := by
    filter_upwards [hrch, ae_all_iff.2 (fun i : Finset.range k => ae_all_iff.2
      (fun q : ℚ => window_finite hL (hr (i + 1) (by omega)) (hp (i + 1) (by omega)) q))]
      with ω hω hf
    exact readTime_eq (M := fun i => F i ω) ha (hω k) (fun _ _ => rfl) hf
  refine ⟨((readTime_meas L a k).comp_aemeasurable hm).congr he, ?_, hrch⟩
  refine IndepFun.congr ?_ he (EventuallyEq.refl _ _)
  let f := fun z : (Finset.range k) → (ℚ → Measure (SpaceTime d)) × Measure (SpaceTime d) =>
    readTime L a k (fun i => (z i).1)
  have hfm : Measurable f := (readTime_meas L a k).comp
    (Measurable.of_eval (fun i => (measurable_pi_apply i).fst))
  exact hs.comp hfm (measurable_pi_apply (⟨k, by simp⟩ : ({k} : Finset ℕ))).snd

/-! ### Comparison with one independent exponential clock -/

private lemma early_hit {k : ℕ} {M : ℕ → Measure (SpaceTime d)} (hL : 0 < L) (ha : 0 < a)
    (hD : 0 < √d * L / (2 * a)) (htime : ∀ p ∈ atoms (M (k + 1)), 0 < p.2)
    (hr : reached L a (fun i => atoms (M i)) (k + 1)) {t : ℝ}
    (ht : firstTime L a (fun i => atoms (M i)) (k + 1) ≤ t) :
    hit L (max 0 (firstTime L a (fun i => atoms (M i)) k - √d * L / (2 * a)))
      (t + √d * L / (2 * a)) (M (k + 1)) := by
  obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hr (ht.trans_lt (lt_add_of_pos_right _ hD))
  obtain ⟨_, -, p, hp, hpu, hpk, -⟩ := nonempty_of_measure_ne_zero hu.2.ne'
  have hp0 := htime p hp
  refine ⟨p, hp, typeAtLeast_subset_cube k _ hpk, max_le hp0.le ?_, hpu.trans hut.le⟩
  rw [sub_le_iff_le_add]
  refine csInf_le ⟨0, fun _ hv => hv.1.le⟩ ⟨add_pos hp0 hD, ?_⟩
  rw [fill hL ha hpk le_rfl]
  exact pos_cube d hL

private lemma time_of_hit {k : ℕ} {M : ℕ → Measure (SpaceTime d)} (hL : 0 < L) (ha : 0 < a)
    (hD : 0 < √d * L / (2 * a)) (hr : reached L a (fun i => atoms (M i)) k) {t : ℝ}
    (hh : hit L (firstTime L a (fun i => atoms (M i)) k + 2 * (√d * L / (2 * a)))
      (t - √d * L / (2 * a)) (M (k + 1))) :
    firstTime L a (fun i => atoms (M i)) (k + 1) ≤ t := by
  obtain ⟨p, hp, hx, hlo, hhi⟩ := hh
  have hlt : firstTime L a (fun i => atoms (M i)) k < p.2 - √d * L / (2 * a) := by linarith
  obtain ⟨s, hs, hsp⟩ := exists_lt_of_csInf_lt hr hlt
  obtain ⟨_, hy⟩ := nonempty_of_measure_ne_zero hs.2.ne'
  have hk : p.1 ∈ typeAtLeast L a (fun i => atoms (M i)) k p.2 := by
    rw [fill hL ha hy (by linarith : s + √d * L / (2 * a) ≤ p.2)]
    exact hx
  refine csInf_le ⟨0, fun _ hv => hv.1.le⟩ ⟨show 0 < t by linarith [hs.1], ?_⟩
  rw [typeAtLeast_eq_cube hL ha hp hk (by linarith : p.2 + √d * L / (2 * a) ≤ t)]
  exact pos_cube d hL

-- Law of a variable with law `ν` plus an independent unit-rate exponential scaled by `r`.
private def withClock (ν : Measure ℝ) (r : ℝ) : Measure ℝ :=
  (ν.prod (expMeasure 1)).map fun z => z.1 + r * z.2

private lemma step_bounds {F : ℕ → Ω → Measure (SpaceTime d)} {r : ℕ → ℝ}
    (hL : 0 < L) (ha : 0 < a) (hr : ∀ i, 1 ≤ i → 0 < r i)
    (hp : ∀ i, 1 ≤ i → IsMutationProcess P L (r i) (F i))
    (hi : iIndepFun (fun i => F (i + 1)) P) (k : ℕ) {b : ℝ} (hb : 0 < b)
    (hD : 0 < √d * L / (2 * a)) (x : ℝ) :
    let D := √d * L / (2 * a)
    let X := fun j ω => b * firstTime L a (fun i => atoms (F i ω)) j
    let Z := withClock (P.map (X k)) (b / (r (k + 1) * L ^ d))
    Z (Iic (x - 3 * b * D)) ≤ P.map (X (k + 1)) (Iic x) ∧
    P.map (X (k + 1)) (Iic x) ≤ Z (Iic (x + 3 * b * D)) := by
  intro D X Z
  have hc := hr (k + 1) (by omega)
  have h := hp (k + 1) (by omega)
  have obs := observation hL ha hr hp hi
  have hX (j : ℕ) : AEMeasurable (X j) P := (obs j 0).1.const_mul b
  have hind (t : ℝ) : IndepFun (X k) (fun ω => window t (F (k + 1) ω)) P :=
    (obs k t).2.1.comp (measurable_const.mul measurable_id) measurable_id
  have hre := (obs k 0).2.2
  have hn : ∀ᵐ z ∂(P.map (X k)).prod (expMeasure 1), 0 ≤ z.1 := by
    have hE : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    apply Measure.quasiMeasurePreserving_fst.ae
    rw [ae_map_iff (hX k) measurableSet_Ici]
    filter_upwards [hre] with ω hω using mul_nonneg hb.le (nonneg_time (hω k))
  let g := fun y : ℝ => max 0 (y / b) + 2 * D
  let f := fun y : ℝ => max 0 (y / b - D)
  have hD' : 0 < D := hD
  have hg := hit_probability hL hc h (hX k) (g := g) (by unfold g; fun_prop)
    (fun y => add_nonneg (le_max_left _ _) (by positivity)) (x / b - D) (hind _)
  have hf := hit_probability hL hc h (hX k) (g := f) (by unfold f; fun_prop)
    (fun y => le_max_left _ _) (x / b + D) (hind _)
  have he (z : ℝ × ℝ) : z.1 + b / (r (k + 1) * L ^ d) * z.2 =
      b * (z.1 / b + z.2 / (r (k + 1) * L ^ d)) := by
    rw [mul_add, mul_div_cancel₀ _ hb.ne']
    ring
  have hx (j : ℕ) (ω : Ω) : X j ω / b = firstTime L a (fun i => atoms (F i ω)) j :=
    mul_div_cancel_left₀ _ hb.ne'
  dsimp only [Z, withClock]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply_of_aemeasurable (hX (k + 1)) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  constructor
  · refine le_trans (le_trans ?_ hg.ge) ?_
    · apply measure_mono_ae
      filter_upwards [hn] with z hz
      simp only [mem_preimage, mem_Iic, g, max_eq_right (div_nonneg hz hb.le), he]
      intro hle
      rw [le_sub_iff_add_le, le_div_iff₀ hb]
      linarith
    · apply measure_mono_ae
      filter_upwards [hre] with ω hω
      simp only [g, hx, max_eq_right (nonneg_time (hω k)), mem_preimage, mem_Iic]
      intro hh
      exact (le_div_iff₀' hb).mp (time_of_hit (M := fun i => F i ω) hL ha hD (hω k) hh)
  · refine le_trans (le_trans ?_ hf.le) ?_
    · apply measure_mono_ae
      filter_upwards [hre, ae_time_pos hL hc h] with ω hω ht
      simp only [mem_preimage, mem_Iic, f, hx]
      intro hle
      exact early_hit (M := fun i => F i ω) hL ha hD ht (hω (k + 1)) ((le_div_iff₀' hb).mpr hle)
    · apply measure_mono
      intro z hz
      change max 0 (z.1 / b - D) + z.2 / (r (k + 1) * L ^ d) ≤ x / b + D at hz
      simp only [mem_preimage, mem_Iic, he]
      have hu := (add_le_add_left (le_max_right 0 (z.1 / b - D))
        (z.2 / (r (k + 1) * L ^ d))).trans hz
      have hv := (le_div_iff₀' hb).mp
        (show z.1 / b + z.2 / (r (k + 1) * L ^ d) - 3 * D ≤ x / b by linarith only [hu, hD'])
      linarith only [hv]

/-! ### Passing from distribution bounds to convergence -/

-- A horizontal error in the cdf bounds gives the same vertical error for the quantiles.
private lemma squeeze_laws {ν ρ : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    {ε : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 μ)) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ x, (ρ n : Measure ℝ) (Iic (x - ε n)) ≤ (ν n : Measure ℝ) (Iic x) ∧
      (ν n : Measure ℝ) (Iic x) ≤ (ρ n : Measure ℝ) (Iic (x + ε n))) :
    Tendsto ν atTop (𝓝 μ) := by
  have hq := ae_tendsto_cdfQuantile (fun n => (ρ n : Measure ℝ)) μ (by
    intro t ht
    simp only [cdf_eq_real, measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hρ
        (measure_mono_null (frontier_Iic_subset t) ht)))
  let U := volume.restrict (Icc (0 : ℝ) 1)
  have hu : ∀ᵐ u ∂U, u ∈ Ioo (0 : ℝ) 1 := by
    unfold U
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have ht : ∀ᵐ u ∂U, Tendsto (fun n => cdfQuantile (ν n) u) atTop (𝓝 (cdfQuantile μ u)) := by
    filter_upwards [hu, hq] with u hu' hqu
    have bounds : ∀ᶠ n in atTop, cdfQuantile (ρ n) u - ε n ≤ cdfQuantile (ν n) u ∧
        cdfQuantile (ν n) u ≤ cdfQuantile (ρ n) u + ε n := by
      filter_upwards [hb] with n hn
      constructor
      · rw [sub_le_iff_le_add, cdfQuantile_le_iff _ hu']
        refine ((cdfQuantile_le_iff (ν n) hu').mp le_rfl).trans ?_
        rw [cdf_eq_real, cdf_eq_real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (hn _).2
      · rw [cdfQuantile_le_iff _ hu']
        refine ((cdfQuantile_le_iff (ρ n) hu').mp le_rfl).trans ?_
        have h := (hn (cdfQuantile (ρ n) u + ε n)).1
        rw [add_sub_cancel_right] at h
        rw [cdf_eq_real, cdf_eq_real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) h
    have h1 := hqu.sub hε
    have h2 := hqu.add hε
    rw [sub_zero] at h1
    rw [add_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (bounds.mono fun _ h => h.1)
      (bounds.mono fun _ h => h.2)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have h := (tendstoInDistribution_of_ae_tendsto
    (fun n => (measurable_cdfQuantile (ν n)).aemeasurable)
    (measurable_cdfQuantile μ).aemeasurable ht).tendsto
  have hmap (p : ProbabilityMeasure ℝ) :
      (⟨U.map (cdfQuantile p), inferInstance⟩ : ProbabilityMeasure ℝ) = p :=
    Subtype.ext (map_cdfQuantile_restrict_Icc p)
  simpa only [hmap] using h

private lemma unit_clock {b : ℝ} (hb : 0 < b) :
    (expMeasure 1).map (fun x => b⁻¹ * x) = expMeasure b := by
  have h1 := isProbabilityMeasure_expMeasure one_pos
  have h2 := isProbabilityMeasure_expMeasure hb
  apply Measure.ext_of_Iic
  intro x
  have he : (fun y => b⁻¹ * y) ⁻¹' Iic x = Iic (b * x) := by
    ext y
    exact inv_mul_le_iff₀ hb
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, he, ← ofReal_cdf, ← ofReal_cdf,
    cdf_expMeasure_eq hb, cdf_expMeasure_eq one_pos, one_mul]
  simp only [mul_nonneg_iff_of_pos_left hb]

private lemma clock_prod (p : ProbabilityMeasure ℝ) (r : ℝ) :
    ((p.prod (ProbabilityMeasure.map ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
      (fun x => r * x))).map (fun z => z.1 + z.2) : Measure ℝ) = withClock p r := by
  have hE := isProbabilityMeasure_expMeasure one_pos
  change ((p : Measure ℝ).prod ((expMeasure 1).map (fun x => r * x))).map _ = _
  have he := Measure.map_prod_map (p : Measure ℝ) (expMeasure 1) measurable_id
    (show Measurable (fun x : ℝ => r * x) by fun_prop)
  rw [Measure.map_id] at he
  rw [he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma clock_law (p : ProbabilityMeasure ℝ) (r : ℝ) :
    IsProbabilityMeasure (withClock (p : Measure ℝ) r) := by
  have hE := isProbabilityMeasure_expMeasure one_pos
  unfold withClock
  infer_instance

private lemma clock_limit {p : ℕ → ProbabilityMeasure ℝ} {q : ProbabilityMeasure ℝ}
    {r : ℕ → ℝ} {b : ℝ} (hp : Tendsto p atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 b)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨withClock (p n) (r n), clock_law (p n) (r n)⟩)
      atTop (𝓝 ⟨withClock q b, clock_law q b⟩) := by
  have hE := isProbabilityMeasure_expMeasure one_pos
  let E : ProbabilityMeasure ℝ := ⟨expMeasure 1, hE⟩
  let Y := fun r : ℝ => E.map (fun x => r * x)
  have hY : Tendsto (fun n => Y (r n)) atTop (𝓝 (Y b)) :=
    (tendstoInDistribution_of_ae_tendsto (μ' := expMeasure 1)
      (X := fun n x => r n * x) (Z := fun x => b * x)
      (by fun_prop) (by fun_prop) (Eventually.of_forall fun x => hr.mul_const x)).tendsto
  have hjoint : Tendsto (fun n => (p n).prod (Y (r n))) atTop (𝓝 (q.prod (Y b))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hp.prodMk_nhds hY)
  have hsum := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint
    (f := fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
  have he (p : ProbabilityMeasure ℝ) (r : ℝ) :
      (p.prod (Y r)).map (fun z => z.1 + z.2) = ⟨withClock p r, clock_law p r⟩ :=
    Subtype.ext (clock_prod p r)
  simpa only [he] using hsum

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

private lemma add_clock {S W : Ω' → ℝ} (hS : AEMeasurable S P') (hW : AEMeasurable W P')
    (hi : IndepFun S W P') {b : ℝ}
    (hw : P'.map W = (expMeasure 1).map (fun x => b * x)) :
    P'.map (fun ω => S ω + W ω) = withClock (P'.map S) b := by
  let p : ProbabilityMeasure ℝ := ⟨P'.map S, inferInstance⟩
  change _ = withClock (p : Measure ℝ) b
  rw [← clock_prod p b]
  change _ = ((P'.map S).prod ((expMeasure 1).map (fun x => b * x))).map _
  rw [← hw, ← (indepFun_iff_map_prod_eq_prod_map_map hS hW).mp hi,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hS.prodMk hW)]
  rfl

/-! ### Asymptotics of the delays -/

private lemma delay_limit (hd : 1 ≤ d) {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ}
    (hslow : MuchLess (fun N => μ N 1) (fillingThreshold d α)) :
    Tendsto (fun N : ℕ => 3 * (N * μ N 1) * (√d * torusSide d N / (2 * α N)))
      atTop (𝓝 0) := by
  have he : ((d : ℝ) + 1) / d = 1 + (d : ℝ)⁻¹ := by
    rw [add_div, div_self (by positivity), one_div]
  have h := hslow.const_mul (3 * √d / 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : 0 < (N : ℝ) := by positivity
  simp only [fillingThreshold, he, Real.rpow_add hn, Real.rpow_one, torusSide]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

-- Under (2), convergence of the ratios alone suffices: none can have zero limit, since
-- this would force its predecessor to have zero limit too.
private lemma clock_rates {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hinc : AsympIncreasing μ) {k : ℕ} {c : ℕ → ℝ≥0∞}
    (hc : ∀ i ∈ Finset.Icc 1 k,
      Tendsto (fun N => ENNReal.ofReal (μ N i / μ N 1)) atTop (𝓝 (c i)))
    (i : ℕ) (hi : i ∈ Finset.Icc 1 k) :
    Tendsto (fun N => μ N 1 / μ N i) atTop (𝓝 (c i).toReal⁻¹) := by
  have hn (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : c j ≠ 0 := by
    induction j, hj using Nat.le_induction with
    | base =>
      have h := hc 1 (Finset.mem_Icc.mpr ⟨le_rfl, hjk⟩)
      simp only [div_self (hμ _ 1 le_rfl).ne', ENNReal.ofReal_one] at h
      exact (tendsto_nhds_unique h tendsto_const_nhds).trans_ne one_ne_zero
    | succ j hj ih =>
      intro hz
      have h := hc (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjk⟩)
      rw [hz] at h
      have ht : Tendsto (fun N => μ N (j + 1) / μ N 1) atTop (𝓝 0) := by
        have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
        simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal
          (div_nonneg (hμ _ (j + 1) (by omega)).le (hμ _ 1 le_rfl).le)] using h'
      obtain ⟨C, hC⟩ := hinc j hj
      have h0 : Tendsto (fun N => μ N j / μ N 1) atTop (𝓝 0) := by
        apply squeeze_zero' (Eventually.of_forall fun N =>
          div_nonneg (hμ N j hj).le (hμ N 1 le_rfl).le) _
          (show Tendsto (fun N => C * (μ N (j + 1) / μ N 1)) atTop (𝓝 0) by
            simpa using ht.const_mul C)
        filter_upwards [hC] with N hN
        have hp := hμ N (j + 1) (by omega)
        calc μ N j / μ N 1 = μ N j / μ N (j + 1) * (μ N (j + 1) / μ N 1) := by
                rw [div_mul_div_cancel₀ hp.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hN (div_nonneg hp.le (hμ N 1 le_rfl).le)
      exact ih (by omega) (tendsto_nhds_unique (hc j (Finset.mem_Icc.mpr ⟨hj, by omega⟩))
        (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0))
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  have h := (ENNReal.tendsto_toReal (ENNReal.inv_ne_top.mpr (hn i hi₁ hi₂))).comp (hc i hi).inv
  simpa only [Function.comp_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (div_nonneg (hμ _ i hi₁).le (hμ _ 1 le_rfl).le), inv_div] using h

omit [IsProbabilityMeasure P'] in
private lemma indep_partial {k j : ℕ} {W : ℕ → Ω' → ℝ} (hj : j < k)
    (hi : iIndepFun (fun i : Finset.Icc 1 k => W i) P')
    (hm : ∀ i ∈ Finset.Icc 1 k, AEMeasurable (W i) P') :
    IndepFun (fun ω => ∑ i ∈ Finset.Icc 1 j, W i ω) (W (j + 1)) P' := by
  let s := Finset.univ.filter fun i : Finset.Icc 1 k => (i : ℕ) ≤ j
  let l : Finset.Icc 1 k := ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, hj⟩⟩
  have h := hi.indepFun_finsetSum_of_notMem₀ (fun i => hm _ i.property)
    (show l ∉ s by simp [l, s])
  have he : (∑ i ∈ s, W (i : ℕ)) = fun ω => ∑ i ∈ Finset.Icc 1 j, W i ω := by
    funext ω
    rw [Finset.sum_apply]
    refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i h => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp i.property).1, (Finset.mem_filter.mp h).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact ⟨⟨i, Finset.mem_Icc.mpr ⟨h1, h2.trans hj.le⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  rw [← he]
  exact h

private lemma step_limit {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ}
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hd : 1 ≤ d)
    (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η)
    (hslow : MuchLess (fun N => μ N 1) (fillingThreshold d α)) {j : ℕ}
    {r : ℝ} (hr : Tendsto (fun N => μ N 1 / μ N (j + 1)) atTop (𝓝 r))
    {S W : Ω' → ℝ} (hW : AEMeasurable W P') (hi : IndepFun S W P')
    (hw : P'.map W = (expMeasure 1).map (fun x => r * x))
    (hprev : TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N j ω)
      atTop S (fun _ => P) P') :
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N (j + 1) ω)
      atTop (fun ω => S ω + W ω) (fun _ => P) P' := by
  have hL (N : ℕ) (hN : 0 < N) : 0 < torusSide d N := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨?_, hprev.aemeasurable_limit.add hW, ?_⟩
  · intro N
    by_cases hN : N = 0
    · simp [hN]
    exact ((observation (hL N (Nat.pos_of_ne_zero hN)) (hα N) (hμ N)
      (hM.poisson N) (hM.indep N) (j + 1) 0).1).const_mul _
  · have ht := clock_limit hprev.tendsto hr
    let q : ProbabilityMeasure ℝ := ⟨P'.map S, inferInstance⟩
    have he : (⟨withClock q r, clock_law q r⟩ : ProbabilityMeasure ℝ) =
        ⟨P'.map (fun ω => S ω + W ω), inferInstance⟩ :=
      Subtype.ext (add_clock hprev.aemeasurable_limit hW hi hw).symm
    refine squeeze_laws (he ▸ ht) (delay_limit hd hslow) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN x
    have hn : (0 : ℝ) < N := by positivity
    have hb := mul_pos hn (hμ N 1 le_rfl)
    have hp := hL N hN
    have ha := hα N
    have h := step_bounds hp ha (hμ N) (hM.poisson N) (hM.indep N) j hb (by positivity) x
    have hrate : (N : ℝ) * μ N 1 / (μ N (j + 1) * torusSide d N ^ d) = μ N 1 / μ N (j + 1) := by
      rw [torusSide, Real.rpow_inv_natCast_pow hn.le (by omega), mul_comm (μ N (j + 1)),
        mul_div_mul_left _ _ hn.ne']
    simp only [hrate] at h
    exact h

end

/-- **Waiting time for `k` mutations under slow mutation** (Theorem 1 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≪ α / N^{(d+1)/d}`. Let `k ∈ ℕ`
and `c i ∈ (0, ∞]` with `μ_i / μ_1 → c i` for every `i ∈ {1, …, k}`. Let `W 1, …, W k` be
independent random variables under a probability measure `P'`, `W i` exponential of rate
`c i` (`expMeasure`) when `c i < ∞` and `W i = 0` when `c i = ∞`. Then `N μ_1 σ_k` converges in
distribution to `W 1 + ⋯ + W k`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 1. -/
public theorem tendstoInDistribution_waitingTime_slow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hslow : MuchLess (fun N => μ N 1) (fillingThreshold d α))
    {k : ℕ} {c : ℕ → ℝ≥0∞} (hc : ∀ i ∈ Finset.Icc 1 k, 0 < c i ∧
      Tendsto (fun N => ENNReal.ofReal (μ N i / μ N 1)) atTop (𝓝 (c i)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω' → ℝ} (hWind : iIndepFun (fun i : Finset.Icc 1 k => W i) P')
    (hWexp : ∀ i ∈ Finset.Icc 1 k, c i ≠ ⊤ → HasLaw (W i) (expMeasure (c i).toReal) P')
    (hWzero : ∀ i ∈ Finset.Icc 1 k, c i = ⊤ → W i = 0) :
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N k ω) atTop
      (fun ω' => ∑ i ∈ Finset.Icc 1 k, W i ω') (fun _ => P) P' := by
  have hm (i : ℕ) (hi : i ∈ Finset.Icc 1 k) : AEMeasurable (W i) P' := by
    by_cases ht : c i = ⊤
    · rw [hWzero i hi ht]; exact aemeasurable_const
    exact (hWexp i hi ht).aemeasurable
  have hl (i : ℕ) (hi : i ∈ Finset.Icc 1 k) :
      P'.map (W i) = (expMeasure 1).map (fun x => (c i).toReal⁻¹ * x) := by
    by_cases ht : c i = ⊤
    · have := isProbabilityMeasure_expMeasure one_pos
      simp [hWzero i hi ht, ht, Pi.zero_def, Measure.map_const]
    rw [(hWexp i hi ht).map_eq, unit_clock (ENNReal.toReal_pos (hc i hi).1.ne' ht)]
  suffices ∀ j ≤ k, TendstoInDistribution
      (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N j ω) atTop
      (fun ω' => ∑ i ∈ Finset.Icc 1 j, W i ω') (fun _ => P) P' from this k le_rfl
  intro j hj
  induction j with
  | zero =>
    have hz (N : ℕ) (ω : Ω) : (N : ℝ) * μ N 1 * waitingTime α η N 0 ω = 0 := by
      by_cases hn : N = 0
      · simp [hn]
      have hL : 0 < torusSide d N := Real.rpow_pos_of_pos (by positivity) _
      rw [waitingTime, first_zero hL, mul_zero]
    simp only [hz, Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), Finset.sum_empty]
    refine ⟨fun _ => aemeasurable_const, aemeasurable_const, ?_⟩
    simp only [Measure.map_const, measure_univ, one_smul]
    exact tendsto_const_nhds
  | succ j ih =>
    have hi : j + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hj⟩
    simp only [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
    exact step_limit hd hα hμ hM hslow (clock_rates hμ hinc (c := c) (k := k)
      (fun i h => (hc i h).2) _ hi) (hm _ hi) (indep_partial hj hWind hm) (hl _ hi)
      (ih (by omega))

end WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted
