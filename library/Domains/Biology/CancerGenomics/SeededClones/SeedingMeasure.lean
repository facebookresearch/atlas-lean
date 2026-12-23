/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.CloneMoments
public import MathlibExt.Analysis.Asymptotics.WeightedPrimitive
public import MathlibExt.Probability.Process.PoissonFutureReward
public import MathlibExt.Probability.Distributions.GammaConvolution

/-!
# Intensity of the marked seeding process

Fix `t ≥ 0` and a deterministic source `f` that is nonnegative and integrable on `[0, t]`.
For any nonnegative measurable reward of an arrival time and its independent clone mark, the
expected sum over arrivals by `t` is the integral of the mean reward against `f(s) ds` on
`(0, t]`. The cumulative intensity need not be strictly increasing. In particular, for birth
and death rates `b, d ≥ 0`, the mean seeded count is `∫₀ᵗ f(s) exp((b - d)(t - s)) ds`.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open MathlibExt.Analysis.WeightedPrimitive ProbabilityTheory.PoissonFutureReward
open MeasureTheory Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal

/-- A single clone's type-one count is jointly measurable in age and the steps driving the clone. -/
lemma measurable_cellCount (b d : ℝ≥0) : Measurable (fun p :
    ℝ × Steps 1 => cellCount (cloneRates b d) 1 1 p.2 p.1) :=
  (measurable_pi_apply (1 : Fin 2)).comp (meas_cpath b d (initialState 1))

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

/-- Summing the laws of all positive-index unit-rate Erlang arrival times gives Lebesgue
intensity on the nonnegative half-line. -/
lemma sum_gamma : Measure.sum (fun k : ℕ => gammaMeasure (k + 1) 1) = volume.restrict (Ici 0) := by
  unfold gammaMeasure
  rw [← withDensity_tsum (fun k : ℕ => measurable_gammaPDF (k + 1) 1),
    ← withDensity_indicator_one (μ := volume) measurableSet_Ici]
  congr 1
  funext x
  rw [ENNReal.tsum_apply]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hs : HasSum (fun n : ℕ => exp (-x) * x ^ n / (n.factorial : ℝ)) 1 :=
      hasSum_one_poissonMeasure (⟨x, hx⟩ : ℝ≥0)
    trans ∑' n : ℕ, ENNReal.ofReal (exp (-x) * x ^ n / (n.factorial : ℝ))
    · apply tsum_congr
      intro n
      rw [gammaPDF_natCast_add_one_of_nonneg n 1 hx]
      congr 1
      simp only [one_pow, one_mul, one_div]
      ring
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (mul_nonneg (exp_pos _).le
        (pow_nonneg hx n)) (Nat.cast_nonneg _)) hs.summable, hs.tsum_eq, ENNReal.ofReal_one]
  · simp [gammaPDF_of_neg (lt_of_not_ge hx), hx]

/-- The expectation of a sum of nonnegative marked rewards in cumulative time is their integral
against unit intensity and the mark law. -/
theorem marked_campbell (b d : ℝ≥0) (G : ℝ × Steps 1 → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, ∑' k, G (epoch k ω.1, ω.2 k) ∂seedInputMeasure b d) =
      ∫⁻ u in Ici 0, ∫⁻ y, G (u, y) ∂exactMeasure (cloneRates b d) 1 := by
  have expOneProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  let Q := exactMeasure (cloneRates b d) 1
  have he (k : ℕ) : MeasurePreserving (epoch k) P (gammaMeasure (k + 1) 1) := by
    have h := PoissonProcess.hasLaw_arrivalTime (r := 1) (P := P) one_pos
      (T := fun i (u : ℕ → ℝ) => u i)
      (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).hasLaw)
      (iIndepFun_infinitePi (X := fun _ (v : ℝ) => v) fun _ => measurable_id) k
    refine ⟨?_, h.map_eq⟩
    unfold epoch PoissonProcess.arrivalTime
    fun_prop
  have hZ (k : ℕ) : MeasurePreserving (fun w : SeedInput => (epoch k w.1, w.2 k))
      (seedInputMeasure b d) ((gammaMeasure (k + 1) 1).prod Q) :=
    (he k).prod (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) k)
  rw [lintegral_tsum (f := fun k (w : SeedInput) => G (epoch k w.1, w.2 k))
    (fun k => (hG.comp (hZ k).measurable).aemeasurable)]
  simp_rw [fun k => (hZ k).lintegral_comp hG, lintegral_prod G hG.aemeasurable]
  rw [← lintegral_sum_measure, sum_gamma]

end

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

/-- Times in the observation interval at which the clock has reached the clipped level. -/
def cutSet (A : ℝ → ℝ) (t v : ℝ) := {s | s ∈ Icc 0 t ∧ min v (A t) ≤ A s}
/-- First time a continuous cumulative clock reaches the specified level, clipped at the finite
horizon. -/
def cutInv (A : ℝ → ℝ) (t v : ℝ) := sInf (cutSet A t v)

/-- The clipped inverse is the least time reaching the clipped level on the finite interval. -/
lemma cutLeast {A : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ContinuousOn A (Icc 0 t)) (v : ℝ) :
    IsLeast (cutSet A t v) (cutInv A t v) := by
  have hsub : cutSet A t v ⊆ Icc 0 t := fun _ hs => hs.1
  have hn : (cutSet A t v).Nonempty := ⟨t, ⟨ht, le_rfl⟩, min_le_right ..⟩
  have hc : IsClosed (cutSet A t v) := isClosed_Icc.isClosed_le continuousOn_const hA
  exact ⟨(isCompact_Icc.of_isClosed_subset hc hsub).sInf_mem hn,
    fun _ => csInf_le (bddBelow_Icc.mono hsub)⟩

/-- The first time reaching a clipped clock level is monotone in that level. -/
lemma mono_cutInv {A : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ContinuousOn A (Icc 0 t)) :
    Monotone (cutInv A t) := by
  intro a b hab
  obtain ⟨⟨hI, hv⟩, _⟩ := cutLeast ht hA b
  exact (cutLeast ht hA a).2 ⟨hI, (min_le_min_right _ hab).trans hv⟩

/-- At a reached arrival level, the clipped inverse is the model's actual seeding time. -/
lemma cutInv_epoch {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ContinuousOn (prim f) (Icc 0 t))
    (k : ℕ) (e : ℕ → ℝ) (h : epoch k e ≤ prim f t) :
    cutInv (prim f) t (epoch k e) = seedTime f e k := by
  let v := epoch k e
  have hleast := cutLeast ht hA v
  have hv : min v (prim f t) = v := min_eq_left h
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨hleast.1.1.1, hv.ge.trans hleast.1.2⟩, ?_⟩
  intro s hs
  by_cases hst : s ≤ t
  · exact hleast.2 ⟨⟨hs.1, hst⟩, hv.le.trans hs.2⟩
  · exact hleast.1.1.2.trans (le_of_not_ge hst)

/-- The cumulative intensity is continuous on each finite interval where the source is
integrable. -/
lemma cont_prim {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t) :
    ContinuousOn (prim f) (Icc 0 t) := by
  change ContinuousOn (fun s => ∫ x in (0 : ℝ)..s, f x) (Icc 0 t)
  simpa only [uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval' hi
    left_mem_uIcc

private lemma map_cutInv {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t)
    (hp : ∀ x ∈ Icc 0 t, 0 ≤ f x) :
    (volume.restrict (Ioc 0 (prim f t))).map (cutInv (prim f) t) =
      (volume.restrict (Ioc 0 t)).withDensity (fun s => ENNReal.ofReal (f s)) := by
  let A := prim f
  let T := cutInv A t
  have hc := cont_prim ht hi
  have hm : Measurable T := (mono_cutInv ht hc).measurable
  have hf : ∀ z ∈ Icc 0 t, IntervalIntegrable f volume 0 z := fun z hz =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).2
      (hi.1.mono_set (Ioc_subset_Ioc_right hz.2))
  have hmono : MonotoneOn A (Icc 0 t) := by
    intro x hx y hy hxy
    apply intervalIntegral.integral_mono_interval le_rfl hx.1 hxy _ (hf y hy)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hp s ⟨hs.1.le,
      hs.2.trans hy.2⟩
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases h0 : 0 ≤ s
  · let z := min s t
    have hz : z ∈ Icc 0 t := ⟨le_min h0 ht, min_le_right ..⟩
    have hpre : T ⁻¹' Iic s ∩ Ioc 0 (A t) = Ioc 0 (A z) := by
      ext v
      change (T v ≤ s ∧ 0 < v ∧ v ≤ A t) ↔ 0 < v ∧ v ≤ A z
      have hL := cutLeast ht hc v
      constructor
      · rintro ⟨hs, hv, hvt⟩
        exact ⟨hv, ((min_eq_left hvt).ge.trans hL.1.2).trans (hmono hL.1.1 hz (le_min hs hL.1.1.2))⟩
      · rintro ⟨hv, hvz⟩
        exact ⟨(hL.2 ⟨hz, (min_le_left ..).trans hvz⟩).trans (min_le_left ..), hv,
          hvz.trans (hmono hz ⟨ht, le_rfl⟩ hz.2)⟩
    have hset : Iic s ∩ Ioc 0 t = Ioc 0 z := by ext u; simp [z, and_comm, and_left_comm, and_assoc]
    rw [hpre, hset, Real.volume_Ioc, sub_zero]
    change ENNReal.ofReal (∫ x in (0 : ℝ)..z, f x) = _
    rw [intervalIntegral.integral_of_le hz.1]
    apply ofReal_integral_eq_lintegral_ofReal (hf z hz).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hp _ ⟨hu.1.le,
      hu.2.trans hz.2⟩
  · have hpre : T ⁻¹' Iic s = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun v hv => h0 ((cutLeast ht hc v).1.1.1.trans hv)
    have hset : Iic s ∩ Ioc 0 t = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun u hu => h0 (hu.2.1.le.trans hu.1)
    simp [hpre, hset]

end

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

/-- The mean marked reward through a finite horizon is its physical-time integral against source
intensity and the clone law. -/
theorem physical_campbell {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t)
    (hp : ∀ x ∈ Icc 0 t, 0 ≤ f x) (b d : ℝ≥0) (H : ℝ × Steps 1 → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω, ∑' k, if epoch k ω.1 ≤ prim f t then H (seedTime f ω.1 k, ω.2 k) else 0
      ∂seedInputMeasure b d) = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (f s) *
      ∫⁻ y, H (s, y) ∂exactMeasure (cloneRates b d) 1 := by
  let T := cutInv (prim f) t
  let Q := exactMeasure (cloneRates b d) 1
  let h (s : ℝ) := ∫⁻ y, H (s, y) ∂Q
  let G (p : ℝ × Steps 1) := if p.1 ≤ prim f t then H (T p.1, p.2) else 0
  have hT : Measurable T := (mono_cutInv ht (cont_prim ht hi)).measurable
  have hG : Measurable G := Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (hH.comp ((hT.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hh : Measurable h := hH.lintegral_prod_right'
  have heq (ω : SeedInput) (k : ℕ) : (if epoch k ω.1 ≤ prim f t then H (seedTime f ω.1 k,
    ω.2 k) else 0) =
      G (epoch k ω.1, ω.2 k) := by
    unfold G
    split_ifs with hv
    · rw [← cutInv_epoch ht (cont_prim ht hi) k ω.1 hv]
    · rfl
  simp_rw [heq]
  rw [marked_campbell b d G hG]
  have inner (v : ℝ) : (∫⁻ y, G (v, y) ∂Q) = (Iic (prim f t)).indicator (fun u => h (T u)) v := by
    by_cases hv : v ≤ prim f t <;> simp [G, h, indicator, hv]
  change (∫⁻ v in Ici 0, ∫⁻ y, G (v, y) ∂Q) = _
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm, Set.Ici_inter_Iic, ← restrict_Ioc_eq_restrict_Icc]
  have hmap := map_cutInv ht hi hp
  have hf : AEMeasurable (fun s => ENNReal.ofReal (f s)) (volume.restrict (Ioc 0 t)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hi.1.aemeasurable
  rw [← lintegral_map hh hT, hmap, lintegral_withDensity_eq_lintegral_mul₀ hf hh.aemeasurable]
  rfl

/-- The seeded population at a finite time is integrable; its mean is the convolution of seeding
intensity and single-clone growth. -/
theorem seeded_mean {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t)
    (hp : ∀ x ∈ Icc 0 t, 0 ≤ f x) (b d : ℝ≥0) :
    Integrable (fun ω => seededClones f b d ω t) (seedInputMeasure b d) ∧
    (∫ ω, seededClones f b d ω t ∂seedInputMeasure b d) =
      ∫ s in (0 : ℝ)..t, f s * exp (((b : ℝ) - d) * (t - s)) := by
  let Q := exactMeasure (cloneRates b d) 1
  let G (p : ℝ × Steps 1) : ℝ≥0∞ := cellCount (cloneRates b d) 1 1 p.2 (t - p.1)
  let J (k : ℕ) (w : SeedInput) := if epoch k w.1 ≤ prim f t then G (seedTime f w.1 k, w.2 k) else 0
  let S (w : SeedInput) := ∑' k, J k w
  let m (s : ℝ) := exp (((b : ℝ) - d) * (t - s))
  have hG : Measurable G := measurable_from_nat.comp ((measurable_cellCount b d).comp
    ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have hJ (k : ℕ) : Measurable (J k) := by
    have he : Measurable (epoch k) := by unfold epoch PoissonProcess.arrivalTime; fun_prop
    let T := cutInv (prim f) t
    have hT : Measurable T := (mono_cutInv ht (cont_prim ht hi)).measurable
    have eqJ : J k = fun w => if epoch k w.1 ≤ prim f t then G (T (epoch k w.1), w.2 k) else 0 := by
      funext w
      unfold J
      split_ifs with h
      · rw [← cutInv_epoch ht (cont_prim ht hi) k w.1 h]
      · rfl
    rw [eqJ]
    exact Measurable.ite (measurableSet_le (he.comp measurable_fst) measurable_const)
      (hG.comp ((hT.comp (he.comp measurable_fst)).prodMk
        ((measurable_pi_apply k).comp measurable_snd)))
      measurable_const
  have hS : Measurable S := Measurable.tsum hJ
  have hZ : (fun w => seededClones f b d w t) = fun w => (S w).toReal := by
    funext w
    unfold S seededClones
    rw [ENNReal.tsum_toReal_eq (fun k => show J k w ≠ ⊤ by unfold J G; split_ifs <;> simp)]
    apply tsum_congr
    intro k
    change (if epoch k w.1 ≤ prim f t then (cellCount (cloneRates b d) 1 1 (w.2 k)
      (t - seedTime f w.1 k) : ℝ) else 0) = (J k w).toReal
    unfold J G
    split_ifs <;> simp
  have hm (s : ℝ) (hs : s ∈ Ioc 0 t) : (∫⁻ y, G (s, y) ∂Q) = ENNReal.ofReal (m s) := by
    have h := single_clone_mean b d (sub_nonneg.mpr hs.2)
    rw [← show (∫ y, (cellCount (cloneRates b d) 1 1 y (t - s) : ℝ) ∂Q) = m s from h.2,
      ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun y => Nat.cast_nonneg _)]
    simp [G, Q]
  have hc : Continuous m := by unfold m; fun_prop
  have hint := hi.mul_continuousOn hc.continuousOn
  have hpos (s) (hs : s ∈ Ioc 0 t) : 0 ≤ f s * m s := mul_nonneg (hp _ ⟨hs.1.le, hs.2⟩)
    (exp_pos _).le
  have hL : (∫⁻ w, S w ∂seedInputMeasure b d) = ENNReal.ofReal (∫ s in (0 : ℝ)..t, f s * m s) := by
    rw [show (∫⁻ w, S w ∂seedInputMeasure b d) = _ from physical_campbell ht hi hp b d G hG,
      intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal hint.1
        ((ae_restrict_mem measurableSet_Ioc).mono hpos)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [hm s hs, ENNReal.ofReal_mul (hp _ ⟨hs.1.le, hs.2⟩)]
  have hfin := hL.trans_lt ENNReal.ofReal_lt_top
  have hae := ae_lt_top hS hfin.ne
  rw [hZ]
  refine ⟨(integrable_toReal_iff hS.aemeasurable (hae.mono fun _ h => h.ne)).mpr hfin.ne, ?_⟩
  rw [integral_toReal hS.aemeasurable hae, hL, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg ht fun u hu => mul_nonneg (hp u hu) (exp_pos _).le

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
