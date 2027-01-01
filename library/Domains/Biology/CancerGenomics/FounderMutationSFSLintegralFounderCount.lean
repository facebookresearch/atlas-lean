/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FounderMutationSFS
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Analysis.PSeries
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Process.PoissonProcess

/-!
# Expected founder count in the two-type tumour model

We derive the spectrum directly from the exponential gaps. Inserting a point at time `t`
adds its weight to the total. Integrating over the gap containing `t` and using memorylessness
gives the contribution of one rank to the expected count. Summing over ranks leaves a power
of `1 / f - 1` times a constant independent of `f`. To determine the constant we integrate
over `f`: each point contributes its fraction of the total, so the integral is one.

## References

* [H.-R. Tung, R. Durrett, *Signatures of neutral evolution in exponentially growing tumors: A
  theoretical perspective* (Site frequency spectrum, Eq. (4))][tung2021signatures].
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess Filter Set Real
open scoped ENNReal NNReal Topology

namespace WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

open Domains.Biology.CancerGenomics.FounderMutationSFS

/-! ### Inserting an arrival -/

private lemma arrival_coord (i : ℕ) :
    HasLaw (fun e : ℕ → ℝ ↦ e i) (expMeasure ((1 : ℝ≥0) : ℝ)) arrivalLaw := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  exact ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval
    (fun _ : ℕ ↦ expMeasure 1) i⟩

private lemma arrival_indep : iIndepFun (fun i (e : ℕ → ℝ) ↦ e i) arrivalLaw := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1)
    (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

private lemma lintegral_arrivalLaw {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e, F e ∂arrivalLaw = ∫⁻ a, ∫⁻ y, F (seqCons a y) ∂arrivalLaw ∂expMeasure 1 := by
  have hmap : ((expMeasure 1).prod arrivalLaw).map (fun p ↦ seqCons p.1 p.2) = arrivalLaw :=
    map_seqCons_expSeq (r := 1) one_pos
  conv_lhs => rw [← hmap]
  rw [lintegral_map hF measurable_seqCons]
  exact lintegral_prod _ (hF.comp measurable_seqCons).aemeasurable

-- Insert a point before the first arrival. Given that no arrival occurred before `t`,
-- the first waiting time has the law of `t` plus a fresh exponential.
private lemma lintegral_first_gap {K : ℝ × (ℕ → ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ e, ∫⁻ t in Ico 0 (e 0), K (t, e) ∂volume ∂arrivalLaw =
      ∫⁻ t, ∫⁻ b, ∫⁻ y, K (t, seqCons (t + b) y) ∂arrivalLaw ∂expMeasure 1 ∂expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  let G := fun t b : ℝ ↦ ∫⁻ y, K (t, seqCons (t + b) y) ∂arrivalLaw
  have hm : Measurable (Function.uncurry G) := by
    unfold G Function.uncurry
    apply Measurable.lintegral_prod_right
    exact hK.comp ((measurable_fst.fst).prodMk (measurable_seqCons.comp
      ((measurable_fst.fst.add measurable_fst.snd).prodMk measurable_snd)))
  simp_rw [← lintegral_indicator measurableSet_Ico]
  rw [lintegral_lintegral_swap, expMeasure, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF _ _) hm.lintegral_prod_right]
  · refine lintegral_congr fun t ↦ ?_
    change (∫⁻ e, (Ico 0 (e 0)).indicator (fun u ↦ K (u, e)) t ∂arrivalLaw) =
      exponentialPDF 1 t * ∫⁻ b, G t b ∂expMeasure 1
    by_cases ht : 0 ≤ t
    · have hmem := lintegral_memoryless (r := 1) one_pos ⟨t, ht⟩
        (g := G t) (hm.comp (measurable_const.prodMk measurable_id))
      simp only [NNReal.coe_one, one_mul] at hmem
      rw [exponentialPDF_of_nonneg ht, one_mul, one_mul]
      refine Eq.trans ?_ hmem
      change _ = ∫⁻ a, (Ioi t).indicator (fun a ↦ G t (a - t)) a ∂expMeasure 1
      have heq : (fun e : ℕ → ℝ ↦ (Ico 0 (e 0)).indicator (fun u ↦ K (u, e)) t) =
          {e : ℕ → ℝ | t < e 0}.indicator (fun e ↦ K (t, e)) := by
        funext e
        simp [indicator, ht]
      rw [heq, lintegral_arrivalLaw (F := {e : ℕ → ℝ | t < e 0}.indicator (fun e ↦ K (t, e)))
        ((hK.comp (measurable_const.prodMk measurable_id)).indicator
          (measurableSet_lt measurable_const (measurable_pi_apply 0)))]
      refine lintegral_congr fun a ↦ ?_
      by_cases ha : t < a <;> simp [indicator, seqCons, ha, G]
    · simp [exponentialPDF_of_neg (not_le.mp ht), indicator, ht]
  · apply Measurable.aemeasurable
    exact (hK.comp measurable_swap).indicator
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_pi_apply 0).comp measurable_fst)))

/-- Total weight of all arrivals, allowing infinite mass. -/
private noncomputable def arrivalMass (g : ℝ → ℝ≥0∞) (e : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' i, g (partialSum e (i + 1))

private lemma measurable_arrivalMass {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (arrivalMass g) :=
  Measurable.tsum fun i ↦ hg.comp (measurable_partialSum (i + 1))

private lemma arrivalMass_seqCons (g : ℝ → ℝ≥0∞) (a : ℝ) (y : ℕ → ℝ) :
    arrivalMass g (seqCons a y) = g a + arrivalMass (fun t ↦ g (a + t)) y := by
  unfold arrivalMass
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [partialSum_seqCons_succ, show partialSum y 0 = 0 by simp [partialSum], add_zero]

variable {g : ℝ → ℝ≥0∞} {H : ℝ × ℝ≥0∞ → ℝ≥0∞}

private lemma measurable_gapIntegral (hg : Measurable g) (hH : Measurable H) (n : ℕ) :
    Measurable fun e ↦ ∫⁻ t in Ico (partialSum e n) (partialSum e (n + 1)),
      H (t, g t + arrivalMass g e) := by
  simp_rw [← lintegral_indicator measurableSet_Ico]
  apply Measurable.lintegral_prod_right
  exact (hH.comp (measurable_snd.prodMk ((hg.comp measurable_snd).add
    ((measurable_arrivalMass hg).comp measurable_fst)))).indicator
    ((measurableSet_le ((measurable_partialSum n).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_partialSum (n + 1)).comp measurable_fst)))

-- Inserting at `t` in the nth gap makes `t` the (n+1)st arrival. For the induction step,
-- condition on the first waiting time `a` and shift the weight function by `a`.
private lemma lintegral_arrival_gap (hg : Measurable g) (hH : Measurable H) (n : ℕ) :
    ∫⁻ e, H (partialSum e (n + 1), arrivalMass g e) ∂arrivalLaw =
      ∫⁻ e, ∫⁻ t in Ico (partialSum e n) (partialSum e (n + 1)),
        H (t, g t + arrivalMass g e) ∂volume ∂arrivalLaw := by
  induction n generalizing g H with
  | zero =>
    have hK : Measurable (fun p : ℝ × (ℕ → ℝ) ↦ H (p.1, g p.1 + arrivalMass g p.2)) :=
      hH.comp (measurable_fst.prodMk ((hg.comp measurable_fst).add
        ((measurable_arrivalMass hg).comp measurable_snd)))
    have hfirst (e : ℕ → ℝ) : partialSum e (0 + 1) = e 0 := by simp [partialSum]
    simp_rw [hfirst, show ∀ e, partialSum e 0 = 0 by simp [partialSum]]
    rw [lintegral_first_gap hK]
    refine (lintegral_arrivalLaw (F := fun e ↦ H (e 0, arrivalMass g e))
      (hH.comp ((measurable_pi_apply 0).prodMk (measurable_arrivalMass hg)))).trans ?_
    refine lintegral_congr fun t ↦ ?_
    simp only [seqCons, arrivalMass_seqCons]
    refine (lintegral_arrivalLaw (F := fun e ↦ H (t, g t + arrivalMass (fun u ↦ g (t + u)) e))
      (hH.comp (measurable_const.prodMk (measurable_const.add
        (measurable_arrivalMass (hg.comp (measurable_const.add measurable_id))))))).trans ?_
    simp only [arrivalMass_seqCons, add_assoc]
  | succ n ih =>
    rw [lintegral_arrivalLaw (F := fun e ↦ H (partialSum e (n + 1 + 1), arrivalMass g e))
      (hH.comp ((measurable_partialSum _).prodMk (measurable_arrivalMass hg))),
      lintegral_arrivalLaw (measurable_gapIntegral hg hH _)]
    refine lintegral_congr fun a ↦ ?_
    simp only [partialSum_seqCons_succ, arrivalMass_seqCons]
    have h := ih (g := fun t ↦ g (a + t)) (H := fun p ↦ H (a + p.1, g a + p.2))
      (hg.comp (measurable_const.add measurable_id))
      (hH.comp ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)))
    refine h.trans (lintegral_congr fun y ↦ ?_)
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_left_eq_self (fun t ↦ (Ico (a + partialSum y n)
        (a + partialSum y (n + 1))).indicator _ t) a]
    refine lintegral_congr fun t ↦ ?_
    simp [indicator, add_left_comm]

private lemma lintegral_insert_point (hg : Measurable g) (hH : Measurable H) :
    ∫⁻ e, ∑' n, H (partialSum e (n + 1), arrivalMass g e) ∂arrivalLaw =
      ∫⁻ e, ∫⁻ t in Ioi 0, H (t, g t + arrivalMass g e) ∂volume ∂arrivalLaw := by
  rw [lintegral_tsum (f := fun n e ↦ H (partialSum e (n + 1), arrivalMass g e)) fun n ↦
    (hH.comp ((measurable_partialSum (n + 1)).prodMk (measurable_arrivalMass hg))).aemeasurable]
  simp_rw [lintegral_arrival_gap hg hH]
  rw [← lintegral_tsum fun n ↦ (measurable_gapIntegral hg hH n).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_interarrival_pos one_pos arrival_coord,
    ae_arrivalTime_tendsto one_pos arrival_coord arrival_indep] with e he ht
  have hmono : Monotone (partialSum e) := (arrivalTime_strictMono
    (T := fun i (x : ℕ → ℝ) ↦ x i) (ω := e) he).monotone
  have hu : ¬ BddAbove (range (partialSum e)) := by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop b).exists
    exact hn.not_ge (hb (mem_range_self n))
  refine (lintegral_iUnion (μ := volume) (fun _ ↦ measurableSet_Ico)
    hmono.pairwise_disjoint_on_Ico_succ (fun t ↦ H (t, g t + arrivalMass g e))).symm.trans ?_
  rw [iUnion_Ico_map_succ_eq_Ici (fun n ↦ hmono (bot_le : (⊥ : ℕ) ≤ n)) hu,
    Measure.restrict_congr_set Ioi_ae_eq_Ici, show partialSum e ⊥ = 0 by simp [partialSum]]

/-! ### The shape of the expected count -/

variable {α f : ℝ}

-- The strong law bounds the points eventually by a summable power of the rank.
private lemma ae_founderPoints (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ e ∂arrivalLaw, (∀ i, 0 < founderPoint 1 α e i) ∧ Summable (founderPoint 1 α e) := by
  have hlaw := strong_law_ae_real (fun i (e : ℕ → ℝ) ↦ e i)
    ((arrival_coord 0).integrable_of_expMeasure one_pos)
    (fun _ _ hij ↦ arrival_indep.indepFun hij)
    (fun i ↦ (arrival_coord i).identDistrib (arrival_coord 0))
  rw [(arrival_coord 0).integral_eq_inv_of_expMeasure one_pos, NNReal.coe_one, inv_one] at hlaw
  filter_upwards [hlaw, ae_interarrival_pos one_pos arrival_coord] with e he hp
  have hm : StrictMono (partialSum e) :=
    arrivalTime_strictMono (T := fun i (x : ℕ → ℝ) ↦ x i) (ω := e) hp
  have hpt (i : ℕ) : founderPoint 1 α e i = partialSum e (i + 1) ^ (-(1 / α)) := by
    rw [founderPoint, div_one]
    rfl
  have hpos (i : ℕ) : 0 < founderPoint 1 α e i := by
    rw [hpt]
    apply Real.rpow_pos_of_pos
    exact (show partialSum e 0 = 0 by simp [partialSum]) ▸ hm (Nat.zero_lt_succ i)
  refine ⟨hpos, ?_⟩
  have hexp : -(1 / α) < -1 := neg_lt_neg ((lt_div_iff₀ hα₀).2 (by simpa))
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_nat_rpow.mpr hexp).mul_left ((1 / 2 : ℝ) ^ (-(1 / α)))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with n hn hn₀
  have hn' : 1 / 2 * (n : ℝ) ≤ partialSum e (n + 1) :=
    ((lt_div_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le.trans (hm (Nat.lt_succ_self n)).le
  rw [Real.norm_of_nonneg (hpos n).le, hpt, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hn' (by linarith)

private lemma founderCount_tsum (α f : ℝ) (e : ℕ → ℝ) :
    (founderCount 1 α f e : ℝ≥0∞) = ∑' i,
      if f * founderSum 1 α e ≤ founderPoint 1 α e i then (1 : ℝ≥0∞) else 0 := by
  rw [founderCount, ← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : ℕ ↦ (1 : ℝ≥0∞))]
  simp [indicator]

-- A new point of size `t ^ (-(1 / α))` meets the frequency threshold iff the arrival
-- time `t` is at most `((1 / f - 1) / s) ^ α`, where `s` is the old total.
private lemma inserted_founder_iff (hα : 0 < α) (hf₀ : 0 < f) (hf₁ : f < 1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    f * (t ^ (-(1 / α)) + s) ≤ t ^ (-(1 / α)) ↔ t ≤ ((1 / f - 1) / s) ^ α := by
  have hf : 0 < 1 / f - 1 := sub_pos.mpr ((lt_div_iff₀ hf₀).2 (by simpa))
  rw [Real.rpow_neg ht.le, one_div α, ← Real.rpow_le_rpow_iff ht.le
    (Real.rpow_pos_of_pos (div_pos hf hs) _).le (inv_pos.mpr hα),
    Real.rpow_rpow_inv (div_pos hf hs).le hα.ne']
  have : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
  field_simp
  constructor <;> intro h <;> nlinarith

private lemma lintegral_inserted_founder (hα : 0 < α) (hf₀ : 0 < f) (hf₁ : f < 1)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), (if f * (t ^ (-(1 / α)) + s) ≤ t ^ (-(1 / α))
      then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (s ^ (-α)) * ENNReal.ofReal ((1 / f - 1) ^ α) := by
  have hf : 0 < 1 / f - 1 := sub_pos.mpr ((lt_div_iff₀ hf₀).2 (by simpa))
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), (Iic (((1 / f - 1) / s) ^ α)).indicator 1 t := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [indicator, mem_Iic, Pi.one_apply, inserted_founder_iff hα hf₀ hf₁ hs ht]
    _ = _ := by
      rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
        Iic_inter_Ioi, Real.volume_Ioc, sub_zero, Real.div_rpow hf.le hs.le, div_eq_mul_inv,
        Real.rpow_neg hs.le, mul_comm, ENNReal.ofReal_mul (by positivity)]

private lemma mean_founderCount_shape (hα₀ : 0 < α) (hα₁ : α < 1) (hf₀ : 0 < f) (hf₁ : f < 1) :
    ∫⁻ e, (founderCount 1 α f e : ℝ≥0∞) ∂arrivalLaw =
      (∫⁻ e, ENNReal.ofReal (founderSum 1 α e ^ (-α)) ∂arrivalLaw) *
        ENNReal.ofReal ((1 / f - 1) ^ α) := by
  let w := fun t : ℝ ↦ t ^ (-(1 / α))
  let g := fun t ↦ ENNReal.ofReal (w t)
  let H := fun p : ℝ × ℝ≥0∞ ↦ if f * p.2.toReal ≤ w p.1 then (1 : ℝ≥0∞) else 0
  have hg : Measurable g := by unfold g w; fun_prop
  have hH : Measurable H := by
    unfold H w
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      measurable_const measurable_const
  have hw (e : ℕ → ℝ) (i : ℕ) : w (partialSum e (i + 1)) = founderPoint 1 α e i := by
    rw [founderPoint, div_one]
    rfl
  have hm : ∀ᵐ e ∂arrivalLaw, 0 < founderSum 1 α e ∧
      arrivalMass g e = ENNReal.ofReal (founderSum 1 α e) := by
    filter_upwards [ae_founderPoints hα₀ hα₁] with e he
    refine ⟨he.2.tsum_pos (fun i ↦ (he.1 i).le) 0 (he.1 0), ?_⟩
    rw [founderSum, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (he.1 i).le) he.2]
    simp only [arrivalMass, g, hw]
  refine Eq.trans ?_ ((lintegral_insert_point hg hH).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [hm] with e he
    simp only [founderCount_tsum, H, he.2, ENNReal.toReal_ofReal he.1.le, hw]
  · rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hm] with e he
    refine Eq.trans ?_ (lintegral_inserted_founder hα₀ hf₀ hf₁ he.1)
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hwt : 0 < w t := Real.rpow_pos_of_pos ht _
    simp only [H, g, he.2, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.1.le, ENNReal.toReal_ofReal hwt.le]
    rfl

/-! ### Normalization by the sum of the frequencies -/

private lemma lintegral_frequency {x s : ℝ} (hs : 0 < s) (hxs : x ≤ s) :
    ∫⁻ f in Ioo (0 : ℝ) 1, (if f * s ≤ x then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (x / s) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hle : x / s ≤ 1 := (div_le_iff₀ hs).2 (by simpa)
  calc
    _ = ∫⁻ f in Ioc (0 : ℝ) 1, (Ioc 0 (x / s)).indicator 1 f := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun f hf ↦ ?_
      simp only [indicator, mem_Ioc, hf.1, true_and, le_div_iff₀ hs, Pi.one_apply]
    _ = _ := by
      rw [lintegral_indicator_one measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hle), Real.volume_Ioc, sub_zero]

private lemma lintegral_mean_founderCount (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∫⁻ f in Ioo (0 : ℝ) 1, ∫⁻ e, (founderCount 1 α f e : ℝ≥0∞) ∂arrivalLaw = 1 := by
  have hpt (i : ℕ) : Measurable fun e ↦ founderPoint 1 α e i := by
    unfold founderPoint arrivalTime
    fun_prop
  have hsum : Measurable (founderSum 1 α) := Measurable.tsum hpt
  simp_rw [founderCount_tsum]
  rw [lintegral_lintegral_swap]
  · suffices h : ∀ᵐ e ∂arrivalLaw, (∫⁻ f in Ioo (0 : ℝ) 1, ∑' i,
        if f * founderSum 1 α e ≤ founderPoint 1 α e i then (1 : ℝ≥0∞) else 0) = 1 by
      rw [lintegral_congr_ae h]
      simp
    filter_upwards [ae_founderPoints hα₀ hα₁] with e he
    have hs : 0 < founderSum 1 α e := he.2.tsum_pos (fun i ↦ (he.1 i).le) 0 (he.1 0)
    rw [lintegral_tsum]
    · have hle (i : ℕ) : founderPoint 1 α e i ≤ founderSum 1 α e :=
        he.2.le_tsum i fun j _ ↦ (he.1 j).le
      simp_rw [lintegral_frequency hs (hle _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ div_nonneg (he.1 i).le hs.le)
        (he.2.div_const _), tsum_div_const, ← founderSum, div_self hs.ne', ENNReal.ofReal_one]
    · intro i
      exact (Measurable.ite (measurableSet_le (measurable_id.mul_const _) measurable_const)
        measurable_const measurable_const).aemeasurable
  · apply Measurable.aemeasurable
    apply Measurable.tsum
    intro i
    exact Measurable.ite (measurableSet_le (measurable_fst.mul (hsum.comp measurable_snd))
      ((hpt i).comp measurable_snd)) measurable_const measurable_const

private lemma lintegral_founderSFS (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∫⁻ f in Ioo (0 : ℝ) 1, ENNReal.ofReal (founderSFS α f) = 1 := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  have h := lintegral_betaPDF_eq_one hβ (show 0 < α + 1 by positivity)
  rw [lintegral_betaPDF] at h
  refine Eq.trans ?_ h
  refine setLIntegral_congr_fun measurableSet_Ioo fun f hf ↦ ?_
  have hc : 1 / beta (1 - α) (α + 1) = Real.sin (π * α) / (π * α) := by
    rw [beta, show 1 - α + (α + 1) = 1 + 1 by ring, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, one_mul, div_one, Real.Gamma_add_one hα₀.ne',
      mul_comm (Real.Gamma (1 - α)), mul_assoc, Real.Gamma_mul_Gamma_one_sub]
    rw [← mul_div_assoc, div_div_eq_mul_div, one_mul, mul_comm α]
  have hpos : 0 < f := hf.1
  have hsub : 0 < 1 - f := sub_pos.mpr hf.2
  rw [hc, founderSFS, show 1 / f - 1 = (1 - f) / f by field_simp,
    Real.div_rpow hsub.le hpos.le, sub_right_comm, sub_self, zero_sub, Real.rpow_neg hpos.le,
    add_sub_cancel_right, div_eq_mul_inv]
  ring_nf

/-- **Expected number of founder mutations (Eq. (4)).** Let `0 < α < 1`, `0 < C` and
`0 < f < 1`. Under `arrivalLaw`, the expected number of points `ξ_j = founderPoint C α e j` of
the Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = C x^{-α}` that are at least `f` times their sum
(`founderCount C α f`) is `SFS_{1A}(f) = founderSFS α f = sin (π α) / (π α) · (1 / f - 1)^α`.
With `C = c_α V₀` these are the type-1 families of Theorem 1, each founded by one advantageous
(type 1A) mutation, and the count is the number of type 1A mutations with frequency at least `f`
in the type-1 population.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum,
Eq. (4). -/
public theorem lintegral_founderCount {α C f : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (hf₀ : 0 < f) (hf₁ : f < 1) :
    ∫⁻ e, (founderCount C α f e : ℝ≥0∞) ∂arrivalLaw = ENNReal.ofReal (founderSFS α f) := by
  have hscale : ∀ᵐ e ∂arrivalLaw, (founderCount C α f e : ℝ≥0∞) = founderCount 1 α f e := by
    filter_upwards [ae_interarrival_pos one_pos arrival_coord] with e he
    rw [founderCount_scale hC α f (fun i ↦ (he i).le)]
  have hc : 0 ≤ Real.sin (π * α) / (π * α) :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos])) (by positivity)
  let shape := fun u : ℝ ↦ ENNReal.ofReal ((1 / u - 1) ^ α)
  have hm : Measurable shape := by unfold shape; fun_prop
  have hmean := lintegral_mean_founderCount hα₀ hα₁
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun u ↦
    (∫⁻ e, ENNReal.ofReal (founderSum 1 α e ^ (-α)) ∂arrivalLaw) * shape u)
      (fun _ hu ↦ mean_founderCount_shape hα₀ hα₁ hu.1 hu.2), lintegral_const_mul _ hm] at hmean
  have hnorm := lintegral_founderSFS hα₀ hα₁
  simp only [founderSFS, ENNReal.ofReal_mul hc] at hnorm
  rw [lintegral_const_mul _ hm] at hnorm
  rw [lintegral_congr_ae hscale, mean_founderCount_shape hα₀ hα₁ hf₀ hf₁, founderSFS,
    ENNReal.ofReal_mul hc, ENNReal.eq_inv_of_mul_eq_one_left hmean,
    ENNReal.eq_inv_of_mul_eq_one_left hnorm]

end WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted
