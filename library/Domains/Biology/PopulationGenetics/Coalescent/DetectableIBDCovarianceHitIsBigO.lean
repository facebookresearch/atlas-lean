/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDRight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.TwoValued
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Distributions.Gamma

/-!
# Covariance orders for detectable IBD pairs

Two lineage pairs `s` and `t` covering all `m` sample labels have detection indicators whose
covariance is of order `1/(Nw)^(m-1)`:

* `m = 2` (`s = t`): the variance has order `1/(Nw)`;
* `m = 3` (one shared label): the covariance has order `1/(Nw)²`;
* `m = 4` (disjoint pairs): the covariance has order `1/(Nw)³`.

For `m = 2` and `m = 3`, the joint detection probability and the product of the marginal
probabilities are each of the stated order. For `m = 4`, the two histories that coalesce both
pairs before the root give a joint detection probability with the same second-order term as the
product of the marginal probabilities, and every other history contributes order `1/(Nw)³`.

Source: S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*,
Theoretical Population Biology (2025), Eq. (5), the bounds immediately after Eq. (6), the
paragraph before Theorem 3.3, Fig. 2, and Lemmas A.3–A.5,
<https://doi.org/10.1016/j.tpb.2025.06.003>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Asymptotics ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

noncomputable section

private abbrev Gene (n : ℕ) := (Icc 2 n → ℝ) × RankedHistory n
private abbrev Clock (n : ℕ) := Bool × KingmanBranch n
private abbrev marks (n : ℕ) := Measure.pi fun _ : Clock n => expMeasure 1

private local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private lemma expTail {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (expMeasure r).real (Set.Ici x) = Real.exp (-(r * max x 0)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let _ : NullSingletonClass (expMeasure r) := by unfold expMeasure gammaMeasure; infer_instance
  rw [← measureReal_congr Ioi_ae_eq_Ici, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq hr]
  by_cases hx : 0 ≤ x <;> simp [hx, le_of_not_ge]

private lemma indep_of_disjoint {ι : Type*} [Fintype ι] {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (S T : Finset ι) (hST : Disjoint S T)
    {f : (ι → ℝ) → A} {g : (ι → ℝ) → B} (hf : Measurable f) (hg : Measurable g)
    (hS : ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b)
    (hT : ∀ a b, (∀ i ∈ T, a i = b i) → g a = g b) :
    IndepFun f g (Measure.pi fun _ : ι => expMeasure 1) := by
  classical
  let extend (U : Finset ι) (a : U → ℝ) (i : ι) := if hi : i ∈ U then a ⟨i, hi⟩ else 0
  have hm (U : Finset ι) : Measurable (extend U) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ U
    · simpa [extend, hi] using (measurable_pi_apply (⟨i, hi⟩ : U))
    · simp [extend, hi, measurable_const]
  have hi := (iIndepFun_pi (μ := fun _ : ι => expMeasure 1) (X := fun _ => id)
    fun _ => aemeasurable_id).indepFun_finset S T hST (fun i => measurable_pi_apply i)
  convert hi.comp (hf.comp (hm S)) (hg.comp (hm T)) using 1
  · funext a
    exact hS a _ fun i hi => by simp [extend, hi]
  · funext a
    exact hT a _ fun i hi => by simp [extend, hi]

private lemma reach_depends {n : ℕ} (N : ℝ) (s : LineagePair n) (b : Bool) (g : Gene n)
    (u v : Clock n → ℝ)
    (h : ∀ j ∈ pairPath g.2 s.val, u (b, j) = v (b, j)) :
    reach N s b (g, u) = reach N s b (g, v) := by
  classical
  unfold reach
  congr 1
  funext j
  change (if j ∈ pairPath g.2 s.val ∧ 0 < N * (kingmanBranchLength n g.1 j : ℝ) then
      ENNReal.ofReal (u (b, j) / _) else ⊤) =
    (if j ∈ pairPath g.2 s.val ∧ 0 < N * (kingmanBranchLength n g.1 j : ℝ) then
      ENNReal.ofReal (v (b, j) / _) else ⊤)
  split
  · rename_i hj
    rw [h j hj.1]
  · rfl

private lemma indep_reaches {n : ℕ} (N : ℝ) (s : LineagePair n) (g : Gene n) :
    IndepFun (fun u => reach N s false (g, u)) (fun u => reach N s true (g, u)) (marks n) := by
  apply indep_of_disjoint (({false} : Finset Bool).product (pairPath g.2 s.val))
    (({true} : Finset Bool).product (pairPath g.2 s.val))
  · simp [Finset.disjoint_left]
  · exact (measurable_reach ..).comp (measurable_const.prodMk measurable_id)
  · exact (measurable_reach ..).comp (measurable_const.prodMk measurable_id)
  · exact fun u v h => reach_depends N s false g u v fun j hj => h _ (by simp [hj])
  · exact fun u v h => reach_depends N s true g u v fun j hj => h _ (by simp [hj])

private lemma indep_hits {n : ℕ} (e : Extent) (N w : ℝ) (s t : LineagePair n) (g : Gene n)
    (h : Disjoint (pairPath g.2 s.val) (pairPath g.2 t.val)) :
    IndepFun (fun u => hit e N w s (g, u)) (fun u => hit e N w t (g, u)) (marks n) := by
  apply indep_of_disjoint (univ.product (pairPath g.2 s.val))
    (univ.product (pairPath g.2 t.val))
  · simpa [Finset.disjoint_left] using h
  · exact (measurable_hit ..).comp (measurable_const.prodMk measurable_id)
  · exact (measurable_hit ..).comp (measurable_const.prodMk measurable_id)
  · intro u v huv
    unfold hit
    rw [reach_depends N s false g u v (fun j hj => huv _ (by simp [hj])),
      reach_depends N s true g u v (fun j hj => huv _ (by simp [hj]))]
  · intro u v huv
    unfold hit
    rw [reach_depends N t false g u v (fun j hj => huv _ (by simp [hj])),
      reach_depends N t true g u v (fun j hj => huv _ (by simp [hj]))]

private def exposure {n : ℕ} (N : ℝ) (g : Gene n) (b : KingmanBranch n) : ℝ :=
  N * (kingmanBranchLength n g.1 b : ℝ)

private def pathRate {n : ℕ} (N : ℝ) (s : LineagePair n) (g : Gene n) : ℝ :=
  ∑ b ∈ pairPath g.2 s.val, exposure N g b

private lemma pathRate_eq {n : ℕ} (N : ℝ) (s : LineagePair n) (g : Gene n)
    (hg : ∀ k, 0 ≤ g.1 k) : pathRate N s g = 2 * N * pairCoalTime g.2 s.val g.1 := by
  have hs : s.val ∈ samplePairs n := Finset.mem_powersetCard.mpr ⟨subset_univ _, s.property⟩
  have H := congrArg NNReal.toReal (sum_pairPath_branchLength g.2 hs g.1)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_ofNat] at H
  have hc (k : Icc 2 n) : ((if PairApart g.2 s.val (n - k) then (g.1 k).toNNReal
      else 0 : NNReal) : ℝ) = if PairApart g.2 s.val (n - k) then g.1 k else 0 := by
    split <;> simp [Real.coe_toNNReal _ (hg _)]
  simp_rw [hc] at H
  unfold pathRate exposure pairCoalTime
  rw [← mul_sum, H]
  ring

private lemma reach_tail {n : ℕ} {N : ℝ} (hN : 0 < N) (s : LineagePair n)
    (b : Bool) (g : Gene n) {x : ℝ} (hx : 0 < x) :
    (marks n).real {u | ENNReal.ofReal x ≤ reach N s b (g, u)} =
      Real.exp (-(pathRate N s g * x)) := by
  classical
  let factors (j : Clock n) : Set ℝ :=
    if j.1 = b ∧ j.2 ∈ pairPath g.2 s.val ∧ 0 < exposure N g j.2 then
      Set.Ici (x * exposure N g j.2) else Set.univ
  have heq : {u | ENNReal.ofReal x ≤ reach N s b (g, u)} = Set.univ.pi factors := by
    ext u
    simp only [Set.mem_ofPred_eq, reach, le_iInf_iff, Set.mem_univ_pi]
    constructor
    · intro h ⟨c, j⟩
      by_cases hj : c = b ∧ j ∈ pairPath g.2 s.val ∧ 0 < exposure N g j
      · obtain ⟨rfl, hj, hp⟩ := hj
        specialize h j
        change ENNReal.ofReal x ≤ (if j ∈ pairPath g.2 s.val ∧ 0 < exposure N g j then
          ENNReal.ofReal (u (c, j) / exposure N g j) else ⊤) at h
        simp only [hj, hp, and_self, ite_true] at h
        simpa [factors, hj, hp] using (le_div_iff₀ hp).mp
          ((ENNReal.ofReal_le_ofReal_iff'.mp h).resolve_right hx.not_ge)
      · simp [factors, hj]
    · intro h j
      change ENNReal.ofReal x ≤ (if j ∈ pairPath g.2 s.val ∧ 0 < exposure N g j then
        ENNReal.ofReal (u (b, j) / exposure N g j) else ⊤)
      split
      · rename_i hj
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hj.2).mpr (by
          simpa [factors, hj.1, hj.2] using h (b, j)))
      · exact le_top
  rw [heq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hf (c : Bool) (j : KingmanBranch n) :
      (expMeasure 1).real (factors (c, j)) =
        Real.exp (if c = b ∧ j ∈ pairPath g.2 s.val then -(x * exposure N g j) else 0) := by
    have he : 0 ≤ exposure N g j := mul_nonneg hN.le (NNReal.coe_nonneg _)
    by_cases hh : c = b ∧ j ∈ pairPath g.2 s.val
    · obtain ⟨hc, hj⟩ := hh
      rcases he.eq_or_lt with hz | hp
      · simp [factors, hc, hj, ← hz]
      · simp [factors, hc, hj, hp, expTail one_pos, max_eq_left (mul_nonneg hx.le hp.le)]
    · have hn : ¬ (c = b ∧ j ∈ pairPath g.2 s.val ∧ 0 < exposure N g j) :=
        fun h => hh ⟨h.1, h.2.1⟩
      simp [factors, hh, hn]
  rw [Fintype.prod_prod_type]
  change (∏ c : Bool, ∏ j : KingmanBranch n, (expMeasure 1).real (factors (c, j))) = _
  simp_rw [hf, ← Real.exp_sum]
  congr 1
  cases b <;> simp [Finset.sum_ite_mem, pathRate, mul_comm, Finset.mul_sum]

private lemma reach_map {n : ℕ} {N : ℝ} (hN : 0 < N) (s : LineagePair n)
    (b : Bool) (g : Gene n) (hr : 0 < pathRate N s g) :
    (marks n).map (fun u => reach N s b (g, u)) =
      (expMeasure (pathRate N s g)).map ENNReal.ofReal := by
  classical
  let _ := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun u => reach N s b (g, u)) :=
    (measurable_reach ..).comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_Ici
  intro y
  rw [Measure.map_apply hm measurableSet_Ici, Measure.map_apply ENNReal.measurable_ofReal
    measurableSet_Ici]
  rcases eq_or_ne y ⊤ with rfl | hy
  · obtain ⟨j, hj, hp⟩ : ∃ j ∈ pairPath g.2 s.val, 0 < exposure N g j := by
      by_contra! hn
      exact hr.not_ge (Finset.sum_nonpos hn)
    have hl (u : Clock n → ℝ) : reach N s b (g, u) < ⊤ := by
      unfold reach
      apply (iInf_le _ j).trans_lt
      simp [hj, exposure] at hp ⊢
      simp [hp]
    have h₁ : (fun u => reach N s b (g, u)) ⁻¹' Set.Ici ⊤ = ∅ := by
      ext u
      simp [(hl u).ne]
    have h₂ : ENNReal.ofReal ⁻¹' Set.Ici ⊤ = ∅ := by ext x; simp
    simp only [h₁, h₂, measure_empty]
  · rcases eq_or_ne y 0 with rfl | h0
    · simp
    have hpos : 0 < y.toReal := ENNReal.toReal_pos h0 hy
    rw [← measureReal_eq_measureReal_iff]
    change (marks n).real {u | y ≤ reach N s b (g, u)} =
      (expMeasure (pathRate N s g)).real {x | y ≤ ENNReal.ofReal x}
    rw [← ENNReal.ofReal_toReal hy]
    simp only [ENNReal.ofReal_le_ofReal_iff', hpos.not_ge, or_false]
    exact (reach_tail hN s b g hpos).trans
      (by change _ = (expMeasure _).real (Set.Ici y.toReal)
          rw [expTail hr, max_eq_left hpos.le])

private def survival (e : Extent) (z : ℝ) : ℝ :=
  (if e = .spanning then 1 + z else 1) * Real.exp (-z)

private lemma exp_sum_tail {r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    ((expMeasure r).prod (expMeasure r)).real {p : ℝ × ℝ | w ≤ p.1 + p.2} =
      survival .spanning (r * w) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let E : Set (ℝ × ℝ) := {p | w ≤ p.1 + p.2}
  have hE : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have hsec (x : ℝ) : Prod.mk x ⁻¹' E = Set.Ici (w - x) := by
    ext y
    exact sub_le_iff_le_add'.symm
  change ((expMeasure r).prod (expMeasure r)).real E = _
  rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
    (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  simp_rw [hsec, ← measureReal_def, expTail hr]
  let f := fun x : ℝ => r * Real.exp (-(r * x)) * Real.exp (-(r * max (w - x) 0))
  have hfi : IntegrableOn f (Set.Ioi 0) := by
    apply (integrable_expMeasure_iff hr).mp
    apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le (le_max_right _ _)))
  rw [integral_expMeasure_eq_setIntegral hr]
  change (∫ x in Set.Ioi 0, f x) = _
  rw [← integral_add_compl measurableSet_Iic hfi, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi, Set.compl_Iic, Measure.restrict_restrict measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_left hw.le]
  have hc : (∫ x in Set.Ioc 0 w, f x) = w * (r * Real.exp (-(r * w))) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => r * Real.exp (-(r * w)))
        (fun x hx => by
      dsimp [f]
      rw [max_eq_left (sub_nonneg.mpr hx.2), mul_assoc, ← Real.exp_add]
      congr 2
      ring), setIntegral_const]
    simp [Real.volume_real_Ioc, hw.le]
  have ht : (∫ x in Set.Ioi w, f x) = Real.exp (-(r * w)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => r * Real.exp (-r * x))
        (fun x hx => by
      simp [f, max_eq_right (sub_nonpos.mpr hx.le), neg_mul]),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
    field_simp
  rw [hc, ht]
  simp only [survival, ite_true]
  ring

private lemma hit_memLp {n : ℕ} (e : Extent) (N w : ℝ) (s : LineagePair n) :
    MemLp (hit e N w s) 2 (law n) :=
  .of_bound (measurable_hit ..).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by unfold hit; split <;> simp)

private lemma hit_one_iff {n : ℕ} (e : Extent) (N w : ℝ) (s : LineagePair n) (ω : Outcome n) :
    hit e N w s ω = 1 ↔ e.detects (ENNReal.ofReal w) (reach N s false ω) (reach N s true ω) := by
  unfold hit
  split <;> simp_all

private lemma hit_cond {n : ℕ} {N w : ℝ} (hN : 0 < N) (hw : 0 < w)
    (e : Extent) (s : LineagePair n) (g : Gene n) :
    (∫ u, hit e N w s (g, u) ∂marks n) = survival e (pathRate N s g * w) := by
  classical
  have hh : Measurable (fun u => hit e N w s (g, u)) :=
    (measurable_hit ..).comp (measurable_const.prodMk measurable_id)
  have h01 : ∀ᵐ u ∂marks n, hit e N w s (g, u) = 0 ∨ hit e N w s (g, u) = 1 :=
    ae_of_all _ fun u => by unfold hit; split <;> simp
  rw [integral_of_ae_eq_zero_or_one hh.aemeasurable h01]
  cases e with
  | right =>
    simpa [hit_one_iff, Extent.detects, survival] using reach_tail hN s true g hw
  | spanning =>
    have hr : 0 ≤ pathRate N s g :=
      Finset.sum_nonneg fun i _ => mul_nonneg hN.le (NNReal.coe_nonneg _)
    rcases hr.eq_or_lt with hz | hp
    · have hzero : ∀ j ∈ pairPath g.2 s.val, exposure N g j = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (f := exposure N g) (fun i _ => mul_nonneg hN.le (NNReal.coe_nonneg _))).mp hz.symm
      have htop (b : Bool) (u : Clock n → ℝ) : reach N s b (g, u) = ⊤ := by
        unfold reach
        apply iInf_eq_top.mpr
        intro j
        by_cases hj : j ∈ pairPath g.2 s.val
        · simp [hj, show N * (kingmanBranchLength n g.1 j : ℝ) = 0 from hzero _ hj]
        · simp [hj]
      simp [hit, Extent.detects, htop, ← hz, survival]
    · let _ := isProbabilityMeasure_expMeasure hp
      let L := fun u => reach N s false (g, u)
      let R := fun u => reach N s true (g, u)
      have hL : Measurable L := (measurable_reach ..).comp (measurable_const.prodMk measurable_id)
      have hR : Measurable R := (measurable_reach ..).comp (measurable_const.prodMk measurable_id)
      let S : Set (ENNReal × ENNReal) := {p | ENNReal.ofReal w ≤ p.1 + p.2}
      have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
      have hm := (indep_reaches N s g).map_prod_eq_prod_map_map hL.aemeasurable hR.aemeasurable
      change (marks n).map (fun u => (L u, R u)) = ((marks n).map L).prod ((marks n).map R) at hm
      have hu : {u | hit .spanning N w s (g, u) = 1} = (fun u => (L u, R u)) ⁻¹' S := by
        ext u
        simp [S, L, R, hit_one_iff, Extent.detects]
      rw [hu, measureReal_def, ← Measure.map_apply (hL.prodMk hR) hS, hm,
        reach_map hN s false g hp, reach_map hN s true g hp,
        Measure.map_prod_map _ _ ENNReal.measurable_ofReal ENNReal.measurable_ofReal,
        Measure.map_apply (by fun_prop) hS, ← measureReal_def]
      refine (measureReal_congr ?_).trans (exp_sum_tail hp hw)
      have ha : ∀ᵐ p ∂(expMeasure (pathRate N s g)).prod (expMeasure (pathRate N s g)),
          0 ≤ p.1 ∧ 0 ≤ p.2 := by
        have hn : ∀ᵐ x ∂expMeasure (pathRate N s g), 0 ≤ x := ae_nonneg_gammaMeasure _ _
        exact (measurePreserving_fst.quasiMeasurePreserving.ae hn).and
          (measurePreserving_snd.quasiMeasurePreserving.ae hn)
      filter_upwards [ha] with p hp'
      change (ENNReal.ofReal w ≤ ENNReal.ofReal p.1 + ENNReal.ofReal p.2) ↔ (w ≤ p.1 + p.2)
      rw [← ENNReal.ofReal_add hp'.1 hp'.2]
      simp [ENNReal.ofReal_le_ofReal_iff', hw.not_ge]

private def early (s t : LineagePair 4) (h : RankedHistory 4) : Prop :=
  ¬PairApart h s.val 1 ∧ ¬PairApart h t.val 2

private instance earlyDecidable (s t : LineagePair 4) (h : RankedHistory 4) :
    Decidable (early s t h) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite list of ranked histories.
private lemma early_card :
    ∀ s t : LineagePair 4, s.val ∪ t.val = univ →
      (univ.filter (early s t)).card = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite list of ranked histories.
private lemma early_spec :
    ∀ (s t : LineagePair 4) (h : RankedHistory 4), s.val ∪ t.val = univ →
      early s t h → ¬early t s h ∧ ¬PairApart h s.val 2 ∧ PairApart h t.val 1 ∧
        Disjoint (pairPath h s.val) (pairPath h t.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite list of ranked histories.
private lemma late_four :
    ∀ (s t : LineagePair 4) (h : RankedHistory 4), s.val ∪ t.val = univ →
      ¬early s t h → ¬early t s h → PairApart h s.val 2 ∨ PairApart h t.val 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite list of ranked histories.
private lemma late_three :
    ∀ (s t : LineagePair 3) (h : RankedHistory 3), s.val ∪ t.val = univ →
      PairApart h s.val 1 ∨ PairApart h t.val 1 := by
  decide +kernel

private def extentWeight (e : Extent) : ℝ := if e = .spanning then 1 else 0

private lemma survival_eq (e : Extent) (z : ℝ) :
    survival e z = (1 + extentWeight e * z) * Real.exp (-z) := by
  cases e <;> simp [survival, extentWeight]

private lemma weight_nonneg (e : Extent) : 0 ≤ extentWeight e := by
  cases e <;> norm_num [extentWeight]

private lemma weight_le (e : Extent) : extentWeight e ≤ 1 := by
  cases e <;> norm_num [extentWeight]

private def meanTerm (e : Extent) (q r : ℝ) : ℝ :=
  (r + q)⁻¹ + extentWeight e * q * ((r + q) ^ 2)⁻¹

private lemma meanTerm_nonneg (e : Extent) {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    0 ≤ meanTerm e q r := by
  unfold meanTerm
  have := weight_nonneg e
  positivity

private lemma meanTerm_le (e : Extent) {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    meanTerm e q r ≤ 2 * q⁻¹ := by
  have hsum : q ≤ r + q := le_add_of_nonneg_left hr
  have h₁ : (r + q)⁻¹ ≤ q⁻¹ := inv_anti₀ hq hsum
  have h₂ : ((r + q) ^ 2)⁻¹ ≤ (q ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr)
  calc
    meanTerm e q r ≤ q⁻¹ + 1 * q * (q ^ 2)⁻¹ := by
      dsimp [meanTerm]
      have := weight_nonneg e
      have := weight_le e
      gcongr
    _ = 2 * q⁻¹ := by field_simp; ring

private lemma meanTerm_sq_diff (e : Extent) {q : ℝ} (hq : 0 < q) :
    |meanTerm e q 3 ^ 2 - meanTerm e q 1 ^ 2| ≤ 24 * (q ^ 3)⁻¹ := by
  let a := (1 + q)⁻¹
  let b := (3 + q)⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : b ≤ a := inv_anti₀ (by positivity) (by linarith)
  have haq : a ≤ q⁻¹ := inv_anti₀ hq (by linarith)
  have hbq := ha.trans haq
  have hd : a - b = 2 * a * b := by dsimp [a, b]; field_simp; ring
  have hδ : 0 ≤ a - b := sub_nonneg.mpr ha
  have hδ' : a - b ≤ 2 * (q ^ 2)⁻¹ := by
    rw [hd, ← inv_pow]
    calc
      2 * a * b ≤ 2 * q⁻¹ * q⁻¹ := by gcongr
      _ = 2 * (q⁻¹ ^ 2) := by ring
  have hiden (r : ℝ) : meanTerm e q r = (r + q)⁻¹ +
      extentWeight e * q * ((r + q)⁻¹) ^ 2 := by simp [meanTerm, inv_pow]
  have hf : meanTerm e q 1 - meanTerm e q 3 =
      (a - b) * (1 + extentWeight e * q * (a + b)) := by
    rw [hiden, hiden]
    change a + _ * _ * a ^ 2 - (b + _ * _ * b ^ 2) = _
    ring
  have hW := weight_nonneg e
  have hA : 0 ≤ a := hb.trans ha
  have hcoef : 1 + extentWeight e * q * (a + b) ≤ 3 := by
    calc
      _ ≤ 1 + 1 * q * (q⁻¹ + q⁻¹) := by gcongr; exact weight_le e
      _ = 3 := by field_simp; ring
  have hsum : meanTerm e q 1 + meanTerm e q 3 ≤ 4 * q⁻¹ := by
    linarith [meanTerm_le e hq (r := 1) (by norm_num), meanTerm_le e hq (r := 3) (by norm_num)]
  have hS := add_nonneg (meanTerm_nonneg e hq (r := 1) (by norm_num))
    (meanTerm_nonneg e hq (r := 3) (by norm_num))
  rw [show meanTerm e q 3 ^ 2 - meanTerm e q 1 ^ 2 =
      -((meanTerm e q 1 - meanTerm e q 3) * (meanTerm e q 1 + meanTerm e q 3)) by ring,
    hf, abs_neg, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * (q ^ 2)⁻¹ * 3 * (4 * q⁻¹) := by gcongr
    _ = _ := by field_simp; ring

private def expIntegrand (c : ℝ) (j : ℕ) (x : ℝ) : ℝ := x ^ j * Real.exp (-(c * x))

private lemma expIntegrand_integrable {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (j : ℕ) :
    Integrable (expIntegrand c j) (expMeasure r) :=
  integrable_pow_mul_exp_neg_mul_gammaMeasure one_pos hr (by positivity) j

private lemma expIntegrand_integral {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (j : ℕ) :
    (∫ x, expIntegrand c j x ∂expMeasure r) = (j.factorial : ℝ) * r / (r + c) ^ (1 + j) := by
  simpa [expIntegrand, expMeasure, ascPochhammer_eval_one, ← Real.rpow_natCast] using
    integral_pow_mul_exp_neg_mul_gammaMeasure one_pos hr (by positivity : 0 < r + c) j

private lemma mean_integral (e : Extent) {q : ℝ} (hq : 0 < q) :
    (∫ u, survival e (q * u) ∂expMeasure 1) = meanTerm e q 1 := by
  have he : (fun u => survival e (q * u)) =
      fun u => expIntegrand q 0 u + (extentWeight e * q) * expIntegrand q 1 u := by
    funext u
    simp only [survival_eq, expIntegrand, pow_zero, pow_one, one_mul]
    ring
  rw [he, integral_add (expIntegrand_integrable one_pos hq.le 0)
    ((expIntegrand_integrable one_pos hq.le 1).const_mul _), integral_const_mul,
    expIntegrand_integral one_pos hq.le, expIntegrand_integral one_pos hq.le]
  norm_num [meanTerm, one_div]

private lemma good_integral (e : Extent) {q : ℝ} (hq : 0 < q) :
    (∫ p : ℝ × ℝ, survival e (q * p.1) * survival e (q * (p.1 + p.2))
      ∂(expMeasure 6).prod (expMeasure 3)) = 9 * meanTerm e q 3 ^ 2 := by
  let _ := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  let _ := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  let d := extentWeight e * q
  let F (i j : ℕ) (p : ℝ × ℝ) :=
    expIntegrand (2 * q) i p.1 * expIntegrand q j p.2
  have hF (i j : ℕ) : Integrable (F i j) ((expMeasure 6).prod (expMeasure 3)) :=
    (expIntegrand_integrable (by norm_num) (by positivity) i).mul_prod
      (expIntegrand_integrable (by norm_num) hq.le j)
  have hI (i j : ℕ) : (∫ p, F i j p ∂(expMeasure 6).prod (expMeasure 3)) =
      ((i.factorial : ℝ) * 6 / (6 + 2 * q) ^ (1 + i)) *
        ((j.factorial : ℝ) * 3 / (3 + q) ^ (1 + j)) := by
    dsimp only [F]
    rw [integral_prod_mul, expIntegrand_integral (by norm_num) (by positivity),
      expIntegrand_integral (by norm_num) hq.le]
  have he : (fun p : ℝ × ℝ => survival e (q * p.1) * survival e (q * (p.1 + p.2))) =
      (((F 0 0 + (fun p => (2 * d) * F 1 0 p)) + (fun p => d * F 0 1 p)) +
        (fun p => d ^ 2 * F 2 0 p)) + (fun p => d ^ 2 * F 1 1 p) := by
    funext p
    simp only [survival_eq, Pi.add_apply, F, expIntegrand, d, pow_zero, pow_one, one_mul]
    rw [show -(q * (p.1 + p.2)) = -(q * p.1) + -(q * p.2) by ring, Real.exp_add,
      show -(2 * q * p.1) = -(q * p.1) + -(q * p.1) by ring, Real.exp_add]
    ring
  have h0 := hF 0 0
  have h1 := (hF 1 0).const_mul (2 * d)
  have h2 := (hF 0 1).const_mul d
  have h3 := (hF 2 0).const_mul (d ^ 2)
  have h4 := (hF 1 1).const_mul (d ^ 2)
  rw [he, integral_add' (((h0.add h1).add h2).add h3) h4,
    integral_add' ((h0.add h1).add h2) h3, integral_add' (h0.add h1) h2, integral_add' h0 h1]
  simp only [integral_const_mul, hI, meanTerm, d]
  norm_num
  rw [show 6 + 2 * q = 2 * (3 + q) by ring]
  have hq' : 3 + q ≠ 0 := by positivity
  field_simp
  ring

private lemma epochs_nonneg (n : ℕ) : ∀ᵐ u ∂piMeasure n, ∀ k, 0 ≤ u k := by
  unfold piMeasure
  exact ae_all_iff.mpr fun k => ae_nonneg_of_hasLaw_expMeasure (KingmanTimes.choose_two_pos k.2)
    (measurePreserving_eval (fun j : Icc 2 n => expMeasure ((j.val.choose 2 : ℕ) : ℝ)) k).hasLaw

private lemma hit_mean {n : ℕ} {N w : ℝ} (hN : 0 < N) (hw : 0 < w)
    (e : Extent) (s : LineagePair n) :
    (∫ ω, hit e N w s ω ∂law n) = meanTerm e (2 * (N * w)) 1 := by
  have hs : s.val ∈ samplePairs n := Finset.mem_powersetCard.mpr ⟨subset_univ _, s.property⟩
  have hn : 2 ≤ n := by simpa [s.property] using card_le_univ s.val
  have hi := (hit_memLp e N w s).integrable (by norm_num)
  rw [law, integral_prod _ hi]
  simp_rw [hit_cond hN hw]
  calc
    _ = ∫ g, survival e (2 * (N * w) * pairCoalTime g.2 s.val g.1) ∂kingmanGenealogyMeasure n := by
      apply integral_congr_ae
      have hpres := measurePreserving_fst (μ := piMeasure n) (ν := randomJoining n)
      have hnon := hpres.quasiMeasurePreserving.ae (epochs_nonneg n)
      filter_upwards [hnon] with g hg
      rw [pathRate_eq N s g hg]
      congr 1
      ring
    _ = ∫ u, survival e (2 * (N * w) * u) ∂expMeasure 1 := by
      apply (hasLaw_pairCoalTime_kingmanGenealogyMeasure hn hs).integral_comp
        (f := fun u => survival e (2 * (N * w) * u))
      rw [show (fun u => survival e (2 * (N * w) * u)) =
          fun u => (1 + extentWeight e * (2 * (N * w) * u)) *
            Real.exp (-(2 * (N * w) * u)) by simp_rw [survival_eq]]
      fun_prop
    _ = _ := mean_integral e (by positivity)

private lemma hit_bounds {n : ℕ} (e : Extent) (N w : ℝ) (s : LineagePair n) (ω : Outcome n) :
    0 ≤ hit e N w s ω ∧ hit e N w s ω ≤ 1 := by
  unfold hit
  split <;> norm_num

private def jointGiven {n : ℕ} (e : Extent) (N w : ℝ) (s t : LineagePair n) (g : Gene n) : ℝ :=
  ∫ u, hit e N w s (g, u) * hit e N w t (g, u) ∂marks n

private def jointHistory {n : ℕ} (e : Extent) (N w : ℝ) (s t : LineagePair n)
    (h : RankedHistory n) : ℝ :=
  ∫ u, jointGiven e N w s t (u, h) ∂piMeasure n

private lemma jointHistory_comm {n : ℕ} (e : Extent) (N w : ℝ)
    (s t : LineagePair n) (h : RankedHistory n) :
    jointHistory e N w s t h = jointHistory e N w t s h := by
  simp only [jointHistory, jointGiven, mul_comm (hit e N w s _)]

private lemma jointGiven_nonneg {n : ℕ} (e : Extent) (N w : ℝ) (s t : LineagePair n)
    (g : Gene n) : 0 ≤ jointGiven e N w s t g :=
  integral_nonneg fun u => mul_nonneg (hit_bounds e N w s (g, u)).1 (hit_bounds e N w t (g, u)).1

private lemma jointGiven_le {n : ℕ} {N w : ℝ} (hN : 0 < N) (hw : 0 < w)
    (e : Extent) (s t : LineagePair n) (g : Gene n) :
    jointGiven e N w s t g ≤ survival e (pathRate N s g * w) := by
  rw [← hit_cond hN hw]
  have hmeas (a : LineagePair n) : Measurable (fun u => hit e N w a (g, u)) :=
    (measurable_hit ..).comp (measurable_const.prodMk measurable_id)
  have hb (a : LineagePair n) : ∀ᵐ u ∂marks n, ‖hit e N w a (g, u)‖ ≤ 1 :=
    ae_of_all _ fun u => by
      obtain ⟨h₁, h₂⟩ := hit_bounds e N w a (g, u)
      rwa [Real.norm_eq_abs, abs_of_nonneg h₁]
  have hi : Integrable (fun u => hit e N w s (g, u)) (marks n) :=
    Integrable.of_bound (hmeas s).aestronglyMeasurable 1 (hb s)
  exact integral_mono (hi.mul_bdd (hmeas t).aestronglyMeasurable (hb t)) hi fun u =>
    mul_le_of_le_one_right (hit_bounds e N w s (g, u)).1 (hit_bounds e N w t (g, u)).2

private lemma jointGiven_integrable {n : ℕ} (e : Extent) (N w : ℝ) (s t : LineagePair n) :
    Integrable (jointGiven e N w s t) (kingmanGenealogyMeasure n) := by
  have h : Integrable (fun ω => hit e N w s ω * hit e N w t ω) (law n) :=
    Integrable.of_bound ((measurable_hit ..).mul (measurable_hit ..)).aestronglyMeasurable 1 <|
      ae_of_all _ fun ω => by
        obtain ⟨hs₀, hs₁⟩ := hit_bounds e N w s ω
        obtain ⟨ht₀, ht₁⟩ := hit_bounds e N w t ω
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs₀ ht₀)]
        exact (mul_le_of_le_one_right hs₀ ht₁).trans hs₁
  have hh : Integrable (fun ω => hit e N w s ω * hit e N w t ω)
      ((kingmanGenealogyMeasure n).prod (marks n)) := h
  exact hh.integral_prod_left

private lemma history_average {n : ℕ} (G : RankedHistory n → ℝ) :
    (∫ h, G h ∂randomJoining n) = (∑ h, G h) / Fintype.card (RankedHistory n) := by
  have hsing (h : RankedHistory n) :
      (randomJoining n).real {h} = (Fintype.card (RankedHistory n) : ℝ)⁻¹ := by
    rw [measureReal_def, randomJoining_singleton_eq_inv, ← card_rankedHistory,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [integral_fintype (Integrable.of_finite)]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]
  rw [inv_mul_eq_div]

private lemma integral_joint {n : ℕ} (e : Extent) (N w : ℝ) (s t : LineagePair n) :
    (∫ ω, hit e N w s ω * hit e N w t ω ∂law n) =
      (∑ h, jointHistory e N w s t h) / Fintype.card (RankedHistory n) := by
  have h : Integrable (fun ω => hit e N w s ω * hit e N w t ω) (law n) :=
    (hit_memLp e N w s).integrable_mul (hit_memLp e N w t)
  rw [law, integral_prod _ h]
  change (∫ g, jointGiven e N w s t g ∂kingmanGenealogyMeasure n) = _
  rw [kingmanGenealogyMeasure, integral_prod_symm _ (jointGiven_integrable e N w s t)]
  exact history_average _

private lemma jointHistory_integrable {n : ℕ} (e : Extent) (N w : ℝ) (s t : LineagePair n)
    (h : RankedHistory n) : Integrable (fun u => jointGiven e N w s t (u, h)) (piMeasure n) := by
  have hi : ∀ᵐ h ∂randomJoining n, Integrable (fun u => jointGiven e N w s t (u, h))
      (piMeasure n) := (jointGiven_integrable e N w s t).prod_left_ae
  have hs : randomJoining n {h} ≠ 0 := by
    rw [randomJoining_singleton_eq_inv]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact (ae_iff_of_countable.mp hi) h hs

private lemma pair_apart_earlier {n : ℕ} {h : RankedHistory n} {s : LineagePair n} {a b : ℕ}
    (hb : PairApart h s.val b) (hab : a ≤ b) : PairApart h s.val a := by
  obtain ⟨x, y, _, heq⟩ := Finset.card_eq_two.mp s.property
  rw [heq] at hb ⊢
  exact pairApart_of_le hb hab

private lemma survival_le (e : Extent) {z : ℝ} (hz : 0 ≤ z) :
    survival e z ≤ 2 * Real.exp (-(z / 2)) := by
  rw [survival_eq]
  have he := Real.add_one_le_exp (z / 2)
  have h : 1 + extentWeight e * z ≤ 2 * Real.exp (z / 2) := by
    have hmul := mul_le_of_le_one_left hz (weight_le e)
    linarith
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private def epochConstant (n : ℕ) : ℝ :=
  2 * ∏ k : Icc 2 n, (2 * ((k.val.choose 2 : ℕ) : ℝ))

private lemma epochConstant_nonneg (n : ℕ) : 0 ≤ epochConstant n := by
  unfold epochConstant
  positivity

private lemma fullEpoch_bound {n : ℕ} {q : ℝ} (hq : 0 < q) :
    Integrable (fun u : Icc 2 n → ℝ => 2 * Real.exp (-((q / 2) * ∑ k, u k))) (piMeasure n) ∧
      (∫ u : Icc 2 n → ℝ, 2 * Real.exp (-((q / 2) * ∑ k, u k)) ∂piMeasure n) ≤
        epochConstant n * (q ^ (n - 1))⁻¹ := by
  let r (k : Icc 2 n) : ℝ := ((k.val.choose 2 : ℕ) : ℝ)
  have hr (k : Icc 2 n) : 0 < r k := KingmanTimes.choose_two_pos k.2
  have hc : 0 ≤ q / 2 := by positivity
  have he (u : Icc 2 n → ℝ) :
      Real.exp (-((q / 2) * ∑ k, u k)) = ∏ k, expIntegrand (q / 2) 0 (u k) := by
    simp only [expIntegrand, pow_zero, one_mul, ← Real.exp_sum, Finset.mul_sum,
      Finset.sum_neg_distrib]
  constructor
  · simp_rw [he]
    unfold piMeasure
    exact (Integrable.fintype_prod_dep (f := fun _ => expIntegrand (q / 2) 0)
      (fun k => expIntegrand_integrable (hr k) hc 0)).const_mul 2
  · simp_rw [he]
    rw [integral_const_mul, piMeasure, integral_fintype_prod_eq_prod
      (fun _ => expIntegrand (q / 2) 0)]
    change 2 * (∏ k : Icc 2 n, ∫ x, expIntegrand (q / 2) 0 x ∂expMeasure (r k)) ≤ _
    have hI (k : Icc 2 n) : (∫ x, expIntegrand (q / 2) 0 x ∂expMeasure (r k)) =
        r k / (r k + q / 2) := by simpa using expIntegrand_integral (hr k) hc 0
    simp_rw [hI]
    have hcard : Fintype.card (Icc 2 n) = n - 1 := by simp
    calc
      _ ≤ 2 * ∏ k : Icc 2 n, (2 * r k * q⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.prod_le_prod₀ (fun k _ => by have := hr k; positivity) (fun k _ => ?_)
        have h := hr k
        calc
          r k / (r k + q / 2) ≤ r k / (q / 2) :=
            div_le_div_of_nonneg_left h.le (by positivity) (by linarith)
          _ = _ := by ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, inv_pow,
          epochConstant, mul_assoc]

private lemma late_bound {n : ℕ} {N w : ℝ} (hN : 0 < N) (hw : 0 < w)
    (e : Extent) (s t : LineagePair n) (h : RankedHistory n)
    (hlate : PairApart h s.val (n - 2) ∨ PairApart h t.val (n - 2)) :
    0 ≤ jointHistory e N w s t h ∧ jointHistory e N w s t h ≤
      epochConstant n * ((2 * (N * w)) ^ (n - 1))⁻¹ := by
  refine ⟨integral_nonneg fun u => jointGiven_nonneg e N w s t (u, h), ?_⟩
  have hs (a b : LineagePair n) (hA : PairApart h a.val (n - 2)) :
      jointHistory e N w a b h ≤ epochConstant n * ((2 * (N * w)) ^ (n - 1))⁻¹ := by
    obtain ⟨hi, hI⟩ := fullEpoch_bound (n := n) (q := 2 * (N * w)) (by positivity)
    refine (integral_mono_ae (jointHistory_integrable e N w a b h) hi ?_).trans hI
    filter_upwards [epochs_nonneg n] with u hu
    have ht : pairCoalTime h a.val u = ∑ k, u k := by
      unfold pairCoalTime
      refine Finset.sum_congr rfl fun k _ => ite_eq_left ?_
      exact pair_apart_earlier hA (Nat.sub_le_sub_left (mem_Icc.mp k.2).1 _)
    refine (jointGiven_le hN hw e a b (u, h)).trans ?_
    rw [pathRate_eq N a (u, h) hu]
    change survival e (2 * N * pairCoalTime h a.val u * w) ≤ _
    rw [ht]
    have hsum : 0 ≤ ∑ k : Icc 2 n, u k := Finset.sum_nonneg fun k _ => hu k
    have hEq : 2 * N * (∑ k, u k) * w = 2 * (N * w) * ∑ k, u k := by ring
    rw [hEq]
    simpa only [mul_div_right_comm, mul_div_cancel_left₀ _ two_ne_zero] using
      (survival_le e (z := 2 * (N * w) * ∑ k, u k) (by positivity))
  rcases hlate with h₁ | h₂
  · exact hs s t h₁
  · rw [jointHistory_comm]
    exact hs t s h₂

private def epochTwo : Icc 2 4 := ⟨2, by decide⟩
private def epochThree : Icc 2 4 := ⟨3, by decide⟩
private def epochFour : Icc 2 4 := ⟨4, by decide⟩

private lemma epochs_four : (univ : Finset (Icc 2 4)) = {epochFour, epochThree, epochTwo} := by
  decide

private lemma initial_apart {n : ℕ} (s : LineagePair n) (h : RankedHistory n) :
    PairApart h s.val 0 := by
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp s.property
  rw [heq]
  exact pairApart_zero h hab

private lemma times_early (s t : LineagePair 4) (h : RankedHistory 4)
    (hc : s.val ∪ t.val = univ) (he : early s t h) (u : Icc 2 4 → ℝ) :
    pairCoalTime h s.val u = u epochFour ∧
      pairCoalTime h t.val u = u epochFour + u epochThree := by
  have hs := initial_apart s h
  have ht := initial_apart t h
  obtain ⟨_, hs₂, ht₁, _⟩ := early_spec s t h hc he
  have h43 : epochFour ≠ epochThree := by decide
  have h42 : epochFour ≠ epochTwo := by decide
  have h32 : epochThree ≠ epochTwo := by decide
  have hmem : epochFour ∉ ({epochThree, epochTwo} : Finset (Icc 2 4)) := by simp [h43, h42]
  have hm' : epochThree ∉ ({epochTwo} : Finset (Icc 2 4)) := by simpa using h32
  constructor <;> unfold pairCoalTime <;> rw [epochs_four, sum_insert hmem, sum_insert hm'] <;>
    simp [epochFour, epochThree, epochTwo, hs, ht, he.1, he.2, hs₂, ht₁]

private lemma epoch_law_four :
    HasLaw (fun u : Icc 2 4 → ℝ => (u epochFour, u epochThree))
      ((expMeasure 6).prod (expMeasure 3)) (piMeasure 4) := by
  let μ (k : Icc 2 4) := expMeasure ((k.val.choose 2 : ℕ) : ℝ)
  have h₄ : HasLaw (fun u : Icc 2 4 → ℝ => u epochFour) (μ epochFour) (Measure.pi μ) :=
    (measurePreserving_eval μ epochFour).hasLaw
  have h₃ : HasLaw (fun u : Icc 2 4 → ℝ => u epochThree) (μ epochThree) (Measure.pi μ) :=
    (measurePreserving_eval μ epochThree).hasLaw
  have hi := iIndepFun_pi (μ := μ) (X := fun _ => id) fun _ => aemeasurable_id
  exact IndepFun.hasLaw_prod h₄ h₃ (hi.indepFun (by decide : epochFour ≠ epochThree))

private lemma jointHistory_early {N w : ℝ} (hN : 0 < N) (hw : 0 < w)
    (e : Extent) (s t : LineagePair 4) (h : RankedHistory 4)
    (hc : s.val ∪ t.val = univ) (he : early s t h) :
    jointHistory e N w s t h = 9 * meanTerm e (2 * (N * w)) 3 ^ 2 := by
  let q := 2 * (N * w)
  let f := fun p : ℝ × ℝ => survival e (q * p.1) * survival e (q * (p.1 + p.2))
  have hd := (early_spec s t h hc he).2.2.2
  have hf : Measurable f := by
    simp only [f, survival_eq]
    fun_prop
  calc
    _ = ∫ u, f (u epochFour, u epochThree) ∂piMeasure 4 := by
      apply integral_congr_ae
      filter_upwards [epochs_nonneg 4] with u hu
      have hs : Measurable (fun v => hit e N w s ((u, h), v)) :=
        (measurable_hit ..).comp (measurable_const.prodMk measurable_id)
      have ht : Measurable (fun v => hit e N w t ((u, h), v)) :=
        (measurable_hit ..).comp (measurable_const.prodMk measurable_id)
      obtain ⟨h₁, h₂⟩ := times_early s t h hc he u
      change jointGiven e N w s t (u, h) = _
      rw [jointGiven, (indep_hits e N w s t (u, h) hd).integral_fun_mul_eq_mul_integral
        hs.aestronglyMeasurable ht.aestronglyMeasurable, hit_cond hN hw, hit_cond hN hw,
        pathRate_eq N s (u, h) hu, pathRate_eq N t (u, h) hu]
      change survival e (2 * N * pairCoalTime h s.val u * w) *
        survival e (2 * N * pairCoalTime h t.val u * w) = f (u epochFour, u epochThree)
      rw [h₁, h₂]
      congr 2 <;> dsimp [q] <;> ring
    _ = ∫ p, f p ∂(expMeasure 6).prod (expMeasure 3) :=
      epoch_law_four.integral_comp (f := f) hf.aestronglyMeasurable
    _ = _ := good_integral e (by dsimp [q]; positivity)

private lemma average_bound {n : ℕ} (A : Finset (RankedHistory n)) (G : RankedHistory n → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ A, 0 ≤ G i ∧ G i ≤ B) :
    0 ≤ (∑ i ∈ A, G i) / Fintype.card (RankedHistory n) ∧
      (∑ i ∈ A, G i) / Fintype.card (RankedHistory n) ≤ B := by
  have hpos : (0 : ℝ) < Fintype.card (RankedHistory n) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨fun i => Classical.arbitrary _⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun i hi => (h i hi).1) hpos.le, ?_⟩
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ ∑ i ∈ A, B := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = (A.card : ℝ) * B := by simp
    _ ≤ B * Fintype.card (RankedHistory n) := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ A) hB

private lemma covariance_four {N w : ℝ} (hN : 0 < N) (hw : 0 < w)
    (e : Extent) (s t : LineagePair 4) (hc : s.val ∪ t.val = univ) :
    |covariance (hit e N w s) (hit e N w t) (law 4)| ≤
      (24 + epochConstant 4) * ((2 * (N * w)) ^ 3)⁻¹ := by
  classical
  let q := 2 * (N * w)
  have hq : 0 < q := by dsimp [q]; positivity
  let A := univ.filter (early s t)
  let B := univ.filter (early t s)
  let C := univ.filter fun h => ¬early s t h ∧ ¬early t s h
  let G := jointHistory e N w s t
  have hA : A.card = 1 := early_card s t hc
  have hc' : t.val ∪ s.val = univ := by simpa [union_comm] using hc
  have hB : B.card = 1 := early_card t s hc'
  have hAB : (univ.filter fun h => ¬early s t h).filter (early t s) = B := by
    ext h
    have hno := fun he => (early_spec t s h hc' he).1
    simp only [B, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun he => ⟨hno he, he⟩⟩
  have hC : (univ.filter fun h => ¬early s t h).filter (fun h => ¬early t s h) = C := by
    ext h
    simp [C]
  have hsA : ∑ h ∈ A, G h = 9 * meanTerm e q 3 ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => 9 * meanTerm e q 3 ^ 2) (fun h hh =>
      jointHistory_early hN hw e s t h hc (mem_filter.mp hh).2)]
    rw [Finset.sum_const, hA, one_nsmul]
  have hsB : ∑ h ∈ B, G h = 9 * meanTerm e q 3 ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => 9 * meanTerm e q 3 ^ 2) (fun h hh => by
      change jointHistory e N w s t h = _
      rw [jointHistory_comm]
      exact jointHistory_early hN hw e t s h hc' (mem_filter.mp hh).2)]
    rw [Finset.sum_const, hB, one_nsmul]
  have hsplit : ∑ h, G h = 9 * meanTerm e q 3 ^ 2 + (9 * meanTerm e q 3 ^ 2 + ∑ h ∈ C, G h) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (early s t),
      ← Finset.sum_filter_add_sum_filter_not (univ.filter fun h => ¬early s t h) (early t s),
      hAB, hC, hsA, hsB]
  have hrem := average_bound C G (B := epochConstant 4 * (q ^ 3)⁻¹) (by
    exact mul_nonneg (epochConstant_nonneg _) (by positivity)) (fun h hm => by
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hm
    exact late_bound hN hw e s t h (late_four s t h hc h₁ h₂))
  have hcard : Fintype.card (RankedHistory 4) = 18 := by
    rw [card_rankedHistory]
    decide
  rw [covariance_eq_sub (hit_memLp e N w s) (hit_memLp e N w t)]
  change |(∫ ω, hit e N w s ω * hit e N w t ω ∂law 4) - _| ≤ _
  rw [integral_joint, hit_mean hN hw, hit_mean hN hw]
  change |(∑ h, G h) / Fintype.card (RankedHistory 4) - meanTerm e q 1 * meanTerm e q 1| ≤ _
  rw [hsplit, show (9 * meanTerm e q 3 ^ 2 + (9 * meanTerm e q 3 ^ 2 + ∑ h ∈ C, G h)) /
      (Fintype.card (RankedHistory 4) : ℝ) - meanTerm e q 1 * meanTerm e q 1 =
      (meanTerm e q 3 ^ 2 - meanTerm e q 1 ^ 2) + (∑ h ∈ C, G h) /
        Fintype.card (RankedHistory 4) by rw [hcard]; push_cast; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg hrem.1, add_mul]
  exact add_le_add (meanTerm_sq_diff e hq) hrem.2

private lemma covariance_small {n : ℕ} {N w : ℝ} (hN : 0 < N) (hw : 0 < w) (hscale : 1 ≤ N * w)
    (e : Extent) (s t : LineagePair n) (hn : n ≤ 3)
    (hlate : ∀ h : RankedHistory n, PairApart h s.val (n - 2) ∨ PairApart h t.val (n - 2)) :
    |covariance (hit e N w s) (hit e N w t) (law n)| ≤
      (epochConstant n + 4) * ((2 * (N * w)) ^ (n - 1))⁻¹ := by
  let q := 2 * (N * w)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : 1 ≤ q := by dsimp [q]; linarith
  have hM := meanTerm_nonneg e hq (r := 1) zero_le_one
  have hP : meanTerm e q 1 * meanTerm e q 1 ≤ 4 * (q ^ (n - 1))⁻¹ := by
    calc
      _ ≤ (2 * q⁻¹) * (2 * q⁻¹) :=
        mul_le_mul (meanTerm_le e hq zero_le_one) (meanTerm_le e hq zero_le_one) hM (by positivity)
      _ = 4 * (q ^ 2)⁻¹ := by rw [← inv_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact inv_anti₀ (pow_pos hq _) (pow_le_pow_right₀ hq₁ (by omega))
  have hJ := average_bound univ (jointHistory e N w s t)
    (B := epochConstant n * (q ^ (n - 1))⁻¹)
    (mul_nonneg (epochConstant_nonneg _) (by positivity))
    (fun h _ => late_bound hN hw e s t h (hlate h))
  rw [covariance_eq_sub (hit_memLp e N w s) (hit_memLp e N w t)]
  change |(∫ ω, hit e N w s ω * hit e N w t ω ∂law n) - _| ≤ _
  rw [integral_joint, hit_mean hN hw, hit_mean hN hw]
  rw [sub_eq_add_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg, abs_of_nonneg hJ.1, abs_of_nonneg (mul_nonneg hM hM), add_mul]
  exact add_le_add hJ.2 hP

/-- Marginal orders from §3: Eq. (5), the bounds immediately after Eq. (6), and the paragraph
before Theorem 3.3. Fig. 2 attributes the right-sided bounds to Eq. (5) and Lemmas A.3–A.4,
and the spanning bounds to Lemma A.5. The population scale `N` counts haploid gene copies
(twice the diploid individual count); `w` is in Morgans.
Two pairs covering `m` labels have variance order `1/(Nw)` when equal (`m=2`), covariance
order `1/(Nw)²` with one common label (`m=3`), and `1/(Nw)³` when disjoint (`m=4`). -/
public theorem covariance_hit_isBigO {m : ℕ} (s t : LineagePair m)
    (hcover : s.val ∪ t.val = Finset.univ) (e : Extent) (N w : ℕ → ℝ)
    (hN : ∀ k, 0 < N k) (hw : ∀ k, 0 < w k)
    (hscale : Tendsto (fun k => N k * w k) atTop atTop) :
    (fun k => covariance (hit e (N k) (w k) s) (hit e (N k) (w k) t) (law m))
      =O[atTop] (fun k => ((N k * w k) ^ (m - 1))⁻¹)
    := by
  have hlo : 2 ≤ m := by simpa [s.property] using card_le_univ s.val
  have hhi : m ≤ 4 := by
    have h := card_union_le s.val t.val
    rwa [hcover, card_univ, Fintype.card_fin, s.property, t.property] at h
  have hbound : ∀ k, 1 ≤ N k * w k →
      |covariance (hit e (N k) (w k) s) (hit e (N k) (w k) t) (law m)| ≤
        (24 + epochConstant m) * ((2 * (N k * w k)) ^ (m - 1))⁻¹ := by
    intro k hk
    obtain rfl | rfl | rfl : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    · refine (covariance_small (hN k) (hw k) hk e s t (by decide)
        (fun h => Or.inl (initial_apart s h))).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine (covariance_small (hN k) (hw k) hk e s t (by decide)
        (fun h => late_three s t h hcover)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact covariance_four (hN k) (hw k) e s t hcover
  refine Asymptotics.IsBigO.of_bound (24 + epochConstant m) ?_
  filter_upwards [hscale.eventually_ge_atTop 1] with k hk
  simp only [Real.norm_eq_abs]
  have hnon : 0 ≤ ((N k * w k) ^ (m - 1))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (mul_nonneg (hN k).le (hw k).le) _)
  rw [abs_of_nonneg hnon]
  refine (hbound k hk).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by linarith [epochConstant_nonneg m])
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith

end

end WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD
