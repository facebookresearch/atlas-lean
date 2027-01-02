/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDSpanning.RestrictedTree
import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDSpanning.Grid
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.Distributions.Gamma

/-!
# Spanning hits for two pairs on one marked tree

For positive `N` and `w`, each sampled pair has spanning-hit probability `spanMean (N * w)`.
For two disjoint pairs on the same marked tree, the joint hit probability is at most the
product of the two means plus `288/(Nw)³`. Neither result assumes a conditional sign.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning

variable {n : ℕ}

-- Every mark read by a hit is on its path; disjoint paths use disjoint sets of coordinates.
private theorem hit_local (g : Genealogy n) (s : LineagePair n) (N w : ℝ) {u v : ClockIndex n → ℝ}
    (he : ∀ j : ClockIndex n, j.2 ∈ pairPath g.2 s.val → u j = v j) :
    hit .spanning N w s (g, u) = hit .spanning N w s (g, v) := by
  have e side : reach N s side (g, u) = reach N s side (g, v) := by
    unfold reach
    congr 1
    funext b
    dsimp only
    by_cases hb : b ∈ pairPath g.2 s.val
    · simp only [hb, he (side, b) hb]
    · simp [hb]
  unfold hit
  rw [e false, e true]

private theorem local_indep {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (S T : Finset ι) (hd : Disjoint S T)
    (X : (ι → ℝ) → α) (Y : (ι → ℝ) → β) (hX : Measurable X) (hY : Measurable Y)
    (sx : ∀ u v, (∀ i ∈ S, u i = v i) → X u = X v) (sy : ∀ u v, (∀ i ∈ T, u i = v i) → Y u = Y v) :
    IndepFun X Y (Measure.pi ν) := by
  classical
  let fill (F : Finset ι) (u : F → ℝ) (i : ι) := if h : i ∈ F then u ⟨i, h⟩ else 0
  have mf (F : Finset ι) : Measurable (fill F) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ F <;> simp [fill, hi, measurable_pi_apply]
  have indep := (iIndepFun_pi (μ := ν) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun_finset S T hd
    (fun i => measurable_pi_apply i)
  have hx : X = (X ∘ fill S) ∘ (fun u (i : S) => u i.val) := by
    funext u; apply sx; intro i hi; simp [fill, hi]
  have hy : Y = (Y ∘ fill T) ∘ (fun u (i : T) => u i.val) := by
    funext u; apply sy; intro i hi; simp [fill, hi]
  rw [hx, hy]
  exact indep.comp (hX.comp (mf S)) (hY.comp (mf T))

private theorem conditional_cherry_indep (g : Genealogy n) (s t : LineagePair n) (N w : ℝ)
    (hgood : cherriesFirst s t (n - 1) g.2) :
    IndepFun (fun u => hit .spanning N w s (g, u))
      (fun u => hit .spanning N w t (g, u)) (clockLaw n) := by
  let unitProb := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let S (s : LineagePair n) := (univ : Finset Bool) ×ˢ pairPath g.2 s.val
  refine local_indep _ (S s) (S t) ?_ _ _ ((measurable_hit ..).comp measurable_prodMk_left)
    ((measurable_hit ..).comp measurable_prodMk_left) ?_ ?_
  · exact disjoint_left.mpr fun _ hu hv => disjoint_left.mp (disjoint_of_success hgood)
      (mem_product.mp hu).2 (mem_product.mp hv).2
  all_goals intro u v he; apply hit_local; intro j hj; exact he j (mem_product.mpr ⟨mem_univ _, hj⟩)

private theorem indep_sides (g : Genealogy n) (s : LineagePair n) (N : ℝ) :
    IndepFun (sideReach g s N false) (sideReach g s N true) (clockLaw n) := by
  let prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let S (side : Bool) := (univ : Finset (ClockIndex n)).filter (fun j => j.1 = side)
  have h side (u v : ClockIndex n → ℝ) (h : ∀ j ∈ S side, u j = v j) :
      sideReach g s N side u = sideReach g s N side v := by
    dsimp only [sideReach, reach]
    congr 1; funext b
    rw [h (side, b) (by simp [S])]
  exact local_indep _ (S false) (S true) (disjoint_left.mpr (fun j hl hr =>
    Bool.false_ne_true ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hr).2)))
    _ _ (measurable_side ..) (measurable_side ..) (h false) (h true)

private theorem rectangle_mass (g : Genealogy n) (s : LineagePair n) {N d : ℝ} (hN : 0 < N)
    (hg : ∀ k, 0 ≤ g.1 k) (hd : 0 ≤ d) (i j : ℕ) :
    (clockLaw n).real (Grid.rect (sideReach g s N false) (sideReach g s N true) d i j) =
      Real.exp (-(2 * N * ((i + j : ℕ) * d) * pairCoalTime g.2 s.val g.1)) := by
  let prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have h := (indep_sides g s N).measure_inter_preimage_eq_mul (Set.Ici (Grid.step d i))
    (Set.Ici (Grid.step d j)) measurableSet_Ici measurableSet_Ici
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at ht
  change (clockLaw n).real (Grid.rect _ _ _ _ _)
    = (clockLaw n).real (_ ⁻¹' Set.Ici (ENNReal.ofReal (i * d))) *
    (clockLaw n).real (_ ⁻¹' Set.Ici (ENNReal.ofReal (j * d))) at ht
  rw [ht, side_tail g s hN hg false (by positivity),
    side_tail g s hN hg true (by positivity), ← Real.exp_add]
  congr 1; push_cast; ring

private def envelope (b c : ℝ) (m : ℕ) (x : ℝ) :=
  (m + 1 : ℝ) * Real.exp (-(b * x)) - m * Real.exp (-(c * x))

private def hitMass (g : Genealogy n) (s : LineagePair n) (N w : ℝ) :=
  (clockLaw n).real {u | hit .spanning N w s (g, u) = 1}

private theorem grid_bracket (g : Genealogy n) (s : LineagePair n) {N d : ℝ} (hN : 0 < N)
    (hg : ∀ k, 0 ≤ g.1 k) (hd : 0 ≤ d) (m : ℕ) :
    let τ := pairCoalTime g.2 s.val g.1
    let p := envelope (2 * N * (m * d)) (2 * N * ((m + 1) * d)) m τ
    hitMass g s N ((m + 1) * d) ≤ p ∧ p ≤ hitMass g s N (m * d) := by
  let prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let l := sideReach g s N false
  let r := sideReach g s N true
  have hm := Grid.cover_mass l r d (clockLaw n) hd (measurable_side ..) (measurable_side ..)
    (fun k => Real.exp (-(2 * N * (k * d) * pairCoalTime g.2 s.val g.1)))
      (rectangle_mass g s hN hg hd) m
  have e (k : ℕ) : {u | hit .spanning N (k * d) s (g, u) = 1}
    = {u | Grid.step d k ≤ l u + r u} := by
    ext u
    by_cases h : Grid.step d k ≤ l u + r u
    all_goals simp_all [l, r, Grid.step, sideReach, hit, Extent.detects]
  simp only [Nat.cast_add, Nat.cast_one] at hm
  dsimp only [hitMass, envelope]
  rw [← hm, ← Nat.cast_add_one m, e, e]
  exact ⟨measureReal_mono (Grid.subset_cover l r d hd),
    measureReal_mono (Grid.cover_subset l r d hd)⟩

private abbrev τ (s : LineagePair n) (g : Genealogy n) : ℝ := pairCoalTime g.2 s.val g.1
private abbrev geneLaw (n : ℕ) := kingmanGenealogyMeasure n
private def good (s t : LineagePair n) : Set (Genealogy n) := {g | cherriesFirst s t (n - 1) g.2}
private theorem meas_good (s t : LineagePair n) : MeasurableSet (good s t) :=
  measurable_snd (MeasurableSet.of_discrete (s := {h | cherriesFirst s t (n - 1) h}))

private theorem tau_nn (s : LineagePair n) : ∀ᵐ g ∂geneLaw n, 0 ≤ τ s g := by
  filter_upwards [ae_nonneg_kingmanGenealogyMeasure] with g hg
  exact Finset.sum_nonneg fun k _ => ite_nonneg (hg k) le_rfl

private theorem tauLaw (s : LineagePair n) : HasLaw (τ s) (expMeasure 1) (geneLaw n) :=
  hasLaw_pairCoalTime_kingmanGenealogyMeasure (by simpa [s.property] using card_le_univ s.val)
    (mem_powersetCard.mpr ⟨subset_univ _, s.property⟩)

private def lap (a x : ℝ) := Real.exp (-(a * x))
private theorem lap_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hn : ∀ᵐ x ∂μ, 0 ≤ X x) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x => lap a (X x)) μ := by
  apply Integrable.of_bound ((aemeasurable_const.mul hX).neg.exp.aestronglyMeasurable) 1
  filter_upwards [hn] with x hx
  simpa [lap, Real.norm_eq_abs] using (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hx)))

private theorem lap_mean (s : LineagePair n) {a : ℝ} (ha : 0 ≤ a) :
    (∫ g, lap a (τ s g) ∂geneLaw n) = (1 + a)⁻¹ := by
  change (∫ g, (lap a ∘ τ s) g ∂geneLaw n) = _
  rw [(tauLaw s).integral_comp (f := lap a) (by unfold lap; fun_prop)]
  simpa [lap, expMeasure, one_div] using integral_pow_mul_exp_neg_mul_gammaMeasure
    (a := 1) (b := 1) (c := a) one_pos one_pos (by linarith) 0

private theorem good_lap_mean (s t : LineagePair n) (hd : Disjoint s.val t.val)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ g in good s t, lap a (τ s g) * lap b (τ t g) ∂geneLaw n) = (3 + a)⁻¹ * (3 + b)⁻¹ := by
  classical
  rw [← integral_indicator (meas_good s t)]
  convert cherry_transform s t hd ha hb using 1
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  by_cases h : g ∈ good s t <;> simp_all [good, lap, ← Real.exp_add, τ, add_comm]

private def envMean (r a b : ℝ) (m : ℕ) := (m + 1 : ℝ) * (r + a)⁻¹ - m * (r + b)⁻¹

private theorem env_mean (s : LineagePair n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (∫ g, envelope a b m (τ s g) ∂geneLaw n) = envMean 1 a b m := by
  let A := fun g => lap a (τ s g)
  let B := fun g => lap b (τ s g)
  have hA : Integrable A (geneLaw n) := lap_int (tauLaw s).aemeasurable (tau_nn s) ha
  have hB : Integrable B (geneLaw n) := lap_int (tauLaw s).aemeasurable (tau_nn s) hb
  change (∫ g, (m + 1 : ℝ) * A g - m * B g ∂_) = _
  rw [integral_sub (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul,
    show (∫ g, A g ∂geneLaw n) = _ from lap_mean s ha,
    show (∫ g, B g ∂geneLaw n) = _ from lap_mean s hb]
  rfl

private theorem good_env_mean (s t : LineagePair n) (hd : Disjoint s.val t.val)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (∫ g in good s t, envelope a b m (τ s g) * envelope a b m (τ t g) ∂geneLaw n) =
      (envMean 3 a b m) ^ 2 := by
  let μ := (geneLaw n).restrict (good s t)
  let G (u v : ℝ) := fun g => lap u (τ s g) * lap v (τ t g)
  have hi {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) : Integrable (G u v) μ := by
    apply Integrable.restrict
    have hsm := (tauLaw s).aemeasurable
    have htm := (tauLaw t).aemeasurable
    have hmeas : AEMeasurable (G u v) (geneLaw n) :=
      ((aemeasurable_const.mul hsm).neg.exp).mul ((aemeasurable_const.mul htm).neg.exp)
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    filter_upwards [tau_nn s, tau_nn t] with g hs ht
    dsimp [G, lap]; rw [← Real.exp_add, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [mul_nonneg hu hs, mul_nonneg hv ht]
  have hG {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) : (∫ g, G u v g ∂μ) = _ := good_lap_mean s t hd hu hv
  let c := (m + 1 : ℝ)
  let d := (m : ℝ)
  have eqn (g : Genealogy n) : envelope a b m (τ s g) * envelope a b m (τ t g) =
      (c * c * G a a g - c * d * G a b g) - (d * c * G b a g - d * d * G b b g) := by
    dsimp [envelope, c, d, G, lap]; ring
  simp_rw [eqn]
  change (∫ g, _ ∂μ) = _
  have h1 : Integrable (fun g => c * c * G a a g - c * d * G a b g) μ :=
    ((hi ha ha).const_mul _).sub ((hi ha hb).const_mul _)
  have h2 : Integrable (fun g => d * c * G b a g - d * d * G b b g) μ :=
    ((hi hb ha).const_mul _).sub ((hi hb hb).const_mul _)
  rw [integral_sub h1 h2, integral_sub ((hi ha ha).const_mul _) ((hi ha hb).const_mul _),
    integral_sub ((hi hb ha).const_mul _) ((hi hb hb).const_mul _)]
  simp_rw [integral_const_mul, hG ha ha, hG ha hb, hG hb ha, hG hb hb]
  dsimp [c, d, envMean]; ring

private theorem envelope_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hn : ∀ᵐ x ∂μ, 0 ≤ X x) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) : Integrable (fun x => envelope a b m (X x)) μ :=
  ((lap_int hX hn ha).const_mul _).sub ((lap_int hX hn hb).const_mul _)

private theorem env_prod_int (s t : LineagePair n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    Integrable (fun g => envelope a b m (τ s g) * envelope a b m (τ t g)) (geneLaw n) := by
  have hI (j : LineagePair n) := envelope_integrable (tauLaw j).aemeasurable (tau_nn j) ha hb m
  refine (hI s).smul_bdd ((m + 1 : ℝ) + m) (hI t).aestronglyMeasurable ?_
  filter_upwards [tau_nn t] with g hg
  have he (q : ℝ) (hq : 0 ≤ q) : Real.exp (-(q * τ t g)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq hg))
  change |(m + 1 : ℝ) * Real.exp (-(a * τ t g)) - m * Real.exp (-(b * τ t g))| ≤ _
  apply abs_le.mpr
  have hm : (0 : ℝ) ≤ m := by positivity
  constructor <;> nlinarith [mul_nonneg hm (sub_nonneg.mpr (he b hb)),
    mul_nonneg (add_nonneg hm zero_le_one) (sub_nonneg.mpr (he a ha)),
    mul_nonneg hm (Real.exp_pos (-(b * τ t g))).le,
      mul_nonneg (add_nonneg hm zero_le_one) (Real.exp_pos (-(a * τ t g))).le]

private theorem fubini_mass (A : Set (Outcome n)) (hA : MeasurableSet A) :
    (law n).real A = ∫ g, (clockLaw n).real (Prod.mk g ⁻¹' A) ∂geneLaw n := by
  let prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  rw [law, measureReal_def, Measure.prod_apply hA, ← integral_toReal
    (measurable_measure_prodMk_left hA).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

private theorem mark_integrable (s : LineagePair n) (N w : ℝ) :
    Integrable (fun g => hitMass g s N w) (geneLaw n) := by
  let prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have hm : MeasurableSet {u | hit .spanning N w s u = 1} :=
    (measurable_hit ..) (measurableSet_singleton 1)
  have hs : Measurable fun g : Genealogy n => (clockLaw n)
    (Prod.mk g ⁻¹' {u | hit .spanning N w s u = 1}) :=
    measurable_measure_prodMk_left hm
  apply Integrable.of_bound hs.ennreal_toReal.aestronglyMeasurable 1
  exact ae_of_all _ fun g => by
    change |(clockLaw n).real _| ≤ 1
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

/-- Mean spanning indicator of one labeled pair under the shared marked-tree law. -/
@[expose] public def meanHit (s : LineagePair n) (N w : ℝ) := ∫ u, hit .spanning N w s u ∂law n

private theorem mean_eq (s : LineagePair n) (N w : ℝ) : meanHit s N w
    = ∫ g, hitMass g s N w ∂geneLaw n := by
  rw [meanHit, integral_hit_eq_prob]
  exact fubini_mass {u | hit .spanning N w s u = 1}
    ((measurable_hit ..) (measurableSet_singleton 1))

private theorem good_joint_eq (s t : LineagePair n) (N w : ℝ) :
    (law n).real {u | u.1 ∈ good s t ∧ hit .spanning N w s u = 1 ∧ hit .spanning N w t u = 1} =
    ∫ g in good s t, hitMass g s N w * hitMass g t N w ∂geneLaw n := by
  let prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  classical
  have hmm (j : LineagePair n) : MeasurableSet {u | hit .spanning N w j u = 1} :=
    (measurable_hit ..) (measurableSet_singleton 1)
  rw [fubini_mass {u | u.1 ∈ good s t ∧ hit .spanning N w s u = 1 ∧ hit .spanning N w t u = 1}
    ((measurable_fst (meas_good s t)).inter ((hmm s).inter (hmm t))),
      ← integral_indicator (meas_good s t)]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  by_cases h : g ∈ good s t
  · rw [Set.indicator_of_mem h]
    have H := (conditional_cherry_indep g s t N w h).measure_inter_preimage_eq_mul {1} {1}
      (measurableSet_singleton _) (measurableSet_singleton _)
    have H' := congrArg ENNReal.toReal H
    rw [ENNReal.toReal_mul] at H'
    have e : ({x | hit .spanning N w s (g, x) = 1} ∩ {x | hit .spanning N w t (g, x) = 1}) =
        {x | hit .spanning N w s (g, x) = 1 ∧ hit .spanning N w t (g, x) = 1} := by ext; simp
    simpa [Set.preimage, h, hitMass, measureReal_def, e] using H'
  · simp [Set.preimage, h]

private theorem mesh_comparison (m : ℕ) {D : ℝ} (hD : 0 ≤ D) (hmax : D ≤ 1) :
    let a := m * D
    let b := (m + 1 : ℝ) * D
    let c := (m + 2 : ℝ) * D
    0 ≤ envMean 3 a b m ∧ envMean 3 a b m ≤ envMean 1 b c (m + 1) := by
  dsimp only
  let a := m * D
  let b := (m + 1 : ℝ) * D
  let c := (m + 2 : ℝ) * D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have e : envMean 3 a b m = 1 / (3 + b) + b / ((3 + a) * (3 + b)) := by
    unfold envMean; field_simp; dsimp [a, b]; ring
  have f : envMean 1 b c (m + 1) = 1 / (1 + b) + b / ((1 + c) * (1 + b)) := by
    unfold envMean; push_cast; field_simp; dsimp [b, c]; ring
  change 0 ≤ envMean 3 a b m ∧ envMean 3 a b m ≤ envMean 1 b c (m + 1)
  rw [e, f]
  have h₁ : 1 + c ≤ 3 + a := by dsimp [a, c]; linarith
  constructor
  · positivity
  · apply add_le_add (by gcongr; norm_num)
    exact div_le_div_of_nonneg_left hb (by positivity)
      (mul_le_mul h₁ (by linarith) (by positivity) (by positivity))

private theorem good_le_means (s t : LineagePair n) (hd : Disjoint s.val t.val) {N w : ℝ}
    (hN : 0 < N) (hw : 0 < w) :
    (law n).real {u | u.1 ∈ good s t ∧ hit .spanning N w s u = 1 ∧ hit .spanning N w t u = 1} ≤
      meanHit s N w * meanHit t N w := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * N * w)
  let d := w / (m + 1 : ℝ)
  let D := 2 * N * d
  have hm0 : 0 < (m + 1 : ℝ) := by positivity
  have hd0 : 0 < d := div_pos hw hm0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD1 : D ≤ 1 := by dsimp [D, d]; rw [← mul_div_assoc, div_le_iff₀ hm0]; linarith
  have hwd : (m + 1 : ℝ) * d = w := by dsimp [d]; field_simp
  let a := m * D
  let b := (m + 1 : ℝ) * D
  let c := (m + 2 : ℝ) * D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have bounds (j : LineagePair n) {g : Genealogy n} (hg : ∀ k, 0 ≤ g.1 k) :
      envelope b c (m + 1) (τ j g) ≤ hitMass g j N w
        ∧ hitMass g j N w ≤ envelope a b m (τ j g) := by
    have h₁ := (grid_bracket g j hN hg hd0.le (m + 1)).2
    have h₂ := (grid_bracket g j hN hg hd0.le m).1
    have heA : 2 * N * (m * d) = a := by dsimp [a, D]; ring
    have heB : 2 * N * ((m + 1 : ℝ) * d) = b := by dsimp [b, D]; ring
    have heC : 2 * N * (((m + 1 : ℝ) + 1) * d) = c := by dsimp [c, D]; ring
    rw [Nat.cast_add_one, heB, heC, hwd] at h₁
    rw [heA, heB, hwd] at h₂
    exact ⟨h₁, h₂⟩
  have H := mesh_comparison m hD hD1
  have lower (j : LineagePair n) : envMean 3 a b m ≤ meanHit j N w := by
    refine H.2.trans ?_
    rw [mean_eq, ← env_mean j hb hc (m + 1)]
    exact integral_mono_ae (envelope_integrable (tauLaw j).aemeasurable (tau_nn j) hb hc _)
      (mark_integrable j N w) (ae_nonneg_kingmanGenealogyMeasure.mono fun _ hg => (bounds _ hg).1)
  rw [good_joint_eq]
  calc
    _ ≤ ∫ g in good s t, envelope a b m (τ s g) * envelope a b m (τ t g) ∂geneLaw n := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
        (env_prod_int s t ha hb m).restrict ?_
      filter_upwards [ae_restrict_of_ae ae_nonneg_kingmanGenealogyMeasure] with g hg
      exact mul_le_mul (bounds s hg).2 (bounds t hg).2 measureReal_nonneg
        (measureReal_nonneg.trans (bounds s hg).2)
    _ = _ := good_env_mean s t hd ha hb m
    _ ≤ _ := by rw [sq]; exact mul_le_mul (lower s) (lower t) H.1 (H.1.trans (lower s))

/-- Disjoint pairs have joint spanning-hit probability at most the product of their means
plus `288/(Nw)³`. -/
public theorem disjoint_joint_bound (s t : LineagePair n) (hd : Disjoint s.val t.val) {N w : ℝ}
    (hN : 0 < N) (hw : 0 < w) :
    (law n).real {u | hit .spanning N w s u = 1 ∧ hit .spanning N w t u = 1} ≤
      meanHit s N w * meanHit t N w + 288 / (N * w) ^ 3 := by
  let S := s.val ∪ t.val
  have h4 : S.card = 4 := by
    rw [show S = s.val ∪ t.val from rfl, card_union_of_disjoint hd, s.property, t.property]
  have a := good_le_means s t hd hN hw
  have b := noncherry_joint_bound S h4 s t hN hw
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add a b))
  rintro u hu
  rcases tracksRoot_or_cherriesFirst s t u.1.2 with h | h
  · exact Or.inr ⟨h, hu⟩
  · exact Or.inl ⟨h, hu⟩

private theorem marginal_exact (s : LineagePair n) {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    let b := 2 * N * w
    (∫ u, hit .spanning N w s u ∂law n) = 1 / (1 + b) + b / (1 + b) ^ 2 := by
  let b := 2 * N * w
  have hb : 0 < b := by dsimp [b]; positivity
  let δ (m : ℕ) := b / (m + 1 : ℝ)
  have br (m : ℕ) :
      1 / (1 + b) + b / ((1 + b) * (1 + b + δ m)) ≤ meanHit s N w ∧
      meanHit s N w ≤ 1 / (1 + b) + b / ((1 + b) * (1 + b - δ m)) := by
    let d := w / (m + 1 : ℝ)
    have hm : (0 : ℝ) < m + 1 := by positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have he : (m + 1 : ℝ) * d = w := by dsimp [d]; field_simp
    have eD : 2 * N * d = δ m := by dsimp [d, δ, b]; ring
    have eB : 2 * N * ((m + 1 : ℝ) * d) = b := by rw [he]
    have eA : 2 * N * (m * d) = b - δ m := by rw [← eB, ← eD]; ring
    have eC : 2 * N * (((m + 1 : ℝ) + 1) * d) = b + δ m := by rw [← eB, ← eD]; ring
    have ha : 0 ≤ b - δ m := eA ▸ (by positivity)
    have hc : 0 ≤ b + δ m := eC ▸ (by positivity)
    have bounds (g : Genealogy n) (hg : ∀ k, 0 ≤ g.1 k) :
        envelope b (b + δ m) (m + 1) (τ s g) ≤ hitMass g s N w ∧
        hitMass g s N w ≤ envelope (b - δ m) b m (τ s g) := by
      have h₁ := (grid_bracket g s hN hg hd.le (m + 1)).2
      have h₂ := (grid_bracket g s hN hg hd.le m).1
      rw [Nat.cast_add_one, eB, eC, he] at h₁
      rw [eA, eB, he] at h₂
      exact ⟨h₁, h₂⟩
    rw [mean_eq]
    have lo := integral_mono_ae (envelope_integrable (tauLaw s).aemeasurable
      (tau_nn s) hb.le hc (m + 1))
      (mark_integrable s N w) (ae_nonneg_kingmanGenealogyMeasure.mono fun g hg => (bounds g hg).1)
    have up := integral_mono_ae (mark_integrable s N w)
      (envelope_integrable (tauLaw s).aemeasurable (tau_nn s) ha hb.le m)
        (ae_nonneg_kingmanGenealogyMeasure.mono fun g hg => (bounds g hg).2)
    rw [env_mean s hb.le hc] at lo; rw [env_mean s ha hb.le] at up
    have hδ : (m + 1 : ℝ) * δ m = b := by dsimp [δ]; field_simp
    have h1 : 0 < 1 + b + δ m := by linarith
    have h2 : 0 < 1 + b - δ m := by linarith
    constructor
    · refine le_trans (le_of_eq ?_) lo
      dsimp [envMean]; push_cast; field_simp; nlinarith [hδ]
    · refine up.trans (le_of_eq ?_)
      dsimp [envMean]; field_simp; nlinarith [hδ]
  have ht : Tendsto δ atTop (nhds 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b)
  have hlim : ∀ (f : ℕ → ℝ), Tendsto f atTop (nhds 0) →
      Tendsto (fun m => 1 / (1 + b) + b / ((1 + b) * (1 + b + f m)))
        atTop (nhds (1 / (1 + b) + b / (1 + b) ^ 2)) := by
    intro f hf
    have hq : Tendsto (fun m => (1 + b) * (1 + b + f m)) atTop (nhds ((1 + b) * (1 + b))) := by
      simpa using (tendsto_const_nhds.add hf).const_mul (1 + b)
    simpa [sq] using tendsto_const_nhds.add (tendsto_const_nhds.div hq (by positivity))
  apply tendsto_nhds_unique (f := fun _ : ℕ => meanHit s N w) (l := atTop) tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim δ ht)
    (hlim (fun m => -(δ m)) (by simpa using ht.neg))
  · exact fun m => (br m).1
  · exact fun m => (br m).2

/-- Common spanning-hit mean as a function of the scaled population size `L = Nw`. -/
@[expose] public def spanMean (L : ℝ) := 1 / (1 + 2 * L) + 2 * L / (1 + 2 * L) ^ 2

/-- Exact spanning probability at positive haploid gene-copy population size and threshold. -/
public theorem integral_hit_spanning (s : LineagePair n) {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    (∫ u, hit .spanning N w s u ∂law n) = spanMean (N * w) := by
  simpa only [spanMean, ← mul_assoc] using marginal_exact s hN hw

end Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning
