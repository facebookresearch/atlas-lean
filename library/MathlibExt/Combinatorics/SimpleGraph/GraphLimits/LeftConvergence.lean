/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonCounting
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.CutDistanceEqZeroIff
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.IntervalGrid
import MathlibExt.Combinatorics.SimpleGraph.GraphLimitsExistsSubseqTendstoCutDistance
import MathlibExt.Probability.CorrelationInequalities.ContinuousFKG
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Left convergence and cut-distance convergence

For `[0, 1]`-valued graphons `Wₙ` and `W'`, homomorphism densities `t(F, Wₙ)` converge to
`t(F, W')` for every simple graph `F` if and only if `δ_□(Wₙ, W') → 0`
(`tendsto_graphonHomDensity_iff_tendsto_cutDistance`).

* The `←` direction follows from the graphon counting lemma (`abs_graphonHomDensity_sub_le`)
  and invariance of `graphonHomDensity` under `UnitIntervalMP` pullbacks.
* For the `→` direction, we establish the triangle inequality for `cutDistance` (showing that the
  cut norm does not increase under measure-preserving pullbacks via Radon–Nikodym weights and
  coupling any two `UnitIntervalMP` maps up to grid error via quantile rearrangements), then
  combine `exists_subseq_tendsto_cutDistance` with `cutDistance_eq_zero_iff`.
-/

public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted

open MeasureTheory Set Filter Topology
open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open StatMech.Probability

section HomDensity

private lemma isGraphon_pullback {K : ℝ → ℝ → ℝ}
    (hK : IsGraphon K) (φ : UnitIntervalMP) :
    IsGraphon (fun x y => K (φ.1 x) (φ.1 y)) :=
  ⟨hK.1.comp (f := Prod.map φ.1 φ.1) (φ.2.measurable.prodMap φ.2.measurable),
    fun _ _ => hK.2.1 _ _, fun _ _ => hK.2.2 _ _⟩

private lemma graphonHomDensity_pullback {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (φ : UnitIntervalMP) :
    graphonHomDensity F (fun x y => W (φ.1 x) (φ.1 y)) = graphonHomDensity F W := by
  let f (x : Fin k → ℝ) := ∏ i : Fin k, ∏ j : Fin k,
    if i < j ∧ F.Adj i j then W (x i) (x j) else 1
  have hf : Measurable f := by
    refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
    split_ifs
    · exact hW.1.comp (f := fun x : Fin k → ℝ => (x i, x j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    · exact measurable_const
  have hφ := measurePreserving_pi (fun _ : Fin k => unitMeasure)
    (fun _ : Fin k => unitMeasure) (fun _ => φ.2)
  simp only [graphonHomDensity, volume_pi, Measure.restrict_pi_pi]
  change (∫ x, f (fun i => φ.1 (x i)) ∂Measure.pi fun _ => unitMeasure) =
    ∫ x, f x ∂Measure.pi fun _ => unitMeasure
  rw [← integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable, hφ.map_eq]

private lemma graphonCutNorm_nonneg (f : ℝ → ℝ → ℝ) : 0 ≤ graphonCutNorm f :=
  Real.iSup_nonneg fun _ => abs_nonneg _

private lemma cutDistance_nonneg (U W : ℝ → ℝ → ℝ) : 0 ≤ cutDistance U W :=
  Real.iInf_nonneg fun _ => graphonCutNorm_nonneg _

private lemma abs_graphonHomDensity_sub_le_cutDistance {k : ℕ} (F : SimpleGraph (Fin k))
    [DecidableRel F.Adj] {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hW : IsGraphon W) :
    |graphonHomDensity F U - graphonHomDensity F W| ≤
      F.edgeFinset.card * cutDistance U W := by
  by_cases hc : F.edgeFinset.card = 0
  · have h0 := abs_graphonHomDensity_sub_le F hU hW
    simp only [hc, Nat.cast_zero, zero_mul] at h0 ⊢
    exact h0
  · have hc' : (0 : ℝ) < F.edgeFinset.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have : Nonempty (UnitIntervalMP × UnitIntervalMP) :=
      ⟨(⟨id, MeasurePreserving.id _⟩, ⟨id, MeasurePreserving.id _⟩)⟩
    rw [← div_le_iff₀' hc']
    refine le_ciInf fun p => ?_
    rw [div_le_iff₀' hc']
    have hb := abs_graphonHomDensity_sub_le F (isGraphon_pullback hU p.1)
      (isGraphon_pullback hW p.2)
    simpa only [graphonHomDensity_pullback F hU, graphonHomDensity_pullback F hW] using hb

private lemma tendsto_graphonHomDensity_of_tendsto_cutDistance
    {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ}
    (hW : ∀ n, IsGraphon (W n)) (hW' : IsGraphon W')
    (hcut : Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0))
    (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F W')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim :
      Tendsto (fun n => (F.edgeFinset.card : ℝ) * cutDistance (W n) W') atTop (𝓝 0) := by
    simpa using hcut.const_mul (F.edgeFinset.card : ℝ)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_graphonHomDensity_sub_le_cutDistance F (hW n) hW'

end HomDensity

section CutNormTools

private noncomputable abbrev squareMeasure : Measure (ℝ × ℝ) := unitMeasure.prod unitMeasure

private lemma integrableOn_cutPair {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hb : ∀ x y, |f x y| ≤ C) (q : CutPair) :
    IntegrableOn (fun z : ℝ × ℝ => f z.1 z.2) (q.1.1 ×ˢ q.1.2) := by
  have hi : Integrable (fun z : ℝ × ℝ => f z.1 z.2) squareMeasure :=
    ContinuousFKG.integrable_of_bdd squareMeasure hf fun z => hb z.1 z.2
  rw [squareMeasure, IntervalGrid.unitI_prod_eq] at hi
  exact IntegrableOn.mono_set hi (prod_mono q.2.2.2.1 q.2.2.2.2)

private lemma graphonCutNorm_bddAbove {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hb : ∀ x y, |f x y| ≤ C) :
    BddAbove (Set.range fun q : CutPair => |∫ z in q.1.1 ×ˢ q.1.2, f z.1 z.2|) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hi : Integrable (fun z : ℝ × ℝ => f z.1 z.2) squareMeasure :=
    ContinuousFKG.integrable_of_bdd squareMeasure hf fun z => hb z.1 z.2
  calc |∫ z in q.1.1 ×ˢ q.1.2, f z.1 z.2|
      ≤ ∫ p, |f p.1 p.2| ∂squareMeasure := IntervalGrid.abs_setIntegral_le_integral_abs hi q
    _ ≤ ∫ _p, C ∂squareMeasure :=
        integral_mono hi.abs (integrable_const C) fun p => hb p.1 p.2
    _ = C := by simp

private lemma graphonCutNorm_add_le {f g : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    {Cf Cg : ℝ} (hfb : ∀ x y, |f x y| ≤ Cf) (hgb : ∀ x y, |g x y| ≤ Cg) :
    graphonCutNorm (fun x y => f x y + g x y) ≤ graphonCutNorm f + graphonCutNorm g := by
  have : Nonempty CutPair :=
    ⟨⟨(∅, ∅), MeasurableSet.empty, MeasurableSet.empty, empty_subset _, empty_subset _⟩⟩
  refine ciSup_le fun q => ?_
  change |∫ z in q.1.1 ×ˢ q.1.2, f z.1 z.2 + g z.1 z.2| ≤ _
  rw [integral_add (integrableOn_cutPair hf hfb q) (integrableOn_cutPair hg hgb q)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_ciSup (graphonCutNorm_bddAbove hf hfb) q
  · exact le_ciSup (graphonCutNorm_bddAbove hg hgb) q

private lemma graphonCutNorm_le_integral {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hb : ∀ x y, |f x y| ≤ C) :
    graphonCutNorm f ≤ ∫ p, |f p.1 p.2| ∂squareMeasure := by
  have : Nonempty CutPair :=
    ⟨⟨(∅, ∅), MeasurableSet.empty, MeasurableSet.empty, empty_subset _, empty_subset _⟩⟩
  refine ciSup_le fun q => ?_
  exact IntervalGrid.abs_setIntegral_le_integral_abs
    (ContinuousFKG.integrable_of_bdd squareMeasure hf fun p => hb p.1 p.2) q

private lemma exists_setIntegral {a g : ℝ → ℝ} (ha : Measurable a)
    (ha01 : ∀ x, a x ∈ Icc (0 : ℝ) 1) (hg : Measurable g) (hgi : Integrable g unitMeasure) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      |∫ x, a x * g x ∂unitMeasure| ≤ |∫ x in S, g x ∂unitMeasure| := by
  have upper (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable f unitMeasure) :
      (∫ x, a x * f x ∂unitMeasure) ≤ ∫ x in {x | 0 ≤ f x}, f x ∂unitMeasure := by
    have hs : MeasurableSet {x | 0 ≤ f x} := measurableSet_le measurable_const hf
    rw [← integral_indicator hs]
    refine integral_mono (hi.bdd_mul ha.aestronglyMeasurable
      (.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (ha01 x).1] using (ha01 x).2))
      (hi.indicator hs) fun x => ?_
    by_cases hx : 0 ≤ f x
    · simpa [Set.indicator, hx] using mul_le_of_le_one_left hx (ha01 x).2
    · simpa [Set.indicator, hx] using mul_nonpos_of_nonneg_of_nonpos (ha01 x).1 (le_of_not_ge hx)
  by_cases h : 0 ≤ ∫ x, a x * g x ∂unitMeasure
  · refine ⟨{x | 0 ≤ g x}, measurableSet_le measurable_const hg, ?_⟩
    rw [abs_of_nonneg h]
    exact (upper g hg hgi).trans (le_abs_self _)
  · refine ⟨{x | 0 ≤ -g x}, measurableSet_le measurable_const hg.neg, ?_⟩
    rw [abs_of_neg (lt_of_not_ge h)]
    have hn := upper (fun x => -g x) hg.neg hgi.neg
    simp only [mul_neg, integral_neg] at hn
    exact hn.trans (neg_le_abs _)

private lemma rectangle_le_cutNorm {d : ℝ × ℝ → ℝ} (hb : ∀ z, |d z| ≤ 1)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |∫ z, d z ∂(unitMeasure.restrict S).prod (unitMeasure.restrict T)| ≤
      graphonCutNorm (fun x y => d (x, y)) := by
  let p : CutPair := ⟨(S ∩ Icc 0 1, T ∩ Icc 0 1), hS.inter measurableSet_Icc,
    hT.inter measurableSet_Icc, inter_subset_right, inter_subset_right⟩
  have cut_eq (q : CutPair) :
      (unitMeasure.restrict q.1.1).prod (unitMeasure.restrict q.1.2) =
        volume.restrict (q.1.1 ×ˢ q.1.2) := by
    rw [unitMeasure, Measure.restrict_restrict q.2.1, Measure.restrict_restrict q.2.2.1,
      inter_eq_left.mpr q.2.2.2.1, inter_eq_left.mpr q.2.2.2.2, Measure.prod_restrict]
    rfl
  have bound (q : CutPair) : |∫ z in q.1.1 ×ˢ q.1.2, d z| ≤ 1 := by
    rw [← cut_eq]
    have h := norm_integral_le_of_norm_le_const (f := d) (C := 1)
      (μ := (unitMeasure.restrict q.1.1).prod (unitMeasure.restrict q.1.2))
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
    simp only [Real.norm_eq_abs, one_mul] at h
    apply h.trans
    rw [Measure.prod_restrict, measureReal_restrict_apply_univ]
    exact measureReal_le_one
  have hp := le_ciSup (f := fun q : CutPair => |∫ z in q.1.1 ×ˢ q.1.2, d z|)
    ⟨1, by simpa [upperBounds] using bound⟩ p
  change _ ≤ ⨆ q : CutPair, |∫ z in q.1.1 ×ˢ q.1.2, d z|
  simpa [unitMeasure, Measure.restrict_restrict hS, Measure.restrict_restrict hT,
    Measure.prod_restrict, p, Measure.volume_eq_prod] using hp

private lemma weighted_cut_bound {d : ℝ × ℝ → ℝ}
    (hd : Measurable d) (hb : ∀ z, |d z| ≤ 1)
    {a b : ℝ → ℝ} (ha : Measurable a) (ha01 : ∀ x, a x ∈ Icc (0 : ℝ) 1)
    (hB : Measurable b) (hb01 : ∀ y, b y ∈ Icc (0 : ℝ) 1) :
    |∫ z, a z.1 * (b z.2 * d z) ∂squareMeasure| ≤ graphonCutNorm (fun x y => d (x, y)) := by
  let f (z : ℝ × ℝ) := b z.2 * d z
  have hf : Measurable f := (hB.comp measurable_snd).mul hd
  have hfb (z : ℝ × ℝ) : |f z| ≤ 1 := by
    rw [abs_mul]
    have hbz : |b z.2| ≤ 1 := by simpa [abs_of_nonneg (hb01 z.2).1] using (hb01 z.2).2
    simpa using mul_le_mul hbz (hb z) (abs_nonneg _) zero_le_one
  have hfull := ContinuousFKG.integrable_of_bdd squareMeasure
    ((ha.comp measurable_fst).mul hf) fun z => by
      change |a z.1 * f z| ≤ 1
      rw [abs_mul]
      have haz : |a z.1| ≤ 1 := by simpa [abs_of_nonneg (ha01 z.1).1] using (ha01 z.1).2
      simpa using mul_le_mul haz (hfb z) (abs_nonneg _) zero_le_one
  change |∫ z, a z.1 * f z ∂squareMeasure| ≤ _
  rw [integral_prod (fun z => a z.1 * f z) hfull]
  simp_rw [integral_const_mul]
  have hfi := ContinuousFKG.integrable_of_bdd squareMeasure hf hfb
  obtain ⟨S, hS, h₁⟩ := exists_setIntegral ha ha01
    (hf.stronglyMeasurable.integral_prod_right'.measurable) hfi.integral_prod_left
  apply h₁.trans
  have hfS := ContinuousFKG.integrable_of_bdd
    ((unitMeasure.restrict S).prod unitMeasure) hf hfb
  rw [← integral_prod f hfS, integral_prod_symm f hfS]
  simp only [f, integral_const_mul]
  have hdS := ContinuousFKG.integrable_of_bdd
    ((unitMeasure.restrict S).prod unitMeasure) hd hb
  obtain ⟨T, hT, h₂⟩ := exists_setIntegral hB hb01
    (hd.stronglyMeasurable.integral_prod_left'.measurable) hdS.integral_prod_right
  apply h₂.trans
  rw [← integral_prod_symm d (ContinuousFKG.integrable_of_bdd _ hd hb)]
  exact rectangle_le_cutNorm hb hS hT

private lemma exists_rnDeriv_weight {R : Set ℝ} (hR : MeasurableSet R) (hR1 : R ⊆ Icc 0 1)
    (σ : UnitIntervalMP) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ u, w u ∈ Icc (0 : ℝ) 1) ∧
      ∀ (g : ℝ → ℝ), Measurable g → (∀ u, |g u| ≤ 1) →
        ∫ x in R, g (σ.1 x) ∂volume = ∫ u, w u * g u ∂unitMeasure := by
  let ν : Measure ℝ := (unitMeasure.restrict R).map σ.1
  have hνle : ν ≤ unitMeasure :=
    (Measure.map_mono Measure.restrict_le_self σ.2.measurable).trans_eq σ.2.map_eq
  have hνac : ν ≪ unitMeasure := Measure.absolutelyContinuous_of_le hνle
  have hνrn : ν.rnDeriv unitMeasure ≤ᵐ[unitMeasure] 1 := Measure.rnDeriv_le_one_of_le hνle
  let w : ℝ → ℝ := fun u => min 1 ((ν.rnDeriv unitMeasure u).toReal)
  refine ⟨w, measurable_const.min (Measure.measurable_rnDeriv ν unitMeasure).ennreal_toReal,
    fun u => ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩, fun g hg hgb => ?_⟩
  have hR_eq : volume.restrict R = unitMeasure.restrict R := by
    rw [unitMeasure, Measure.restrict_restrict hR, inter_eq_left.mpr hR1]
  have hwae : w =ᵐ[unitMeasure] fun u => (ν.rnDeriv unitMeasure u).toReal := by
    filter_upwards [hνrn] with u hu
    have hle : (ν.rnDeriv unitMeasure u).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu
    exact min_eq_right hle
  rw [hR_eq, ← integral_map σ.2.measurable.aemeasurable hg.aestronglyMeasurable]
  change ∫ u, g u ∂ν = _
  rw [← integral_toReal_rnDeriv_mul hνac]
  exact integral_congr_ae (hwae.symm.mono fun u hu => by simp [hu])

private lemma graphonCutNorm_comp_mp {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) (hKb : ∀ x y, |K x y| ≤ 1) (σ : UnitIntervalMP) :
    graphonCutNorm (fun x y => K (σ.1 x) (σ.1 y)) ≤ graphonCutNorm K := by
  have : Nonempty CutPair :=
    ⟨⟨(∅, ∅), MeasurableSet.empty, MeasurableSet.empty, empty_subset _, empty_subset _⟩⟩
  refine ciSup_le fun q => ?_
  obtain ⟨⟨S, T⟩, hS, hT, hS1, hT1⟩ := q
  dsimp only
  obtain ⟨wS, hwSm, hwS01, hwSint⟩ := exists_rnDeriv_weight hS hS1 σ
  obtain ⟨wT, hwTm, hwT01, hwTint⟩ := exists_rnDeriv_weight hT hT1 σ
  have hm : Measurable (fun z : ℝ × ℝ => K (σ.1 z.1) (σ.1 z.2)) :=
    hK.comp (f := Prod.map σ.1 σ.1) (σ.2.measurable.prodMap σ.2.measurable)
  have hb : ∀ z : ℝ × ℝ, |K (σ.1 z.1) (σ.1 z.2)| ≤ 1 := fun z => hKb _ _
  have hfin : ∀ R : Set ℝ, R ⊆ Icc 0 1 → IsFiniteMeasure (volume.restrict R) := fun R hR =>
    isFiniteMeasure_restrict.mpr ((measure_mono hR).trans_lt isCompact_Icc.measure_lt_top).ne
  have hSfin := hfin S hS1
  have hTfin := hfin T hT1
  have hiST : Integrable (fun z : ℝ × ℝ => K (σ.1 z.1) (σ.1 z.2))
      ((volume.restrict S).prod (volume.restrict T)) :=
    ContinuousFKG.integrable_of_bdd _ hm hb
  have hμ : volume.restrict (S ×ˢ T) = (volume.restrict S).prod (volume.restrict T) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hrw : ∫ z in S ×ˢ T, K (σ.1 z.1) (σ.1 z.2) =
      ∫ p, wS p.1 * (wT p.2 * K p.1 p.2) ∂squareMeasure := by
    rw [hμ, integral_prod _ hiST]
    have hinner : ∀ x : ℝ, (∫ y in T, K (σ.1 x) (σ.1 y)) =
        ∫ v, wT v * K (σ.1 x) v ∂unitMeasure := fun x =>
      hwTint (fun y => K (σ.1 x) y) (hK.comp (measurable_const.prodMk measurable_id))
        (fun y => hKb _ _)
    simp_rw [hinner]
    let G : ℝ → ℝ := fun u => ∫ v, wT v * K u v ∂unitMeasure
    have hGm : Measurable G :=
      ((hwTm.comp measurable_snd).mul hK).stronglyMeasurable.integral_prod_right'.measurable
    have hGb : ∀ u, |G u| ≤ 1 := fun u => by
      have hiG : Integrable (fun v => wT v * K u v) unitMeasure :=
        ContinuousFKG.integrable_of_bdd unitMeasure
          (hwTm.mul (hK.comp (measurable_const.prodMk measurable_id)))
          fun v => by
            rw [abs_mul]
            have h1 : |wT v| ≤ 1 := by simpa [abs_of_nonneg (hwT01 v).1] using (hwT01 v).2
            simpa using mul_le_mul h1 (hKb u v) (abs_nonneg _) zero_le_one
      calc |G u| ≤ ∫ v, |wT v * K u v| ∂unitMeasure := abs_integral_le_integral_abs
        _ ≤ ∫ _v, (1 : ℝ) ∂unitMeasure :=
          integral_mono hiG.abs (integrable_const 1) fun v => by
            rw [abs_mul]
            have h1 : |wT v| ≤ 1 := by simpa [abs_of_nonneg (hwT01 v).1] using (hwT01 v).2
            simpa using mul_le_mul h1 (hKb u v) (abs_nonneg _) zero_le_one
        _ = 1 := by simp
    change (∫ x in S, G (σ.1 x)) = _
    rw [hwSint G hGm hGb]
    have hprodInt :
        Integrable (fun p : ℝ × ℝ => wS p.1 * (wT p.2 * K p.1 p.2)) squareMeasure :=
      ContinuousFKG.integrable_of_bdd squareMeasure
        ((hwSm.comp measurable_fst).mul ((hwTm.comp measurable_snd).mul hK))
        fun p => by
          rw [abs_mul, abs_mul]
          have h1 : |wS p.1| ≤ 1 := by simpa [abs_of_nonneg (hwS01 p.1).1] using (hwS01 p.1).2
          have h2 : |wT p.2| ≤ 1 := by simpa [abs_of_nonneg (hwT01 p.2).1] using (hwT01 p.2).2
          have h3 := mul_le_mul h2 (hKb p.1 p.2) (abs_nonneg _) zero_le_one
          simpa using mul_le_mul h1 (by simpa using h3) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            zero_le_one
    rw [integral_prod _ hprodInt]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only [G]
    rw [integral_const_mul]
  rw [hrw]
  exact weighted_cut_bound hK (fun p => hKb p.1 p.2) hwSm hwS01 hwTm hwT01

end CutNormTools

section Rearrangement

open IntervalGrid

private noncomputable def gridCell (N : ℕ) (j : Fin (N + 1)) : Set ℝ :=
  Ico ((j : ℕ) / ((N : ℝ) + 1)) (((j : ℕ) + 1) / ((N : ℝ) + 1))

private lemma mem_gridCell_of_mem_Ico {N : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x ∈ gridCell N (gridIdx N x) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfl := Nat.floor_le (mul_nonneg hN.le hx.1)
  have hlt := Nat.lt_floor_add_one (((N : ℝ) + 1) * x)
  have hidx := gridIdx_of_mem_Ico N hx
  simp only [gridCell, mem_Ico, hidx, div_le_iff₀ hN, lt_div_iff₀ hN]
  exact ⟨by linarith, by linarith⟩

private lemma gridCell_subset_Ico (N : ℕ) (j : Fin (N + 1)) : gridCell N j ⊆ Ico 0 1 := by
  rintro x ⟨hl, hr⟩
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨le_trans (by positivity) hl, hr.trans_le ((div_le_one hN).mpr ?_)⟩
  exact_mod_cast j.isLt

private lemma gridIdx_of_mem_gridCell {N : ℕ} {j : Fin (N + 1)} {x : ℝ}
    (hx : x ∈ gridCell N j) :
    gridIdx N x = j := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hx01 := gridCell_subset_Ico N j hx
  apply Fin.ext
  rw [gridIdx_of_mem_Ico N hx01, Nat.floor_eq_iff (mul_nonneg hN.le hx01.1)]
  exact ⟨by linarith [(div_le_iff₀ hN).mp hx.1], by linarith [(lt_div_iff₀ hN).mp hx.2]⟩

private lemma pairwise_disjoint_gridCell (N : ℕ) :
    Pairwise (Function.onFun Disjoint (gridCell N)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  rw [← gridIdx_of_mem_gridCell hi, ← gridIdx_of_mem_gridCell hj]

private lemma iUnion_gridCell (N : ℕ) : (⋃ j : Fin (N + 1), gridCell N j) = Ico 0 1 := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ => gridCell_subset_Ico N j hj,
    fun hx => ⟨gridIdx N x, mem_gridCell_of_mem_Ico hx⟩⟩

private lemma volume_gridCell (N : ℕ) (j : Fin (N + 1)) :
    volume (gridCell N j) = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
  have hle : ((j : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ (((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [gridCell, Real.volume_Ico]
  congr 1
  ring

private lemma exists_map_restrict_Ico_eq_restrict {S : Set ℝ}
    (hS01 : S ⊆ Ico 0 1) {a b : ℝ} (hab : a ≤ b) (hvol : volume S = ENNReal.ofReal (b - a)) :
    ∃ g : ℝ → ℝ, Measurable g ∧
      (volume.restrict (Ico a b)).map g = volume.restrict S := by
  let F : ℝ → ℝ := fun x => (volume (S ∩ Iic x)).toReal
  have hSfin : volume S ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hF_mono : Monotone F := fun x y hxy =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left))
      (measure_mono (inter_subset_inter_right S (Iic_subset_Iic.mpr hxy)))
  have hF_zero : F 0 = 0 := by
    have hsub : S ∩ Iic 0 ⊆ ({0} : Set ℝ) := fun z ⟨hzS, hz0⟩ =>
      le_antisymm hz0 (hS01 hzS).1
    have h0 : volume (S ∩ Iic 0) = 0 := measure_mono_null hsub (by simp)
    simp [F, h0]
  have hF_one : F 1 = b - a := by
    have hsub : S ∩ Iic 1 = S := inter_eq_left.mpr fun z hz => (hS01 hz).2.le
    simp only [F, hsub, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hF_nonneg : ∀ x, 0 ≤ F x := fun _ => ENNReal.toReal_nonneg
  have hF_le : ∀ x, F x ≤ b - a := fun x => by
    calc F x ≤ (volume S).toReal := ENNReal.toReal_mono hSfin (measure_mono inter_subset_left)
      _ = b - a := by rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hF_lip : ∀ {x y : ℝ}, x ≤ y → F y - F x ≤ y - x := fun {x y} hxy => by
    have hsub : S ∩ Iic y ⊆ (S ∩ Iic x) ∪ Ioc x y := fun z ⟨hzS, hzy⟩ => by
      rcases le_or_gt z x with hzx | hxz
      · exact Or.inl ⟨hzS, hzx⟩
      · exact Or.inr ⟨hxz, hzy⟩
    have hfin1 : volume (S ∩ Iic x) ≠ ⊤ :=
      ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
    have hle : volume (S ∩ Iic y) ≤ volume (S ∩ Iic x) + volume (Ioc x y) :=
      (measure_mono hsub).trans (measure_union_le (S ∩ Iic x) (Ioc x y))
    rw [Real.volume_Ioc] at hle
    have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at hle'
    exact sub_le_iff_le_add'.mpr (by linarith)
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hxy))]
      exact (hF_lip hxy).trans_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF_mono hyx))]
      exact (hF_lip hyx).trans_lt (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy)
  let g : ℝ → ℝ := fun t => sInf (insert 1 {x ∈ Icc 0 1 | t - a ≤ F x})
  have hg_mono : Monotone g := fun t₁ t₂ ht => by
    refine csInf_le_csInf ⟨0, ?_⟩ ⟨1, mem_insert 1 _⟩ fun x hx => ?_
    · rintro x (rfl | ⟨hx, -⟩)
      · exact zero_le_one
      · exact hx.1
    · rcases hx with rfl | ⟨hx, htx⟩
      · exact mem_insert 1 _
      · exact mem_insert_of_mem _ ⟨hx, le_trans (sub_le_sub_right ht a) htx⟩
  have hg_mem : ∀ t, g t ∈ Icc (0 : ℝ) 1 := fun t => by
    refine ⟨le_csInf ⟨1, mem_insert 1 _⟩ ?_, csInf_le ⟨0, ?_⟩ (mem_insert 1 _)⟩
    · rintro x (rfl | ⟨hx, -⟩)
      · exact zero_le_one
      · exact hx.1
    · rintro x (rfl | ⟨hx, -⟩)
      · exact zero_le_one
      · exact hx.1
  have hg_le_iff : ∀ {t : ℝ}, t ∈ Ico a b → ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 →
      (g t ≤ c ↔ t - a ≤ F c) := fun {t} ht {c} hc => by
    let B : Set ℝ := {x ∈ Icc 0 1 | t - a ≤ F x}
    have h1B : (1 : ℝ) ∈ B := ⟨⟨zero_le_one, le_rfl⟩, by linarith [ht.2, hF_one]⟩
    have hB_eq : insert 1 B = B := insert_eq_of_mem h1B
    have hB_closed : IsClosed B :=
      isClosed_Icc.inter (isClosed_Ici.preimage hF_cont)
    have hgtB : g t ∈ B := by
      dsimp only [g]
      rw [hB_eq]
      exact hB_closed.csInf_mem ⟨1, h1B⟩ ⟨0, fun _ hx => hx.1.1⟩
    constructor
    · intro hgtc
      exact hgtB.2.trans (hF_mono hgtc)
    · intro htc
      dsimp only [g]
      rw [hB_eq]
      exact csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨hc, htc⟩
  refine ⟨g, hg_mono.measurable, ?_⟩
  have hfinL : IsFiniteMeasure ((volume.restrict (Ico a b)).map g) := by
    have : IsFiniteMeasure (volume.restrict (Ico a b)) :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    exact Measure.isFiniteMeasure_map _ g
  refine Measure.ext_of_Iic _ _ fun c => ?_
  rw [Measure.map_apply hg_mono.measurable measurableSet_Iic,
    Measure.restrict_apply (hg_mono.measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge c 0 with hc0 | hc0
  · have h1 : Iic c ∩ S = ∅ := eq_empty_of_forall_notMem fun x ⟨hxc, hxS⟩ =>
      not_lt_of_ge hxc (hc0.trans_le (hS01 hxS).1)
    have h2 : g ⁻¹' Iic c ∩ Ico a b = ∅ := eq_empty_of_forall_notMem fun t ⟨hgtc, _⟩ =>
      not_lt_of_ge (hg_mem t).1 (hgtc.trans_lt hc0)
    rw [h1, h2]
  · rcases le_or_gt 1 c with hc1 | hc1
    · have h1 : Iic c ∩ S = S := inter_eq_right.mpr fun x hx => (hS01 hx).2.le.trans hc1
      have h2 : g ⁻¹' Iic c ∩ Ico a b = Ico a b :=
        inter_eq_right.mpr fun t _ => (hg_mem t).2.trans hc1
      rw [h1, h2, Real.volume_Ico, hvol]
    · have hvolL : volume (g ⁻¹' Iic c ∩ Ico a b) = ENNReal.ofReal (F c) := by
        rcases lt_or_ge (F c) (b - a) with hFlt | hFge
        · have hset : g ⁻¹' Iic c ∩ Ico a b = Icc a (a + F c) := by
            ext t
            simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ico, mem_Icc]
            constructor
            · rintro ⟨hgtc, hta, htb⟩
              have hle := (hg_le_iff ⟨hta, htb⟩ ⟨hc0, hc1.le⟩).mp hgtc
              exact ⟨hta, by linarith⟩
            · rintro ⟨hta, htf⟩
              have htb : t < b := by linarith
              exact ⟨(hg_le_iff ⟨hta, htb⟩ ⟨hc0, hc1.le⟩).mpr (by linarith), hta, htb⟩
          rw [hset, Real.volume_Icc, add_sub_cancel_left]
        · have hFeq : F c = b - a := le_antisymm (hF_le c) hFge
          have hset : g ⁻¹' Iic c ∩ Ico a b = Ico a b := by
            refine inter_eq_right.mpr fun t ht => ?_
            exact (hg_le_iff ht ⟨hc0, hc1.le⟩).mpr (by linarith [ht.2, hFeq])
          rw [hset, Real.volume_Ico, hFeq]
      have hfinC : volume (S ∩ Iic c) ≠ ⊤ :=
        ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
      have hvolR : volume (Iic c ∩ S) = ENNReal.ofReal (F c) := by
        dsimp only [F]
        rw [ENNReal.ofReal_toReal hfinC, inter_comm]
      rw [hvolL, hvolR]

private lemma exists_mp_gridIdx_ae_eq (ψ : UnitIntervalMP) (N : ℕ) :
    ∃ σ : UnitIntervalMP, ∀ᵐ t ∂unitMeasure, gridIdx N (ψ.1 (σ.1 t)) = gridIdx N t := by
  let f : ℝ → ℝ := ψ.1
  have hf : MeasurePreserving f unitMeasure unitMeasure := ψ.2
  let S : Fin (N + 1) → Set ℝ := fun j => f ⁻¹' gridCell N j ∩ Ico 0 1
  have hcellM : ∀ j, MeasurableSet (gridCell N j) := fun _ => measurableSet_Ico
  have hS : ∀ j, MeasurableSet (S j) := fun j =>
    (hf.measurable (hcellM j)).inter measurableSet_Ico
  have hU_Ico : unitMeasure = volume.restrict (Ico 0 1) := by
    rw [unitMeasure, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
  have hS_vol : ∀ j : Fin (N + 1), volume (S j) =
      ENNReal.ofReal ((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) - (j : ℕ) / ((N : ℝ) + 1)) := by
    intro j
    have h1 : volume (S j) = unitMeasure (f ⁻¹' gridCell N j) := by
      change volume (f ⁻¹' gridCell N j ∩ Ico 0 1) = unitMeasure (f ⁻¹' gridCell N j)
      rw [hU_Ico, Measure.restrict_apply (hf.measurable (hcellM j))]
    have h2 : unitMeasure (f ⁻¹' gridCell N j) = unitMeasure (gridCell N j) :=
      hf.measure_preimage (hcellM j).nullMeasurableSet
    have h3 : unitMeasure (gridCell N j) = volume (gridCell N j) := by
      rw [hU_Ico, Measure.restrict_apply (hcellM j), inter_eq_left.mpr (gridCell_subset_Ico N j)]
    rw [h1, h2, h3, volume_gridCell N j]
    congr 1
    ring
  have hab : ∀ j : Fin (N + 1),
      ((j : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ (((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) := fun j =>
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  choose g hgm hgmap using fun j : Fin (N + 1) =>
    exists_map_restrict_Ico_eq_restrict inter_subset_right (hab j) (hS_vol j)
  let σ : ℝ → ℝ := fun t => ∑ j : Fin (N + 1), if gridIdx N t = j then g j t else 0
  have hσm : Measurable σ := Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurable_gridIdx N (measurableSet_singleton j)) (hgm j) measurable_const
  have hσ_eq : ∀ j (t : ℝ), t ∈ gridCell N j → σ t = g j t := fun j t ht => by
    dsimp only [σ]
    rw [Finset.sum_eq_single j]
    · simp [gridIdx_of_mem_gridCell ht]
    · intro i _ hij
      simp [gridIdx_of_mem_gridCell ht, hij.symm]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hU_sum : unitMeasure = Measure.sum fun j => volume.restrict (gridCell N j) := by
    rw [hU_Ico, ← iUnion_gridCell N]
    exact Measure.restrict_iUnion (pairwise_disjoint_gridCell N) fun _ => measurableSet_Ico
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
    Set.disjoint_left.2 fun x hxi hxj =>
      (pairwise_disjoint_gridCell N hij).le_bot ⟨hxi.1, hxj.1⟩
  have hiUnion_S : (⋃ j, S j) = f ⁻¹' Ico 0 1 ∩ Ico 0 1 := by
    dsimp only [S]
    rw [← iUnion_inter, ← preimage_iUnion, iUnion_gridCell]
  have hS_ae : (⋃ j, S j) =ᵐ[volume] Ico (0 : ℝ) 1 := by
    rw [hiUnion_S, ae_eq_set]
    constructor
    · have hem : (f ⁻¹' Ico 0 1 ∩ Ico 0 1) \ Ico 0 1 = ∅ := by
        ext x; simp
      rw [hem, measure_empty]
    · have hsub : Ico (0 : ℝ) 1 \ (f ⁻¹' Ico 0 1 ∩ Ico 0 1) ⊆
          Icc 0 1 ∩ f ⁻¹' (Ico 0 1)ᶜ := by
        rintro x ⟨⟨hx0, hx1⟩, hnot⟩
        exact ⟨⟨hx0, hx1.le⟩, fun h => hnot ⟨h, hx0, hx1⟩⟩
      have hnull : volume (Icc (0 : ℝ) 1 ∩ f ⁻¹' (Ico 0 1)ᶜ) = 0 := by
        have hpre : volume (Icc (0 : ℝ) 1 ∩ f ⁻¹' (Ico 0 1)ᶜ) =
            unitMeasure (f ⁻¹' (Ico 0 1)ᶜ) := by
          rw [inter_comm]
          exact (Measure.restrict_apply (hf.measurable measurableSet_Ico.compl)).symm
        have hcompl : unitMeasure (Ico (0 : ℝ) 1)ᶜ =
            volume ((Ico (0 : ℝ) 1)ᶜ ∩ Icc 0 1) :=
          Measure.restrict_apply measurableSet_Ico.compl
        rw [hpre, hf.measure_preimage measurableSet_Ico.compl.nullMeasurableSet, hcompl]
        have heq : (Ico (0 : ℝ) 1)ᶜ ∩ Icc 0 1 = ({1} : Set ℝ) := by
          ext x
          simp only [mem_inter_iff, mem_compl_iff, mem_Ico, not_and, not_lt, mem_Icc,
            mem_singleton_iff]
          constructor
          · rintro ⟨hc, hx0, hx1⟩
            exact le_antisymm hx1 (hc hx0)
          · rintro rfl
            exact ⟨fun _ => le_rfl, zero_le_one, le_rfl⟩
        rw [heq]
        simp
      exact measure_mono_null hsub hnull
  have hσmp : MeasurePreserving σ unitMeasure unitMeasure := by
    refine ⟨hσm, ?_⟩
    conv_lhs => rw [hU_sum]
    rw [Measure.map_sum hσm.aemeasurable]
    have hpiece : ∀ j,
        (volume.restrict (gridCell N j)).map σ = volume.restrict (S j) := fun j => by
      have hae : σ =ᵐ[volume.restrict (gridCell N j)] g j :=
        ae_restrict_of_forall_mem measurableSet_Ico fun t ht => hσ_eq j t ht
      rw [Measure.map_congr hae]
      exact hgmap j
    simp_rw [hpiece]
    rw [← Measure.restrict_iUnion hS_disj hS, Measure.restrict_congr_set hS_ae, ← hU_Ico]
  refine ⟨⟨σ, hσmp⟩, ?_⟩
  let E : Set ℝ := {t | gridIdx N (ψ.1 (σ t)) ≠ gridIdx N t}
  have hEm : MeasurableSet E := by
    have hEq : E = (⋃ j : Fin (N + 1),
        (fun t => gridIdx N (ψ.1 (σ t))) ⁻¹' {j} ∩ (gridIdx N) ⁻¹' {j})ᶜ := by
      ext t
      simp only [E, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_singleton_iff, not_exists, not_and]
      exact ⟨fun h i hi hj => h (hi.trans hj.symm), fun h heq => h (gridIdx N t) heq rfl⟩
    rw [hEq]
    refine MeasurableSet.compl (MeasurableSet.iUnion fun j => ?_)
    exact ((measurable_gridIdx N).comp (ψ.2.measurable.comp hσm)
      (measurableSet_singleton j)).inter (measurable_gridIdx N (measurableSet_singleton j))
  change unitMeasure E = 0
  rw [hU_sum, Measure.sum_apply _ hEm]
  refine tsum_eq_zero_iff.2 fun j => ?_
  rw [Measure.restrict_apply hEm]
  have hsub : E ∩ gridCell N j ⊆ (g j)⁻¹' (S j)ᶜ ∩ gridCell N j := by
    rintro t ⟨htE, htj⟩
    refine ⟨?_, htj⟩
    intro hmem
    apply htE
    rw [hσ_eq j t htj, gridIdx_of_mem_gridCell htj, gridIdx_of_mem_gridCell hmem.1]
  refine measure_mono_null hsub ?_
  rw [← Measure.restrict_apply ((hgm j) (hS j).compl),
    ← Measure.map_apply (hgm j) (hS j).compl]
  dsimp only [gridCell]
  rw [hgmap j, Measure.restrict_apply (hS j).compl, compl_inter_self, measure_empty]

private lemma exists_mp_pair_close {B : ℝ → ℝ → ℝ} (hB : IsGraphon B)
    (ψ₁ φ₂ : UnitIntervalMP) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ τ : UnitIntervalMP,
      graphonCutNorm (fun x y => B (ψ₁.1 (σ.1 x)) (ψ₁.1 (σ.1 y)) -
        B (φ₂.1 (τ.1 x)) (φ₂.1 (τ.1 y))) ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  have hBi : Integrable (Function.uncurry B) squareMeasure :=
    ContinuousFKG.integrable_of_bdd squareMeasure hB.1 fun z => by
      simpa [Function.uncurry, abs_of_nonneg (hB.2.2 _ _).1] using (hB.2.2 z.1 z.2).2
  obtain ⟨g₀, hgc, hg₀err, hg₀cont, hg₀int⟩ :=
    hBi.exists_hasCompactSupport_integral_sub_le hε3
  let g (p : ℝ × ℝ) := max 0 (min 1 (g₀ p))
  have hgu : UniformContinuous g :=
    (hgc.comp_left (g := fun t : ℝ => max 0 (min 1 t))
      (by norm_num)).uniformContinuous_of_continuous
      (continuous_const.max (continuous_const.min hg₀cont))
  have hg01 : ∀ z, g z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_err : ∫ p, |B p.1 p.2 - g p| ∂squareMeasure ≤ ε / 3 := by
    refine le_trans ?_ hg₀err
    refine integral_mono ?_ (hBi.sub hg₀int).norm fun p => ?_
    · exact ContinuousFKG.integrable_of_bdd squareMeasure
        (hB.1.sub hgu.continuous.measurable).abs (C := 1) fun p => by
        have h1 := hB.2.2 p.1 p.2
        have h2 := hg01 p
        rw [abs_abs, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have hw := hB.2.2 p.1 p.2
      dsimp only [g, Function.uncurry]
      simpa only [coe_projIcc, min_eq_right hw.2, max_eq_right hw.1, Real.norm_eq_abs] using
        Set.abs_projIcc_sub_projIcc (c := B p.1 p.2) (d := g₀ p) (a := 0) (b := 1) zero_le_one
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hgu (ε / 3) hε3
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  obtain ⟨σ, hσ⟩ := exists_mp_gridIdx_ae_eq ψ₁ N
  obtain ⟨τ, hτ⟩ := exists_mp_gridIdx_ae_eq φ₂ N
  refine ⟨σ, τ, ?_⟩
  let f₁ (t : ℝ) := ψ₁.1 (σ.1 t)
  let f₂ (t : ℝ) := φ₂.1 (τ.1 t)
  have hf₁ : MeasurePreserving f₁ unitMeasure unitMeasure := ψ₁.2.comp σ.2
  have hf₂ : MeasurePreserving f₂ unitMeasure unitMeasure := φ₂.2.comp τ.2
  have hIco : ∀ᵐ y ∂unitMeasure, y ∈ Ico (0 : ℝ) 1 := by
    rw [unitMeasure, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ico
  have hclose1 : ∀ᵐ t ∂unitMeasure, |f₁ t - f₂ t| ≤ 1 / ((N : ℝ) + 1) := by
    filter_upwards [hσ, hτ, hf₁.quasiMeasurePreserving.ae hIco,
      hf₂.quasiMeasurePreserving.ae hIco] with t h1 h2 hy1 hy2
    have c1 := mem_gridCell_of_mem_Ico (N := N) hy1
    have c2 := mem_gridCell_of_mem_Ico (N := N) hy2
    rw [h1] at c1
    rw [h2] at c2
    rcases c1 with ⟨l1, r1⟩
    rcases c2 with ⟨l2, r2⟩
    rw [abs_le]
    constructor <;> linarith [show (((gridIdx N t : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) -
      ((gridIdx N t : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) by ring]
  have hclose2 : ∀ᵐ p ∂squareMeasure,
      |g (f₁ p.1, f₁ p.2) - g (f₂ p.1, f₂ p.2)| ≤ ε / 3 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hclose1,
      Measure.quasiMeasurePreserving_snd.ae hclose1] with p hp1 hp2
    have hdist : dist (f₁ p.1, f₁ p.2) (f₂ p.1, f₂ p.2) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (max_le hp1 hp2).trans_lt hN
    exact (hmod hdist).le
  have hcut := graphonCutNorm_le_integral
    (f := fun x y => B (f₁ x) (f₁ y) - B (f₂ x) (f₂ y)) (C := 1)
    ((hB.1.comp (hf₁.measurable.prodMap hf₁.measurable)).sub
      (hB.1.comp (hf₂.measurable.prodMap hf₂.measurable))) fun x y => by
    have h1 := hB.2.2 (f₁ x) (f₁ y)
    have h2 := hB.2.2 (f₂ x) (f₂ y)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine hcut.trans ?_
  have hm_bg := (hB.1.sub hgu.continuous.measurable).abs
  have hf1p : MeasurePreserving (Prod.map f₁ f₁) squareMeasure squareMeasure := hf₁.prod hf₁
  have hf2p : MeasurePreserving (Prod.map f₂ f₂) squareMeasure squareMeasure := hf₂.prod hf₂
  have hi1 : Integrable (fun p : ℝ × ℝ => |B (f₁ p.1) (f₁ p.2) - g (f₁ p.1, f₁ p.2)|)
      squareMeasure :=
    ContinuousFKG.integrable_of_bdd squareMeasure
      (hm_bg.comp hf1p.measurable) (C := 1) fun p => by
      have h1 := hB.2.2 (f₁ p.1) (f₁ p.2)
      have h2 := hg01 (f₁ p.1, f₁ p.2)
      rw [abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hi2 : Integrable (fun p : ℝ × ℝ => |g (f₁ p.1, f₁ p.2) - g (f₂ p.1, f₂ p.2)|)
      squareMeasure :=
    ContinuousFKG.integrable_of_bdd squareMeasure
      ((hgu.continuous.measurable.comp hf1p.measurable).sub
        (hgu.continuous.measurable.comp hf2p.measurable)).abs (C := 1) fun p => by
      have h1 := hg01 (f₁ p.1, f₁ p.2)
      have h2 := hg01 (f₂ p.1, f₂ p.2)
      rw [abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hi3 : Integrable (fun p : ℝ × ℝ => |g (f₂ p.1, f₂ p.2) - B (f₂ p.1) (f₂ p.2)|)
      squareMeasure :=
    ContinuousFKG.integrable_of_bdd squareMeasure
      ((hgu.continuous.measurable.comp hf2p.measurable).sub (hB.1.comp hf2p.measurable)).abs
      (C := 1) fun p => by
        have h1 := hg01 (f₂ p.1, f₂ p.2)
        have h2 := hB.2.2 (f₂ p.1) (f₂ p.2)
        rw [abs_abs, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hi0 : Integrable (fun p : ℝ × ℝ => |B (f₁ p.1) (f₁ p.2) - B (f₂ p.1) (f₂ p.2)|)
      squareMeasure :=
    ContinuousFKG.integrable_of_bdd squareMeasure
      ((hB.1.comp hf1p.measurable).sub (hB.1.comp hf2p.measurable)).abs (C := 1) fun p => by
        have h1 := hB.2.2 (f₁ p.1) (f₁ p.2)
        have h2 := hB.2.2 (f₂ p.1) (f₂ p.2)
        rw [abs_abs, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hint1 :
      ∫ p, |B (f₁ p.1) (f₁ p.2) - g (f₁ p.1, f₁ p.2)| ∂squareMeasure ≤ ε / 3 := by
    have heq : ∫ p, |B (f₁ p.1) (f₁ p.2) - g (f₁ p.1, f₁ p.2)| ∂squareMeasure =
        ∫ z, |B z.1 z.2 - g z| ∂squareMeasure := by
      conv_rhs => rw [← hf1p.map_eq]
      exact (integral_map hf1p.measurable.aemeasurable hm_bg.aestronglyMeasurable).symm
    rw [heq]
    exact hg_err
  have hint2 :
      ∫ p, |g (f₁ p.1, f₁ p.2) - g (f₂ p.1, f₂ p.2)| ∂squareMeasure ≤ ε / 3 := by
    calc ∫ p, |g (f₁ p.1, f₁ p.2) - g (f₂ p.1, f₂ p.2)| ∂squareMeasure
        ≤ ∫ _p, ε / 3 ∂squareMeasure :=
          integral_mono_ae hi2 (integrable_const (ε / 3)) hclose2
      _ = ε / 3 := by simp
  have hint3 :
      ∫ p, |g (f₂ p.1, f₂ p.2) - B (f₂ p.1) (f₂ p.2)| ∂squareMeasure ≤ ε / 3 := by
    have heq : ∫ p, |g (f₂ p.1, f₂ p.2) - B (f₂ p.1) (f₂ p.2)| ∂squareMeasure =
        ∫ z, |B z.1 z.2 - g z| ∂squareMeasure := by
      simp_rw [abs_sub_comm (g _)]
      conv_rhs => rw [← hf2p.map_eq]
      exact (integral_map hf2p.measurable.aemeasurable hm_bg.aestronglyMeasurable).symm
    rw [heq]
    exact hg_err
  have htri : ∀ p : ℝ × ℝ, |B (f₁ p.1) (f₁ p.2) - B (f₂ p.1) (f₂ p.2)| ≤
      |B (f₁ p.1) (f₁ p.2) - g (f₁ p.1, f₁ p.2)| +
        |g (f₁ p.1, f₁ p.2) - g (f₂ p.1, f₂ p.2)| +
        |g (f₂ p.1, f₂ p.2) - B (f₂ p.1) (f₂ p.2)| := fun p => by
    linarith [abs_sub_le (B (f₁ p.1) (f₁ p.2)) (g (f₁ p.1, f₁ p.2))
        (B (f₂ p.1) (f₂ p.2)),
      abs_sub_le (g (f₁ p.1, f₁ p.2)) (g (f₂ p.1, f₂ p.2)) (B (f₂ p.1) (f₂ p.2))]
  calc ∫ p, |B (f₁ p.1) (f₁ p.2) - B (f₂ p.1) (f₂ p.2)| ∂squareMeasure
      ≤ ∫ p, (|B (f₁ p.1) (f₁ p.2) - g (f₁ p.1, f₁ p.2)| +
          |g (f₁ p.1, f₁ p.2) - g (f₂ p.1, f₂ p.2)| +
          |g (f₂ p.1, f₂ p.2) - B (f₂ p.1) (f₂ p.2)|) ∂squareMeasure :=
        integral_mono hi0 ((hi1.add hi2).add hi3) htri
    _ = (∫ p, |B (f₁ p.1) (f₁ p.2) - g (f₁ p.1, f₁ p.2)| ∂squareMeasure +
          ∫ p, |g (f₁ p.1, f₁ p.2) - g (f₂ p.1, f₂ p.2)| ∂squareMeasure) +
          ∫ p, |g (f₂ p.1, f₂ p.2) - B (f₂ p.1) (f₂ p.2)| ∂squareMeasure :=
        (integral_add (hi1.add hi2) hi3).trans (congrArg (· + _) (integral_add hi1 hi2))
    _ ≤ ε := by linarith

end Rearrangement

section TriangleAndMain

private lemma cutDistance_triangle {A B C : ℝ → ℝ → ℝ}
    (hA : IsGraphon A) (hB : IsGraphon B)
    (hC : IsGraphon C) : cutDistance A C ≤ cutDistance A B + cutDistance B C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have : Nonempty (UnitIntervalMP × UnitIntervalMP) :=
    ⟨(⟨id, MeasurePreserving.id _⟩, ⟨id, MeasurePreserving.id _⟩)⟩
  have h1 : ∀ p₁ : UnitIntervalMP × UnitIntervalMP,
      cutDistance A C - graphonCutNorm (fun x y => A (p₁.1.1 x) (p₁.1.1 y) -
        B (p₁.2.1 x) (p₁.2.1 y)) - ε ≤ cutDistance B C := by
    intro ⟨φ₁, ψ₁⟩
    refine le_ciInf fun ⟨φ₂, ψ₂⟩ => ?_
    obtain ⟨σ, τ, hστ⟩ := exists_mp_pair_close hB ψ₁ φ₂ hε
    let α₁ : UnitIntervalMP := ⟨φ₁.1 ∘ σ.1, φ₁.2.comp σ.2⟩
    let γ₂ : UnitIntervalMP := ⟨ψ₂.1 ∘ τ.1, ψ₂.2.comp τ.2⟩
    have hAC : cutDistance A C ≤
        graphonCutNorm (fun x y => A (α₁.1 x) (α₁.1 y) - C (γ₂.1 x) (γ₂.1 y)) :=
      ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact graphonCutNorm_nonneg _⟩ (α₁, γ₂)
    let D₁ (x y : ℝ) := A (φ₁.1 x) (φ₁.1 y) - B (ψ₁.1 x) (ψ₁.1 y)
    let D₁σ (x y : ℝ) := D₁ (σ.1 x) (σ.1 y)
    let M (x y : ℝ) :=
      B (ψ₁.1 (σ.1 x)) (ψ₁.1 (σ.1 y)) - B (φ₂.1 (τ.1 x)) (φ₂.1 (τ.1 y))
    let D₂ (x y : ℝ) := B (φ₂.1 x) (φ₂.1 y) - C (ψ₂.1 x) (ψ₂.1 y)
    let D₂τ (x y : ℝ) := D₂ (τ.1 x) (τ.1 y)
    have hD₁m : Measurable (Function.uncurry D₁) :=
      (hA.1.comp (φ₁.2.measurable.prodMap φ₁.2.measurable)).sub
        (hB.1.comp (ψ₁.2.measurable.prodMap ψ₁.2.measurable))
    have hD₁σm : Measurable (Function.uncurry D₁σ) :=
      hD₁m.comp (σ.2.measurable.prodMap σ.2.measurable)
    have hMm : Measurable (Function.uncurry M) :=
      (hB.1.comp ((ψ₁.2.comp σ.2).measurable.prodMap (ψ₁.2.comp σ.2).measurable)).sub
        (hB.1.comp ((φ₂.2.comp τ.2).measurable.prodMap (φ₂.2.comp τ.2).measurable))
    have hD₂m : Measurable (Function.uncurry D₂) :=
      (hB.1.comp (φ₂.2.measurable.prodMap φ₂.2.measurable)).sub
        (hC.1.comp (ψ₂.2.measurable.prodMap ψ₂.2.measurable))
    have hD₂τm : Measurable (Function.uncurry D₂τ) :=
      hD₂m.comp (τ.2.measurable.prodMap τ.2.measurable)
    have hbnd : ∀ {U V : ℝ → ℝ → ℝ}, IsGraphon U → IsGraphon V →
        ∀ x y, |U x y - V x y| ≤ 1 := fun hU hV x y => by
      have h1 := hU.2.2 x y
      have h2 := hV.2.2 x y
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hD₁b : ∀ x y, |D₁ x y| ≤ 1 := fun x y =>
      hbnd (isGraphon_pullback hA φ₁) (isGraphon_pullback hB ψ₁) x y
    have hD₁σb : ∀ x y, |D₁σ x y| ≤ 1 := fun x y => hD₁b (σ.1 x) (σ.1 y)
    have hMb : ∀ x y, |M x y| ≤ 1 := fun x y =>
      hbnd (isGraphon_pullback hB ⟨ψ₁.1 ∘ σ.1, ψ₁.2.comp σ.2⟩)
        (isGraphon_pullback hB ⟨φ₂.1 ∘ τ.1, φ₂.2.comp τ.2⟩) x y
    have hD₂b : ∀ x y, |D₂ x y| ≤ 1 := fun x y =>
      hbnd (isGraphon_pullback hB φ₂) (isGraphon_pullback hC ψ₂) x y
    have hD₂τb : ∀ x y, |D₂τ x y| ≤ 1 := fun x y => hD₂b (τ.1 x) (τ.1 y)
    have hsplit : (fun x y => A (α₁.1 x) (α₁.1 y) - C (γ₂.1 x) (γ₂.1 y)) =
        fun x y => (D₁σ x y + M x y) + D₂τ x y := by
      funext x y
      simp only [α₁, γ₂, D₁σ, D₁, M, D₂τ, D₂, Function.comp_apply]
      ring
    have hadd1 := graphonCutNorm_add_le (f := fun x y => D₁σ x y + M x y) (g := D₂τ)
      (Cf := 2) (Cg := 1) (hD₁σm.add hMm) hD₂τm
      (fun x y => by linarith [abs_add_le (D₁σ x y) (M x y), hD₁σb x y, hMb x y]) hD₂τb
    have hadd2 := graphonCutNorm_add_le (Cf := 1) (Cg := 1) hD₁σm hMm hD₁σb hMb
    have hmp1 := graphonCutNorm_comp_mp hD₁m hD₁b σ
    have hmp2 := graphonCutNorm_comp_mp hD₂m hD₂b τ
    rw [hsplit] at hAC
    have htot : cutDistance A C ≤
        graphonCutNorm D₁ + graphonCutNorm D₂ + ε := by
      linarith
    linarith
  have h2 : cutDistance A C - cutDistance B C - ε ≤ cutDistance A B := by
    refine le_ciInf fun p₁ => ?_
    linarith [h1 p₁]
  linarith

private lemma tendsto_cutDistance_of_tendsto_graphonHomDensity
    {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ}
    (hW : ∀ n, IsGraphon (W n)) (hW' : IsGraphon W')
    (hconv : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F W'))) :
    Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose next hnext_ge hnext_val using hfreq
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ k => next (k + 1)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    change φ n < next (φ n + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (φ n + 1))
  have hφ_ge : ∀ n, ε ≤ cutDistance (W (φ n)) W' := fun n => by
    cases n with
    | zero =>
      change ε ≤ cutDistance (W (next 0)) W'
      simpa [Real.dist_eq, abs_of_nonneg (cutDistance_nonneg _ _)] using hnext_val 0
    | succ n =>
      change ε ≤ cutDistance (W (next (φ n + 1))) W'
      simpa [Real.dist_eq, abs_of_nonneg (cutDistance_nonneg _ _)] using hnext_val (φ n + 1)
  obtain ⟨ψ, hψ, U, hU, hUlim⟩ :=
    exists_subseq_tendsto_cutDistance (fun n => W (φ n)) (fun n => hW (φ n))
  have hden : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      graphonHomDensity F U = graphonHomDensity F W' := by
    intro k F _
    have h1 := tendsto_graphonHomDensity_of_tendsto_cutDistance
      (fun n => hW (φ (ψ n))) hU hUlim k F
    have h2 := (hconv k F).comp (hφ_strict.comp hψ).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hUW' : cutDistance U W' = 0 := (cutDistance_eq_zero_iff hU hW').mpr hden
  have htri : ∀ n, cutDistance (W (φ (ψ n))) W' ≤ cutDistance (W (φ (ψ n))) U := fun n => by
    have := cutDistance_triangle (hW (φ (ψ n))) hU hW'
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hUlim ε hε
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cutDistance_nonneg _ _)] at h1
  linarith [htri N, hφ_ge (ψ N)]

end TriangleAndMain

/-- **Left convergence is cut-distance convergence.** For graphons `Wₙ, W` with values in `[0, 1]`,
`t(F, Wₙ) → t(F, W)` for every simple graph `F` if and only if `δ_□(Wₙ, W) → 0`
(Borgs–Chayes–Lovász–Sós–Vesztergombi, *Convergent sequences of dense graphs I* (2008),
Theorem 3.8, final statement, with `I = [0, 1]`). -/
public theorem tendsto_graphonHomDensity_iff_tendsto_cutDistance
    {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ}
    (hW : ∀ n, IsGraphon (W n)) (hW' : IsGraphon W') :
    (∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F W'))) ↔
    Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0) :=
  ⟨tendsto_cutDistance_of_tendsto_graphonHomDensity hW hW',
    fun hcut k F _ => tendsto_graphonHomDensity_of_tendsto_cutDistance hW hW' hcut k F⟩

end MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
