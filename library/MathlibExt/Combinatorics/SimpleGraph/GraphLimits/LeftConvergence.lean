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
import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import Mathlib.Probability.Kernel.Representation

/-!
# Left convergence and cut-distance convergence

Along a sequence of graphons with values in `[0, 1]`, the homomorphism densities of all finite
simple graphs converge to those of a graphon exactly when the cut distance to that graphon tends
to zero.
-/

public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted

open _root_.MeasureTheory Set Filter Topology
open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)

open IntervalGrid
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (exists_gluing)
open StatMech.Probability (unitMeasure)

private lemma isGraphon_comp {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (φ : UnitIntervalMP) :
    IsGraphon fun x y => W (φ.1 x) (φ.1 y) :=
  ⟨hW.1.comp (φ.2.measurable.prodMap φ.2.measurable), fun _ _ => hW.2.1 _ _,
    fun _ _ => hW.2.2 _ _⟩

private lemma cutNorm_nonneg (K : ℝ → ℝ → ℝ) : 0 ≤ graphonCutNorm K :=
  Real.iSup_nonneg fun _ => abs_nonneg _

private lemma cutDistance_nonneg (U W : ℝ → ℝ → ℝ) : 0 ≤ cutDistance U W :=
  Real.iInf_nonneg fun _ => cutNorm_nonneg _

private lemma cutDistance_le_cutNorm (U W : ℝ → ℝ → ℝ) (φ ψ : UnitIntervalMP) :
    cutDistance U W ≤ graphonCutNorm fun x y => U (φ.1 x) (φ.1 y) - W (ψ.1 x) (ψ.1 y) :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact cutNorm_nonneg _⟩ (φ, ψ)

private instance instNonemptyUnitIntervalMP : Nonempty UnitIntervalMP := ⟨⟨id, .id _⟩⟩

/-! ### Densities are continuous in the cut distance -/

-- A graphon and its rearrangement are at cut distance zero, so they have the same densities.
private lemma density_comp {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (φ : UnitIntervalMP) :
    graphonHomDensity F (fun x y => W (φ.1 x) (φ.1 y)) = graphonHomDensity F W := by
  refine (cutDistance_eq_zero_iff (isGraphon_comp hW φ) hW).1
    (le_antisymm ?_ (cutDistance_nonneg _ _)) k F
  refine (cutDistance_le_cutNorm _ W ⟨id, .id _⟩ φ).trans_eq ?_
  simp [graphonCutNorm]

-- The counting lemma, with the cut distance in place of the cut norm.
private lemma abs_density_sub_le {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hW : IsGraphon W) :
    |graphonHomDensity F U - graphonHomDensity F W| ≤ F.edgeFinset.card * cutDistance U W := by
  rw [cutDistance, Real.mul_iInf_of_nonneg (Nat.cast_nonneg _)]
  refine le_ciInf fun p => ?_
  rw [← density_comp F hU p.1, ← density_comp F hW p.2]
  exact abs_graphonHomDensity_sub_le F (isGraphon_comp hU p.1) (isGraphon_comp hW p.2)

private lemma tendsto_density {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ} (hW : ∀ n, IsGraphon (W n))
    (hW' : IsGraphon W') (h : Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0))
    {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F W')) := by
  refine tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm (fun n => abs_density_sub_le F (hW n) hW') ?_)
  simpa using h.const_mul (F.edgeFinset.card : ℝ)

/-! ### Cuts of a rearranged kernel -/

private lemma integrable_graphon {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasure ρ] : Integrable (fun z => W z.1 z.2) ρ :=
  .of_bound hW.1.aestronglyMeasurable 1 (ae_of_all _ fun z =>
    abs_le.2 ⟨by linarith [(hW.2.2 z.1 z.2).1], (hW.2.2 z.1 z.2).2⟩)

-- Against a measure below the uniform one, a function integrates to at most its positive part.
private lemma integral_le_setIntegral_nonneg {μ : Measure ℝ} (hμ : μ ≤ unitMeasure) {g : ℝ → ℝ}
    (hg : StronglyMeasurable g) (hi : Integrable g unitMeasure) :
    ∫ x, g x ∂μ ≤ ∫ x in {x | 0 ≤ g x}, g x ∂unitMeasure := by
  have h := setIntegral_le_nonneg .univ hg (hi.mono_measure hμ)
  rw [Measure.restrict_univ] at h
  exact h.trans (integral_mono_measure (Measure.restrict_mono_measure hμ _)
    (ae_restrict_of_forall_mem (stronglyMeasurable_const.measurableSet_le hg) fun _ hx => hx)
    hi.integrableOn)

-- Each marginal gives way to the uniform measure on the set where the partial integral of `D`
-- against the other one is nonnegative.
private lemma exists_integral_prod_le {D : ℝ × ℝ → ℝ} (hD : Measurable D)
    (hi : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ], Integrable D ρ) {μ ν : Measure ℝ}
    (hμ : μ ≤ unitMeasure) (hν : ν ≤ unitMeasure) :
    ∃ q : CutPair, ∫ z, D z ∂μ.prod ν ≤ ∫ z in q.1.1 ×ˢ q.1.2, D z := by
  have := isFiniteMeasure_of_le _ hμ
  have := isFiniteMeasure_of_le _ hν
  let S : Set ℝ := {x | 0 ≤ ∫ y, D (x, y) ∂ν}
  let T : Set ℝ := {y | 0 ≤ ∫ x in S, D (x, y) ∂unitMeasure}
  have h₁ : StronglyMeasurable fun x => ∫ y, D (x, y) ∂ν :=
    hD.stronglyMeasurable.integral_prod_right'
  have h₂ : StronglyMeasurable fun y => ∫ x in S, D (x, y) ∂unitMeasure :=
    hD.stronglyMeasurable.integral_prod_left'
  have hS : MeasurableSet S := stronglyMeasurable_const.measurableSet_le h₁
  have hT : MeasurableSet T := stronglyMeasurable_const.measurableSet_le h₂
  refine ⟨⟨(S ∩ Icc 0 1, T ∩ Icc 0 1), hS.inter measurableSet_Icc, hT.inter measurableSet_Icc,
    inter_subset_right, inter_subset_right⟩, ?_⟩
  calc ∫ z, D z ∂μ.prod ν = ∫ x, ∫ y, D (x, y) ∂ν ∂μ := integral_prod _ (hi _)
    _ ≤ ∫ x in S, ∫ y, D (x, y) ∂ν ∂unitMeasure :=
        integral_le_setIntegral_nonneg hμ h₁ (hi _).integral_prod_left
    _ = ∫ y, ∫ x in S, D (x, y) ∂unitMeasure ∂ν := by
        rw [← integral_prod _ (hi _), integral_prod_symm _ (hi _)]
    _ ≤ ∫ y in T, ∫ x in S, D (x, y) ∂unitMeasure ∂unitMeasure :=
        integral_le_setIntegral_nonneg hν h₂ (hi _).integral_prod_right
    _ = _ := by
        rw [← integral_prod_symm _ (hi _), unitMeasure, Measure.restrict_restrict hS,
          Measure.restrict_restrict hT, Measure.prod_restrict, Measure.volume_eq_prod]

-- Both marginals of a rearranged cut are pushed forward below the uniform measure.
private lemma abs_setIntegral_comp_le {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hW : IsGraphon W)
    (φ : UnitIntervalMP) (q : CutPair) :
    |∫ z in q.1.1 ×ˢ q.1.2, (U (φ.1 z.1) (φ.1 z.2) - W (φ.1 z.1) (φ.1 z.2))| ≤
      graphonCutNorm fun x y => U x y - W x y := by
  let D (z : ℝ × ℝ) := U z.1 z.2 - W z.1 z.2
  have hD : Measurable D := hU.1.sub hW.1
  have hi (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] : Integrable D ρ :=
    (integrable_graphon hU ρ).sub (integrable_graphon hW ρ)
  have hφ := φ.2.measurable
  have hle {S : Set ℝ} (hS : S ⊆ Icc 0 1) : (volume.restrict S).map φ.1 ≤ unitMeasure :=
    (Measure.map_mono (Measure.restrict_mono hS le_rfl) hφ).trans_eq φ.2.map_eq
  have hmap : ∫ z in q.1.1 ×ˢ q.1.2, D (φ.1 z.1, φ.1 z.2) =
      ∫ z, D z ∂((volume.restrict q.1.1).map φ.1).prod ((volume.restrict q.1.2).map φ.1) := by
    rw [Measure.map_prod_map _ _ hφ hφ, integral_map (hφ.prodMap hφ).aemeasurable
      hD.aestronglyMeasurable, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hcut (r : CutPair) : |∫ z in r.1.1 ×ˢ r.1.2, D z| ≤ graphonCutNorm fun x y => D (x, y) :=
    le_ciSup (f := fun r : CutPair => |∫ z in r.1.1 ×ˢ r.1.2, D z|)
      ⟨_, by rintro _ ⟨r, rfl⟩; exact abs_setIntegral_le_integral_abs (hi _) r⟩ r
  obtain ⟨r, hr⟩ := exists_integral_prod_le hD hi (hle q.2.2.2.1) (hle q.2.2.2.2)
  obtain ⟨s, hs⟩ := exists_integral_prod_le hD.neg (fun ρ _ => (hi ρ).neg) (hle q.2.2.2.1)
    (hle q.2.2.2.2)
  simp only [Pi.neg_apply, integral_neg] at hs
  change |∫ z in q.1.1 ×ˢ q.1.2, D (φ.1 z.1, φ.1 z.2)| ≤ _
  rw [hmap]
  exact abs_le'.2 ⟨hr.trans ((le_abs_self _).trans (hcut r)),
    hs.trans ((neg_le_abs _).trans (hcut s))⟩

/-! ### The triangle inequality for the cut distance -/

-- Glue the graphs of `φ` and `ψ` along their common uniform marginal, and read the glued law from
-- one uniform variable.
private lemma exists_comp_ae_eq {φ ψ : ℝ → ℝ} (hφ : MeasurePreserving φ unitMeasure unitMeasure)
    (hψ : MeasurePreserving ψ unitMeasure unitMeasure) :
    ∃ α β : UnitIntervalMP, ∀ᵐ t ∂unitMeasure, φ (α.1 t) = ψ (β.1 t) := by
  have hφm := hφ.measurable
  have hψm := hψ.measurable
  have h₁ : Measurable fun x => (x, φ x) := by fun_prop
  have h₂ : Measurable fun y => (ψ y, y) := by fun_prop
  have h₃ : Measurable fun z : (ℝ × ℝ) × ℝ => (z.1.2, z.2) := by fun_prop
  have hprob : IsProbabilityMeasure (unitMeasure.map fun x => (x, φ x)) :=
    (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).2 inferInstance
  obtain ⟨π, hπ, hπ₁, hπ₂⟩ := exists_gluing (unitMeasure.map fun x => (x, φ x))
    (unitMeasure.map fun y => (ψ y, y)) (by
      rw [Measure.map_map measurable_snd h₁, Measure.map_map measurable_fst h₂]
      exact hφ.map_eq.trans hψ.map_eq.symm)
  have hα : MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => z.1.1) π unitMeasure := by
    have h := congrArg (Measure.map Prod.fst) hπ₁
    rw [Measure.map_map measurable_fst measurable_fst, Measure.map_map measurable_fst h₁] at h
    exact ⟨by fun_prop, h.trans Measure.map_id⟩
  have hβ : MeasurePreserving Prod.snd π unitMeasure := by
    have h := congrArg (Measure.map Prod.snd) hπ₂
    rw [Measure.map_map measurable_snd h₃, Measure.map_map measurable_snd h₂] at h
    exact ⟨measurable_snd, h.trans Measure.map_id⟩
  have hae₁ : ∀ᵐ z ∂π, z.1.2 = φ z.1.1 := by
    refine ae_of_ae_map (p := fun w : ℝ × ℝ => w.2 = φ w.1) measurable_fst.aemeasurable ?_
    rw [hπ₁, ae_map_iff h₁.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact ae_of_all _ fun _ => rfl
  have hae₂ : ∀ᵐ z ∂π, z.1.2 = ψ z.2 := by
    refine ae_of_ae_map (p := fun w : ℝ × ℝ => w.1 = ψ w.2) h₃.aemeasurable ?_
    rw [hπ₂, ae_map_iff h₂.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact ae_of_all _ fun _ => rfl
  obtain ⟨f, hf, hfπ⟩ := π.exists_measurable_map_eq
  have hg : MeasurePreserving (fun t => f (projIcc 0 1 zero_le_one t)) unitMeasure π := by
    refine (⟨hf, hfπ⟩ : MeasurePreserving f volume π).comp ⟨continuous_projIcc.measurable, ?_⟩
    rw [unitMeasure, ← unitInterval.measurePreserving_coe.map_eq,
      Measure.map_map continuous_projIcc.measurable measurable_subtype_coe]
    exact (congrArg (Measure.map · volume) (funext fun t => projIcc_val _ t)).trans Measure.map_id
  exact ⟨⟨_, hα.comp hg⟩, ⟨_, hβ.comp hg⟩, hg.quasiMeasurePreserving.ae
    (hae₁.mp (hae₂.mono fun _ h₂ h₁ => h₁.symm.trans h₂))⟩

private lemma cutDistance_triangle {U V W : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hV : IsGraphon V)
    (hW : IsGraphon W) : cutDistance U W ≤ cutDistance U V + cutDistance V W := by
  refine le_ciInf_add_ciInf fun p q => ?_
  obtain ⟨α, β, hαβ⟩ := exists_comp_ae_eq p.2.2 q.1.2
  have hne : Nonempty CutPair := ⟨⟨(∅, ∅), .empty, .empty, empty_subset _, empty_subset _⟩⟩
  refine (cutDistance_le_cutNorm U W ⟨_, p.1.2.comp α.2⟩ ⟨_, q.2.2.comp β.2⟩).trans
    (ciSup_le fun s => ?_)
  have hle : volume.restrict (s.1.1 ×ˢ s.1.2) ≤ unitMeasure.prod unitMeasure := by
    rw [unitI_prod_eq]
    exact Measure.restrict_mono (prod_mono s.2.2.2.1 s.2.2.2.2) le_rfl
  have hfin := isFiniteMeasure_of_le _ hle
  have hi {K : ℝ → ℝ → ℝ} (hK : IsGraphon K) (φ ψ : UnitIntervalMP) :
      Integrable (fun z : ℝ × ℝ => K (φ.1 (ψ.1 z.1)) (φ.1 (ψ.1 z.2)))
        (volume.restrict (s.1.1 ×ˢ s.1.2)) :=
    integrable_graphon (isGraphon_comp (isGraphon_comp hK φ) ψ) _
  -- On `[0, 1]²` the two rearrangements of `V` agree almost everywhere.
  have hV' : ∫ z in s.1.1 ×ˢ s.1.2, V (p.2.1 (α.1 z.1)) (p.2.1 (α.1 z.2)) =
      ∫ z in s.1.1 ×ˢ s.1.2, V (q.1.1 (β.1 z.1)) (q.1.1 (β.1 z.2)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mono hle (Measure.quasiMeasurePreserving_fst.ae hαβ),
      ae_mono hle (Measure.quasiMeasurePreserving_snd.ae hαβ)] with z h₁ h₂
    rw [h₁, h₂]
  have hUV := abs_setIntegral_comp_le (isGraphon_comp hU p.1) (isGraphon_comp hV p.2) α s
  have hVW := abs_setIntegral_comp_le (isGraphon_comp hV q.1) (isGraphon_comp hW q.2) β s
  rw [integral_sub (hi hU p.1 α) (hi hV p.2 α), hV'] at hUV
  rw [integral_sub (hi hV q.1 β) (hi hW q.2 β)] at hVW
  exact (congrArg abs (integral_sub (hi hU p.1 α) (hi hW q.2 β))).trans_le
    ((abs_sub_le _ _ _).trans (add_le_add hUV hVW))

/-- **Left convergence is cut-distance convergence.** For graphons `Wₙ, W` with values in `[0, 1]`,
`t(F, Wₙ) → t(F, W)` for every simple graph `F` if and only if `δ_□(Wₙ, W) → 0`
(Borgs–Chayes–Lovász–Sós–Vesztergombi, *Convergent sequences of dense graphs I* (2008),
Theorem 3.8, final statement, with `I = [0, 1]`). -/
public theorem tendsto_graphonHomDensity_iff_tendsto_cutDistance
    {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ} (hW : ∀ n, IsGraphon (W n)) (hW' : IsGraphon W') :
    (∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F W'))) ↔
    Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0) := by
  refine ⟨fun h => tendsto_of_subseq_tendsto fun ns hns => ?_,
    fun h _ F _ => tendsto_density hW hW' h F⟩
  -- A further subsequence converges in the cut distance to a graphon with the densities of `W'`.
  obtain ⟨ms, hms, U, hU, hlim⟩ := exists_subseq_tendsto_cutDistance _ fun n => hW (ns n)
  have h0 : cutDistance U W' = 0 := (cutDistance_eq_zero_iff hU hW').2 fun k F _ =>
    tendsto_nhds_unique (tendsto_density (fun n => hW (ns (ms n))) hU hlim F)
      ((h k F).comp (hns.comp hms.tendsto_atTop))
  refine ⟨ms, squeeze_zero (fun _ => cutDistance_nonneg _ _) (fun n => ?_) hlim⟩
  simpa [h0] using cutDistance_triangle (hW (ns (ms n))) hU hW'

end MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
