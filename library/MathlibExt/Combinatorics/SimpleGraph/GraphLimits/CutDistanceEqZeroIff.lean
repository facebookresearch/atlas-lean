/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonCounting
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.IntervalGrid
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Zero cut distance and homomorphism densities

Two measurable symmetric kernels with values in `[0, 1]` have cut distance zero exactly when
all finite simple graphs have the same homomorphism densities in the two kernels.

## References

* [C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós and K. Vesztergombi, *Convergent sequences of
  dense graphs I: Subgraph frequencies, metric properties and testing*
  (Corollary 3.10)][borgs2008convergent].
-/

public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)

open IntervalGrid
open StatMech.Probability (unitMeasure)

-- Pullbacks on the unit interval act coordinatewise on the product integral.
private lemma density_pullback {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (φ : UnitIntervalMP) :
    graphonHomDensity F (fun x y => W (φ.1 x) (φ.1 y)) = graphonHomDensity F W := by
  let μ := unitMeasure
  let f (x : Fin k → ℝ) := ∏ i : Fin k, ∏ j : Fin k,
    if i < j ∧ F.Adj i j then W (x i) (x j) else 1
  have hf : Measurable f := by
    refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
    split_ifs
    · exact hW.1.comp (f := fun x : Fin k → ℝ => (x i, x j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    · exact measurable_const
  have hφ := measurePreserving_pi (fun _ : Fin k => μ) (fun _ : Fin k => μ) (fun _ => φ.2)
  simp only [graphonHomDensity, volume_pi, Measure.restrict_pi_pi]
  change (∫ x, f (fun i => φ.1 (x i)) ∂Measure.pi fun _ => μ) = ∫ x, f x ∂Measure.pi fun _ => μ
  rw [← integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable, hφ.map_eq]

private lemma density_eq_of_cutDistance_zero {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U)
    (hW : IsGraphon W) (h : cutDistance U W = 0) (k : ℕ) (F : SimpleGraph (Fin k))
    [DecidableRel F.Adj] : graphonHomDensity F U = graphonHomDensity F W := by
  let idMP : UnitIntervalMP := ⟨id, MeasurePreserving.id _⟩
  have hn : Nonempty UnitIntervalMP := ⟨idMP⟩
  have pull {K : ℝ → ℝ → ℝ} (hK : IsGraphon K) (φ : UnitIntervalMP) :
      IsGraphon (fun x y => K (φ.1 x) (φ.1 y)) :=
    ⟨hK.1.comp (f := Prod.map φ.1 φ.1) (φ.2.measurable.prodMap φ.2.measurable),
      fun _ _ => hK.2.1 _ _, fun _ _ => hK.2.2 _ _⟩
  have bound (p : UnitIntervalMP × UnitIntervalMP) :=
    abs_graphonHomDensity_sub_le F (pull hU p.1) (pull hW p.2)
  simp only [density_pullback F hU, density_pullback F hW] at bound
  refine sub_eq_zero.mp (abs_nonpos_iff.mp ?_)
  by_cases hc : F.edgeFinset.card = 0
  · simpa [hc] using bound (idMP, idMP)
  · have hc' : (0 : ℝ) < F.edgeFinset.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have hb : |graphonHomDensity F U - graphonHomDensity F W| / F.edgeFinset.card ≤
        cutDistance U W := le_ciInf fun p => (div_le_iff₀ hc').mpr
          (by simpa [mul_comm] using bound p)
    rwa [h, div_le_iff₀ hc', zero_mul] at hb

-- Edge masks use the strict upper triangle, with one entry per unordered edge.
private abbrev Pairs (k : ℕ) := Finset (Fin k × Fin k)

private noncomputable abbrev cube (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => unitMeasure

private noncomputable def factors {k : ℕ} (W : ℝ → ℝ → ℝ) (s : Pairs k) (x : Fin k → ℝ) : ℝ :=
  ∏ e ∈ s, W (x e.1) (x e.2)

private lemma integral_factors {k : ℕ} (s : Pairs k) (hs : ∀ e ∈ s, e.1 < e.2) (W : ℝ → ℝ → ℝ) :
    ∫ x, factors W s x ∂cube k = @graphonHomDensity k
      (SimpleGraph.fromRel fun i j => (i, j) ∈ s) (Classical.decRel _) W := by
  classical
  rw [graphonHomDensity, volume_pi, Measure.restrict_pi_pi]
  congr 1
  funext x
  have h (i j : Fin k) : (i < j ∧ (SimpleGraph.fromRel fun a b => (a, b) ∈ s).Adj i j) ↔
      (i, j) ∈ s := by
    simp only [SimpleGraph.fromRel_adj]
    constructor
    · exact fun ⟨hij, _, h⟩ => h.resolve_right fun h' => lt_asymm hij (hs _ h')
    · exact fun h => ⟨hs _ h, (hs _ h).ne, Or.inl h⟩
  simp_rw [h]
  rw [← Fintype.prod_prod_type' (fun i j : Fin k => if (i, j) ∈ s then W (x i) (x j) else 1)]
  simp [factors]

private lemma factors_integrable {k : ℕ} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (s : Pairs k) :
    Integrable (factors W s) (cube k) := by
  have hm : Measurable (factors W s) := Finset.measurable_prod _ fun e _ =>
    hW.1.comp (f := fun x : Fin k → ℝ => (x e.1, x e.2))
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine ae_of_all _ fun x => ?_
  have hlo := Finset.prod_nonneg (s := s) fun e _ => (hW.2.2 (x e.1) (x e.2)).1
  rw [Real.norm_eq_abs, factors, abs_of_nonneg hlo]
  exact Finset.prod_le_one₀ (fun e _ => (hW.2.2 _ _).1) (fun e _ => (hW.2.2 _ _).2)

private noncomputable def cylinderMass {k : ℕ} (W : ℝ → ℝ → ℝ) (s t : Pairs k) : ℝ :=
  ∫ x, factors W s x * factors (fun a b => 1 - W a b) t x ∂cube k

-- Expand every prescribed non-edge into the difference of two edge moments.
private lemma cylinderMass_eq_sum {k : ℕ} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (s t : Pairs k)
    (hd : Disjoint s t) :
    cylinderMass W s t = ∑ r ∈ t.powerset,
      (-1 : ℝ) ^ r.card * ∫ x, factors W (s ∪ r) x ∂cube k := by
  have expand (x : Fin k → ℝ) : factors W s x * factors (fun a b => 1 - W a b) t x =
      ∑ r ∈ t.powerset, (-1 : ℝ) ^ r.card * factors W (s ∪ r) x := by
    simp only [factors, Finset.prod_sub, Finset.prod_const_one, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.prod_union (hd.mono_right (Finset.mem_powerset.mp hr))]
    ring
  simp only [cylinderMass, expand]
  rw [integral_finsetSum _ fun r _ => (factors_integrable hW (s ∪ r)).const_mul _]
  simp only [integral_const_mul]

private lemma cylinderMass_eq_of_densities_eq {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U)
    (hW : IsGraphon W) {k : ℕ}
    (h : ∀ (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      graphonHomDensity F U = graphonHomDensity F W)
    (s t : Pairs k) (hs : ∀ e ∈ s, e.1 < e.2) (ht : ∀ e ∈ t, e.1 < e.2) (hd : Disjoint s t) :
    cylinderMass U s t = cylinderMass W s t := by
  classical
  rw [cylinderMass_eq_sum hU s t hd, cylinderMass_eq_sum hW s t hd]
  refine Finset.sum_congr rfl fun r hr => ?_
  have he (e) (hmem : e ∈ s ∪ r) : e.1 < e.2 :=
    (Finset.mem_union.mp hmem).elim (hs e) (fun her => ht e (Finset.mem_powerset.mp hr her))
  rw [integral_factors _ he, integral_factors _ he, h]

private noncomputable abbrev edgeMeasure (k : ℕ) : Measure ((Fin k × Fin k) → ℝ) :=
  Measure.pi fun _ => unitMeasure

private def allPairs (k : ℕ) : Pairs k := Finset.univ.filter fun e => e.1 < e.2

private noncomputable def sample {k : ℕ} (W : ℝ → ℝ → ℝ) (x : Fin k → ℝ)
    (r : (Fin k × Fin k) → ℝ) : Pairs k :=
  (allPairs k).filter fun e => r e < W (x e.1) (x e.2)

private lemma unitMeasure_Iio {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    unitMeasure (Iio p) = ENNReal.ofReal p := by
  rw [unitMeasure, Measure.restrict_apply measurableSet_Iio]
  have he : Iio p ∩ Icc (0 : ℝ) 1 = Ico 0 p := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    grind
  rw [he, Real.volume_Ico, sub_zero]

private def region {k : ℕ} (s : Pairs k) (w : Fin k × Fin k → ℝ) (e : Fin k × Fin k) : Set ℝ :=
  if e ∈ s then Iio (w e) else if e ∈ allPairs k then (Iio (w e))ᶜ else univ

private lemma sample_fiber {k : ℕ} (W : ℝ → ℝ → ℝ) (x : Fin k → ℝ) (s : Pairs k)
    (hs : s ⊆ allPairs k) :
    {r | sample W x r = s} = univ.pi (region s fun e => W (x e.1) (x e.2)) := by
  ext r
  simp only [Set.mem_ofPred_eq, sample, Finset.ext_iff, Finset.mem_filter, mem_univ_pi]
  apply forall_congr' fun e => ?_
  have hsub := @hs e
  by_cases he : e ∈ s <;> by_cases ha : e ∈ allPairs k <;> simp_all [region]

private lemma sample_fiber_mass {k : ℕ} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W)
    (x : Fin k → ℝ) (s : Pairs k) (hs : s ⊆ allPairs k) :
    (edgeMeasure k).real {r | sample W x r = s} =
      factors W s x * factors (fun a b => 1 - W a b) (allPairs k \ s) x := by
  rw [sample_fiber _ _ _ hs, measureReal_def, edgeMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  let w (e : Fin k × Fin k) := W (x e.1) (x e.2)
  have prob (e) : unitMeasure.real (Iio (w e)) = w e := by
    rw [measureReal_def, unitMeasure_Iio (hW.2.2 _ _), ENNReal.toReal_ofReal (hW.2.2 _ _).1]
  unfold factors
  rw [← Fintype.prod_ite_mem s, ← Fintype.prod_ite_mem (allPairs k \ s), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  change unitMeasure.real (region s w e) = _
  by_cases he : e ∈ s
  · simp [region, he, prob, w]
  · by_cases ha : e ∈ allPairs k
    · simp only [region, he, ha, ↓reduceIte, Finset.mem_sdiff, not_false_eq_true, and_self,
        one_mul, measureReal_compl measurableSet_Iio, prob, probReal_univ, w]
    · simp [region, he, ha]

private lemma measurable_sample {k : ℕ} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    Measurable (Function.uncurry (@sample k W)) := by
  refine measurable_finset_iff.mpr fun e => ?_
  simp only [Function.uncurry, sample, Finset.mem_filter]
  apply Measurable.and measurable_const
  apply Measurable.lt
  · exact (measurable_pi_apply e).comp measurable_snd
  · exact hW.1.comp (f := fun p : (Fin k → ℝ) × ((Fin k × Fin k) → ℝ) => (p.1 e.1, p.1 e.2))
      (((measurable_pi_apply _).comp measurable_fst).prodMk
        ((measurable_pi_apply _).comp measurable_fst))

private noncomputable def sampleLaw (k : ℕ) (W : ℝ → ℝ → ℝ) : Measure (Pairs k) :=
  ((cube k).prod (edgeMeasure k)).map (Function.uncurry (sample W))

private lemma sampleLaw_real_singleton {k : ℕ} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (s : Pairs k)
    (hs : s ⊆ allPairs k) : (sampleLaw k W).real {s} = cylinderMass W s (allPairs k \ s) := by
  rw [measureReal_def, sampleLaw,
    Measure.map_apply (measurable_sample hW) (measurableSet_singleton s),
    Measure.prod_apply (measurable_sample hW (measurableSet_singleton s)), ← integral_toReal]
  · exact integral_congr_ae (.of_forall fun x => sample_fiber_mass hW x s hs)
  · exact (measurable_measure_prodMk_left
      (measurable_sample hW (measurableSet_singleton s))).aemeasurable
  · exact .of_forall fun _ => measure_lt_top _ _

private lemma sampleLaw_eq_of_densities_eq {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U)
    (hW : IsGraphon W) (k : ℕ) (h : ∀ (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      graphonHomDensity F U = graphonHomDensity F W) : sampleLaw k U = sampleLaw k W := by
  have null_off {K : ℝ → ℝ → ℝ} (hK : IsGraphon K) (s : Pairs k) (hs : ¬s ⊆ allPairs k) :
      sampleLaw k K {s} = 0 := by
    rw [sampleLaw, Measure.map_apply (measurable_sample hK) (measurableSet_singleton s)]
    have hempty : Function.uncurry (@sample k K) ⁻¹' {s} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, r⟩ (he : sample K x r = s)
      exact hs (he ▸ Finset.filter_subset _ _)
    rw [hempty, measure_empty]
  apply Measure.ext_of_singleton
  intro s
  by_cases hs : s ⊆ allPairs k
  · have mass := cylinderMass_eq_of_densities_eq hU hW h s (allPairs k \ s)
      (fun e he => (Finset.mem_filter.mp (hs he)).2)
      (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) Finset.disjoint_sdiff
    have fin (K : ℝ → ℝ → ℝ) : IsFiniteMeasure (sampleLaw k K) :=
      inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa only [← measureReal_def, sampleLaw_real_singleton hU _ hs,
      sampleLaw_real_singleton hW _ hs] using mass
  · rw [null_off hU s hs, null_off hW s hs]

private noncomputable def step (n : ℕ) (s : Pairs (n + 1)) (x y : ℝ) : ℝ :=
  if (gridIdx n x, gridIdx n y) ∈ s ∨ (gridIdx n y, gridIdx n x) ∈ s then 1 else 0

private lemma step_isGraphon (n : ℕ) (s : Pairs (n + 1)) : IsGraphon (step n s) := by
  have hk := measurable_of_finite (fun p : Fin (n + 1) × Fin (n + 1) =>
    if p ∈ s ∨ p.swap ∈ s then (1 : ℝ) else 0)
  refine ⟨hk.comp ((measurable_gridIdx n).prodMap (measurable_gridIdx n)),
    fun x y => ?_, fun x y => ?_⟩
  · simp only [step, or_comm]
  · unfold step
    split_ifs <;> simp

private def good (n : ℕ) (U : ℝ → ℝ → ℝ) (η : ℝ) : Set (Pairs (n + 1)) :=
  {s | ∃ φ : UnitIntervalMP, ∀ q : CutPair,
    |(∫ z in q.1.1 ×ˢ q.1.2, U (φ.1 z.1) (φ.1 z.2)) - ∫ z in q.1.1 ×ˢ q.1.2, step n s z.1 z.2| ≤ η}

private lemma integrable_cut {K : ℝ → ℝ → ℝ} (hK : IsGraphon K) (φ : UnitIntervalMP)
    (q : CutPair) : IntegrableOn (fun z : ℝ × ℝ => K (φ.1 z.1) (φ.1 z.2)) (q.1.1 ×ˢ q.1.2) := by
  have hμ : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (q.1.1 ×ˢ q.1.2)) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono (prod_mono q.2.2.2.1 q.2.2.2.2))
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne
  refine Integrable.of_bound (hK.1.comp (f := Prod.map φ.1 φ.1)
    (φ.2.measurable.prodMap φ.2.measurable)).aestronglyMeasurable 1 (.of_forall fun z => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hK.2.2 _ _).1] using (hK.2.2 (φ.1 z.1) (φ.1 z.2)).2

private lemma cutDistance_le_of_good {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hW : IsGraphon W)
    {n : ℕ} {η : ℝ} {s : Pairs (n + 1)} (hu : s ∈ good n U η) (hw : s ∈ good n W η) :
    cutDistance U W ≤ η + η := by
  obtain ⟨φ, hφ⟩ := hu
  obtain ⟨ψ, hψ⟩ := hw
  have hn : Nonempty CutPair := ⟨⟨(∅, ∅), .empty, .empty, empty_subset _, empty_subset _⟩⟩
  have hl (f : ℝ → ℝ → ℝ) : 0 ≤ graphonCutNorm f := Real.iSup_nonneg fun _ => abs_nonneg _
  refine (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact hl _⟩ (φ, ψ)).trans (ciSup_le fun q => ?_)
  change |∫ z in q.1.1 ×ˢ q.1.2, U (φ.1 z.1) (φ.1 z.2) - W (ψ.1 z.1) (ψ.1 z.2)| ≤ _
  rw [integral_sub (integrable_cut hU φ q) (integrable_cut hW ψ q)]
  have hψ' := hψ q
  rw [abs_sub_comm] at hψ'
  exact (abs_sub_le _ _ _).trans (add_le_add (hφ q) hψ')

private def SamplingClose (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / 2 < (sampleLaw (n + 1) K).real (good n K η)

private lemma cutDistance_zero_of_samplingClose {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U)
    (hW : IsGraphon W) (hu : SamplingClose U) (hw : SamplingClose W)
    (h : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      graphonHomDensity F U = graphonHomDensity F W) : cutDistance U W = 0 := by
  have hn : Nonempty UnitIntervalMP := ⟨⟨id, MeasurePreserving.id _⟩⟩
  have h₀ : 0 ≤ cutDistance U W := le_ciInf fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  by_contra heq
  have hp := lt_of_le_of_ne h₀ (Ne.symm heq)
  let η := cutDistance U W / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨n, ha, hb⟩ := ((hu η hη).and (hw η hη)).exists
  rw [← sampleLaw_eq_of_densities_eq hU hW _ (h _)] at hb
  let μ := sampleLaw (n + 1) U
  change 1 / 2 < μ.real (good n U η) at ha
  change 1 / 2 < μ.real (good n W η) at hb
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sample hU).aemeasurable).mpr inferInstance
  have common : ((good n U η) ∩ (good n W η)).Nonempty := by
    by_contra hempty
    have hd : Disjoint (good n U η) (good n W η) := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hempty)
    have hle : μ.real ((good n U η) ∪ (good n W η)) ≤ 1 := measureReal_le_one
    rw [measureReal_union hd (Set.to_countable _).measurableSet] at hle
    linarith
  obtain ⟨s, hs, ht⟩ := common
  have hle := cutDistance_le_of_good hU hW hs ht
  dsimp only [η] at hle
  linarith

-- A two-sided bound for a sum of independent centered variables, one per coordinate.
private lemma tail_sum {ι : Type*} [Fintype ι] (X : ι → ℝ → ℝ) (hm : ∀ e, Measurable (X e))
    (hb : ∀ e t, X e t ∈ Icc (-1 : ℝ) 1) (hz : ∀ e, ∫ t, X e t ∂unitMeasure = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi fun _ : ι => unitMeasure).real {r | a ≤ |∑ e, X e (r e)|} ≤
      2 * Real.exp (-a ^ 2 / (2 * Fintype.card ι)) := by
  let μ := Measure.pi fun _ : ι => unitMeasure
  let S (r : ι → ℝ) := ∑ e, X e (r e)
  have h_i (e : ι) : HasSubgaussianMGF (fun r : ι → ℝ => X e (r e)) 1 μ := by
    have hmp := measurePreserving_eval (fun _ : ι => unitMeasure) e
    have hmean : (∫ r, X e (r e) ∂μ) = 0 := by
      rw [← integral_map (μ := μ) hmp.measurable.aemeasurable (hm e).aestronglyMeasurable,
        hmp.map_eq, hz]
    have hg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
      (X := fun r : ι → ℝ => X e (r e))
      ((hm e).comp (measurable_pi_apply e)).aemeasurable (.of_forall fun r => hb e (r e)) hmean
    norm_num at hg
    exact hg
  have hS : HasSubgaussianMGF S (Fintype.card ι) μ := by
    simpa [S] using HasSubgaussianMGF.sum_of_iIndepFun
      (iIndepFun_pi (μ := fun _ : ι => unitMeasure)
      (fun e => (hm e).aemeasurable)) (s := Finset.univ) (fun e _ => h_i e)
  have sub : {r | a ≤ |S r|} ⊆ {r | a ≤ S r} ∪ {r | a ≤ (-S) r} := by
    intro r hr
    simpa [le_abs, or_comm] using hr
  calc μ.real {r | a ≤ |S r|} ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
      have hp := hS.measure_ge_le ha
      have hn := hS.neg.measure_ge_le ha
      push_cast at hp hn
      linarith

private noncomputable def delta (p t : ℝ) : ℝ := (if t < p then 1 else 0) - p

private lemma integral_delta {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∫ t, delta p t ∂unitMeasure = 0 := by
  have hfun : delta p = fun t => (Iio p).indicator (1 : ℝ → ℝ) t - p := by
    funext t
    simp [delta, Set.indicator, mem_Iio]
  have hi : Integrable ((Iio p).indicator (1 : ℝ → ℝ)) unitMeasure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  rw [hfun, integral_sub hi (integrable_const p),
    integral_indicator_one measurableSet_Iio, measureReal_def, unitMeasure_Iio hp,
    ENNReal.toReal_ofReal hp.1]
  simp

private def rectPairs {k : ℕ} (q : Finset (Fin k) × Finset (Fin k)) : Pairs k :=
  (allPairs k).filter fun e => e.1 ∈ q.1 ∧ e.2 ∈ q.2

private lemma edge_noise {k : ℕ} (w : Fin k × Fin k → ℝ) (hw : ∀ e, w e ∈ Icc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a) :
    (edgeMeasure k).real {r | ∃ q, a ≤ |∑ e ∈ rectPairs q, delta (w e) (r e)|} ≤
      (4 : ℝ) ^ k * (2 * Real.exp (-a ^ 2 / (2 * (k:ℝ) ^ 2))) := by
  let E (q : Finset (Fin k) × Finset (Fin k)) :=
    {r : (Fin k × Fin k) → ℝ | a ≤ |∑ e ∈ rectPairs q, delta (w e) (r e)|}
  have hq (q) : (edgeMeasure k).real (E q) ≤ 2 * Real.exp (-a ^ 2 / (2 * (k:ℝ) ^ 2)) := by
    let X (e : Fin k × Fin k) (t : ℝ) := if e ∈ rectPairs q then delta (w e) t else 0
    have hm (e) : Measurable (X e) := by
      dsimp only [X]
      split_ifs
      · exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).sub
          measurable_const
      · exact measurable_const
    have hz (e) : ∫ t, X e t ∂unitMeasure = 0 := by
      by_cases he : e ∈ rectPairs q <;> simp [X, he, integral_delta (hw e)]
    have hb (e t) : X e t ∈ Icc (-1 : ℝ) 1 := by
      have hp := hw e
      unfold X delta
      split_ifs <;> constructor <;> linarith [hp.1, hp.2]
    simpa [E, X, Fintype.sum_ite_mem, sq] using tail_sum X hm hb hz ha
  calc _ = (edgeMeasure k).real (⋃ q, E q) := by congr 1; ext; simp [E]
    _ ≤ ∑ q, (edgeMeasure k).real (E q) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _q : Finset (Fin k) × Finset (Fin k), _ := Finset.sum_le_sum fun q _ => hq q
    _ = _ := by simp [Fintype.card_finset, ← mul_pow]

-- Equal grid cells partition `[0, 1)`; translations along a permutation preserve its measure.
private noncomputable abbrev denom (n : ℕ) : ℝ := ↑(n + 1 : ℕ)

private noncomputable def cell (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  Ico ((i : ℕ) / denom n) (((i : ℕ) + 1) / denom n)

private lemma mem_cell_pixel {n : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x ∈ cell n (gridIdx n x) := by
  have h0 := hx.1
  have h := Nat.floor_le (by positivity : 0 ≤ denom n * x)
  have h' := Nat.lt_floor_add_one (denom n * x)
  have hidx := gridIdx_of_mem_Ico n hx
  rw [← Nat.cast_add_one] at hidx
  simp only [cell, mem_Ico, hidx, div_le_iff₀ (by positivity : 0 < denom n),
    lt_div_iff₀ (by positivity : 0 < denom n)]
  constructor <;> linarith

private lemma cell_sub {n : ℕ} (i : Fin (n + 1)) : cell n i ⊆ Ico 0 1 := by
  rintro x ⟨hl, hr⟩
  refine ⟨le_trans (by positivity) hl, hr.trans_le ((div_le_one (by positivity)).mpr ?_)⟩
  exact_mod_cast i.isLt

private lemma pixel_of_mem_cell {n : ℕ} {i : Fin (n + 1)} {x : ℝ} (hx : x ∈ cell n i) :
    gridIdx n x = i := by
  apply Fin.ext
  rw [gridIdx_of_mem_Ico n (cell_sub _ hx), ← Nat.cast_add_one, Nat.floor_eq_iff]
  · have h := (div_le_iff₀ (by positivity : 0 < denom n)).mp hx.1
    have h' := (lt_div_iff₀ (by positivity : 0 < denom n)).mp hx.2
    constructor <;> linarith
  · exact mul_nonneg (by positivity) (cell_sub _ hx).1

private lemma pixel_mass (n : ℕ) (i : Fin (n + 1)) :
    unitMeasure.real (gridIdx n ⁻¹' {i}) = 1 / denom n := by
  have hs : gridIdx n ⁻¹' {i} ∩ Ico 0 1 = cell n i := by
    ext x
    constructor
    · rintro ⟨(h : gridIdx n x = i), hx⟩
      exact h ▸ mem_cell_pixel hx
    · intro hx
      exact ⟨pixel_of_mem_cell hx, cell_sub _ hx⟩
  rw [unitMeasure, ← Measure.restrict_congr_set Ico_ae_eq_Icc,
    measureReal_restrict_apply ((measurable_gridIdx n) (measurableSet_singleton i)), hs, cell,
    Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  ring

-- Counts at a finite mesh of thresholds control the displacement of every order statistic.
private noncomputable def countBelow {k : ℕ} (x : Fin k → ℝ) (p : ℝ) : ℝ :=
  ∑ i, if x i < p then 1 else 0

private lemma count_sort {k : ℕ} (x : Fin k → ℝ) (p : ℝ) (i : Fin k) :
    (p ≤ x (Tuple.sort x i) → countBelow x p ≤ i.val) ∧
    (x (Tuple.sort x i) < p → (i.val : ℝ) ≤ countBelow x p) := by
  classical
  let y := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have hc : countBelow x p = ((Finset.univ.filter fun l => y l < p).card : ℝ) := by
    rw [countBelow, ← Equiv.sum_comp (Tuple.sort x) (fun j => if x j < p then (1 : ℝ) else 0)]
    exact Finset.sum_boole _ _
  rw [hc, ← Fin.card_Iio i]
  constructor
  · intro hi
    exact_mod_cast Finset.card_le_card
      (show (Finset.univ.filter fun l => y l < p) ⊆ Finset.Iio i from
      fun j hj => Finset.mem_Iio.mpr (lt_of_not_ge fun hij =>
        (not_lt_of_ge (hi.trans (hy hij))) (Finset.mem_filter.mp hj).2))
  · intro hi
    exact_mod_cast Finset.card_le_card
      (show Finset.Iio i ⊆ Finset.univ.filter (fun l => y l < p) from
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (hy (Finset.mem_Iio.mp hj).le) hi⟩)

private lemma grid_quantile {n m : ℕ} {x : Fin (n + 1) → ℝ} (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1)
    {d : ℝ} (hmesh : ∀ j : Fin (m + 2), |countBelow x ((j : ℕ) / denom m) -
      denom n * ((j : ℕ) / denom m)| ≤ denom n * d) (v : Fin (n + 1)) :
    |x v - (((Tuple.sort x).symm v : ℕ) : ℝ) / denom n| ≤ 1 / denom m + d := by
  let i := (Tuple.sort x).symm v
  let j := gridIdx m (x v)
  have hcell := mem_cell_pixel (n := m) (hx v)
  change (j : ℕ) / denom m ≤ x v ∧ x v < ((j : ℕ) + 1) / denom m at hcell
  have h₀ := (abs_le.mp (hmesh j.castSucc)).1
  have h₁ := (abs_le.mp (hmesh j.succ)).2
  rw [show ((j.succ.val : ℝ)) = (j.val : ℝ) + 1 by simp] at h₁
  change -(denom n * d) ≤ countBelow x ((j : ℕ) / denom m) - denom n * ((j : ℕ) / denom m) at h₀
  have hlo := (count_sort x ((j : ℕ) / denom m) i).1 (by simpa [i] using hcell.1)
  have hhi := (count_sort x (((j : ℕ) + 1) / denom m) i).2 (by simpa [i] using hcell.2)
  have hnp : 0 < denom n := by positivity
  have h₃ : (j : ℕ) / denom m - d ≤ (i.val : ℝ) / denom n := by
    apply (le_div_iff₀ hnp).mpr
    linarith
  have h₄ : (i.val : ℝ) / denom n ≤ ((j : ℕ) + 1) / denom m + d := by
    apply (div_le_iff₀ hnp).mpr
    linarith
  rw [add_div] at hcell h₄
  change |x v - (i.val : ℝ) / denom n| ≤ _
  rw [abs_le]
  constructor <;> linarith [hcell.1, hcell.2]

private def badMesh (n m : ℕ) (d : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | ∃ j : Fin (m + 2), denom n * d ≤ |countBelow x ((j : ℕ) / denom m) -
    denom n * ((j : ℕ) / denom m)|}

private lemma prob_badMesh (n m : ℕ) {d : ℝ} (hd : 0 < d) :
    (cube (n + 1)).real (badMesh n m d) ≤
      (m + 2) * (2 * Real.exp (-(denom n * d) ^ 2 / (2 * denom n))) := by
  let A (j : Fin (m + 2)) :=
    {x : Fin (n + 1) → ℝ | denom n * d ≤ |countBelow x ((j : ℕ) / denom m) -
    denom n * ((j : ℕ) / denom m)|}
  have hj (j) : (cube (n + 1)).real (A j) ≤ 2 * Real.exp (-(denom n * d) ^ 2 / (2 * denom n)) := by
    let p := ((j : Fin (m + 2)) : ℕ) / denom m
    have hp : p ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [p]; positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
    have hm : Measurable (delta p) :=
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).sub measurable_const
    have hb (t : ℝ) : delta p t ∈ Icc (-1 : ℝ) 1 := by
      unfold delta
      split_ifs <;> constructor <;> linarith [hp.1, hp.2]
    simpa [A, countBelow, delta, Finset.sum_sub_distrib, p, denom] using
      tail_sum (ι := Fin (n + 1)) (fun _ => delta p) (fun _ => hm) (fun _ => hb)
        (fun _ => integral_delta hp) (a := denom n * d) (by positivity)
  calc _ = (cube (n + 1)).real (⋃ j, A j) := by congr 1; ext; simp [A, badMesh]
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ _ := (Finset.sum_le_sum fun j _ => hj j).trans_eq (by simp)

-- Approximate a graphon in mean by a uniformly continuous kernel with the same range.
private noncomputable abbrev squareMeasure : Measure (ℝ × ℝ) := unitMeasure.prod unitMeasure

private lemma bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hm : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

private lemma continuous_approx {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ × ℝ → ℝ, UniformContinuous g ∧ (∀ z, g z ∈ Icc (0 : ℝ) 1) ∧
      ∫ z, |W z.1 z.2 - g z| ∂squareMeasure ≤ a := by
  have hi : Integrable (Function.uncurry W) squareMeasure := bounded_integrable hW.1
    (fun z => by simpa [Function.uncurry, abs_of_nonneg (hW.2.2 _ _).1] using (hW.2.2 z.1 z.2).2)
  obtain ⟨g, hc, herr, hg, hgint⟩ := hi.exists_hasCompactSupport_integral_sub_le ha
  let u (p : ℝ × ℝ) := max 0 (min 1 (g p))
  have hcu : HasCompactSupport u := hc.comp_left (g := fun t : ℝ => max 0 (min 1 t)) (by norm_num)
  have huc : UniformContinuous u :=
    hcu.uniformContinuous_of_continuous (continuous_const.max (continuous_const.min hg))
  have hu (p) : u p ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨u, huc, hu,
    (integral_mono (g := fun z => ‖Function.uncurry W z - g z‖) ?_ ?_ ?_).trans herr⟩
  · exact bounded_integrable (hW.1.sub huc.continuous.measurable).abs (C := 1) (fun p => by
      rw [abs_abs, abs_le]; obtain ⟨hl, hr⟩ := hW.2.2 p.1 p.2; obtain ⟨hl', hr'⟩ := hu p
      constructor <;> linarith)
  · exact (hi.sub hgint).norm
  · intro p
    have hw := hW.2.2 p.1 p.2
    dsimp [u, Function.uncurry]
    simpa only [coe_projIcc, min_eq_right hw.2, max_eq_right hw.1] using
      (Set.abs_projIcc_sub_projIcc (c := W p.1 p.2) (d := g p) (a := 0) (b := 1) zero_le_one)

private noncomputable def empirical {k : ℕ} (f : ℝ × ℝ → ℝ) (x : Fin k → ℝ) :=
  (∑ i, ∑ j, f (x i, x j)) / (k : ℝ) ^ 2

private lemma eval_prod {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin k → ℝ => (x i, x j)) (cube k) squareMeasure := by
  have hind := iIndepFun_pi (X := fun _ : Fin k => (id : ℝ → ℝ)) (μ := fun _ => unitMeasure)
    (fun _ => aemeasurable_id)
  have h := (hind.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable
  refine ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _), ?_⟩
  simpa only [id_eq, (measurePreserving_eval (fun _ : Fin k => unitMeasure) i).map_eq,
    (measurePreserving_eval (fun _ : Fin k => unitMeasure) j).map_eq] using h

private lemma empirical_mean (n : ℕ) {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    ∫ x, empirical f x ∂cube (n + 1) ≤ (∫ z, f z ∂squareMeasure) + 1 / denom n := by
  let A := ∫ z, f z ∂squareMeasure
  have hA : 0 ≤ A := integral_nonneg fun z => (hb z).1
  have hi (i j : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ => f (x i, x j)) (cube (n + 1)) :=
    bounded_integrable (hm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
      (fun x => by simpa [abs_of_nonneg (hb _).1] using (hb (x i, x j)).2)
  have hterm (i j : Fin (n + 1)) :
      ∫ x, f (x i, x j) ∂cube (n + 1) ≤ A + (if i = j then 1 else 0) := by
    split_ifs with hij
    · have h := integral_mono (hi i j) (integrable_const (1 : ℝ)) (fun x => (hb (x i, x j)).2)
      simp at h
      linarith
    · have hmp := eval_prod hij
      rw [add_zero, ← integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable, hmp.map_eq]
  simp only [empirical, integral_div,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j)]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm i j))
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  simp [Finset.sum_add_distrib, A, denom]
  field_simp

-- A cut of a step function gives a weighted rectangle sum on the finite grid.
private lemma pixel_integral (n : ℕ) (a b : Measure ℝ) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∫ z, f (gridIdx n z.1) (gridIdx n z.2) ∂a.prod b = ∑ i, ∑ j,
      a.real (gridIdx n ⁻¹' {i}) * b.real (gridIdx n ⁻¹' {j}) * f i j := by
  change (∫ z, Function.uncurry f (Prod.map (gridIdx n) (gridIdx n) z) ∂a.prod b) = _
  rw [integral_comp_fintype ((measurable_gridIdx n).prodMap (measurable_gridIdx n))
    (Function.uncurry f),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have pre : Prod.map (gridIdx n) (gridIdx n) ⁻¹' {(i, j)} =
      (gridIdx n ⁻¹' {i}) ×ˢ (gridIdx n ⁻¹' {j}) := by ext z; simp [Prod.ext_iff]
  rw [pre, measureReal_prod_prod]
  rfl

private lemma pixel_empirical (n : ℕ) (f : ℝ × ℝ → ℝ) (x : Fin (n + 1) → ℝ) :
    ∫ z, f (x (gridIdx n z.1), x (gridIdx n z.2)) ∂squareMeasure = empirical f x := by
  rw [pixel_integral n unitMeasure unitMeasure (fun i j => f (x i, x j)), empirical]
  simp only [pixel_mass, div_eq_mul_inv, one_mul, Finset.sum_mul, ← inv_pow]
  apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma finite_weighted_cut {V : Type*} [Fintype V] (f : V → V → ℝ) (a b : V → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) {B : ℝ}
    (hc : ∀ S T : Finset V, |∑ i ∈ S, ∑ j ∈ T, f i j| ≤ B) :
    |∑ i, ∑ j, a i * b j * f i j| ≤ B := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  obtain ⟨S, -, hS⟩ := exists_abs_sum_mul_le Finset.univ a (fun i => ∑ j, b j * f i j) ha
  refine hS.trans ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  obtain ⟨T, -, hT⟩ := exists_abs_sum_mul_le Finset.univ b (fun j => ∑ i ∈ S, f i j) hb
  refine hT.trans ?_
  rw [Finset.sum_comm]
  exact hc _ _

private lemma pixel_cut (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℝ) {B : ℝ}
    (hc : ∀ S T : Finset (Fin (n + 1)), |∑ i ∈ S, ∑ j ∈ T, f i j| ≤ B) (q : CutPair) :
    |∫ z in q.1.1 ×ˢ q.1.2, f (gridIdx n z.1) (gridIdx n z.2)| ≤ B / (denom n) ^ 2 := by
  let a (s : Set ℝ) (i : Fin (n + 1)) := denom n * (volume.restrict s).real (gridIdx n ⁻¹' {i})
  have hf (s : Set ℝ) (hs : s ⊆ Icc 0 1) : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne
  have ha (s : Set ℝ) (hs : s ⊆ Icc 0 1) (i : Fin (n + 1)) : a s i ∈ Icc (0 : ℝ) 1 := by
    have hle : (volume.restrict s).real (gridIdx n ⁻¹' {i}) ≤ 1 / denom n := by
      rw [← pixel_mass n i]
      apply ENNReal.toReal_mono (measure_ne_top unitMeasure _)
      exact Measure.restrict_mono hs le_rfl _
    exact ⟨mul_nonneg (by positivity) measureReal_nonneg,
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp)⟩
  have hS := hf _ q.2.2.2.1
  have hT := hf _ q.2.2.2.2
  have h := finite_weighted_cut f _ _ (ha _ q.2.2.2.1) (ha _ q.2.2.2.2) hc
  simp only [a] at h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, pixel_integral, le_div_iff₀ (by positivity)]
  rw [← abs_of_nonneg (sq_nonneg (denom n)), ← abs_mul, Finset.sum_mul]
  convert h using 2
  apply Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

-- Symmetrizing the independent upper-triangular edge trials also removes the diagonal.
private def matrixEntry {k : ℕ} (s : Pairs k) (i j : Fin k) : ℝ :=
  if (i, j) ∈ s ∨ (j, i) ∈ s then 1 else 0

private def badNoise {k : ℕ} (W : ℝ → ℝ → ℝ) (a : ℝ) (x : Fin k → ℝ) : Set ((Fin k × Fin k) → ℝ) :=
  {r | ∃ q, a ≤ |∑ e ∈ rectPairs q, delta (W (x e.1) (x e.2)) (r e)|}

private lemma sample_matrix_cut {k : ℕ} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (x : Fin k → ℝ)
    {a : ℝ} {r : (Fin k × Fin k) → ℝ} (hr : r ∉ badNoise W a x) (S T : Finset (Fin k)) :
    |∑ i ∈ S, ∑ j ∈ T, (W (x i) (x j) - matrixEntry (sample W x r) i j)| ≤ a + a + k := by
  let u (i j : Fin k) := if i < j then delta (W (x i) (x j)) (r (i, j)) else 0
  have hb (A B : Finset (Fin k)) : |∑ i ∈ A, ∑ j ∈ B, u i j| ≤ a := by
    have h : |∑ e ∈ rectPairs (A, B), delta (W (x e.1) (x e.2)) (r e)| < a :=
      lt_of_not_ge fun ht => hr ⟨(A, B), ht⟩
    convert h.le using 2
    simp only [rectPairs, allPairs, Finset.filter_filter, Finset.sum_filter, Fintype.sum_prod_type]
    rw [← Fintype.sum_ite_mem A]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Fintype.sum_ite_mem B]
    by_cases hi : i ∈ A
    · simp only [hi, true_and, ite_true]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ B <;> simp [hj, u]
    · simp [hi]
  have hd : |∑ i ∈ S, ∑ j ∈ T, (if i = j then W (x i) (x j) else 0)| ≤ k := by
    simp only [Finset.sum_ite_eq]
    have h₀ i : 0 ≤ (if i ∈ T then W (x i) (x i) else 0) := by
      split_ifs <;> positivity [hW.2.2 (x i) (x i) |>.1]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => h₀ i))]
    calc
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        split_ifs <;> simp [(hW.2.2 _ _).2]
      _ ≤ k := by
        simpa using Nat.cast_le (α := ℝ).mpr (Finset.card_le_univ S)
  have point (i j) : W (x i) (x j) - matrixEntry (sample W x r) i j =
      (if i = j then W (x i) (x j) else 0) - u i j - u j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [matrixEntry, sample, allPairs, u, delta, hij, hij.ne, not_lt_of_gt hij]
    · simp [matrixEntry, sample, allPairs, u]
    · rw [hW.2.1 (x i) (x j)]
      simp [matrixEntry, sample, allPairs, u, delta, hji, hji.ne', not_lt_of_gt hji,
        hW.2.1 (x i) (x j)]
  simp_rw [point, Finset.sum_sub_distrib]
  have ht : |∑ i ∈ S, ∑ j ∈ T, u j i| ≤ a := by rw [Finset.sum_comm]; exact hb _ _
  have hs := hb S T
  rw [abs_le] at hd hs ht ⊢
  constructor <;> linarith [hd.1, hd.2, hs.1, hs.2, ht.1, ht.2]

-- Compare the true and sampled kernels in one coordinate system by relabeling the intervals.
private lemma dist_shuffle {n m : ℕ} {x : Fin (n + 1) → ℝ} (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1)
    {d : ℝ} (hm : x ∉ badMesh n m d) (t : ℝ) :
    dist (shuffle n (Tuple.sort x).symm t) (x (gridIdx n t)) ≤ 1 / denom n + 1 / denom m + d := by
  have hr := grid_quantile hx (d := d) (m := m)
    (fun j => le_of_lt (lt_of_not_ge fun h => hm ⟨j, h⟩)) (gridIdx n t)
  let u := Int.fract (denom n * t) / denom n
  have hu₀ : 0 ≤ u := div_nonneg (Int.fract_nonneg _) (by positivity)
  have hu₁ : u ≤ 1 / denom n := div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
  rw [Real.dist_eq, shuffle, ← Nat.cast_add_one, add_div, abs_le]
  rw [abs_le] at hr
  change 0 ≤ Int.fract (denom n * t) / denom n at hu₀
  dsimp only [u] at hu₁
  constructor <;> linarith [hr.1, hr.2]

private lemma abs_sub_unit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma good_of_sample {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) {g : ℝ × ℝ → ℝ}
    (hg : UniformContinuous g) (hg1 : ∀ z, g z ∈ Icc (0 : ℝ) 1) {n m : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1) {r : (Fin (n + 1) × Fin (n + 1)) → ℝ} {d a b c η : ℝ}
    (hc : ∫ z, |W z.1 z.2 - g z| ∂squareMeasure ≤ c)
    (hb : empirical (fun z => |W z.1 z.2 - g z|) x ≤ b) (hm : x ∉ badMesh n m d)
    (hgδ : ∀ u v : ℝ × ℝ, dist u v ≤ 1 / denom n + 1 / denom m + d → dist (g u) (g v) ≤ b)
    (hr : r ∉ badNoise W a x) (htotal : c + b + b + (a + a + denom n) / (denom n) ^ 2 ≤ η) :
    sample W x r ∈ good n W η := by
  let φ := shuffle n (Tuple.sort x).symm
  let τ (t : ℝ) := x (gridIdx n t)
  have hφ := measurePreserving_shuffle n (Tuple.sort x).symm
  have hτ : Measurable τ := (measurable_of_finite x).comp (measurable_gridIdx n)
  let K := Function.uncurry W
  let A := Prod.map φ φ
  let B := Prod.map τ τ
  let H := Function.uncurry (step n (sample W x r))
  have hA : MeasurePreserving A squareMeasure squareMeasure := hφ.prod hφ
  have hB : Measurable B := hτ.prodMap hτ
  have hi {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hf1 : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
      Integrable f squareMeasure := bounded_integrable (C := 1) hf
        (fun z => by simpa only [abs_of_nonneg (hf1 z).1] using (hf1 z).2)
  have i₀ := hi (hW.1.comp hA.measurable) (fun z => hW.2.2 (A z).1 (A z).2)
  have i₁ := hi (hg.continuous.measurable.comp hA.measurable) (fun z => hg1 (A z))
  have i₂ := hi (hg.continuous.measurable.comp hB) (fun z => hg1 (B z))
  have i₃ := hi (hW.1.comp hB) (fun z => hW.2.2 (B z).1 (B z).2)
  have i₄ := hi (step_isGraphon n (sample W x r)).1
    (fun z => (step_isGraphon n (sample W x r)).2.2 z.1 z.2)
  refine ⟨⟨φ, hφ⟩, fun q => ?_⟩
  let I (f : ℝ × ℝ → ℝ) := ∫ z in q.1.1 ×ˢ q.1.2, f z
  have sub {f g : ℝ × ℝ → ℝ} (hf : Integrable f squareMeasure) (hg : Integrable g squareMeasure) :
      I (f-g) = I f - I g := by
    rw [squareMeasure, unitI_prod_eq] at hf hg
    exact integral_sub (IntegrableOn.mono_set hf (prod_mono q.2.2.2.1 q.2.2.2.2))
      (IntegrableOn.mono_set hg (prod_mono q.2.2.2.1 q.2.2.2.2))
  have h₀ : |I (K ∘ A) - I (g ∘ A)| ≤ c := by
    rw [← sub i₀ i₁]
    refine (abs_setIntegral_le_integral_abs (i₀.sub i₁) q).trans ?_
    change (∫ z, (fun y => |K y - g y|) (A z) ∂squareMeasure) ≤ c
    have hf : Measurable (fun z => |K z - g z|) := (hW.1.sub hg.continuous.measurable).abs
    rw [← integral_map (μ := squareMeasure) hA.measurable.aemeasurable hf.aestronglyMeasurable,
      hA.map_eq]
    exact hc
  have h₁ : |I (g ∘ A) - I (g ∘ B)| ≤ b := by
    rw [← sub i₁ i₂]
    refine (abs_setIntegral_le_integral_abs (i₁.sub i₂) q).trans ?_
    calc _ ≤ ∫ _z, b ∂squareMeasure := integral_mono_ae (i₁.sub i₂).abs (integrable_const _) (by
          exact .of_forall fun z => hgδ (A z) (B z)
            (max_le (dist_shuffle hx hm z.1) (dist_shuffle hx hm z.2)))
      _ = _ := by simp
  have h₂ : |I (g ∘ B) - I (K ∘ B)| ≤ b := by
    rw [abs_sub_comm, ← sub i₃ i₂]
    refine (abs_setIntegral_le_integral_abs (i₃.sub i₂) q).trans ?_
    exact (pixel_empirical n (fun z => |K z - g z|) x).le.trans hb
  have h₃ : |I (K ∘ B) - I H| ≤ (a + a + denom n) / (denom n) ^ 2 := by
    rw [← sub i₃ i₄]
    exact pixel_cut n (fun i j => W (x i) (x j) - matrixEntry (sample W x r) i j)
      (sample_matrix_cut hW x hr) q
  change |I (K ∘ A) - I H| ≤ η
  rw [abs_le] at h₀ h₁ h₂ h₃ ⊢
  constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

-- The exponential tail for each cut dominates the number of cuts as the sample size grows.
private lemma badNoise_eventually {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (4 : ℝ) ^ (n + 1) *
      (2 * Real.exp (-(b * (denom n) ^ 2) ^ 2 / (2 * (denom n) ^ 2))) < 1 / 8 := by
  have ht : Tendsto denom atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n => 2 * Real.exp (-denom n)) atTop (𝓝 (0 : ℝ)) :=
    by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul 2
  filter_upwards [he.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8),
    ((ht.const_mul_atTop (sq_pos_of_pos hb)).eventually_ge_atTop (2 * (Real.log 4 + 1)))]
    with n hn hn'
  apply lt_of_le_of_lt _ hn
  have hD : 0 < denom n := by positivity
  have hex : (4 : ℝ) ^ (n + 1) = Real.exp (denom n * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have ha : -(b * (denom n) ^ 2) ^ 2 / (2 * (denom n) ^ 2) = -(b ^ 2 * (denom n) ^ 2) / 2 := by
    field_simp
  rw [hex, mul_left_comm, ← Real.exp_add, ha]
  gcongr
  have h := mul_le_mul_of_nonneg_right hn' hD.le
  nlinarith

private lemma badMesh_eventually (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (cube (n + 1)).real (badMesh n m d) < 1 / 8 := by
  have ht : Tendsto denom atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n => (m + 2 : ℝ) * (2 * Real.exp (-(d ^ 2 / 2 * denom n))))
      atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.const_mul_atTop (by positivity : 0 < d ^ 2 / 2))).const_mul 2).const_mul (m + 2 : ℝ))
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)] with n hn
  refine (prob_badMesh n m hd).trans_lt ?_
  have he : -(denom n * d) ^ 2 / (2 * denom n) = -(d ^ 2 / 2 * denom n) := by
    have hD : denom n ≠ 0 := by positivity
    field_simp
  simpa only [he] using hn

private lemma cube_in_interval (k : ℕ) : ∀ᵐ x ∂cube k, ∀ i, x i ∈ Ico (0 : ℝ) 1 := by
  have h : ∀ᵐ t ∂unitMeasure, t ∈ Ico (0 : ℝ) 1 := by
    rw [unitMeasure, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ico
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin k => unitMeasure) i).quasiMeasurePreserving.ae h

-- Condition on vertex positions before taking the upper bound for the independent edge noise.
private lemma prod_prob_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) (A : Set α) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, x ∉ A → ν.real (Prod.mk x ⁻¹' E) ≤ c) : (μ.prod ν).real E ≤ μ.real A + c := by
  let A' := toMeasurable μ A
  have hA' : MeasurableSet A' := measurableSet_toMeasurable _ _
  let f := E.indicator (1 : α × β → ℝ)
  have hi : Integrable f (μ.prod ν) := (integrable_const (1 : ℝ)).indicator hE
  have hi' : Integrable (A'.indicator (1 : α → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA'
  rw [← integral_indicator_one hE, integral_prod _ hi]
  calc _ ≤ ∫ x, A'.indicator (1 : α → ℝ) x + c ∂μ := integral_mono_ae hi.integral_prod_left
        (hi'.add (integrable_const c)) (by
          filter_upwards [h] with x hx
          change (∫ y, (Prod.mk x ⁻¹' E).indicator 1 y ∂ν) ≤ _
          rw [integral_indicator_one (hE.preimage measurable_prodMk_left)]
          by_cases hxa : x ∈ A'
          · simp only [indicator_of_mem hxa, Pi.one_apply]
            linarith [measureReal_le_one (μ := ν) (s := Prod.mk x ⁻¹' E)]
          · simp only [indicator_of_notMem hxa, zero_add]
            exact hx (fun hx => hxa (subset_toMeasurable _ _ hx)))
    _ = _ := by
      rw [integral_add hi' (integrable_const c), integral_indicator_one hA']
      simp [A', measureReal_def]

private lemma empirical_markov {n : ℕ} {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1) {b : ℝ} (hbpos : 0 < b)
    (h : (∫ z, f z ∂squareMeasure) + 1 / denom n < b / 8) :
    (cube (n + 1)).real {x | b ≤ empirical f x} < 1 / 8 := by
  have hi : Integrable (fun x : Fin (n + 1) → ℝ => empirical f x) (cube (n + 1)) := by
    apply Integrable.div_const
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      bounded_integrable (hm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
        (C := 1) (fun x => by simp only [abs_of_nonneg (hb _).1]; exact (hb (x i, x j)).2)
  have hp : ∀ x : Fin (n + 1) → ℝ, 0 ≤ empirical f x := fun x => div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hb _).1) (by positivity)
  have hh := (mul_meas_ge_le_integral_of_nonneg (.of_forall hp) hi b).trans_lt
    ((empirical_mean n hm hb).trans_lt h)
  exact (mul_lt_mul_iff_right₀ hbpos).mp (by linarith : b * _ < b * (1 / 8))

private lemma samplingClose {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) : SamplingClose W := by
  intro η hη
  let b := η / 8
  let c := b / 32
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨g, hg, hg1, happrox⟩ := continuous_approx hW hc
  let f (z : ℝ × ℝ) := |W z.1 z.2 - g z|
  have hf : Measurable f := (hW.1.sub hg.continuous.measurable).abs
  have hf1 (z : ℝ × ℝ) : f z ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_sub_unit (hW.2.2 _ _) (hg1 z)⟩
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hg b hb
  let d := δ / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hlim : Tendsto (fun n : ℕ => 1 / denom n) atTop (𝓝 (0 : ℝ)) := by
    simpa [denom] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hd).exists
  filter_upwards [badNoise_eventually hb, badMesh_eventually m hd, hlim.eventually_lt_const hc,
    hlim.eventually_lt_const hd] with n hn hmesh hnsize hngrid
  let k := n + 1
  let a := b * (denom n) ^ 2
  let A := badMesh n m d ∪ {x : Fin k → ℝ | b ≤ empirical f x}
  have hA : (cube k).real A ≤ 1 / 4 := by
    refine (measureReal_union_le _ _).trans ?_
    have he := empirical_markov (n := n) hf hf1 hb (by dsimp [f, c] at *; linarith)
    linarith
  let E := Function.uncurry (sample W) ⁻¹' (good n W η)ᶜ
  have hgood : MeasurableSet (good n W η) := (Set.to_countable _).measurableSet
  have hμ : IsProbabilityMeasure (sampleLaw k W) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sample hW).aemeasurable).mpr inferInstance
  have hE : MeasurableSet E := measurable_sample hW hgood.compl
  have hbad : ((cube k).prod (edgeMeasure k)).real E ≤ (cube k).real A + 1 / 8 := by
    apply prod_prob_le _ _ hE A (by norm_num)
    filter_upwards [cube_in_interval k] with x hx hxA
    refine (measureReal_mono (μ := edgeMeasure k) (s₂ := badNoise W a x) ?_).trans ?_
    · intro r hr
      by_contra hnoise
      apply hr
      apply good_of_sample hW hg hg1 hx happrox (b := b) (d := d)
        (m := m) (a := a) ?_ ?_ ?_ hnoise ?_
      · exact le_of_lt (lt_of_not_ge fun h => hxA (Or.inr h))
      · exact fun h => hxA (Or.inl h)
      · intro u v huv
        exact (hmod (lt_of_le_of_lt huv (by dsimp [d] at hm hngrid ⊢; linarith))).le
      · have hD : denom n ≠ 0 := by positivity
        have e : (a + a + denom n) / (denom n) ^ 2 = 2 * b + 1 / denom n := by
          dsimp [a]
          field_simp
          ring
        rw [e]
        dsimp [c, b] at hnsize ⊢
        linarith
    · exact (edge_noise (fun e => W (x e.1) (x e.2)) (fun e => hW.2.2 _ _)
      (a := a) (by dsimp [a]; positivity)).trans hn.le
  have hmass : (sampleLaw k W).real (good n W η)ᶜ = ((cube k).prod (edgeMeasure k)).real E := by
    rw [measureReal_def, sampleLaw, Measure.map_apply (measurable_sample hW) hgood.compl]; rfl
  rw [measureReal_compl hgood, probReal_univ] at hmass
  change 1 / 2 < (sampleLaw k W).real (good n W η)
  linarith

/-- **Uniqueness of the limit.** Two graphons with values in `[0, 1]` are at cut distance `0` if and
only if they have the same homomorphism density for every simple graph
(Borgs–Chayes–Lovász–Sós–Vesztergombi, *Convergent sequences of dense graphs I* (2008),
Corollary 3.10, for graphons in `W_[0,1]`). -/
public theorem cutDistance_eq_zero_iff {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U)
    (hW : IsGraphon W) :
    cutDistance U W = 0 ↔
      ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
        graphonHomDensity F U = graphonHomDensity F W := by
  constructor
  · intro h k F _
    exact density_eq_of_cutDistance_zero hU hW h k F
  · exact cutDistance_zero_of_samplingClose hU hW (samplingClose hU) (samplingClose hW)

end MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
