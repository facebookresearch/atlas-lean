/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Probability.DistributionalTransform
import MathlibExt.Probability.Quantile

/-!
# Sklar's theorem and coordinate reflections of copulas

A copula is represented by its probability law on the unit cube, with uniform coordinate
margins but no assumption of a density. The distributional transform constructs a copula for
any finite-dimensional joint law, including atomic ones. Marginal quantiles give the converse.

Reflecting any finite subset of coordinates yields another copula. Its lower-orthant CDF is an
alternating sum over subsets; its corresponding mixed-orthant probabilities are exactly the
original lower-orthant probabilities. Full reflection gives the survival copula. Finite mixtures
preserve uniform margins.

Sources: A. Onken, S. Grünewälder, M. H. J. Munk and K. Obermayer, PLoS Comput. Biol. 5 (2009),
e1000577, Methods, Theorems 1–2 and Text S1, <https://doi.org/10.1371/journal.pcbi.1000577>.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory Set Filter
open scoped unitInterval Topology ENNReal NNReal

/-- A copula law on a cube with coordinate index `ι` is a probability measure on `ι → [0,1]`
whose image under each coordinate projection is uniform (Lebesgue measure on `[0,1]`). For
finite `ι` its lower-orthant probabilities form the usual multivariate copula CDF.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Definition 1 and Text S1, Theorem 2,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
@[ext] structure CopulaLaw (ι : Type*) where
  law : Measure (ι → I)
  probability : IsProbabilityMeasure law
  uniform (i : ι) : MeasurePreserving (fun z : ι → I => z i) law volume

attribute [instance] CopulaLaw.probability

namespace CopulaLaw

variable {ι : Type*}

/-- For a copula law `C` and thresholds `u : ι → [0,1]`, take the real measure of the lower
orthant `Iic u` in the pointwise order. For countably many coordinates the orthant is measurable,
so this is the probability that every coordinate is at most its threshold.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Definition 1,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
noncomputable def cdf (C : CopulaLaw ι) (u : ι → I) : ℝ := C.law.real (Iic u)

private theorem measurable_lower [Countable ι] (u : ι → I) : MeasurableSet (Iic u) := by
  have h : Iic u = ⋂ i, (fun z : ι → I => z i) ⁻¹' Iic (u i) := by ext z; simp [Pi.le_def]
  rw [h]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Iic

/-- For any copula on a countable family of coordinates and any fixed threshold vector `a`,
almost surely every coordinate avoids its own threshold, since the margins are atomless.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Definition 1; the countable union
of null coordinate faces is derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem ae_forall_coord_ne [Countable ι] (C : CopulaLaw ι) (a : ι → I) :
    ∀ᵐ z ∂C.law, ∀ i, z i ≠ a i :=
  ae_all_iff.2 fun i => (C.uniform i).quasiMeasurePreserving.ae (volume.ae_ne (a i))

/-- Every finite-dimensional copula CDF is continuous on the entire closed cube, including its
faces, even if the joint law is singular. Only the one-dimensional margins must be uniform.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Definition 1; continuity is derived
here from the uniform margins, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem continuous_cdf [Finite ι] (C : CopulaLaw ι) : Continuous C.cdf := by
  classical
  let g (v : ι → I) := (Iic v).indicator (1 : (ι → I) → ℝ)
  have hg (v : ι → I) : ∫ z, g v z ∂C.law = C.cdf v := integral_indicator_one (measurable_lower v)
  refine continuous_iff_continuousAt.2 fun u => ?_
  change Tendsto (fun v => C.cdf v) (𝓝 u) (𝓝 (C.cdf u))
  simp_rw [← hg]
  apply tendsto_integral_filter_of_norm_le_const
  · exact .of_forall fun v => (measurable_const.indicator (measurable_lower v)).aestronglyMeasurable
  · refine ⟨1, .of_forall fun v => .of_forall fun z => ?_⟩
    by_cases h : z ∈ Iic v <;> simp [g, h]
  · filter_upwards [ae_forall_coord_ne C u] with z hz
    have he (i : ι) : ∀ᶠ v in 𝓝 u, z i ≤ v i ↔ z i ≤ u i := by
      rcases lt_or_gt_of_ne (hz i) with h | h
      · filter_upwards [(continuous_apply i).continuousAt.tendsto.eventually_const_lt h] with v hv
        simp [hv.le, h.le]
      · filter_upwards [(continuous_apply i).continuousAt.tendsto.eventually_lt_const h] with v hv
        simp [not_le_of_gt hv, not_le_of_gt h]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.2 he] with v hv
    have hh : z ∈ Iic v ↔ z ∈ Iic u := forall_congr' hv
    by_cases h : z ∈ Iic u
    · simp [g, h, hh.2 h]
    · simp [g, h, mt hh.1 h]

/-- For a real vector with probability law `μ`, the CDF level of coordinate `i` at `x` is the
probability of `(-∞,x]` under the image of `μ` by projection onto that coordinate. It belongs
to the closed unit interval, without any continuity assumption.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
noncomputable def marginalCDF (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (i : ι) (x : ℝ) : I :=
  ⟨(μ.map (fun z => z i)).real (Iic x), measureReal_nonneg, measureReal_le_one⟩

/-- A copula law `C` represents a real vector law `μ` of total mass one if, at every real
threshold vector `x`, the real measure of its lower orthant equals the copula CDF evaluated
at all the one-dimensional marginal CDF levels `Fᵢ(xᵢ)`. In finite dimension these orthants
are measurable, so the identity is the joint CDF factorization.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1 (Sklar),
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
def Represents (C : CopulaLaw ι) (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] : Prop :=
  ∀ x : ι → ℝ, μ.real (Iic x) = C.cdf (fun i => marginalCDF μ i (x i))

private noncomputable def rank (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (q : (ι → ℝ) × I) (i : ι) : I :=
  let m := μ.map (fun z => z i)
  ⟨MathlibExt.Probability.distribTransform m (q.1 i) q.2,
    add_nonneg measureReal_nonneg (mul_nonneg q.2.2.1 measureReal_nonneg),
    (MathlibExt.Probability.distribTransform_le_cdf _ _ q.2.2.2).trans
      (ProbabilityTheory.cdf_le_one _ _)⟩

private theorem measurable_rank (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (i : ι) :
    Measurable (fun q => rank μ q i) := by
  unfold rank
  apply Measurable.subtype_mk
  have h : Measurable (fun q : (ι → ℝ) × I => (q.1 i, (q.2 : ℝ))) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  exact (MathlibExt.Probability.measurable_distribTransform (μ.map (fun z => z i))).comp h

private theorem uniform_rank (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun q => rank μ q i) (μ.prod volume) volume := by
  refine ⟨measurable_rank μ i, unitInterval.measurableEmbedding_coe.map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe (measurable_rank μ i),
    unitInterval.measurePreserving_coe.map_eq]
  exact (MathlibExt.Probability.hasLaw_distribTransform (μ := μ)
    (measurable_pi_apply i).aemeasurable).map_eq

/-- **Sklar existence.** For any finite-dimensional real joint probability law `μ`, there is
a copula `C` such that `P(X ≤ x) = C(F₁(x₁), …, Fd(xd))` for every real threshold vector `x`.
The marginal CDFs may have atoms, flat intervals, or both; independence is not required.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1,
<https://doi.org/10.1371/journal.pcbi.1000577>; L. Rüschendorf, *On the distributional
transform, Sklar's theorem, and the empirical copula process* (2009), Proposition 2.1. -/
theorem sklar_exists [Finite ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] :
    ∃ C : CopulaLaw ι, C.Represents μ := by
  let P := μ.prod (volume : Measure I)
  have hm : Measurable (rank μ) := Measurable.of_eval (measurable_rank μ)
  let C : CopulaLaw ι := ⟨P.map (rank μ), inferInstance, fun i =>
    (uniform_rank μ i).map_of_comp (measurable_pi_apply i) hm⟩
  refine ⟨C, fun x => ?_⟩
  let v := fun i => marginalCDF μ i (x i)
  have havoid : ∀ᵐ q ∂P, ∀ i, rank μ q i ≠ v i := ae_all_iff.2 fun i =>
    (uniform_rank μ i).quasiMeasurePreserving.ae (volume.ae_ne (v i))
  calc μ.real (Iic x) = P.real ((Iic x) ×ˢ (univ : Set I)) := by simp [P, measureReal_prod_prod]
       _ = P.real (rank μ ⁻¹' Iic v) := by
         apply measureReal_congr
         filter_upwards [havoid] with q hq
         change (q.1 ≤ x ∧ q.2 ∈ (univ : Set I)) ↔ rank μ q ≤ v
         simp only [mem_univ, and_true, Pi.le_def]
         apply forall_congr' fun i => ?_
         let m := μ.map (fun z => z i)
         constructor
         · intro h
           change MathlibExt.Probability.distribTransform m (q.1 i) q.2 ≤ m.real (Iic (x i))
           rw [← ProbabilityTheory.cdf_eq_real]
           exact (MathlibExt.Probability.distribTransform_le_cdf _ _ q.2.2.2).trans
             (ProbabilityTheory.monotone_cdf _ h)
         · intro h
           by_contra! hlt
           apply hq i (le_antisymm h ?_)
           change m.real (Iic (x i)) ≤ m.real (Iio (q.1 i)) + (q.2 : ℝ) * m.real {q.1 i}
           exact (measureReal_mono (Iic_subset_Iio.2 hlt)).trans
             (le_add_of_nonneg_right (mul_nonneg q.2.2.1 measureReal_nonneg))
       _ = C.cdf v := (map_measureReal_apply hm (measurable_lower v)).symm

/-- **Sklar converse.** Given any finite-dimensional copula `C` and any collection of real
probability margins `mᵢ`, there is a joint probability law with exactly those margins whose
joint CDF is `C(F₁(x₁), …, Fd(xd))` at every threshold. The construction uses generalized
inverses and does not require the margins to be continuous or strictly increasing.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1, converse and the
inversion method immediately following it, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem sklar_converse [Finite ι] (C : CopulaLaw ι) (m : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (m i)] : ∃ μ : ProbabilityMeasure (ι → ℝ),
    (∀ i, (μ : Measure (ι → ℝ)).map (fun z => z i) = m i) ∧ C.Represents μ := by
  let Q (z : ι → I) (i : ι) := ProbabilityTheory.cdfQuantile (m i) (z i)
  have hm : Measurable Q := Measurable.of_eval fun i =>
    (ProbabilityTheory.measurable_cdfQuantile (m i)).comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hmap (i : ι) : (C.law.map Q).map (fun z => z i) = m i := by
    rw [Measure.map_map (measurable_pi_apply i) hm]
    change C.law.map (ProbabilityTheory.cdfQuantile (m i) ∘ (Subtype.val ∘ Function.eval i)) = _
    rw [← Measure.map_map (ProbabilityTheory.measurable_cdfQuantile (m i))
      (measurable_subtype_coe.comp (measurable_pi_apply i)),
      ← Measure.map_map measurable_subtype_coe (measurable_pi_apply i), (C.uniform i).map_eq,
      unitInterval.measurePreserving_coe.map_eq, ProbabilityTheory.map_cdfQuantile_restrict_Icc]
  refine ⟨⟨C.law.map Q, inferInstance⟩, hmap, fun x => ?_⟩
  change (C.law.map Q).real (Iic x) = _
  rw [map_measureReal_apply hm measurableSet_Iic, cdf]
  apply measureReal_congr
  filter_upwards [ae_forall_coord_ne C (fun _ => 0), ae_forall_coord_ne C (fun _ => 1)] with z h₀ h₁
  apply forall_congr' fun i => ?_
  have htop : z i < (1 : I) := lt_of_le_of_ne unitInterval.le_one' (h₁ i)
  have hI : (z i : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨unitInterval.pos_iff_ne_zero.2 (h₀ i), htop⟩
  change ProbabilityTheory.cdfQuantile (m i) (z i) ≤ x i ↔
    (z i : ℝ) ≤ ((C.law.map Q).map (fun z => z i)).real (Iic (x i))
  rw [ProbabilityTheory.cdfQuantile_le_iff _ hI, hmap, ProbabilityTheory.cdf_eq_real]

/-- Two copulas representing the same real joint probability law agree on the Cartesian
product of the marginal CDF ranges. No continuity or strict monotonicity of a margin is needed.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1, uniqueness on the
marginal ranges in finite dimension. The arbitrary-index implication from the two given
factorizations is derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem sklar_unique_on_ranges {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {C D : CopulaLaw ι} (hC : C.Represents μ) (hD : D.Represents μ) :
    EqOn C.cdf D.cdf (univ.pi (fun i => range (marginalCDF μ i))) := by
  intro u hu
  choose x hx using fun i => hu i (mem_univ i)
  have h : (fun i => marginalCDF μ i (x i)) = u := funext hx
  exact h ▸ (hC x).symm.trans (hD x)

/-- **Sklar uniqueness with continuous margins.** For a real joint probability law in finite
dimension, if each marginal CDF is continuous on the real line, any two representing copulas
have identical CDFs on the entire closed unit cube, including faces at zero and one. The
marginal CDFs need not be strictly increasing or attain their extreme levels at finite points.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem sklar_unique_of_continuous [Finite ι] {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    (hc : ∀ i, Continuous (ProbabilityTheory.cdf (μ.map (fun z => z i))))
    {C D : CopulaLaw ι} (hC : C.Represents μ) (hD : D.Represents μ) : C.cdf = D.cdf := by
  have hd (i : ι) : Dense (range (marginalCDF μ i)) := by
    have hI : Dense (Ioo (0 : I) 1) := by
      rw [dense_iff_closure_eq, closure_Ioo zero_ne_one, ← unitInterval.univ_eq_Icc]
    apply hI.mono
    intro u hu
    refine ⟨ProbabilityTheory.cdfQuantile (μ.map (fun z => z i)) u, Subtype.ext ?_⟩
    change (μ.map (fun z => z i)).real _ = (u : ℝ)
    rw [← ProbabilityTheory.cdf_eq_real]
    exact ProbabilityTheory.cdf_cdfQuantile_eq_of_continuous _ (hc i) ⟨hu.1, hu.2⟩
  have h := (sklar_unique_on_ranges hC hD).closure C.continuous_cdf D.continuous_cdf
  rw [(dense_pi univ (fun i _ => hd i)).closure_eq] at h
  exact funext fun u => h (mem_univ u)

/-- For a copula on countably many coordinates, bound every coordinate above by `hi`, and
impose a strict lower bound `lo` on a finite set `S`, so that
`loᵢ < zᵢ ≤ hiᵢ` on `S`. Assume `loᵢ ≤ hiᵢ` there. The slice probability is the alternating
sum over `T ⊆ S`, evaluating the CDF at `lo` on `T` and `hi` off `T`.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Text S1, inclusion–exclusion under a
restricted law; the general threshold-slice formula is derived here,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem measureReal_slice [Countable ι] [DecidableEq ι] (C : CopulaLaw ι) (S : Finset ι)
    (lo hi : ι → I) (hle : ∀ i ∈ S, lo i ≤ hi i) :
    C.law.real {z | z ≤ hi ∧ ∀ i ∈ S, lo i < z i} =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * C.cdf (fun i => if i ∈ T then lo i else hi i) := by
  classical
  let ν := C.law.restrict (Iic hi)
  let A (i : ι) := (fun z : ι → I => z i) ⁻¹' Iic (lo i)
  have hm (i : ι) : MeasurableSet (A i) := measurable_pi_apply i measurableSet_Iic
  have hU : MeasurableSet (⋃ i ∈ S, A i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have hcut : C.law.real {z | z ≤ hi ∧ ∀ i ∈ S, lo i < z i} = ν.real (⋃ i ∈ S, A i)ᶜ := by
    rw [show ν = C.law.restrict (Iic hi) from rfl, measureReal_restrict_apply hU.compl]
    congr 1
    ext z
    simp [A, and_comm]
  have hterm (T : Finset ι) (hT : T ∈ S.powerset) :
      ν.real (⋂ i ∈ T, A i) = C.cdf (fun i => if i ∈ T then lo i else hi i) := by
    rw [show ν = C.law.restrict (Iic hi) from rfl,
      measureReal_restrict_apply' (measurable_lower hi), cdf]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_Iic, A, Pi.le_def]
    constructor
    · rintro ⟨h₁, h₂⟩ i
      split_ifs with h
      · exact h₁ i h
      · exact h₂ i
    · intro h
      constructor
      · intro i hiT
        simpa [hiT] using h i
      · intro i
        by_cases hiT : i ∈ T
        · have hz : z i ≤ lo i := by simpa [hiT] using h i
          exact hz.trans (hle i (Finset.mem_powerset.1 hT hiT))
        · simpa [hiT] using h i
  rw [hcut, measureReal_compl hU,
    measureReal_biUnion_eq_sum_powerset (t := S) (s := A) (μ := ν) (fun i _ => hm i)]
  conv_rhs => rw [← Finset.sum_filter_not_add_sum_filter (s := S.powerset) (p := Finset.Nonempty)]
  have hem : S.powerset.filter (fun T => ¬ T.Nonempty) = {∅} := by
    ext T
    by_cases h : T = ∅ <;> simp [h]
  rw [hem]
  simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty,
    ↓reduceIte, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [ν, cdf]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [hterm T (Finset.mem_filter.1 hT).1, pow_succ]
    ring

/-- For a set `S` of coordinates, reflect the selected entries of a unit-cube vector as `1 - zᵢ`
and leave all the others fixed. This acts on the uniform inputs, not on observed counts.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 2 and Text S1,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
def reflect [DecidableEq ι] (S : Finset ι) (z : ι → I) (i : ι) : I :=
  if i ∈ S then unitInterval.symm (z i) else z i

/-- Coordinate reflection of a cube is measurable for every finite set of selected coordinates.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Text S1, coordinate reflection; measurability
derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem measurable_reflect [DecidableEq ι] (S : Finset ι) : Measurable (reflect S) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ S <;> simp only [reflect, h, ↓reduceIte]
  · exact unitInterval.measurable_symm.comp (measurable_pi_apply i)
  · exact measurable_pi_apply i

/-- The flashlight transform of a copula law and a finite set `S` is the pushforward under
coordinate reflection on `S`. It is again a copula law: on each selected coordinate `1-Uᵢ` is
uniform when `Uᵢ` is uniform. No assumption of independence is made.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 2, Eq. (1) and Text S1,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
noncomputable def flashlight [DecidableEq ι] (C : CopulaLaw ι) (S : Finset ι) : CopulaLaw ι where
  law := C.law.map (reflect S)
  probability := inferInstance
  uniform i := by
    apply MeasurePreserving.map_of_comp _ (measurable_pi_apply i) (measurable_reflect S)
    by_cases h : i ∈ S
    · simpa only [Function.comp_def, reflect, h, ↓reduceIte] using
        unitInterval.measurePreserving_symm.comp (C.uniform i)
    · simpa only [Function.comp_def, reflect, h, ↓reduceIte] using C.uniform i

/-- For a copula with countably many coordinates, finite subset `S` and point `u` in the cube, the
reflected CDF equals the sum over `T ⊆ S` with sign `(-1)^|T|`: evaluate the original CDF at
`1-uᵢ` on `T`, at one on `S` outside `T`, and at `uᵢ` off `S`. The uniform margins have no
atoms, so strict and weak reflected thresholds give the same probability.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 2, Eq. (1) and Text S1
in finite dimension; the countable-coordinate extension for a finite `S` is derived here,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem flashlight_cdf [Countable ι] [DecidableEq ι] (C : CopulaLaw ι) (S : Finset ι) (u : ι → I) :
    (C.flashlight S).cdf u = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
      C.cdf (fun i => if i ∈ T then unitInterval.symm (u i) else if i ∈ S then 1 else u i) := by
  let hi := fun i => if i ∈ S then (1 : I) else u i
  have hle : ∀ i ∈ S, unitInterval.symm (u i) ≤ hi i := by
    intro i h
    simpa only [hi, h, ↓reduceIte] using (unitInterval.le_one' (t := unitInterval.symm (u i)))
  rw [← measureReal_slice C S (fun i => unitInterval.symm (u i)) hi hle]
  change (C.law.map (reflect S)).real (Iic u) = _
  rw [map_measureReal_apply (measurable_reflect S) (measurable_lower u)]
  apply measureReal_congr
  filter_upwards [ae_forall_coord_ne C (fun i => unitInterval.symm (u i))] with z hz
  change (reflect S z ≤ u) ↔ (z ≤ hi ∧ ∀ i ∈ S, unitInterval.symm (u i) < z i)
  constructor
  · intro h
    constructor
    · intro i
      by_cases hiS : i ∈ S
      · simpa [hi, hiS] using (unitInterval.le_one' (t := z i))
      · simpa [hi, reflect, hiS] using h i
    · intro i hiS
      apply lt_of_le_of_ne _ (hz i).symm
      exact unitInterval.symm_le_comm.1 (by simpa [reflect, hiS] using h i)
  · rintro ⟨h, h'⟩ i
    by_cases hiS : i ∈ S
    · simpa [reflect, hiS, unitInterval.symm_le_comm] using (h' i hiS).le
    · simpa [reflect, hi, hiS] using h i

/-- Reflecting no coordinates leaves any copula law unchanged.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Fig. 3A and Theorem 2,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem flashlight_empty [DecidableEq ι] (C : CopulaLaw ι) : C.flashlight ∅ = C := by
  apply CopulaLaw.ext
  change C.law.map (reflect ∅) = C.law
  have h : reflect (∅ : Finset ι) = id := by funext z i; simp [reflect]
  rw [h, Measure.map_id]

/-- For any copula law and any finite set of coordinates `S`, reflecting `S` twice recovers the
entire original law, not just its marginal CDFs.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Text S1, coordinate reflection; the
involution of laws is derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem flashlight_involution [DecidableEq ι] (C : CopulaLaw ι) (S : Finset ι) :
    (C.flashlight S).flashlight S = C := by
  have hf : reflect S ∘ reflect S = id := by
    funext z i
    by_cases h : i ∈ S <;> simp [reflect, h]
  apply CopulaLaw.ext
  change (C.law.map (reflect S)).map (reflect S) = C.law
  rw [Measure.map_map (measurable_reflect S) (measurable_reflect S), hf, Measure.map_id]

/-- The mixed orthant at a vector of unit thresholds `u`, high on a finite set `S` and low
elsewhere, consists of the points `z` with `1-uᵢ ≤ zᵢ` for `i ∈ S` and `zᵢ ≤ uᵢ` otherwise.
Closed faces are used; for a finite family with uniform margins their boundaries have zero mass.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 2 and Fig. 3,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
def mixedOrthant [DecidableEq ι] (S : Finset ι) (u : ι → I) : Set (ι → I) :=
  univ.pi (fun i => if i ∈ S then Ici (unitInterval.symm (u i)) else Iic (u i))

/-- Given a copula with countably many coordinates, a finite reflection set `S` and a vector
`u` of unit thresholds, the reflected law's probability of the orthant high on `S` and low
elsewhere is exactly the original lower-orthant probability `C(u)`, including all endpoints.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 2 and Fig. 3;
the exact event identity and its countable extension are derived here,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem flashlight_mixedOrthant [Countable ι] [DecidableEq ι] (C : CopulaLaw ι)
    (S : Finset ι) (u : ι → I) : (C.flashlight S).law.real (mixedOrthant S u) = C.cdf u := by
  have hm : MeasurableSet (mixedOrthant S u) := MeasurableSet.univ_pi fun i => by
    by_cases h : i ∈ S <;> simp only [h, ↓reduceIte]
    · exact measurableSet_Ici
    · exact measurableSet_Iic
  change (C.law.map (reflect S)).real _ = C.law.real (Iic u)
  rw [map_measureReal_apply (measurable_reflect S) hm]
  congr 1
  ext z
  simp only [mem_preimage, mixedOrthant, Set.mem_pi, mem_univ, forall_true_left, mem_Iic, Pi.le_def]
  apply forall_congr' fun i => ?_
  by_cases h : i ∈ S <;> simp [reflect, h, unitInterval.symm_le_symm]

/-- With countably many uniform coordinates and any finite reflection set `S`, the limit of
the reflected mixed-orthant probability divided by `t` as `t ↓ 0` exists with value `a` iff
the same is true of the original lower-tail ratio. In the mixed orthant all coordinates of
`S` exceed or equal `1-t` and the remaining coordinates are at most `t`; no tail limit is assumed.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, discussion of Fig. 3 and Theorem 2;
the limit equivalence and countable extension are derived here,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem flashlight_mixed_tail_limit [Countable ι] [DecidableEq ι] (C : CopulaLaw ι)
    (S : Finset ι) (a : ℝ) :
    Tendsto (fun t : I => (C.flashlight S).law.real (mixedOrthant S (fun _ => t)) / (t : ℝ))
      (𝓝[>] 0) (𝓝 a) ↔ Tendsto (fun t : I => C.cdf (fun _ => t) / (t : ℝ)) (𝓝[>] 0) (𝓝 a) := by
  simp only [flashlight_mixedOrthant]

/-- The CDF after reflecting every coordinate is the probability of the upper orthant with
lower faces `1-uᵢ`, for any finite family of uniform coordinates and any cube point `u`.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 2 and the survival case
following Eq. (1), <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem survival_cdf [Fintype ι] [DecidableEq ι] (C : CopulaLaw ι) (u : ι → I) :
    (C.flashlight Finset.univ).cdf u = C.law.real (Ici (fun i => unitInterval.symm (u i))) := by
  change (C.law.map (reflect Finset.univ)).real (Iic u) = _
  rw [map_measureReal_apply (measurable_reflect _) (measurable_lower u)]
  congr 1
  ext z
  change (∀ i, reflect Finset.univ z i ≤ u i) ↔ ∀ i, unitInterval.symm (u i) ≤ z i
  simp only [reflect, Finset.mem_univ, ↓reduceIte, unitInterval.symm_le_comm]

/-- For a finite family of neurons and a copula `C`, full reflection exchanges the
lower and upper diagonal tail coefficients, in both directions. Each coefficient is specified
by the limit of the joint tail probability divided by `t` as `t` decreases to zero; no limit
is assumed to exist. When there is a coordinate, its uniform tail probability is exactly `t`.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Fig. 3 and Theorem 2; the two limit
equivalences are derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem survival_tail_limits [Fintype ι] [DecidableEq ι] (C : CopulaLaw ι) (a : ℝ) :
    (Tendsto (fun t : I => (C.flashlight Finset.univ).cdf (fun _ => t) / (t : ℝ))
        (𝓝[>] 0) (𝓝 a) ↔ Tendsto (fun t : I => C.law.real (Ici (fun _ => unitInterval.symm t)) /
          (t : ℝ)) (𝓝[>] 0) (𝓝 a)) ∧
    (Tendsto (fun t : I => (C.flashlight Finset.univ).law.real
        (Ici (fun _ => unitInterval.symm t)) / (t : ℝ)) (𝓝[>] 0) (𝓝 a) ↔
      Tendsto (fun t : I => C.cdf (fun _ => t) / (t : ℝ)) (𝓝[>] 0) (𝓝 a)) := by
  constructor
  · simp only [survival_cdf]
  · have h (t : I) := survival_cdf (C.flashlight Finset.univ) (fun _ => t)
    simp only [flashlight_involution] at h
    simp only [← h]

/-- For any bivariate copula law and unit thresholds `u₀,u₁`, its survival CDF is
`u₀ + u₁ - 1 + C(1-u₀,1-u₁)`. This formula includes all four edges of the square.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 2, Eq. (1), both coordinates
reflected; bivariate simplification derived here,
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem survival_cdf_pair (C : CopulaLaw Bool) (u : Bool → I) :
    (C.flashlight Finset.univ).cdf u = (u false : ℝ) + u true - 1 +
      C.cdf (fun i => unitInterval.symm (u i)) := by
  let v := fun i => unitInterval.symm (u i)
  let A (i : Bool) := (fun z : Bool → I => z i) ⁻¹' Iic (v i)
  have hm (i) : MeasurableSet (A i) := measurable_pi_apply i measurableSet_Iic
  have hA (i) : C.law.real (A i) = 1 - (u i : ℝ) := by
    change (C.law ((fun z => z i) ⁻¹' Iic (v i))).toReal = _
    exact (congrArg ENNReal.toReal ((C.uniform i).measure_preimage
      (measurableSet_Iic (a := v i)).nullMeasurableSet)).trans
      ((congrArg ENNReal.toReal (unitInterval.volume_Iic (v i))).trans
        (ENNReal.toReal_ofReal (v i).2.1))
  have hinter : A false ∩ A true = Iic v := by
    ext z
    exact ⟨fun ⟨h₀, h₁⟩ i => by cases i <;> assumption, fun h => ⟨h false, h true⟩⟩
  have hcomp : Ici v =ᵐ[C.law] (A false ∪ A true)ᶜ := by
    filter_upwards [ae_forall_coord_ne C v] with z hz
    change (∀ i, v i ≤ z i) ↔ ¬ (z false ≤ v false ∨ z true ≤ v true)
    constructor
    · intro h
      exact not_or.2 ⟨(lt_of_le_of_ne (h false) (hz false).symm).not_ge,
        (lt_of_le_of_ne (h true) (hz true).symm).not_ge⟩
    · intro h i
      cases i
      · exact le_of_not_ge (not_or.1 h).1
      · exact le_of_not_ge (not_or.1 h).2
  have h := measureReal_union_add_inter (μ := C.law) (s := A false) (hm true)
  rw [hinter, hA false, hA true] at h
  rw [survival_cdf, measureReal_congr hcomp, probReal_compl_eq_one_sub ((hm false).union (hm true))]
  change _ = _ + C.law.real (Iic v)
  linarith

/-- If a bivariate copula has the Clayton CDF of parameter `a > 0` on positive coordinates,
its full reflection has CDF `u+v-1+max((1-u)^(-a)+(1-v)^(-a)-1,0)^(-1/a)` for `u,v < 1`.
Restricting these two thresholds avoids raising zero to a negative power; the general survival
identity also determines the edges. The hypothesis identifies the family before reflection.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Table 1, Theorem 2 and Fig. 3D; substitution
in the bivariate survival formula derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem survival_clayton (C : CopulaLaw Bool) (a : Ioi (0 : ℝ))
    (hC : ∀ v : Bool → I, (∀ i, 0 < v i) → C.cdf v =
      (max (((v false : ℝ) ^ (-(a : ℝ))) + (v true : ℝ) ^ (-(a : ℝ)) - 1) 0) ^ (-1 / (a : ℝ)))
    (u : Bool → I) (hu : ∀ i, u i < 1) :
    (C.flashlight Finset.univ).cdf u = (u false : ℝ) + u true - 1 +
      (max ((1 - (u false : ℝ)) ^ (-(a : ℝ)) + (1 - (u true : ℝ)) ^ (-(a : ℝ)) - 1) 0) ^
        (-1 / (a : ℝ)) := by
  rw [survival_cdf_pair, hC _ (fun i => unitInterval.pos_iff_ne_zero.2
    (fun h => (hu i).ne (unitInterval.symm_eq_zero.1 h)))]
  simp only [unitInterval.coe_symm_eq]

/-- If a bivariate copula has the Gumbel–Hougaard CDF with parameter `a ≥ 1` on positive
coordinates, its full reflection at `u,v < 1` is `u+v-1` plus
`exp(-(( -log(1-u))^a + (-log(1-v))^a)^(1/a))`. The thresholds exclude the logarithm at zero;
the general survival identity determines the edges as well.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Table 1 and Theorem 2; substitution in the
bivariate survival formula derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem survival_gumbel (C : CopulaLaw Bool) (a : Ici (1 : ℝ))
    (hC : ∀ v : Bool → I, (∀ i, 0 < v i) → C.cdf v = Real.exp
      (-(((-Real.log (v false)) ^ (a : ℝ) + (-Real.log (v true)) ^ (a : ℝ)) ^ (1 / (a : ℝ)))))
    (u : Bool → I) (hu : ∀ i, u i < 1) :
    (C.flashlight Finset.univ).cdf u = (u false : ℝ) + u true - 1 +
      Real.exp (-(((-Real.log (1 - (u false : ℝ))) ^ (a : ℝ) +
        (-Real.log (1 - (u true : ℝ))) ^ (a : ℝ)) ^ (1 / (a : ℝ)))) := by
  rw [survival_cdf_pair, hC _ (fun i => unitInterval.pos_iff_ne_zero.2
    (fun h => (hu i).ne (unitInterval.symm_eq_zero.1 h)))]
  simp only [unitInterval.coe_symm_eq]

/-- A finite mixture of copula laws on the same cube is a copula law: the law is the sum
of the component measures scaled by nonnegative weights whose sum is one. The components may
have different dependence structures and may themselves be reflected copulas.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, finite mixtures following Eq. (1),
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
noncomputable def mixture {κ : Type*} [Fintype κ] (C : κ → CopulaLaw ι)
    (w : κ → ℝ≥0) (hw : ∑ k, w k = 1) : CopulaLaw ι where
  law := ∑ k, (w k : ℝ≥0∞) • (C k).law
  probability := ⟨by
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast hw⟩
  uniform i := by
    refine ⟨measurable_pi_apply i, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply (measurable_pi_apply i) hs]
    have h (k : κ) := ((C k).uniform i).measure_preimage hs.nullMeasurableSet
    have hw' : (∑ k, (w k : ℝ≥0∞)) = 1 := by exact_mod_cast hw
    simp only [sum_apply, smul_apply, smul_eq_mul, h, ← Finset.sum_mul, hw', one_mul]

/-- For a finite collection of copula laws, nonnegative weights summing to one, and any cube
point `u`, the real measure of its lower orthant is the weighted sum of the component
values there. For countably many coordinates these are probabilities of measurable events.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, finite mixtures following Eq. (1),
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem mixture_cdf {κ : Type*} [Fintype κ] (C : κ → CopulaLaw ι) (w : κ → ℝ≥0)
    (hw : ∑ k, w k = 1) (u : ι → I) :
    (mixture C w hw).cdf u = ∑ k, (w k : ℝ) * (C k).cdf u := by
  simp only [cdf, mixture, measureReal_def, sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
  simp

end CopulaLaw

end MathlibExt.Probability
