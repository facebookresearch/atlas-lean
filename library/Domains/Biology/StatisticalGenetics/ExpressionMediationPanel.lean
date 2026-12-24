/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ExpressionMediatedHeritability
public import Domains.Biology.StatisticalGenetics.LDScore
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Expression-mediated heritability on a genotype panel

Here the data are a matrix with standardized, uncorrelated columns and random effects.
The variance samples a row uniformly as well as sampling the effects. We do not assume
conditional genotype moments or separate integrability hypotheses on products of effects.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open MathlibExt.Biology.StatisticalGenetics.LDScore

namespace StatisticalGenetics.ExpressionMediation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [hμ : IsProbabilityMeasure μ]
    {N M G : ℕ}

-- Truncate a whole row of B on one common event. The diagonal moment lemma then
-- computes the truncated second moment without assuming that B times α is in L².
private lemma mediatedEffect_secondMoment {D : Finset (Fin G)} {b : MeasurableSpace Ω}
    {α : Fin G → Ω → ℝ} {a : ℝ} (hα : HasDiagonalCondMoments μ b D α (fun _ => a))
    {B : Fin M → Fin G → Ω → ℝ} (j : Fin M) (hB : ∀ i ∈ D, Measurable[b] (B j i))
    (hB₂ : ∀ i ∈ D, MemLp (B j i) 2 μ) :
    Integrable (fun ω => mediatedEffect D B α j ω ^ 2) μ ∧
      (∫ ω, mediatedEffect D B α j ω ^ 2 ∂μ) = ∑ i ∈ D, (∫ ω, B j i ω ^ 2 ∂μ) * a := by
  let s (k : ℕ) := ⋂ i ∈ D, {ω | ‖B j i ω‖ ≤ (k : ℝ)}
  have hs (k) : MeasurableSet[b] (s k) := D.measurableSet_biInter fun i hi =>
    measurableSet_le (hB i hi).norm measurable_const
  let : MeasurableSpace Ω := mΩ
  have hc : AECover μ atTop s := by
    refine ⟨ae_of_all _ fun ω => ?_, fun k => hα.le _ (hs k)⟩
    simp only [s, Set.mem_iInter, Set.mem_ofPred_eq, Finset.eventually_all]
    exact fun i _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  let w (k : ℕ) (i : Fin G) := (s k).indicator (B j i)
  have hw (k i) (hi : i ∈ D) : Measurable[b] (w k i) := (hB i hi).indicator (hs k)
  have hwα (k i) (hi : i ∈ D) : MemLp (w k i * α i) 2 μ := by
    refine (hα.memLp i hi).of_le_mul (c := k)
      (((hw k i hi).mono hα.le le_rfl).aestronglyMeasurable.mul
        (hα.memLp i hi).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Pi.mul_apply, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases h : ω ∈ s k
    · rw [show w k i ω = B j i ω from Set.indicator_of_mem h _]
      exact Set.mem_iInter₂.mp h i hi
    · simp [w, h]
  have he (k) : (s k).indicator (fun ω => mediatedEffect D B α j ω ^ 2) =
      fun ω => (∑ i ∈ D, w k i ω * α i ω) ^ 2 := by
    funext ω
    by_cases h : ω ∈ s k <;> simp [w, h, mediatedEffect]
  have hi (k) : IntegrableOn (fun ω => mediatedEffect D B α j ω ^ 2) (s k) μ := by
    rw [← integrable_indicator_iff (hc.measurableSet k), he]
    exact (memLp_finsetSum D (hwα k)).integrable_sq
  have ht : Tendsto (fun k => ∫ ω in s k, mediatedEffect D B α j ω ^ 2 ∂μ) atTop
      (𝓝 (∑ i ∈ D, (∫ ω, B j i ω ^ 2 ∂μ) * a)) := by
    refine (tendsto_finsetSum D (fun i hi =>
      (hc.integral_tendsto_of_countably_generated (hB₂ i hi).integrable_sq).mul_const a)).congr
      (fun k => ?_)
    rw [← integral_indicator (hc.measurableSet k), he,
      hα.integral_sq_sum_mul (fun i hi => (hw k i hi).aestronglyMeasurable) (hwα k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_indicator (hc.measurableSet k)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by by_cases h : ω ∈ s k <;> simp [w, h]
  have h := hc.integrable_of_integral_tendsto_of_nonneg_ae _ hi
    (ae_of_all _ fun _ => sq_nonneg _) ht
  exact ⟨h, tendsto_nhds_unique (hc.integral_tendsto_of_countably_generated h) ht⟩

private lemma panel_variance [hN : NeZero N] {X : Ω → Matrix (Fin N) (Fin M) ℝ}
    (hXm : ∀ n j, Measurable fun ω => X ω n j)
    (hX : ∀ᵐ ω ∂μ, IsStandardized (X ω) ∧ ∀ j k, j ≠ k → ldCorr (X ω) j k = 0)
    {w : Fin M → Ω → ℝ} (hw : ∀ j, MemLp (w j) 2 μ) :
    Var[fun z => ∑ j, w j z.1 * X z.1 z.2 j; μ.prod (uniformOn (Set.univ : Set (Fin N)))] =
      ∫ ω, ∑ j, w j ω ^ 2 ∂μ := by
  let ν := uniformOn (Set.univ : Set (Fin N))
  let f (z : Ω × Fin N) := ∑ j, w j z.1 * X z.1 z.2 j
  have hfm : AEStronglyMeasurable f (μ.prod ν) := by
    refine Finset.univ.aestronglyMeasurable_fun_sum fun j _ => ?_
    exact (hw j).aestronglyMeasurable.comp_fst.mul
      (measurable_from_prod_countable_left fun n => hXm n j).aestronglyMeasurable
  have avg (g : Fin N → ℝ) : (∫ n, g n ∂ν) = (∑ n, g n) / N := by
    simp [ν, uniformOn, ProbabilityTheory.cond, integral_smul_measure, div_eq_mul_inv, mul_comm]
  have hs : (fun ω => ∫ n, f (ω, n) ^ 2 ∂ν) =ᵐ[μ] fun ω => ∑ j, w j ω ^ 2 := by
    filter_upwards [hX] with ω h
    have gram (j k) : ldCorr (X ω) j k = if j = k then 1 else 0 := by
      split
      · subst k; exact h.1.ldCorr_self (NeZero.ne N) j
      · exact h.2 _ _ ‹_›
    rw [avg]
    simp only [f, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    calc
      _ = ∑ k, w j ω * w k ω * ldCorr (X ω) j k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ldCorr, ← mul_div_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun n _ => by ac_rfl
      _ = _ := by simp [gram]
  have hfi : MemLp f 2 (μ.prod ν) := by
    rw [memLp_two_iff_integrable_sq hfm, integrable_prod_iff (f := fun z => f z ^ 2) (hfm.pow 2)]
    refine ⟨ae_of_all _ fun _ => Integrable.of_finite, ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (integrable_finsetSum Finset.univ (fun j _ => (hw j).integrable_sq)).congr hs.symm
  have hzero : (∫ z, f z ∂μ.prod ν) = 0 := by
    rw [integral_prod _ (hfi.integrable one_le_two)]
    apply integral_eq_zero_of_ae
    filter_upwards [hX] with ω h
    rw [avg]
    simp only [f]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, fun j => (h.1 j).1]
  change Var[f; μ.prod ν] = _
  rw [variance_eq_integral hfm.aemeasurable, hzero]
  simp only [sub_zero]
  rw [integral_prod _ hfi.integrable_sq]
  exact integral_congr_ae hs

/-- **Expression-mediated heritability.** Take a random panel of `N > 0` individuals, `M` SNPs
and `G` genes under a probability law `μ`. Almost surely the measurable genotype matrix `X` has
centered, mutually uncorrelated columns of mean square one. The random trait `Xγ + XBα + ε`
is standardized on the panel. The square-integrable effects are the causal cis-eQTL effects
`B`, the gene expression effects `α` in the gene set `D`, and the non-mediated SNP effects `γ`.
The environmental terms `ε` and expression effects outside `D` need only be random variables.
On `D`, conditional on the entire matrix `B`, the raw second moments of `α` are `a` on the
diagonal and zero otherwise. The unconditional raw second moments of `γ` are `q` on the
diagonal and zero otherwise. Thus `a` and `q` represent the mean squared effects per gene in
`D` and per SNP, respectively, for nonempty index sets.

Sample a row uniformly in addition to drawing the panel. The variance `hm` mediated through
`D` equals the expected sum of squared mediated SNP effects, hence `|D| · a · H`, where `H`
averages the expected cis-heritabilities `∑ j, B j i ^ 2` over genes in `D`. Take `D` to be all
`G` genes, or apply the formula separately to each disjoint category with its own `a`.
The non-mediated variance `hn` is `M · q`. Trait standardization (`_hy`) puts both variances on
the heritability scale. The component identities do not use it or measurability of terms outside
those components (`_hε`, `_hother`). Column orthogonality makes the off-diagonal conditions on
`γ` redundant.

For each realized panel and assayed profile `BT`, let `c` be the mean over `D` of the squared
genetic correlations between causal and assayed expression scores across individuals. The
assayed allocation is `c · hm` and `hn + (1 - c) · hm`, respectively. This uses the Results
interpretation, not a correlation of squared effect profiles. The ordinary correlations require
positive score variances; a zero denominator contributes zero. An empty gene set has zero
averages and zero mediated component.

Source: [D. W. Yao, L. J. O'Connor, A. L. Price and A. Gusev, *Quantifying genetic effects on
disease mediated by assayed gene expression levels*, Nature Genetics 52 (2020) (author manuscript
PMC7276299, Results, “Definition of expression-mediated heritability”; Methods, “Definition of
h²med”, Eq. (1), and “Stratified MESC”)][yao2020quantifying]. The panel identities under the
explicit conditional cross-moment assumptions are derived here. -/
theorem heritability_decomposition [hN : NeZero N] {X : Ω → Matrix (Fin N) (Fin M) ℝ}
    {B : Fin M → Fin G → Ω → ℝ} {α : Fin G → Ω → ℝ} {γ : Fin M → Ω → ℝ}
    {ε : Fin N → Ω → ℝ} {D : Finset (Fin G)} {a q : ℝ}
    (hXm : ∀ n j, Measurable fun ω => X ω n j)
    (hX : ∀ᵐ ω ∂μ, IsStandardized (X ω) ∧ ∀ j k, j ≠ k → ldCorr (X ω) j k = 0)
    (_hε : ∀ n, AEMeasurable (ε n) μ)
    (_hother : ∀ i ∉ D, AEMeasurable (α i) μ)
    (_hy : ∀ᵐ ω ∂μ,
      let y := fun n => phenotype (fun j t => X t n j) γ B α (ε n) ω
      (∑ n, y n) = 0 ∧ (∑ n, y n ^ 2) = N)
    (hB₂ : ∀ j i, MemLp (B j i) 2 μ)
    (hα : HasDiagonalCondMoments μ (MeasurableSpace.comap (fun ω j i => B j i ω) inferInstance)
      D α (fun _ => a))
    (hγ₂ : ∀ j, MemLp (γ j) 2 μ)
    (hγ : ∀ j k, (∫ ω, γ j ω * γ k ω ∂μ) = if j = k then q else 0) :
    let ν := uniformOn (Set.univ : Set (Fin N))
    let x := fun j (z : Ω × Fin N) => X z.1 z.2 j
    let hm := causalMediatedHeritability (μ.prod ν) D x (fun j i z => B j i z.1)
      (fun i z => α i z.1)
    let hn := causalNonmediatedHeritability (μ.prod ν) x (fun j z => γ j z.1)
    hm = (∫ ω, ∑ j, mediatedEffect D B α j ω ^ 2 ∂μ) ∧
    hm = D.card * a * meanCisHeritability μ D B ∧ hn = M * q ∧
    ∀ (ω : Ω) (BT : Fin M → Fin G → ℝ),
      let c := meanSquaredGeneticCorrelation ν (fun j n => X ω n j) D (fun j i => B j i ω) BT
      assayedComponents c hm hn =
        (c * (D.card * a * meanCisHeritability μ D B),
          M * q + (1 - c) * (D.card * a * meanCisHeritability μ D B)) := by
  intro ν x hm hn
  have hB (j i) : Measurable[MeasurableSpace.comap (fun ω j i => B j i ω) inferInstance]
      (B j i) := by
    have hb : Measurable[MeasurableSpace.comap (fun ω j i => B j i ω) inferInstance]
        (fun ω j i => B j i ω) := measurable_iff_comap_le.mpr le_rfl
    exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hb)
  have hs (j) := mediatedEffect_secondMoment (B := B) hα j (fun i _ => hB j i)
    (fun i _ => hB₂ j i)
  have hw (j) : MemLp (mediatedEffect D B α j) 2 μ := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hs j).1
    exact D.aestronglyMeasurable_fun_sum fun i hi =>
      (hB₂ j i).aestronglyMeasurable.mul (hα.memLp i hi).aestronglyMeasurable
  have hm₁ : hm = ∫ ω, ∑ j, mediatedEffect D B α j ω ^ 2 ∂μ := by
    simpa only [hm, causalMediatedHeritability, x, ν, mediatedEffect] using
      panel_variance hXm hX hw
  have hm₂ : hm = D.card * a * meanCisHeritability μ D B := by
    rw [hm₁, integral_finsetSum Finset.univ (fun j _ => (hs j).1)]
    simp_rw [fun j => (hs j).2]
    rw [Finset.sum_comm]
    have hcis (i) : (∫ ω, cisHeritability B i ω ∂μ) = ∑ j, ∫ ω, B j i ω ^ 2 ∂μ :=
      integral_finsetSum Finset.univ (fun j _ => (hB₂ j i).integrable_sq)
    simp_rw [← Finset.sum_mul, ← hcis]
    by_cases hD : D.card = 0
    · simp [Finset.card_eq_zero.mp hD]
    · unfold meanCisHeritability
      field_simp [Nat.cast_ne_zero.mpr hD]
  have hn₁ : hn = M * q := by
    change Var[fun z => ∑ j, γ j z.1 * X z.1 z.2 j; μ.prod ν] = _
    rw [panel_variance hXm hX hγ₂,
      integral_finsetSum Finset.univ (fun j _ => (hγ₂ j).integrable_sq)]
    simp [pow_two, hγ]
  refine ⟨hm₁, hm₂, hn₁, fun ω BT => ?_⟩
  rw [hm₂, hn₁]
  rfl

end StatisticalGenetics.ExpressionMediation
