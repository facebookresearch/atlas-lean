/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Moments.ConditionalLinearCombination
public import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Expression-mediated heritability

In `y = Xγ + XBα + ε`, `X j` denotes marker `j` in the genotype row of a randomly sampled
individual. The genotypes and effects in the causal model share one probability space. The finite
gene set `D` can be all genes or one stratum. There are two moment calculations: conditional on
the effects for `X`, and conditional on the cis-eQTL effects `B` for `α`. Cross terms need not
vanish in a single realization. The assayed-tissue split reallocates a part of the causal
mediated variance; it is not an assertion that two arbitrary genetic scores are uncorrelated.
The Methods display correlates squared cis-eQTL effects over markers. The Results description
squares the correlation of expression scores over individuals. We keep the two quantities distinct.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace StatisticalGenetics.ExpressionMediation

/-- For a finite set `D` of genes, matrix of random cis-eQTL effects `B` (marker by gene),
random expression effects `α`, and marker `j`, its mediated trait effect in outcome `ω` is
`∑ i ∈ D, B j i ω · α i ω`. Taking `D` to be all genes gives the `j`th entry of `Bα`.

Sources: Yao, O'Connor, Price and Gusev (2020), Methods, Eq. (1) and “Unstratified MESC”,
doi:10.1038/s41588-020-0625-2. -/
noncomputable def mediatedEffect {Ω S G : Type*} (D : Finset G) (B : S → G → Ω → ℝ)
    (α : G → Ω → ℝ) (j : S) (ω : Ω) : ℝ := ∑ i ∈ D, B j i ω * α i ω

/-- For finite marker and gene types, genotypes `X`, non-mediated marker effects `γ`, cis-eQTL
effects `B`, expression effects `α` and environmental residual `ε`, the modeled phenotype of the
sampled individual is `Xγ + XBα + ε` at each outcome. No variance or normalization is imposed by
this definition of the linear predictor.

Sources: Yao et al. (2020), Methods, Eq. (1), doi:10.1038/s41588-020-0625-2. -/
noncomputable def phenotype {Ω S G : Type*} [Fintype S] [Fintype G]
    (X γ : S → Ω → ℝ) (B : S → G → Ω → ℝ)
    (α : G → Ω → ℝ) (ε : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j, γ j ω * X j ω) + (∑ j, mediatedEffect Finset.univ B α j ω * X j ω) + ε ω

/-- For finitely many markers and cis-eQTL effects `B`, `∑ j, (B j i ω)²` for gene `i` in
outcome `ω`. For standardized expression, this is its cis-genetic variance when the genotype
columns, conditional on the effects (or with effects fixed), are centered, have unit variances
and are pairwise uncorrelated. Marginal genotype moments alone do not suffice for random `B`.

Sources: Yao et al. (2020), Methods, “Definition of h²med” and “Stratified MESC”,
doi:10.1038/s41588-020-0625-2. -/
noncomputable def cisHeritability {Ω S G : Type*} [Fintype S] (B : S → G → Ω → ℝ)
    (i : G) (ω : Ω) : ℝ :=
  ∑ j, B j i ω ^ 2

/-- For finite markers and a finite gene set `D`, the sum over `D` of the integrated cis sums of
squares under `μ`, divided by the gene count. This averages the expected cis-heritabilities when
`μ` is a probability law, the cis sums are integrable, expression is standardized, and the
genotypes are centered, of unit variance and pairwise uncorrelated conditional on the random
effects (or with effects fixed). The empty-set average is zero.

Sources: Yao et al. (2020), Methods, “Stratified MESC”, doi:10.1038/s41588-020-0625-2. -/
noncomputable def meanCisHeritability {Ω S G : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    (μ : Measure Ω) (D : Finset G)
    (B : S → G → Ω → ℝ) : ℝ := (∑ i ∈ D, ∫ ω, cisHeritability B i ω ∂μ) / D.card

/-- For finite markers, a finite gene set `D`, genotypes `X` in a sampled individual, causal
cis-eQTL effects `B` and expression effects `α`, the causal mediated component is the variance
under `μ` of `∑ j, X j · ∑ i ∈ D, B j i · α i`. For a standardized trait, the outcome law `μ`
must be a probability and the mediated score must be in `L²(μ)` for this finite variance to be
on the heritability scale. For a measurable score outside `L²` on a probability space, Lean
returns zero, not a finite biological variance. `D = univ` includes all genes.

Sources: Yao et al. (2020), Methods, “Definition of h²med” and “Stratified MESC”,
doi:10.1038/s41588-020-0625-2. -/
noncomputable def causalMediatedHeritability {Ω S G : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    (μ : Measure Ω) (D : Finset G)
    (X : S → Ω → ℝ) (B : S → G → Ω → ℝ) (α : G → Ω → ℝ) : ℝ :=
  Var[fun ω => ∑ j, mediatedEffect D B α j ω * X j ω; μ]

/-- For finitely many markers, genotypes `X` and non-mediated SNP effects `γ`, the causal
non-mediated component is the variance under `μ` of `∑ j, X j · γ j`. For a standardized trait
under a probability law this is non-mediated heritability when the non-mediated score belongs to
`L²(μ)`. For a measurable score outside `L²` under that law, Lean returns zero, not a finite
biological variance.

Sources: Yao et al. (2020), Methods, “Definition of h²med”, doi:10.1038/s41588-020-0625-2. -/
noncomputable def causalNonmediatedHeritability {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    (μ : Measure Ω)
    (X γ : S → Ω → ℝ) : ℝ := Var[fun ω => ∑ j, γ j ω * X j ω; μ]

/-- For finite markers and a finite gene set `D` under a probability law, suppose genotypes are
square integrable and, given an effects sub-σ-algebra `e`, centered with identity second-moment
matrix. If each mediated marker effect `w j = ∑ i ∈ D, B j i · α i` is `e`-a.e. strongly
measurable and both `w j` and `w j · X j` are square integrable, mediated heritability equals
`E[∑ j, (w j)²]`. This step does not require orthogonality of the gene effects.

Sources: Yao et al. (2020), Methods, “Definition of h²med”, doi:10.1038/s41588-020-0625-2;
the intermediate sum of squared marker effects is derived here. -/
theorem causalMediatedHeritability_eq_integral {Ω S G : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype S] [DecidableEq S]
    {e : MeasurableSpace Ω} {D : Finset G} {X : S → Ω → ℝ} {B : S → G → Ω → ℝ}
    {α : G → Ω → ℝ}
    (hX : HasDiagonalCondMoments μ e Finset.univ X (fun _ => 1))
    (hX₀ : ∀ j, μ[X j | e] =ᵐ[μ] 0)
    (hw : ∀ j, AEStronglyMeasurable[e] (mediatedEffect D B α j) μ)
    (hw₂ : ∀ j, MemLp (mediatedEffect D B α j) 2 μ)
    (hwX : ∀ j, MemLp (mediatedEffect D B α j * X j) 2 μ) :
    causalMediatedHeritability μ D X B α = ∫ ω, ∑ j, mediatedEffect D B α j ω ^ 2 ∂μ := by
  rw [causalMediatedHeritability, hX.variance_sum_mul (fun j _ => hX₀ j) (fun j _ => hw j)
    (fun j _ => hwX j), integral_finsetSum Finset.univ (fun j _ => (hw₂ j).integrable_sq)]
  simp

/-- For finite markers and a finite gene set `D` under a probability law, let genotypes be in
`L²` and, given an effects sub-σ-algebra `e`, centered with identity second-moment matrix. Let
the mediated marker scores `w j = ∑ i ∈ D, B j i · α i` be `e`-a.e. strongly measurable and
`w j · X j` square integrable. Given a sub-σ-algebra `b` revealing the cis effects (`B j i` is
`b`-a.e. strongly measurable), suppose the `L²` gene effects on `D` have conditional raw
second moments `v` on the diagonal and zero off it. If `B j i` and `B j i · α i` are in `L²`
for `i ∈ D`, mediated heritability through `D` is `|D| · v · meanCisHeritability(D)`.
This covers all genes by taking `D = univ`, or a category with its own `v`; an empty category
contributes zero. No independence of `B` and `α` is assumed.

Sources: Yao et al. (2020), Methods, “Definition of h²med” and “Stratified MESC”,
doi:10.1038/s41588-020-0625-2; the conditional raw-moment hypotheses are explicit here. -/
theorem causalMediatedHeritability_eq_card_mul {Ω S G : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype S] [DecidableEq S] [DecidableEq G]
    {e b : MeasurableSpace Ω} {D : Finset G} {X : S → Ω → ℝ} {B : S → G → Ω → ℝ}
    {α : G → Ω → ℝ} {v : ℝ}
    (hX : HasDiagonalCondMoments μ e Finset.univ X (fun _ => 1))
    (hX₀ : ∀ j, μ[X j | e] =ᵐ[μ] 0)
    (hw : ∀ j, AEStronglyMeasurable[e] (mediatedEffect D B α j) μ)
    (hwX : ∀ j, MemLp (mediatedEffect D B α j * X j) 2 μ)
    (hα : HasDiagonalCondMoments μ b D α (fun _ => v))
    (hB : ∀ j i, i ∈ D → AEStronglyMeasurable[b] (B j i) μ)
    (hB₂ : ∀ j i, i ∈ D → MemLp (B j i) 2 μ)
    (hBα : ∀ j i, i ∈ D → MemLp (B j i * α i) 2 μ) :
    causalMediatedHeritability μ D X B α = D.card * v * meanCisHeritability μ D B := by
  have hw₂ (j : S) : MemLp (mediatedEffect D B α j) 2 μ := memLp_finsetSum D (hBα j)
  rw [causalMediatedHeritability_eq_integral hX hX₀ hw hw₂ hwX,
    integral_finsetSum Finset.univ (fun j _ => (hw₂ j).integrable_sq)]
  calc
    _ = ∑ j, ∑ i ∈ D, (∫ ω, B j i ω ^ 2 ∂μ) * v :=
      Finset.sum_congr rfl fun j _ => hα.integral_sq_sum_mul (hB j) (hBα j)
    _ = (∑ i ∈ D, ∫ ω, cisHeritability B i ω ∂μ) * v := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold cisHeritability
      rw [integral_finsetSum Finset.univ (fun j _ => (hB₂ j i hi).integrable_sq),
        Finset.sum_mul]
    _ = _ := by
      by_cases hD : D.card = 0
      · simp [Finset.card_eq_zero.mp hD]
      · unfold meanCisHeritability
        field_simp [Nat.cast_ne_zero.mpr hD]

/-- For finitely many markers in a probability law let `X j` be square integrable, with zero
conditional mean and identity conditional second-moment matrix given a sub-σ-algebra `e`.
Suppose `γ j` is `e`-a.e. strongly measurable, `γ j · X j` is in `L²`, and every `γ j` has the
same integrated square `q`. Then non-mediated heritability is the marker count times `q`. No
off-diagonal moment hypothesis on `γ` is needed because the genotypes already remove those terms.

Sources: Yao et al. (2020), Methods, “Definition of h²med”, doi:10.1038/s41588-020-0625-2. -/
theorem causalNonmediatedHeritability_eq_card_mul {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype S] [DecidableEq S] {e : MeasurableSpace Ω}
    {X γ : S → Ω → ℝ} {q : ℝ}
    (hX : HasDiagonalCondMoments μ e Finset.univ X (fun _ => 1))
    (hX₀ : ∀ j, μ[X j | e] =ᵐ[μ] 0) (hγ : ∀ j, AEStronglyMeasurable[e] (γ j) μ)
    (hγX : ∀ j, MemLp (γ j * X j) 2 μ) (hq : ∀ j, (∫ ω, γ j ω ^ 2 ∂μ) = q) :
    causalNonmediatedHeritability μ X γ = Fintype.card S * q := by
  rw [causalNonmediatedHeritability, hX.variance_sum_mul (fun j _ => hX₀ j) (fun j _ => hγ j)
    (fun j _ => hγX j)]
  simp [hq]

/-- Given a finite nonempty marker panel, finite nonempty gene set `D`, and two fixed real
marker-by-gene cis-eQTL profiles `B` (causal) and `B'` (assayed), average over genes the Pearson
correlation **across uniformly weighted markers of the two squared profiles**. The summand is
`Cov(Bᵢ², B'ᵢ²) / (√Var(Bᵢ²) · √Var(B'ᵢ²))`, meaningful when both squared profiles have positive
variance. The totalized value is zero for an empty panel or gene set; a constant squared profile
contributes zero. This displayed factor can be negative; it is not in general the square of a
correlation of expression scores across individuals.

Sources: Yao et al. (2020), Methods, “Definition of h²med”, display defining `r²g(T)` immediately
after the two assayed-component formulas, doi:10.1038/s41588-020-0625-2. -/
noncomputable def squaredProfileCorrelationMean {S G : Type*} [Fintype S] (D : Finset G)
    (B B' : S → G → ℝ) : ℝ :=
  letI : MeasurableSpace S := ⊤
  let ν : Measure S := (Fintype.card S : ENNReal)⁻¹ • Measure.count
  (∑ i ∈ D, CDIS.correlation (fun j => B j i ^ 2) (fun j => B' j i ^ 2) ν) / D.card

/-- Given a probability law `μ` for an individual, a finite marker panel with genotype row `X`,
two fixed cis-eQTL profiles, and a nonempty gene set `D`, average the squared Pearson correlations
**across individuals** of the two expression scores `∑ j, X j · B j i` and `∑ j, X j · B' j i`.
The correlation interpretation requires both scores in `L²(μ)` with positive variance for each
gene. The formula uses totalized variance and division for arbitrary measures and scores; a zero
denominator contributes zero, and the empty-set mean is zero. The square is outside each
correlation, unlike `squaredProfileCorrelationMean`.

Sources: Yao et al. (2020), Results, “Definition of expression-mediated heritability”, description
of average squared genetic correlation, and Methods, Eq. (1), doi:10.1038/s41588-020-0625-2. -/
noncomputable def meanSquaredGeneticCorrelation {Ω S G : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] (μ : Measure Ω) (X : S → Ω → ℝ) (D : Finset G) (B B' : S → G → ℝ) : ℝ :=
  (∑ i ∈ D, CDIS.correlation (fun ω => ∑ j, X j ω * B j i)
    (fun ω => ∑ j, X j ω * B' j i) μ ^ 2) / D.card

/-- For a tissue factor `c` and causal mediated and non-mediated components `hm` and `hn`, the
assayed pair is `(c · hm, hn + (1 - c) · hm)`. It is an allocation of nonnegative causal
components when `0 ≤ c ≤ 1`. The Methods display supplies `squaredProfileCorrelationMean`; the
Results interpretation supplies `meanSquaredGeneticCorrelation`. The algebra does not identify
the two and makes sense for any three real numbers.

Sources: Yao et al. (2020), Methods, “Definition of h²med”, doi:10.1038/s41588-020-0625-2. -/
noncomputable def assayedComponents (c hm hn : ℝ) : ℝ × ℝ := (c * hm, hn + (1 - c) * hm)

/-- For finite markers, a finite gene set `D`, fixed causal and assayed cis-eQTL effects and
causal components `hm, hn`, compute `(c · hm, hn + (1 - c) · hm)` with the Methods display's
`c`, the mean marker-wise correlation of the two squared effect profiles. Its correlation factors
require positive variances of the squared effects, and both index sets nonempty, for the ordinary
statistical interpretation. A zero denominator contributes zero. The formula is an attenuation
split when `0 ≤ c ≤ 1`, not a claim that arbitrary profile inputs meet that condition.

Sources: Yao et al. (2020), Methods, “Definition of h²med”, successive formulas for the assayed
components and `r²g(T)`, doi:10.1038/s41588-020-0625-2. -/
noncomputable def assayedComponentsOfProfiles {S G : Type*} [Fintype S] (D : Finset G)
    (B B' : S → G → ℝ) (hm hn : ℝ) : ℝ × ℝ :=
  assayedComponents (squaredProfileCorrelationMean D B B') hm hn

/-- For any real tissue factor and any real causal component values, the assayed components sum
to the same total as the causal components. No sign or nonzero-total hypothesis is needed.

Sources: derived here from Yao et al. (2020), Methods, assayed-tissue definitions,
doi:10.1038/s41588-020-0625-2. -/
theorem assayedComponents_total (c hm hn : ℝ) :
    (assayedComponents c hm hn).1 + (assayedComponents c hm hn).2 = hm + hn := by
  unfold assayedComponents
  ring

/-- For any real tissue factor `c` and causal components `hm, hn`, the assayed mediated share
of the two-component total equals `c` times the causal mediated share. The fractions describe
proportions for nonnegative causal components of positive total and `c ∈ [0,1]`. At zero total
both quotients are zero by convention.

Sources: derived here from Yao et al. (2020), Methods, assayed-tissue definitions,
doi:10.1038/s41588-020-0625-2. -/
theorem assayedComponents_mediated_share (c hm hn : ℝ) :
    (assayedComponents c hm hn).1 / ((assayedComponents c hm hn).1 +
      (assayedComponents c hm hn).2) = c * (hm / (hm + hn)) := by
  rw [assayedComponents_total]
  exact mul_div_assoc ..

end StatisticalGenetics.ExpressionMediation
