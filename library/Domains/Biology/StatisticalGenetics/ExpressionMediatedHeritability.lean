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

-- The conditional expectation of the square of a linear combination whose weights are known
-- given `m` and whose factors have diagonal conditional raw second moments: expand the square,
-- pull the weights out of each conditional expectation and use the conditional Gram matrix.
private theorem condExp_sq_sum_mul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {Z w : ι → Ω → ℝ} {v : ι → ℝ} (h : HasDiagonalCondMoments μ m Finset.univ Z v)
    (hw : ∀ i, AEStronglyMeasurable[m] (w i) μ) (hwZ : ∀ i, MemLp (w i * Z i) 2 μ) :
    μ[fun ω => (∑ i, w i ω * Z i ω) ^ 2 | m] =ᵐ[μ] fun ω => ∑ i, w i ω ^ 2 * v i := by
  have hsq : (fun ω => (∑ i, w i ω * Z i ω) ^ 2) = ∑ i, ∑ j, (w i * w j) * (Z i * Z j) := by
    funext ω
    simp only [pow_two, Finset.sum_mul_sum, Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint (i j : ι) : Integrable ((w i * w j) * (Z i * Z j)) μ := by
    have he : (w i * w j) * (Z i * Z j) = (w i * Z i) * (w j * Z j) := by ac_rfl
    rw [he]
    exact (hwZ i).integrable_mul (hwZ j)
  have hterm (i j : ι) : μ[(w i * w j) * (Z i * Z j) | m] =ᵐ[μ]
      fun ω => w i ω * w j ω * (if i = j then v i else 0) :=
    (condExp_mul_of_aestronglyMeasurable_left ((hw i).mul (hw j)) (hint i j)
      ((h.memLp i (Finset.mem_univ _)).integrable_mul (h.memLp j (Finset.mem_univ _)))).trans
      ((h.gram i (Finset.mem_univ _) j (Finset.mem_univ _)).mono fun ω hω => by
        simp only [Pi.mul_apply, hω])
  have hrow (i : ι) : μ[∑ j, (w i * w j) * (Z i * Z j) | m] =ᵐ[μ] fun ω => w i ω ^ 2 * v i := by
    refine (condExp_finsetSum (fun j _ => hint i j) m).trans ?_
    filter_upwards [ae_all_iff.2 (hterm i)] with ω hω
    simp only [Finset.sum_apply, hω, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, pow_two]
  rw [hsq]
  refine (condExp_finsetSum (fun i _ => integrable_finsetSum' _ fun j _ => hint i j) m).trans ?_
  filter_upwards [ae_all_iff.2 hrow] with ω hω
  simp only [Finset.sum_apply, hω]

/-- **Mediated expression score regression (MESC).** In the model of expression-mediated
heritability under a probability law, let $\beta_{ik}$ be the cis-eQTL effect of SNP $k$ on gene
$i$, $\alpha_i$ the effect of the expression of gene $i$ on the trait and $\gamma_k$ the
non-mediated effect of SNP $k$, for finitely many genes $i = 1, \ldots, G$. The total effect of
SNP $k$ on the trait is

$$
\omega_k = \sum_{i=1}^{G} \beta_{ik}\alpha_i + \gamma_k,
$$

the mediated effect `mediatedEffect` over all genes plus $\gamma_k$. Write
$\beta_{\cdot k} = (\beta_{1k}, \ldots, \beta_{Gk})$ and assume, conditionally on
$\beta_{\cdot k}$, zero cross moments and constant second moments: almost surely,

$$
\mathbb E[\alpha_i\alpha_{i'} \mid \beta_{\cdot k}] = 0 \ (i \ne i'), \quad
\mathbb E[\alpha_i\gamma_k \mid \beta_{\cdot k}] = 0, \quad
\mathbb E[\alpha_i^2 \mid \beta_{\cdot k}] = \mathbb E[\alpha^2], \quad
\mathbb E[\gamma_k^2 \mid \beta_{\cdot k}] = \mathbb E[\gamma^2]
$$

for constants $\mathbb E[\alpha^2]$ and $\mathbb E[\gamma^2]$. Then, almost surely,

$$
\mathbb E\left[\omega_k^2 \,\middle|\, \beta_{\cdot k}\right]
  = \mathbb E[\alpha^2]\sum_{i=1}^{G}\beta_{ik}^2 + \mathbb E[\gamma^2].
$$

The conditioning is on the σ-algebra generated by $\beta_{\cdot k}$, whose entries are measurable.
The effects $\alpha_i$ and $\gamma_k$ and the products $\beta_{ik}\alpha_i$ are square integrable,
so that these conditional expectations are those of integrable variables; the page leaves these
measurability and integrability conditions implicit.

Source: as stated on the repository page `graph/roadmap/Biology/statistical-genetics/`
`ld-score-regression-and-summary-statistics/ld-score-regression/`
`expression-mediated-heritability/mediated-expression-score-regression.md`, which credits
[D. W. Yao, L. J. O'Connor, A. L. Price et al., *Quantifying genetic effects on disease mediated
by assayed gene expression levels* (Methods ("Definition of $h^2_{\mathrm{med}}$", "Unstratified
MESC" with Equations 1–2, "Model assumptions", "Stratified MESC"))][yao2020quantifying] (not
read; unverified). -/
theorem condExp_sq_mediatedEffect_add {Ω S G : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype G]
    {B : S → G → Ω → ℝ} {α : G → Ω → ℝ} {γ : S → Ω → ℝ} {k : S} {a c : ℝ}
    (hB : ∀ i, Measurable (B k i)) (hα : ∀ i, MemLp (α i) 2 μ) (hγ : MemLp (γ k) 2 μ)
    (hBα : ∀ i, MemLp (B k i * α i) 2 μ)
    (hαα : ∀ i i', i ≠ i' →
      μ[α i * α i' | MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi] =ᵐ[μ] 0)
    (hαγ : ∀ i,
      μ[α i * γ k | MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi] =ᵐ[μ] 0)
    (hα₂ : ∀ i, μ[α i ^ 2 | MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi]
      =ᵐ[μ] fun _ => a)
    (hγ₂ : μ[γ k ^ 2 | MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi]
      =ᵐ[μ] fun _ => c) :
    μ[fun ω => (mediatedEffect Finset.univ B α k ω + γ k ω) ^ 2 |
        MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi] =ᵐ[μ]
      fun ω => a * (∑ i, B k i ω ^ 2) + c := by
  classical
  -- The total effect is a linear combination of the factors `γ k, α 1, …, α G` (indexed by
  -- `Option G`) with weights `1, β 1k, …, β Gk` known given `β·k`.
  have hle : MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi ≤ mΩ :=
    (measurable_pi_iff.mpr hB).comap_le
  have hBm (i : G) :
      AEStronglyMeasurable[MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi]
        (B k i) μ :=
    ((measurable_pi_apply i).comp
      (comap_measurable (fun ω (j : G) => B k j ω))).aestronglyMeasurable
  set m := MeasurableSpace.comap (fun ω j => B k j ω) MeasurableSpace.pi
  let Z : Option G → Ω → ℝ := fun o => o.elim (γ k) α
  let w : Option G → Ω → ℝ := fun o => o.elim (fun _ => 1) (B k)
  let v : Option G → ℝ := fun o => o.elim c fun _ => a
  have hZ : HasDiagonalCondMoments μ m Finset.univ Z v := by
    refine ⟨hle, fun o _ => ?_, fun o _ o' _ => ?_⟩
    · cases o with
      | none => exact hγ
      | some i => exact hα i
    · cases o with
      | none =>
        cases o' with
        | none => simpa only [Z, v, Option.elim_none, pow_two, ↓reduceIte] using hγ₂
        | some i' =>
          have h := hαγ i'
          rw [mul_comm] at h
          simpa only [Z, Option.elim_none, Option.elim_some, reduceCtorEq, ↓reduceIte,
            Pi.zero_def] using h
      | some i =>
        cases o' with
        | none =>
          simpa only [Z, Option.elim_none, Option.elim_some, reduceCtorEq, ↓reduceIte,
            Pi.zero_def] using hαγ i
        | some i' =>
          by_cases hii : i = i'
          · subst hii
            simpa only [Z, v, Option.elim_some, pow_two, ↓reduceIte] using hα₂ i
          · simpa only [Z, Option.elim_some, Option.some.injEq, hii, ↓reduceIte,
              Pi.zero_def] using hαα i i' hii
  have hsum : (fun ω => (mediatedEffect Finset.univ B α k ω + γ k ω) ^ 2) =
      fun ω => (∑ o, w o ω * Z o ω) ^ 2 := by
    funext ω
    simp only [Fintype.sum_option, w, Z, mediatedEffect, Option.elim_none, Option.elim_some,
      one_mul, add_comm]
  rw [hsum]
  refine (condExp_sq_sum_mul hZ (fun o => ?_) (fun o => ?_)).trans (ae_of_all _ fun ω => ?_)
  · cases o with
    | none => exact aestronglyMeasurable_const
    | some i => exact hBm i
  · cases o with
    | none =>
      have h1 : (fun _ : Ω => (1 : ℝ)) * γ k = γ k := by
        funext ω
        simp only [Pi.mul_apply, one_mul]
      simpa only [w, Z, Option.elim_none, h1] using hγ
    | some i => exact hBα i
  · simp only [Fintype.sum_option, w, v, Option.elim_none, Option.elim_some, one_pow, one_mul,
      Finset.mul_sum]
    rw [add_comm]
    exact congrArg (· + c) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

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
