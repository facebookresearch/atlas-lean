/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import MathlibExt.Probability.Distributions.ChiSquareMedian
public import MathlibExt.Probability.Distributions.SnedecorF
public import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
public import MathlibExt.Probability.Statistics.LinearModel.Inference
public import MathlibExt.Probability.Statistics.SampleCorrelation
import Mathlib.Tactic.FieldSimp
import MathlibExt.LinearAlgebra.Matrix.FrischWaughLovell
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Power of a local-ancestry interaction test

For a causal product `C = G₁ G₂`, the paper compares the standardized phenotype signal seen by
`C`, a local-ancestry product, and a tag-SNP product. Two distinctions matter: raw products need
not be orthogonal to the fitted main effects, and phenotype variance is not residual variance.
We separate the correlation scores in equations (5)–(7) from the known-noise Wald law underlying
the power calculation in equation (8). The finite-sample law with *estimated* noise is different.

Reference: H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, “Leveraging local ancestry to detect
gene-gene interactions in genome-wide data”, BMC Genetics 16, 124 (2015),
<https://doi.org/10.1186/s12863-015-0283-z>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open MathlibExt.Probability.Statistics.LinearModel
open MathlibExt.Probability.Statistics.SampleCorrelation
open CDIS (correlation)

namespace Domains.Biology.StatisticalGenetics.LocalAncestryInteraction

/-- **Independent loci separate the product moments.** Give the two loci independent laws `P,Q`.
Let `g,h` be measurable, centered genotypes of variance one, and `u,v` centered tag columns.
The causal product `C = g h` has unit variance. The covariance with the tested product `T = u v`
factors as `Cov(g,u) Cov(h,v)`, and each single-locus genotype has zero covariance with `T`.
Centering a dosage before forming `T` changes the raw product only by fitted main effects and a
constant. The integral identities use the library's total integral convention.

Sources: Aschard et al. (2015), Methods, “Genetic model” and “A single major causal SNP per
segment”, equations (1)–(7); the product-moment calculation for independent loci is derived here. -/
theorem unlinked_product_moments {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (g u : Ω → ℝ) (h v : Ξ → ℝ) (hg : Measurable g) (hh : Measurable h)
    (mg : P[g] = 0) (mh : Q[h] = 0) (mu : P[u] = 0) (mv : Q[v] = 0)
    (vg : Var[g; P] = 1) (vh : Var[h; Q] = 1) :
    let C := fun z : Ω × Ξ ↦ g z.1 * h z.2
    let T := fun z : Ω × Ξ ↦ u z.1 * v z.2
    Var[C; P.prod Q] = 1 ∧ cov[C, T; P.prod Q] = cov[g, u; P] * cov[h, v; Q] ∧
      cov[fun z : Ω × Ξ ↦ g z.1, T; P.prod Q] = 0 ∧
      cov[fun z : Ω × Ξ ↦ h z.2, T; P.prod Q] = 0 := by
  dsimp only
  have mC : (∫ z : Ω × Ξ, g z.1 * h z.2 ∂P.prod Q) = 0 := by rw [integral_prod_mul, mg, zero_mul]
  have mT : (∫ z : Ω × Ξ, u z.1 * v z.2 ∂P.prod Q) = 0 := by rw [integral_prod_mul, mu, zero_mul]
  rw [variance_of_integral_eq_zero (by fun_prop) mC]
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x ↦ g x ^ 2) (fun y ↦ h y ^ 2),
    ← variance_of_integral_eq_zero hg.aemeasurable mg,
    ← variance_of_integral_eq_zero hh.aemeasurable mh, vg, vh, one_mul]
  simp only [covariance, mC, mT, mg, mh, mu, mv, sub_zero, true_and]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [mul_mul_mul_comm (g _) (h _) (u _) (v _)]
    exact integral_prod_mul (fun x ↦ g x * u x) (fun y ↦ h y * v y)
  · simp_rw [← mul_assoc]
    rw [integral_prod_mul (fun x ↦ (g x - ∫ z : Ω × Ξ, g z.1 ∂P.prod Q) * u x) v, mv, mul_zero]
  · simp_rw [mul_left_comm (_ - _) (u _) (v _)]
    rw [integral_prod_mul u (fun y ↦ (h y - ∫ z : Ω × Ξ, h z.2 ∂P.prod Q) * v y), mu, zero_mul]

/-- **Attenuation of the interaction score.** Let the phenotype after main-effect adjustment be
`Y = b C + E`, with square-integrable causal product `C`, residual `E`, and tested product `T`.
If `Var(C) = 1` and `E` has zero covariance with both products, the signal `N corr(Y,T)²`
is `N corr(Y,C)² corr(C,T)²`. This applies separately to the ancestry and tag-SNP products.
The identity includes zero variances with the correlation convention `x / 0 = 0`.

Sources: Aschard et al. (2015), Methods, “A single major causal SNP per segment”, equations
(3)–(7); the orthogonality conditions for this correlation calculation are explicit here. -/
theorem interactionScore_attenuation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C E T : Ω → ℝ} (hC : MemLp C 2 P) (hE : MemLp E 2 P)
    (hT : MemLp T 2 P) (hV : Var[C; P] = 1) (heC : cov[E, C; P] = 0)
    (heT : cov[E, T; P] = 0) (N : ℕ) (b : ℝ) :
    N * correlation (b • C + E) T P ^ 2 =
      (N * correlation (b • C + E) C P ^ 2) * correlation C T P ^ 2 := by
  simp only [correlation, covariance_add_left (hC.const_smul b) hE hT,
    covariance_add_left (hC.const_smul b) hE hC, covariance_smul_left, heC, heT,
    covariance_self hC.aemeasurable, hV, Real.sqrt_one, mul_one, one_mul, add_zero,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- **The signal-to-noise correction.** In `Y = b C + E` with unit-variance `C`,
uncorrelated square-integrable `C,E`, and positive noise variance `v`, write `r² = corr(Y,C)²`.
Then `r² = b²/(b²+v)` and `N b²/v = N r²/(1-r²)`. With nonzero effect and positive sample size,
`N r²` strictly understates the standardized squared mean shift `N b²/v`.

Sources: Aschard et al. (2015), Methods, “Genetic model” and “A single major causal SNP per
segment”, equations (3), (5), (8); the variance-scale correction is derived here. -/
theorem causalInteraction_varianceCorrection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C E : Ω → ℝ} (hC : MemLp C 2 P) (hE : MemLp E 2 P)
    (hV : Var[C; P] = 1) (heC : cov[C, E; P] = 0) (hv : 0 < Var[E; P]) (N : ℕ) (b : ℝ) :
    let r₂ := correlation (b • C + E) C P ^ 2
    r₂ = b ^ 2 / (b ^ 2 + Var[E; P]) ∧
      N * b ^ 2 / Var[E; P] = N * r₂ / (1 - r₂) ∧
      (0 < N → b ≠ 0 → N * r₂ < N * b ^ 2 / Var[E; P]) := by
  dsimp only
  have heC' : cov[E, C; P] = 0 := (covariance_comm _ _).trans heC
  have htot : 0 < b ^ 2 + Var[E; P] := by positivity
  have hr : correlation (b • C + E) C P ^ 2 = b ^ 2 / (b ^ 2 + Var[E; P]) := by
    simp only [correlation, covariance_add_left (hC.const_smul b) hE hC, covariance_smul_left,
      covariance_self hC.aemeasurable, heC', variance_add (hC.const_smul b) hE, variance_smul,
      heC, hV, Real.sqrt_one, mul_one, mul_zero, add_zero, div_pow, Real.sq_sqrt htot.le]
  refine ⟨hr, ?_, ?_⟩
  · rw [hr]
    have hsub : 1 - b ^ 2 / (b ^ 2 + Var[E; P]) = Var[E; P] / (b ^ 2 + Var[E; P]) := by
      field_simp
      ring
    rw [hsub]
    field_simp
  · intro hn hb
    rw [hr, ← mul_div_assoc]
    exact div_lt_div_of_pos_left (by positivity) hv (by nlinarith [sq_pos_of_ne_zero hb])

/-- **Sequence, ancestry and tag-SNP scores in the same population.** For causal genotypes
`g₁,g₂`, diploid ancestry counts `l₁,l₂ ∈ {0,1,2}` and tag genotypes `t₁,t₂`, form the three
products `C,L,T`. Suppose they and the residual `E` are square-integrable, `Var(C)=1`,
`Var(E)>0`, and `E` is uncorrelated with all three products. For `Y = b C + E` the direct
score `s = N corr(Y,C)²` equals `N b²/(b²+Var(E))`; the two proxy scores are respectively
`s corr(C,L)²` and `s corr(C,T)²`. This concerns ordinary correlations; it does not assert
that a regression adjusting for main effects uses the raw product `L` or `T`.

Sources: Aschard et al. (2015), Methods, “A single major causal SNP per segment”, equations
(3)–(7); these are the correlation scores used in the power approximation. -/
theorem threeScan_correlation_scores {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g₁ g₂ : Ω → ℝ) (l₁ l₂ : Ω → Fin 3) (t₁ t₂ E : Ω → ℝ)
    (N : ℕ) (b : ℝ) :
    let C := g₁ * g₂
    let L := fun ω ↦ ((l₁ ω).val : ℝ) * (l₂ ω).val
    let T := t₁ * t₂
    let Y := b • C + E
    let s := N * correlation Y C P ^ 2
    MemLp C 2 P → MemLp L 2 P → MemLp T 2 P → MemLp E 2 P →
      Var[C; P] = 1 → 0 < Var[E; P] → cov[E, C; P] = 0 → cov[E, L; P] = 0 → cov[E, T; P] = 0 →
      s = N * (b ^ 2 / (b ^ 2 + Var[E; P])) ∧
        N * correlation Y L P ^ 2 = s * correlation C L P ^ 2 ∧
        N * correlation Y T P ^ 2 = s * correlation C T P ^ 2 := by
  intro C L T Y s hC hL hT hE hV hv heC heL heT
  exact ⟨congrArg ((N : ℝ) * ·) (causalInteraction_varianceCorrection hC hE hV
    ((covariance_comm C E).trans heC) hv N b).1,
    interactionScore_attenuation hC hE hL hV heC heL N b,
    interactionScore_attenuation hC hE hT hV heC heT N b⟩

open Filter Topology in
/-- **Local-alternative limit of the correlation score.** For a square-integrable unit-variance
causal product `C` and square-integrable background `E` of variance `v > 0` uncorrelated with
`C`, set the interaction effect to `h/√N`. Then `N corr((h/√N) C + E,C)² → h²/v`. Here `v`
includes any main effects left in the phenotype; only after removing them is it noise variance.

Sources: Aschard et al. (2015), Methods, equations (3), (5), (8); local-alternative
interpretation derived here, not a finite-sample identity asserted by the source. -/
theorem localAlternative_correlation_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C E : Ω → ℝ} (hC : MemLp C 2 P) (hE : MemLp E 2 P)
    (hV : Var[C; P] = 1) (heC : cov[C, E; P] = 0) (hv : 0 < Var[E; P]) (h : ℝ) :
    Tendsto (fun N : ℕ ↦ N * correlation ((h / √N) • C + E) C P ^ 2)
      atTop (𝓝 (h ^ 2 / Var[E; P])) := by
  have hden := (tendsto_const_div_atTop_nhds_zero_nat (h ^ 2)).add
    (tendsto_const_nhds (x := Var[E; P]) (f := atTop))
  rw [zero_add] at hden
  apply (tendsto_const_nhds.div hden hv.ne').congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  change h ^ 2 / (h ^ 2 / (N : ℝ) + Var[E; P]) = _
  rw [(causalInteraction_varianceCorrection hC hE hV heC hv N (h / √N)).1,
    div_pow, Real.sq_sqrt hn.le]
  field_simp

/-- The main-effect-adjusted product for two locus measurements `u,v` and a nuisance design `A`
is `(I - A(AᵀA)⁻¹Aᵀ)(u v)`, using componentwise multiplication. For regression the columns
of `A` (typically the intercept and the two main effects) must be linearly independent; the
matrix inverse follows the library's total convention outside that domain.

Sources: Aschard et al. (2015), Methods, “A single major causal SNP per segment”, equations
(3)–(4); the fixed-design residual projection is made explicit here. -/
noncomputable def residualProduct {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (u v : Fin n → ℝ) : Fin n → ℝ := residualMatrix A *ᵥ (u * v)

/-- For full column rank, the adjusted product is orthogonal to every fitted nuisance mean
`Aγ`. Thus a fitted intercept or main effect makes no contribution to its score.

Sources: Aschard et al. (2015), Methods, equations (3)–(4); projection argument derived here. -/
theorem residualProduct_dot_main {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A)) (u v : Fin n → ℝ) (γ : Fin k → ℝ) :
    residualProduct A u v ⬝ᵥ (A *ᵥ γ) = 0 := by
  rw [residualProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    residualMatrix_transpose, mulVec_mulVec, residualMatrix_mul hA, zero_mulVec, zero_dotProduct]

/-- The fitted interaction coefficient `t` from the normal equations gives exactly the same
known-noise squared Wald contrast as projection onto the residual product `R`:
`t²/(σ²/(R·R)) = (R·y/(σ√(R·R)))²` for full-rank nuisance design and `R·R > 0`.
The algebra also holds with both sides zero at `σ = 0` by total division.

Sources: Aschard et al. (2015), Methods, equations (3)–(4) and the Wald statistic before (5);
Frisch–Waugh–Lovell applied to the interaction coefficient, derived here. -/
theorem fittedInteraction_wald {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A)) (u v y : Fin n → ℝ) (γ : Fin k → ℝ) (t σ : ℝ)
    (hfit : Aᵀ *ᵥ (y - A *ᵥ γ - t • (u * v)) = 0)
    (hint : (u * v) ⬝ᵥ (y - A *ᵥ γ - t • (u * v)) = 0)
    (hr : 0 < residualProduct A u v ⬝ᵥ residualProduct A u v) :
    let R := residualProduct A u v
    t ^ 2 / (σ ^ 2 / (R ⬝ᵥ R)) = ((R ⬝ᵥ y) / (σ * √(R ⬝ᵥ R))) ^ 2 := by
  let R := residualProduct A u v
  have hAT : Aᵀ * residualMatrix A = 0 := by
    simpa [residualMatrix_transpose] using congrArg Matrix.transpose (residualMatrix_mul hA)
  have hu : Aᵀ *ᵥ ((u * v) - A *ᵥ olsEstimator A (u * v)) = 0 := by
    rw [sub_mulVec_olsEstimator, mulVec_mulVec, hAT, zero_mulVec]
  have hf := frischWaughLovell (W := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp)
    (by simpa using hfit) (by simpa using hint) (by simpa using hu)
  simp only [one_mulVec, sub_mulVec_olsEstimator] at hf
  change t * (R ⬝ᵥ R) = R ⬝ᵥ y at hf
  change t ^ 2 / (σ ^ 2 / (R ⬝ᵥ R)) = ((R ⬝ᵥ y) / (σ * √(R ⬝ᵥ R))) ^ 2
  rw [← hf, div_pow, mul_pow σ, Real.sq_sqrt hr.le, mul_pow]
  by_cases hσ : σ = 0
  · simp [hσ]
  · field_simp
    dsimp only [R]
    ring

private theorem sq_map_abs (d : ℝ) :
    (gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2) =
      (gaussianReal |d| 1).map (fun x : ℝ ↦ x ^ 2) := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, ← gaussianReal_map_neg, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

private theorem upperTail_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {d : ℝ} (hW : HasLaw W ((gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2)) P)
    (c : ℝ) : P.real {z | c < W z} = 1 - cdf ((gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2)) c := by
  let ν := (gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2
    (inferInstance : IsProbabilityMeasure (gaussianReal d 1))
  rw [hW.measureReal_eq (p := fun x ↦ c < x) measurableSet_Ioi]
  change ν.real (Ioi c) = 1 - cdf ν c
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

/-- **Power of an adjusted interaction scan.** Fix a normalized causal product `C` (squared
length `N`), two tested locus columns `u,v`, and a full-rank nuisance design `A`. Let `R` be
their nonzero residual product, `r = R·C/(‖R‖√N)`, and let the trait vector be
`Aγ + b C + σ Z`, where `Z` consists of independent standard normals and `σ > 0` is known.
The squared Wald contrast `(R·Y/(σ‖R‖))²` has the one-degree noncentral chi-square law of the
square of a unit-variance normal with mean `√(N(b/σ)² r²)`. At the central critical value for
`α / choose(m,2)`, its upper-tail probability is one minus this law's CDF. For `m ≥ 2` markers
and family level `0 < α < 1`, this is the pairwise Bonferroni power; for `m < 2` there are no
pairs and Lean's division convention gives level zero. Use causal, ancestry or tag-SNP columns
and the corresponding marker count for each scan. This formulation requires the true main-effect
mean to lie in the fitted nuisance span.

Sources: Aschard et al. (2015), Methods, “A single major causal SNP per segment”, equations
(3)–(8) and the pairwise comparison following (8); the known-noise formulation is derived here. -/
theorem interactionWald_law_power {N k : ℕ} {A : Matrix (Fin N) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A)) (γ : Fin k → ℝ) (C u v : Fin N → ℝ)
    (hC : C ⬝ᵥ C = (N : ℝ)) (hN : 0 < N) (b : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hR : 0 < residualProduct A u v ⬝ᵥ residualProduct A u v) (α : ℝ) (m : ℕ) :
    let R := residualProduct A u v
    let q := √(R ⬝ᵥ R)
    let r := (R ⬝ᵥ C) / (q * √(C ⬝ᵥ C))
    let S := (N : ℝ) * (b / σ) ^ 2 * r ^ 2
    let P := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
    let W := fun z ↦ ((R ⬝ᵥ (A *ᵥ γ + b • C + σ • z)) / (σ * q)) ^ 2
    let ν := (gaussianReal (√S) 1).map (fun x : ℝ ↦ x ^ 2)
    let c := chiSquareCriticalValue 1 (α / m.choose 2)
    HasLaw W ν P ∧ P.real {z | c < W z} = 1 - cdf ν c := by
  dsimp only
  let R := residualProduct A u v
  let q := √(R ⬝ᵥ R)
  let d := b * (R ⬝ᵥ C) / (σ * q)
  let P := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hq : 0 < q := Real.sqrt_pos.2 hR
  have hq2 : q ^ 2 = R ⬝ᵥ R := Real.sq_sqrt hR.le
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hshift : (N : ℝ) * (b / σ) ^ 2 * ((R ⬝ᵥ C) / (q * √(C ⬝ᵥ C))) ^ 2 = d ^ 2 := by
    rw [hC]
    dsimp only [d]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    field_simp
  have hu : (q⁻¹ • R) ⬝ᵥ (q⁻¹ • R) = 1 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hq2]
    field_simp
  have hZ : HasLaw (fun z : Fin N → ℝ ↦ (q⁻¹ • R) ⬝ᵥ z) (gaussianReal 0 1) P :=
    ⟨by fun_prop, by rw [pi_gaussianReal_map_dotProduct, hu]; norm_num⟩
  have hmean := gaussianReal_const_add hZ d
  rw [zero_add] at hmean
  have hscore : HasLaw (fun z ↦ (R ⬝ᵥ (A *ᵥ γ + b • C + σ • z)) / (σ * q))
      (gaussianReal d 1) P := by
    apply hmean.congr
    filter_upwards with z
    simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      show R ⬝ᵥ (A *ᵥ γ) = 0 from residualProduct_dot_main hA u v γ, zero_add, d]
    field_simp
  have hlaw := (hasLaw_map (P := gaussianReal d 1)
    (X := fun x : ℝ ↦ x ^ 2) (by fun_prop)).fun_comp hscore
  rw [sq_map_abs] at hlaw
  have hw : HasLaw (fun z ↦ ((R ⬝ᵥ (A *ᵥ γ + b • C + σ • z)) / (σ * q)) ^ 2)
      ((gaussianReal (√((N : ℝ) * (b / σ) ^ 2 * ((R ⬝ᵥ C) / (q * √(C ⬝ᵥ C))) ^ 2)) 1).map
        (fun x : ℝ ↦ x ^ 2)) P := by
    rw [hshift, Real.sqrt_sq_eq_abs]
    exact hlaw
  exact ⟨hw, upperTail_of_hasLaw hw _⟩

/-- **Size under the no-interaction null.** With full-rank nuisance design `A`, fitted mean
`Aγ`, nonzero adjusted product `R`, known `σ > 0`, and independent standard normal errors `Z`,
`(R·(Aγ + σZ)/(σ‖R‖))²` has the central chi-square law with one degree of freedom. For `m ≥ 2`
markers and family level `0 < α < 1`, the rejection probability of this individual pair is
exactly `α / choose(m,2)` at its Bonferroni critical value.

Sources: Aschard et al. (2015), Methods, “A single major causal SNP per segment”, text preceding
(5) and following (8); exact size here is for known, rather than estimated, noise. -/
theorem interactionWald_null {N k : ℕ} {A : Matrix (Fin N) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A)) (γ : Fin k → ℝ) (u v : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hR : 0 < residualProduct A u v ⬝ᵥ residualProduct A u v)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {m : ℕ} (hm : 2 ≤ m) :
    let R := residualProduct A u v
    let P := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
    let W := fun z ↦ ((R ⬝ᵥ (A *ᵥ γ + σ • z)) / (σ * √(R ⬝ᵥ R))) ^ 2
    let a := α / (m.choose 2 : ℝ)
    HasLaw W (chiSquareMeasure 1) P ∧
      P {z | chiSquareCriticalValue 1 a < W z} = ENNReal.ofReal a := by
  have hN : 0 < N := by
    by_contra! h
    have : N = 0 := by omega
    subst N
    simp [dotProduct] at hR
  have hc : (1 : Fin N → ℝ) ⬝ᵥ 1 = (N : ℝ) := by simp [dotProduct]
  have h := (interactionWald_law_power hA γ 1 u v hc hN 0 hσ hR α m).1
  simp only [zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, Real.sqrt_zero,
    zero_smul, add_zero, gaussianReal_map_sq] at h
  have hp : (1 : ℝ) ≤ m.choose 2 := by exact_mod_cast Nat.choose_pos hm
  have ha : α / (m.choose 2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα.1 (by linarith), (div_lt_one (by linarith)).2 (hα.2.trans_le hp)⟩
  exact ⟨h, measure_chiSquareCriticalValue_lt_of_hasLaw h one_pos ha⟩

/-- **The `F(1,1)` and `χ²₁` laws are distinct.** The ratio of two independent `χ²₁` variables
has median `1`, whereas the unique median of `χ²₁` is less than `0.455`.

Sources: Aschard et al. (2015), Methods, text before equation (5) (null-law comparison).
The measure inequality is derived here. The regression interpretation comes from
`MathlibExt.Probability.Statistics.LinearModel.hasLaw_tStatistic_sq`: in a full-rank Gaussian
linear model with one residual degree of freedom, a nonzero Studentized contrast squared has
`F(1,1)` law under its null. -/
theorem oneResidualDf_null_ne_chiSquare : snedecorFMeasure 1 1 ≠ chiSquareMeasure 1 := by
  let μ := chiSquareMeasure 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquareMeasure one_pos
  let P := μ.prod μ
  have hfst : HasLaw Prod.fst μ P := measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd μ P := measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hf := map_div_chiSquare_eq_snedecorF one_pos one_pos hfst hsnd hind
  simp only [Nat.cast_one, div_one] at hf
  have hpos : ∀ᵐ x ∂μ, 0 < x := by
    have hn : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_gammaMeasure _ _
    have hnz : ∀ᵐ x ∂μ, x ≠ 0 := by
      rw [ae_iff]
      simp [μ]
    filter_upwards [hn, hnz] with x hx hx'
    exact lt_of_le_of_ne hx hx'.symm
  have hy := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hpos
  let S : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  let T : Set (ℝ × ℝ) := {z | z.2 ≤ z.1}
  have hst : P.real T = P.real S :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).hasLaw.measureReal_eq
      (p := fun z ↦ z.1 ≤ z.2) (measurableSet_le measurable_fst measurable_snd)
  have hun : S ∪ T = univ := eq_univ_iff_forall.2 fun z ↦ le_total z.1 z.2
  have hmass := measureReal_union_le (μ := P) S T
  rw [hun, probReal_univ, hst] at hmass
  have hm : IsMedian (snedecorFMeasure 1 1) 1 := by
    rw [← hf]
    unfold IsMedian
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    have hlo : (fun z : ℝ × ℝ ↦ z.1 / z.2) ⁻¹' Iic 1 =ᵐ[P] S := by
      filter_upwards [hy] with z hz
      exact div_le_one hz
    have hhi : (fun z : ℝ × ℝ ↦ z.1 / z.2) ⁻¹' Ici 1 =ᵐ[P] T := by
      filter_upwards [hy] with z hz
      exact one_le_div hz
    rw [measureReal_congr hlo, measureReal_congr hhi, hst]
    constructor <;> linarith
  intro heq
  rw [heq, isMedian_chiSquareMeasure_one_iff] at hm
  linarith [cdfQuantile_three_quarters_sq_mem_Ioo.2]

/-- **Raw ancestry products need not measure interaction tagging.** In the balanced four-cell
design take independent standardized genotypes in `{-1,1}` and dosage `Lᵢ = Gᵢ + 1` in `{0,2}`.
The raw ancestry product has squared correlation `1/3` with the causal product. Removing its
intercept and two main effects gives the causal product itself, of squared correlation `1`;
that product is orthogonal to each nuisance column in the four cells.

Sources: Aschard et al. (2015), Methods, equations (3)–(6); counterexample to using the raw
product correlation in a main-effect-adjusted Wald regression, derived here. -/
theorem rawAncestryProduct_counterexample :
    let g₁ : ℕ → ℝ := fun i ↦ if i % 4 < 2 then -1 else 1
    let g₂ : ℕ → ℝ := fun i ↦ if i % 2 = 0 then -1 else 1
    let l₁ := fun i ↦ g₁ i + 1
    let l₂ := fun i ↦ g₂ i + 1
    let C := fun i ↦ g₁ i * g₂ i
    let L := fun i ↦ l₁ i * l₂ i
    let R := fun i ↦ L i - l₁ i - l₂ i + 1
    sampleCorrSq C L 4 = 1 / 3 ∧ (∀ i, R i = C i) ∧ sampleCorrSq C R 4 = 1 ∧
      sampleMean R 4 = 0 ∧ sampleMean (R * l₁) 4 = 0 ∧ sampleMean (R * l₂) 4 = 0 := by
  dsimp only
  refine ⟨?_, fun i ↦ by ring, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [sampleCorrSq, sampleMean, Finset.sum_range_succ, Pi.mul_apply]

/-- Adding causal variants with same-sign weighted covariances cannot decrease the *unnormalized*
ancestry covariance: the covariance of a weighted genetic score with ancestry is the sum of its
weighted covariances, and is at least each term when every term is nonnegative. This is not a
monotonicity assertion about correlation or power, which also involve the variance of the score.

Sources: Aschard et al. (2015), Methods, “Genetic model”, equation (2), and “Multiple causal
SNPs per segment”; the covariance identity and inequality are derived here. -/
theorem multilocus_ancestry_covariance {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (G : ι → Ω → ℝ) (w : ι → ℝ) (L : Ω → ℝ)
    (hG : ∀ i, MemLp (G i) 2 P) (hL : MemLp L 2 P)
    (hw : ∀ i, 0 ≤ w i * cov[G i, L; P]) :
    cov[∑ i, w i • G i, L; P] = ∑ i, w i * cov[G i, L; P] ∧
      ∀ j, w j * cov[G j, L; P] ≤ cov[∑ i, w i • G i, L; P] := by
  rw [covariance_sum_left (fun i ↦ (hG i).const_smul (w i)) hL]
  simp only [covariance_smul_left]
  exact ⟨trivial, fun j ↦ Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ j)⟩

/-- **Positive effects alone need not improve ancestry tagging.** Across eight equally weighted
rows, let `g` alternate between `-1` and `1`, let dosage `l = g+1`, and reverse `g` in two
rows to form a second genotype `h`. Its mean cross-product with centered ancestry is positive
(`1/2`), yet adding it with coefficient `+1` reduces the squared correlation with ancestry from
`1` to `3/4`. In contrast, two variants with identical genotype columns both contribute to
`g+g`, which a single tag `g` tracks perfectly.

Sources: Aschard et al. (2015), Results, “Multiple causal SNPs per segment”, Figure 3;
counterexamples to unconditional monotonicity and single-variant tagging derived here. -/
theorem positiveEffects_tagging_counterexample :
    let g : ℕ → ℝ := fun i ↦ if i % 2 = 0 then -1 else 1
    let h := fun i ↦ if i % 8 < 2 then -g i else g i
    let l := fun i ↦ g i + 1
    sampleMean (h * g) 8 = 1 / 2 ∧ sampleCorrSq g l 8 = 1 ∧
      sampleCorrSq (g + h) l 8 = 3 / 4 ∧ sampleCorrSq (g + g) g 8 = 1 := by
  norm_num [sampleCorrSq, sampleMean, Finset.sum_range_succ, Pi.mul_apply, Pi.add_apply]

end Domains.Biology.StatisticalGenetics.LocalAncestryInteraction
