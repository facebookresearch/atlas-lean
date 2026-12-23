/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Algebra.BigOperators.Balance
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.NNReal.Defs

/-! # Iterative sure independence screening with the SCAD penalty -/

namespace WantedExt.Biology.IterativeSureIndependenceScreeningSCADWanted

open MeasureTheory ProbabilityTheory

@[expose] public section

/-- A linear genetic model for `n` observations of `p` SNPs on the probability space `(Ω, P)`: an
overall mean `μ` (`mean`), SNP effects `β` (`effect`), a standard deviation `σ ≥ 0` (`sigma`) and
a noise vector `ε : Ω → ℝⁿ` (`noise`) whose law under `P` is the multivariate Gaussian
`MVNₙ(0, σ² I)`. -/
structure GeneticModel (n p : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  mean : ℝ
  effect : Fin p → ℝ
  sigma : NNReal
  noise : Ω → EuclideanSpace ℝ (Fin n)
  noise_law : HasLaw noise
    (multivariateGaussian 0 ((sigma : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P

/-- The trait `μ + ∑ᵢ Xᵢ βᵢ + ε` at one observation of the noise vector. -/
noncomputable def phenotype {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : GeneticModel n p Ω P) (X : Matrix (Fin n) (Fin p) ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => M.mean + ∑ j, X k j * M.effect j + M.noise ω k)

/-- Center and scale each genotype column separately by its sample standard deviation. -/
noncomputable def standardizedGenotypes {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun k j => Fintype.balance (fun i => X i j) k /
    Real.sqrt (MathlibExt.Probability.FiniteProbability.sampleVarUnbiased (fun i => X i j))

/-- The SCAD (smoothly clipped absolute deviation) penalty with parameters `λ` (`lam`) and `γ`
(`gamma`) at `t ≥ 0`: `λ t` if `t ≤ λ`, `(γ λ t − (t² + λ²)/2) / (γ − 1)` if `λ < t ≤ γ λ`, and
`λ² (γ + 1) / 2` if `γ λ < t`. -/
noncomputable def scadPenalty (lam gamma : ℝ) (t : NNReal) : ℝ :=
  if (t : ℝ) ≤ lam then lam * t
  else if (t : ℝ) ≤ gamma * lam then
    (gamma * lam * t - ((t : ℝ) ^ 2 + lam ^ 2) / 2) / (gamma - 1)
  else lam ^ 2 * (gamma + 1) / 2

/-- Coefficients are zero outside the screened set. -/
def SupportedOn {p : ℕ} (s : Finset (Fin p)) (β : Fin p → ℝ) : Prop :=
  Function.support β ⊆ (s : Set (Fin p))

/-- `∑ₖ (rₖ − ∑_{j ∈ s} Z_{kj} βⱼ)² + ∑_{j ∈ s} scadPenalty lam gamma |βⱼ|`: the residual sum of
squares of `r` on the columns of `Z` in `s`, with no intercept, plus the SCAD penalties of those
coefficients. -/
noncomputable def scadObjective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (lam gamma : ℝ) (s : Finset (Fin p))
    (β : Fin p → ℝ) : ℝ :=
  (∑ k, (r k - ∑ j ∈ s, Z k j * β j) ^ 2) +
    ∑ j ∈ s, scadPenalty lam gamma ⟨|β j|, abs_nonneg (β j)⟩

/-- The span of the all-ones vector and the columns of `Z` indexed by `s`. -/
noncomputable def conditioningSpace {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    ({WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))} ∪
      Set.range (fun j : s => WithLp.toLp 2 (fun k => Z k j)))

/-- The SNPs `j ∉ s` such that column `j` of `Z` and the response `r` both have positive variance
over the `n` observations and `significant s c` holds, where `c` is the Pearson correlation of
column `j` of `Z` with `r` over the `n` observations. -/
noncomputable def screen {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (significant : Finset (Fin p) → ℝ → Prop)
    (s : Finset (Fin p)) : Finset (Fin p) := by
  classical
  let ν := uniformOn (Set.univ : Set (Fin n))
  exact Finset.univ.filter fun j =>
    j ∉ s ∧ 0 < Var[fun k => Z k j; ν] ∧ 0 < Var[fun k => r k; ν] ∧
      significant s
        (cov[fun k => Z k j, fun k => r k; ν] /
          (Real.sqrt Var[fun k => Z k j; ν] * Real.sqrt Var[fun k => r k; ν]))

/-- Fixed-effect design containing the intercept and the supplied covariate columns. -/
def fixedEffectDesign {n q : ℕ} (C : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin n) (Unit ⊕ Fin q) ℝ :=
  fun k j => Sum.elim (fun _ => 1) (fun i => C k i) j

open Classical in
/-- A run of `rounds` rounds of residual screening and SCAD fitting: selected sets
`S₀ = ∅, S₁, …, S_rounds` and coefficient vectors such that, in round `k`, with `r` the residual
of `y` after orthogonal projection onto the span of the all-ones vector and the columns of `Z` in
`S_k`, and `T = screen Z r significant S_k`, the round's coefficient vector vanishes outside `T`
and minimizes `scadObjective Z r lam gamma T` over the vectors vanishing outside `T`, and
`S_{k+1}` is `S_k` together with the `j ∈ T` whose coefficient is nonzero; together with the
union `U` of the selected sets and the value of `mixedModelEstimator` at `U`, the columns of `X`
in `U`, `fixedEffectDesign C` and `rawTrait`. -/
structure ScreeningRun {n p q : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ)
    (y rawTrait : EuclideanSpace ℝ (Fin n)) (C : Matrix (Fin n) (Fin q) ℝ)
    (lam gamma : ℝ) (significant : Finset (Fin p) → ℝ → Prop) (rounds : ℕ)
    (mixedModelEstimator : (s : Finset (Fin p)) → Matrix (Fin n) s ℝ →
      Matrix (Fin n) (Unit ⊕ Fin q) ℝ → EuclideanSpace ℝ (Fin n) →
      (s → ℝ) × (s → ℝ)) where
  selected : Fin (rounds + 1) → Finset (Fin p)
  coefficient : Fin rounds → Fin p → ℝ
  initial : selected 0 = ∅
  step : ∀ k : Fin rounds,
    let s := selected k.castSucc
    let r := (conditioningSpace Z s)ᗮ.starProjection y
    let candidates := screen Z r significant s
    SupportedOn candidates (coefficient k) ∧
      IsMinOn (scadObjective Z r lam gamma candidates) {β | SupportedOn candidates β}
        (coefficient k) ∧
      selected k.succ = s ∪ candidates.filter (fun j => coefficient k j ≠ 0)
  unionSelected : Finset (Fin p)
  union_eq : unionSelected = Finset.univ.biUnion selected
  result : (unionSelected → ℝ) × (unionSelected → ℝ)
  result_eq : result = mixedModelEstimator unionSelected (fun k j => X k j)
    (fixedEffectDesign C) rawTrait

end

private lemma scadPenalty_abs (lam gamma x : ℝ) :
    scadPenalty lam gamma ⟨|x|, abs_nonneg x⟩ =
      if |x| ≤ lam then lam * |x|
      else if |x| ≤ gamma * lam then
        (gamma * lam * |x| - (|x| ^ 2 + lam ^ 2) / 2) / (gamma - 1)
      else lam ^ 2 * (gamma + 1) / 2 := rfl

private lemma scad_continuous {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 2 < gamma) :
    Continuous fun x : ℝ => scadPenalty lam gamma ⟨|x|, abs_nonneg x⟩ := by
  have h : lam ≤ gamma * lam := le_mul_of_one_le_left hlam.le (by linarith)
  have hne : gamma - 1 ≠ 0 := by linarith
  simp only [scadPenalty_abs]
  refine Continuous.if_le (by fun_prop) ?_ continuous_id.abs continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id.abs continuous_const ?_
    intro x hx
    change |x| = gamma * lam at hx
    rw [hx]
    field_simp
    ring
  · intro x hx
    change |x| = lam at hx
    rw [hx, ite_eq_left h]
    field_simp
    ring

private lemma scad_le_cap {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 2 < gamma) (x : ℝ) :
    scadPenalty lam gamma ⟨|x|, abs_nonneg x⟩ ≤ lam ^ 2 * (gamma + 1) / 2 := by
  simp only [scadPenalty_abs]
  split_ifs with h
  · nlinarith [mul_le_mul_of_nonneg_left h hlam.le,
      mul_nonneg (sq_nonneg lam) (show 0 ≤ gamma - 1 by linarith)]
  · rw [div_le_iff₀ (by linarith : 0 < gamma - 1)]
    nlinarith [sq_nonneg (|x| - gamma * lam)]
  · exact le_rfl

private lemma exists_min_flat_penalty {n p : ℕ} (A : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin p)) (ρ : ℝ → ℝ) (hc : Continuous ρ)
    (B cap : ℝ) (hB : 0 ≤ B) (hle : ∀ x, ρ x ≤ cap) (hflat : ∀ x, B < |x| → ρ x = cap) :
    ∃ x, ∀ y, ‖r - A x‖ ^ 2 + ∑ j ∈ s, ρ (x j) ≤ ‖r - A y‖ ^ 2 + ∑ j ∈ s, ρ (y j) := by
  let loss (x : Fin p → ℝ) := ‖r - A x‖ ^ 2 + ∑ j ∈ s, ρ (x j)
  have candidate (t : Finset (Fin p)) : ∃ x, ∀ y : Fin p → ℝ,
      (∀ j, j ∈ t ↔ B < |y j|) → loss x ≤ loss y := by
    let cut : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
      LinearMap.pi fun j => if j ∈ t then LinearMap.proj j else 0
    have cut_apply (x : Fin p → ℝ) (j : Fin p) : cut x j = if j ∈ t then x j else 0 := by
      by_cases h : j ∈ t <;> simp [cut, h]
    let K := (A.comp cut).range
    let score (x : Fin p → ℝ) := Metric.infDist (r - A x) (K : Set _) ^ 2 +
      ∑ j ∈ s, if j ∈ t then cap else ρ (x j)
    have hscore : Continuous score := by
      have hr : Continuous fun x => r - A x :=
        continuous_const.sub A.continuous_of_finiteDimensional
      have hd : Continuous fun x => Metric.infDist (r - A x) (K : Set _) := by fun_prop
      refine (hd.pow 2).add (continuous_finsetSum s fun j _ => ?_)
      by_cases h : j ∈ t
      · simp only [ite_eq_left h]
        exact continuous_const
      · simp only [ite_eq_right h]
        exact hc.comp (continuous_apply j)
    let box := Set.Icc (fun _ : Fin p => -B) (fun _ => B)
    have hbox : box.Nonempty := Set.nonempty_Icc.mpr fun _ => neg_le_self hB
    obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn hbox hscore.continuousOn
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (K.starProjection_apply_mem (r - A x))
    change A (cut v) = _ at hv
    refine ⟨x + cut v, fun y hy => ?_⟩
    have hybox : y - cut y ∈ box := by
      have h (j) : |(y - cut y) j| ≤ B := by
        rw [Pi.sub_apply, cut_apply]
        split
        · simpa using hB
        · simpa using le_of_not_gt (mt (hy j).mpr ‹j ∉ t›)
      exact ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩
    calc
      loss (x + cut v) ≤ score x := by
        refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
        · rw [map_add, ← sub_sub, hv, ← dist_eq_norm, K.dist_starProjection_eq_infDist]
        · rw [Pi.add_apply, cut_apply]
          split
          · exact hle _
          · simp
      _ ≤ score (y - cut y) := isMinOn_iff.mp hx _ hybox
      _ ≤ loss y := by
        refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
        · have hmem : A (cut y) ∈ K := LinearMap.mem_range_self _ y
          have h := Metric.infDist_le_dist_of_mem (x := r - A (y - cut y)) hmem
          rw [dist_eq_norm, sub_sub, ← map_add, sub_add_cancel] at h
          exact pow_le_pow_left₀ Metric.infDist_nonneg h 2
        · rw [Pi.sub_apply, cut_apply]
          split
          · rw [hflat _ ((hy j).mp ‹j ∈ t›)]
          · simp
  choose x hx using candidate
  obtain ⟨t, _, ht⟩ := Finset.univ.exists_min_image (fun t => loss (x t)) Finset.univ_nonempty
  refine ⟨x t, fun y => ?_⟩
  let u := Finset.univ.filter fun j => B < |y j|
  exact (ht u (Finset.mem_univ _)).trans (hx u y (by simp [u]))

private lemma exists_scad_min {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 2 < gamma)
    (s : Finset (Fin p)) : ∃ β, SupportedOn s β ∧
      IsMinOn (scadObjective Z r lam gamma s) {x | SupportedOn s x} β := by
  let A : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun β => WithLp.toLp 2 fun k => ∑ j ∈ s, Z k j * β j
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }
  let ρ (x : ℝ) := scadPenalty lam gamma ⟨|x|, abs_nonneg x⟩
  have h : lam ≤ gamma * lam := le_mul_of_one_le_left hlam.le (by linarith)
  obtain ⟨x, hx⟩ := exists_min_flat_penalty A r s ρ (scad_continuous hlam hgamma)
    (gamma * lam) _ (hlam.le.trans h) (scad_le_cap hlam hgamma) (by
      intro y hy
      simp [ρ, scadPenalty_abs, not_le.mpr hy, not_le.mpr (h.trans_lt hy)])
  refine ⟨(s : Set (Fin p)).indicator x, Set.support_indicator_subset, isMinOn_iff.mpr ?_⟩
  intro y _
  have hxy := hx y
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hxy
  change scadObjective Z r lam gamma s x ≤ scadObjective Z r lam gamma s y at hxy
  refine le_trans (le_of_eq ?_) hxy
  unfold scadObjective
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)]
  · exact Finset.sum_congr rfl fun j hj =>
      congrArg ρ (Set.indicator_of_mem (Finset.mem_coe.mpr hj) x)

/-- Construct iterative sure independence screening with SCAD for an OLS-corrected trait
following `y = μ + ∑ᵢ Xᵢ βᵢ + ε`, with `ε ∼ MVNₙ(0, σ² I)`.

The source states: "We center each input variables so that the observed mean is 0, and scale
each predictor so that the sample standard deviation is 1." Each genotype column is centered
and scaled separately, the sample standard deviation being taken with divisor `n − 1`, which the
source does not specify, and the corrected response is centered
before the no-intercept SCAD objective. At least two observations and positive sample deviations
of the input columns supply the conditions needed for this convention.

Following the source's ISIS paragraph, regress the response on the selected SNPs and use
"the residuals as the new responses" for marginal screening and SCAD on the remaining variables.
Each round correlates original standardized candidate columns with the response residual,
fits that residual on only newly screened candidates, and adds their nonzero coefficients.
This gives the source's `T₁ ∪ T₂` construction and its cumulative iteration. Every unselected
SNP is reconsidered, allowing jointly relevant SNPs to enter in later rounds.

The SCAD parameters satisfy `λ > 0` and `γ > 2`; its input is `|βⱼ| ≥ 0` and its three
branches are `λt`, `(γλt − (t² + λ²)/2)/(γ − 1)`, and `λ²(γ + 1)/2`, with boundaries
`t ≤ λ`, `λ < t ≤ γλ`, and `γλ < t`, respectively. The significance predicate and positive
number of rounds are supplied rather than fixing a threshold or stopping rule. Screening
excludes zero-variance responses or predictors. The qualitative setting `p ≫ n` is weakened
to `n < p`; no screening probability or oracle-property guarantee is asserted.

The original trait, an explicit intercept-plus-covariate design spanning the fixed covariates,
and the original genotype matrix restricted to the selected union are passed to the supplied
multi-locus mixed-model estimator for effect estimation and testing.

Sources: C. L. Tamba, Y. L. Ni and Y. M. Zhang, "Iterative sure independence screening
EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies", PLoS
Computational Biology (2017), Methods, "Genetic model", "SCAD", equations (1)–(4), and
"Iterative Sure Independence Screening-EM Bayesian LASSO", including the estimation model (10),
https://doi.org/10.1371/journal.pcbi.1005357; J. Fan and R. Li, "Variable selection via
nonconcave penalized likelihood and its oracle properties", Journal of the American
Statistical Association 96 (2001), 1348–1360, https://doi.org/10.1198/016214501753382273. -/
public noncomputable def iterativeSureIndependenceScreeningSCAD (n p : ℕ) (hn : 2 ≤ n)
    (hp : n < p) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GeneticModel n p Ω P)
    (X : Matrix (Fin n) (Fin p) ℝ) (ω : Ω)
    (hX : ∀ j, 0 < Real.sqrt
      (MathlibExt.Probability.FiniteProbability.sampleVarUnbiased (fun k => X k j)))
    (fixedCovariates : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (q : ℕ) (C : Matrix (Fin n) (Fin q) ℝ)
    (hcovariates : Submodule.span ℝ
      (Set.range (fun j => WithLp.toLp 2 (fun k => C k j))) = fixedCovariates)
    (rawTrait : EuclideanSpace ℝ (Fin n))
    (hcorrected : phenotype M X ω = fixedCovariatesᗮ.starProjection rawTrait)
    (lam gamma : ℝ) (hlam : 0 < lam) (hgamma : 2 < gamma)
    (significant : Finset (Fin p) → ℝ → Prop) (rounds : ℕ) (hrounds : 0 < rounds)
    (mixedModelEstimator : (s : Finset (Fin p)) → Matrix (Fin n) s ℝ →
      Matrix (Fin n) (Unit ⊕ Fin q) ℝ → EuclideanSpace ℝ (Fin n) →
      (s → ℝ) × (s → ℝ)) :
    ScreeningRun X (standardizedGenotypes X)
      (WithLp.toLp 2 (Fintype.balance (fun k => phenotype M X ω k))) rawTrait C
      lam gamma significant rounds mixedModelEstimator := by
  -- The model's probability law, sample-size, standardization and round-count conditions
  -- restrict the inputs, not the pointwise fit: division is total and iteration starts at zero.
  have _ := (inferInstance : IsProbabilityMeasure P)
  have _ := hn
  have _ := hp
  have _ := hX
  have _ := hrounds
  classical
  rw [hcorrected, ← hcovariates]
  let Z := standardizedGenotypes X
  let F := Submodule.span ℝ (Set.range (fun j => WithLp.toLp 2 (fun k => C k j)))
  let y := WithLp.toLp 2 (Fintype.balance (fun k => Fᗮ.starProjection rawTrait k))
  let residual (s : Finset (Fin p)) := (conditioningSpace Z s)ᗮ.starProjection y
  let candidates (s : Finset (Fin p)) := screen Z (residual s) significant s
  choose fit hfit using fun s => exists_scad_min Z (residual s) hlam hgamma (candidates s)
  let update (s : Finset (Fin p)) := s ∪ (candidates s).filter fun j => fit s j ≠ 0
  let selected (k : Fin (rounds + 1)) := update^[k.val] ∅
  let U := Finset.univ.biUnion selected
  exact
    { selected := selected
      coefficient := fun k => fit (selected k.castSucc)
      initial := rfl
      step := fun k => ⟨(hfit _).1, (hfit _).2, Function.iterate_succ_apply' update k.val ∅⟩
      unionSelected := U
      union_eq := rfl
      result := mixedModelEstimator U (fun k j => X k j) (fixedEffectDesign C) rawTrait
      result_eq := rfl }

end WantedExt.Biology.IterativeSureIndependenceScreeningSCADWanted
