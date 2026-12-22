/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.RegionalHeterogeneity
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Binomial GLM interaction test for intratumour heterogeneity

The quasi-binomial interaction test of Yates et al. on the read counts of a panel of genes
observed in several samples of each tumour: the additive (main-effect) logit space, the scaled
deviances of the full model and of each gene-specific model against it, their chi-square reference
p-values, and the Benjamini–Hochberg correction across tumours. `binomialGLMInteractionTest`
assembles them for every tumour.

The facts the construction records are derived here. The additive predictors
`(i, j) ↦ α i + β j` are the range of a linear map whose kernel is the line of the pairs
`(c, -c)` of constants, so they span `g + b - 1` dimensions and the interaction quotient has
dimension `g * b - (g + b - 1) = (g - 1) * (b - 1)`. With two genes and two samples, an
interaction of one gene with one sample is not additive, so each gene-specific model has
positive reference degrees of freedom. The binomial log likelihood is at most zero and the
alternatives contain the additive space, so the likelihood suprema are finite and the scaled
deviances are nonnegative. Chi-square laws with positive degrees of freedom are probability
measures, so every reference tail lies in `[0, 1]`; at level `1` the last BH threshold is
`m / m = 1`, so the BH step-up rule rejects every tumour and each BH adjustment set is nonempty.

## References

* L. R. Yates et al., "Subclonal diversification of primary breast cancer revealed by
  multiregion sequencing", Nature Medicine 21 (2015), 751–759, Online Methods, "Measuring
  heterogeneity in targeted capture data", part (iv), "Testing for heterogeneity",
  https://doi.org/10.1038/nm.3886.
-/

@[expose] public section

namespace WantedExt.Biology.BinomialGLMInteractionWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.RegionalHeterogeneity
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped BigOperators

/-- Success probability of gene `i` in sample `j`: the inverse logit of the gene effect `α i` plus
the sample-wide cellularity shift `β j` plus the departure `γ i j`. -/
noncomputable def successProbability {g b : ℕ} (α : Fin g → ℝ) (β : Fin b → ℝ)
    (γ : Fin g → Fin b → ℝ) (i : Fin g) (j : Fin b) : ℝ :=
  Real.sigmoid (α i + β j + γ i j)

/-- Sum-to-zero constraints: the sample effects `β j` sum to zero, and the interactions `γ i j` sum
to zero over samples for each gene and over genes for each sample. -/
def CenteredEffects {g b : ℕ} (β : Fin b → ℝ) (γ : Fin g → Fin b → ℝ) : Prop :=
  (∑ j, β j) = 0 ∧ (∀ i, (∑ j, γ i j) = 0) ∧ (∀ j, (∑ i, γ i j) = 0)

/-- Quasi-binomial moments for real-valued latent quasi-counts with finite second moments.
No support bound is imposed on these variables; the observed reads retain `Panel`'s bounds. -/
def OverdispersedBinomial {g b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Panel g b) (X : Fin g → Fin b → Ω → ℝ)
    (α : Fin g → ℝ) (β : Fin b → ℝ) (γ : Fin g → Fin b → ℝ) (φ : ℝ) : Prop :=
  1 ≤ φ ∧ ∀ i j,
    Measurable (X i j) ∧ MemLp (X i j) 2 P ∧
    (∫ ω, X i j ω ∂P) = (s.read i j).depth * successProbability α β γ i j ∧
    variance (X i j) P =
      φ * (s.read i j).depth * successProbability α β γ i j *
        (1 - successProbability α β γ i j)

/-- Additive logit predictors; their quotient in the full predictor space is the interaction
space, so its dimension counts identifiable interactions independently of coordinates. -/
def mainEffectSpace (g b : ℕ) : Submodule ℝ (Fin g → Fin b → ℝ) where
  carrier := {η | ∃ α : Fin g → ℝ, ∃ β : Fin b → ℝ, ∀ i j, η i j = α i + β j}
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro η ζ ⟨α, β, hη⟩ ⟨α', β', hζ⟩
    exact ⟨α + α', β + β', fun i j => by simp [hη i j, hζ i j]; ring⟩
  smul_mem' := by
    rintro c η ⟨α, β, hη⟩
    exact ⟨c • α, c • β, fun i j => by simp [hη i j, mul_add]⟩

/-- The tumour-wide interaction null: every interaction vanishes, `γ i j = 0` for all genes `i` and
samples `j`. -/
def InteractionNull {g b : ℕ} (γ : Fin g → Fin b → ℝ) : Prop :=
  ∀ i j, γ i j = 0

/-- The gene-specific null: all interactions of the selected gene `k` vanish, `γ k j = 0` for every
sample `j`. -/
def GeneInteractionNull {g b : ℕ} (γ : Fin g → Fin b → ℝ) (k : Fin g) : Prop :=
  ∀ j, γ k j = 0

/-- The alternative for a gene-specific test adds sample interactions on that gene alone. -/
def geneOnlySpace (g b : ℕ) (k : Fin g) : Set (Fin g → Fin b → ℝ) :=
  {η | ∃ α : Fin g → ℝ, ∃ β δ : Fin b → ℝ,
    ∀ i j, η i j = α i + β j + if i = k then δ j else 0}

/-- Gene-specific reference degrees of freedom are the increase in identifiable model dimension. -/
noncomputable def geneDegreesOfFreedom (g b : ℕ) (k : Fin g) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (geneOnlySpace g b k)) -
    Module.finrank ℝ (mainEffectSpace g b)

/-- Binomial log likelihood up to the parameter-independent combinatorial constant. -/
noncomputable def binomialLogLik {g b : ℕ} (s : Panel g b)
    (η : Fin g → Fin b → ℝ) : ℝ :=
  ∑ i, ∑ j, ((s.read i j).variant * Real.log (Real.sigmoid (η i j)) +
    ((s.read i j).depth - (s.read i j).variant : ℕ) *
      Real.log (1 - Real.sigmoid (η i j)))

/-- A likelihood supremum allows boundary fits without assuming a finite logistic maximizer. -/
noncomputable def fittedLogLik {g b : ℕ} (s : Panel g b)
    (S : Set (Fin g → Fin b → ℝ)) : ℝ :=
  sSup (binomialLogLik s '' S)

/-- Twice the fitted log-likelihood improvement over the additive null, divided by dispersion. -/
noncomputable def scaledDeviance {g b : ℕ} (s : Panel g b) (φ : ℝ)
    (S : Set (Fin g → Fin b → ℝ)) : ℝ :=
  2 * (fittedLogLik s S - fittedLogLik s (mainEffectSpace g b)) / φ

/-- Chi-square reference tail: gamma shape `d / 2` and rate `1 / 2`, for positive `d`. -/
noncomputable def referencePValue (d : ℕ) (D : ℝ) : ℝ :=
  (gammaMeasure ((d : ℝ) / 2) (1 / 2)).real (Set.Ioi D)

/-- Significance levels in `[0, 1]` at which the BH step-up rule rejects a tumour. -/
def bhRejectionLevels {m : ℕ} (p : Fin m → ℝ) (t : Fin m) : Set ℝ :=
  {q : ℝ | q ∈ Set.Icc 0 1 ∧
    p t ≤ q * stepUpIndex (fun k => q * k / m) p / m}

/-- BH adjusted p-value: the infimum of the significance levels in `[0, 1]` at which the BH step-up
rule rejects (`bhRejectionLevels`). -/
noncomputable def bhAdjustedPValue {m : ℕ} (p : Fin m → ℝ) (t : Fin m) : ℝ :=
  sInf (bhRejectionLevels p t)

/-- An observed tumour's interaction tests and its p-value after correction across tumours. -/
structure TestResult (g : ℕ) where
  statistic : ℝ
  geneStatistic : Fin g → ℝ
  genePValue : Fin g → ℝ
  pValue : ℝ
  adjustedPValue : ℝ
  nullHypothesis : Prop
  geneNullHypothesis : Fin g → Prop
  geneRejectsNull : Fin g → Prop
  rejectsNull : Prop
  heterogeneous : Prop

end WantedExt.Biology.BinomialGLMInteractionWanted

end

-- The construction's own facts are private; its body is not exposed, so it may use them.
public section

namespace WantedExt.Biology.BinomialGLMInteractionWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.RegionalHeterogeneity
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped BigOperators

/-! ### Facts used by the construction -/

-- The binomial log likelihood is at most zero: the inverse logit and its complement lie in
-- `[0, 1]`, so both logarithms are nonpositive, and the read counts are nonnegative.
private theorem binomialLogLik_nonpos {g b : ℕ} (s : Panel g b) (η : Fin g → Fin b → ℝ) :
    binomialLogLik s η ≤ 0 := by
  unfold binomialLogLik
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  have h₁ : Real.log (Real.sigmoid (η i j)) ≤ 0 :=
    Real.log_nonpos (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)
  have h₂ : Real.log (1 - Real.sigmoid (η i j)) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr (Real.sigmoid_le_one _))
      (sub_le_self _ (Real.sigmoid_nonneg _))
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h₁)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h₂)

-- Enlarging the fitted set beyond the additive space does not lower the likelihood supremum.
private theorem fittedLogLik_mainEffectSpace_le {g b : ℕ} (s : Panel g b)
    {S : Set (Fin g → Fin b → ℝ)} (hS : (mainEffectSpace g b : Set (Fin g → Fin b → ℝ)) ⊆ S) :
    fittedLogLik s (mainEffectSpace g b) ≤ fittedLogLik s S := by
  refine csSup_le_csSup ⟨0, ?_⟩ ⟨_, 0, (mainEffectSpace g b).zero_mem, rfl⟩ (Set.image_mono hS)
  rintro _ ⟨η, -, rfl⟩
  exact binomialLogLik_nonpos s η

-- A scaled deviance against the additive model is nonnegative for a nonnegative dispersion.
private theorem scaledDeviance_nonneg {g b : ℕ} (s : Panel g b) {φ : ℝ} (hφ : 0 ≤ φ)
    {S : Set (Fin g → Fin b → ℝ)} (hS : (mainEffectSpace g b : Set (Fin g → Fin b → ℝ)) ⊆ S) :
    0 ≤ scaledDeviance s φ S :=
  div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (fittedLogLik_mainEffectSpace_le s hS))) hφ

-- Taking no gene-specific interaction shows that the additive space is in each gene-only space.
private theorem mainEffectSpace_subset_geneOnlySpace (g b : ℕ) (k : Fin g) :
    (mainEffectSpace g b : Set (Fin g → Fin b → ℝ)) ⊆ geneOnlySpace g b k := by
  rintro η ⟨α, β, hη⟩
  exact ⟨α, β, 0, fun i j => by simp [hη i j]⟩

-- The additive predictors as the range of the linear map `(α, β) ↦ (i, j) ↦ α i + β j`.
private def additive (g b : ℕ) : ((Fin g → ℝ) × (Fin b → ℝ)) →ₗ[ℝ] (Fin g → Fin b → ℝ) where
  toFun x i j := x.1 i + x.2 j
  map_add' x y := by
    ext i j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c x := by
    ext i j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem range_additive (g b : ℕ) :
    LinearMap.range (additive g b) = mainEffectSpace g b := by
  ext η
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, fun i j => rfl⟩
  · rintro ⟨α, β, hη⟩
    exact ⟨(α, β), funext fun i => funext fun j => (hη i j).symm⟩

-- With a gene and a sample, `α i + β j = 0` for all `i, j` forces `α = c` and `β = -c`.
private theorem ker_additive {g b : ℕ} (hg : 0 < g) (hb : 0 < b) :
    LinearMap.ker (additive g b) = Submodule.span ℝ {((1 : Fin g → ℝ), (-1 : Fin b → ℝ))} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h : ∀ i j, x.1 i + x.2 j = 0 := fun i j => congrFun (congrFun hx i) j
    refine ⟨x.1 ⟨0, hg⟩, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
    · have h₁ := h i ⟨0, hb⟩
      have h₂ := h ⟨0, hg⟩ ⟨0, hb⟩
      simp only [Prod.smul_fst, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith
    · have h₁ := h ⟨0, hg⟩ j
      simp only [Prod.smul_snd, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul,
        mul_neg, mul_one]
      linarith
  · rintro ⟨c, rfl⟩
    ext i j
    simp [additive]

-- Rank–nullity for `additive`: `g + b` parameters minus the one-dimensional kernel.
private theorem finrank_mainEffectSpace {g b : ℕ} (hg : 0 < g) (hb : 0 < b) :
    Module.finrank ℝ (mainEffectSpace g b) = g + b - 1 := by
  have hv : ((1 : Fin g → ℝ), (-1 : Fin b → ℝ)) ≠ 0 := fun h => by
    have := congrFun (congrArg Prod.fst h) ⟨0, hg⟩
    simp at this
  have hrn := LinearMap.finrank_range_add_finrank_ker (additive g b)
  rw [range_additive, ker_additive hg hb, finrank_span_singleton hv, Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  omega

-- The full predictor space has dimension `g * b`, so the interaction quotient has dimension
-- `g * b - (g + b - 1) = (g - 1) * (b - 1)`.
private theorem finrank_quotient_mainEffectSpace {g b : ℕ} (hg : 0 < g) (hb : 0 < b) :
    Module.finrank ℝ ((Fin g → Fin b → ℝ) ⧸ mainEffectSpace g b) = (g - 1) * (b - 1) := by
  have h := Submodule.finrank_quotient_add_finrank (mainEffectSpace g b)
  have hV : Module.finrank ℝ (Fin g → Fin b → ℝ) = g * b := by
    simp [Module.finrank_pi_fintype]
  rw [finrank_mainEffectSpace hg hb, hV] at h
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h₁ : g' + 1 + (b' + 1) - 1 = g' + b' + 1 := by omega
  have h₂ : (g' + 1) * (b' + 1) = g' * b' + (g' + b' + 1) := by ring
  rw [h₁, h₂] at h
  simpa using Nat.add_right_cancel h

-- With two genes and two samples, the interaction of gene `k` with one sample is not additive,
-- so the span of the gene-only space strictly contains the additive space.
private theorem finrank_mainEffectSpace_lt {g b : ℕ} (hg : 2 ≤ g) (hb : 2 ≤ b) (k : Fin g) :
    Module.finrank ℝ (mainEffectSpace g b) <
      Module.finrank ℝ (Submodule.span ℝ (geneOnlySpace g b k)) := by
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.mpr hg
  obtain ⟨k', hk'⟩ := exists_ne k
  let j₀ : Fin b := ⟨0, by omega⟩
  let j₁ : Fin b := ⟨1, by omega⟩
  have hj : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  apply Submodule.finrank_lt_finrank_of_lt
  refine IsConcreteLE.lt_iff_le_and_exists.mpr ⟨fun η hη =>
    Submodule.subset_span (mainEffectSpace_subset_geneOnlySpace g b k hη), ?_⟩
  refine ⟨fun i j => if i = k then (if j = j₀ then 1 else 0) else 0,
    Submodule.subset_span ⟨0, 0, fun j => if j = j₀ then 1 else 0, fun i j => by simp⟩, ?_⟩
  rintro ⟨α, β, h⟩
  have h₁ := h k j₀
  have h₂ := h k j₁
  have h₃ := h k' j₀
  have h₄ := h k' j₁
  simp [hk', hj] at h₁ h₂ h₃ h₄
  linarith

-- A chi-square tail with positive degrees of freedom is a probability.
private theorem referencePValue_mem_Icc {d : ℕ} (hd : 0 < d) (D : ℝ) :
    referencePValue d D ∈ Set.Icc 0 1 := by
  have := isProbabilityMeasure_gammaMeasure (a := (d : ℝ) / 2) (r := 1 / 2)
    (div_pos (Nat.cast_pos.mpr hd) two_pos) (by norm_num)
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

-- At level `1` the last BH threshold is `m / m = 1`, so the step-up index is `m` and every
-- p-value at most `1` is rejected.
private theorem one_mem_bhRejectionLevels {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    (hp : ∀ u, p u ≤ 1) (t : Fin m) : (1 : ℝ) ∈ bhRejectionLevels p t := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlast : (1 : ℝ) * m / m = 1 := by field_simp
  have hidx : stepUpIndex (fun k => (1 : ℝ) * k / m) p = m := by
    refine le_antisymm (stepUpIndex_le _ _) (le_stepUpIndex le_rfl ?_)
    rw [hlast, numBelow, Finset.filter_true_of_mem fun u _ => hp u, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [hidx, hlast]
  exact hp t

/-- **Binomial GLM interaction test for intratumour heterogeneity.** On the read counts used by
`Panel.heterogeneityIndex`, use the quasi-binomial model with inverse-logit gene effects `α`,
sample-wide cellularity shifts `β`, and interactions `γ`, with mean `n * π` and variance
`φ * n * π * (1 - π)`. The dispersion `φ ≥ 1` is fixed across fits. The sample effects and
interactions satisfy the sum-to-zero constraints `CenteredEffects`. Each tumour `t` has its own gene
and sample counts `g t` and `b t`: there are `g t * b t` observations, `g t + b t - 1` main-effect
parameters, and at most `(g t - 1) * (b t - 1)` identifiable interactions.

Compare the additive null `∀ i j, γ t i j = 0` to the full model using twice the improvement in
binomial log likelihood divided by `φ`, with a chi-square reference having
`(g t - 1) * (b t - 1)` degrees of freedom. The gene-specific comparison adds interactions on
that gene only and has null `∀ j, γ t k j = 0`; its chi-square reference degrees of freedom are
the increase in model dimension. Correct tumour p-values with the Benjamini–Hochberg step-up
procedure over the entire family and call a tumour heterogeneous at the supplied corrected
significance level. Raw p-values lie in `[0, 1]`, and each BH adjustment set is nonempty.

This is a specification of the testing procedure, not an exact finite-sample chi-square-law or
FDR-control claim. The latent `X` are real-valued quasi-counts with finite second moments, not
bounded binomial random counts: only their quasi-binomial moments are specified. In particular,
there is no restriction `φ ≤ n` on a cell's depth. The observed realization remains the bounded
integer reads in `Panel`. At least two genes per tumour are required for positive reference
degrees of freedom; `Panel` already requires at least two samples, positive depths, and sample
signal. Likelihood suprema include boundary fits.

The construction needs neither the instance `_hP` that `P` is a probability measure, nor the
bound `_hq` on the significance level, nor the sum-to-zero constraints `_hcentered`, nor the
identification `_hread` of the observed reads with a realization of `X`: every statistic is
computed from the reads in `s`, and these hypotheses state the source's model.

Source: L. R. Yates et al., "Subclonal diversification of primary breast cancer revealed by
multiregion sequencing", Nature Medicine 21 (2015), 751–759, Online Methods, "Measuring
heterogeneity in targeted capture data", part (iv), "Testing for heterogeneity",
https://doi.org/10.1038/nm.3886. -/
noncomputable def binomialGLMInteractionTest {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [_hP : IsProbabilityMeasure P] (ω₀ : Ω) (m : ℕ)
    (g b : Fin m → ℕ) (hg : ∀ t, 2 ≤ g t) (hm : 0 < m)
    (s : (t : Fin m) → Panel (g t) (b t))
    (X : (t : Fin m) → Fin (g t) → Fin (b t) → Ω → ℝ)
    (α : (t : Fin m) → Fin (g t) → ℝ) (β : (t : Fin m) → Fin (b t) → ℝ)
    (γ : (t : Fin m) → Fin (g t) → Fin (b t) → ℝ) (φ q : ℝ)
    (_hq : q ∈ Set.Ioo 0 1)
    (hmodel : ∀ t, OverdispersedBinomial P (s t) (X t) (α t) (β t) (γ t) φ)
    (_hcentered : ∀ t, CenteredEffects (β t) (γ t))
    (_hread : ∀ t i j, X t i j ω₀ = (((s t).read i j).variant : ℝ)) :
    {result : (t : Fin m) → TestResult (g t) // ∀ t,
      Fintype.card (Fin (g t) × Fin (b t)) = g t * b t ∧
      Module.finrank ℝ (mainEffectSpace (g t) (b t)) = g t + b t - 1 ∧
      Module.finrank ℝ ((Fin (g t) → Fin (b t) → ℝ) ⧸ mainEffectSpace (g t) (b t)) =
        (g t - 1) * (b t - 1) ∧
      (∀ r : ℕ, ∀ v : Fin r →
          ((Fin (g t) → Fin (b t) → ℝ) ⧸ mainEffectSpace (g t) (b t)),
        LinearIndependent ℝ v → r ≤ (g t - 1) * (b t - 1)) ∧
      ((result t).nullHypothesis ↔ InteractionNull (γ t)) ∧
      (∀ k, (result t).geneNullHypothesis k ↔ GeneInteractionNull (γ t) k) ∧
      (result t).statistic = scaledDeviance (s t) φ Set.univ ∧
      0 ≤ (result t).statistic ∧
      (∀ k, (result t).geneStatistic k =
          scaledDeviance (s t) φ (geneOnlySpace (g t) (b t) k) ∧
        0 ≤ (result t).geneStatistic k ∧
        0 < geneDegreesOfFreedom (g t) (b t) k ∧
        (result t).genePValue k =
          referencePValue (geneDegreesOfFreedom (g t) (b t) k) ((result t).geneStatistic k) ∧
        (result t).genePValue k ∈ Set.Icc 0 1 ∧
        ((result t).geneRejectsNull k ↔ (result t).genePValue k ≤ q)) ∧
      (result t).pValue =
        referencePValue ((g t - 1) * (b t - 1)) (result t).statistic ∧
      (result t).pValue ∈ Set.Icc 0 1 ∧
      ((result t).rejectsNull ↔ (result t).pValue ≤ q) ∧
      (bhRejectionLevels (fun u => (result u).pValue) t).Nonempty ∧
      (result t).adjustedPValue = bhAdjustedPValue (fun u => (result u).pValue) t ∧
      ((result t).heterogeneous ↔
        (result t).pValue ≤ q *
          stepUpIndex (fun k => q * k / m) (fun u => (result u).pValue) / m)} :=
  let pv : Fin m → ℝ := fun u =>
    referencePValue ((g u - 1) * (b u - 1)) (scaledDeviance (s u) φ Set.univ)
  have hpv : ∀ u, pv u ∈ Set.Icc 0 1 := fun u =>
    referencePValue_mem_Icc (Nat.mul_pos (by have := hg u; omega)
      (by have := (s u).two_samples; omega)) _
  ⟨fun t =>
    { statistic := scaledDeviance (s t) φ Set.univ
      geneStatistic := fun k => scaledDeviance (s t) φ (geneOnlySpace (g t) (b t) k)
      genePValue := fun k => referencePValue (geneDegreesOfFreedom (g t) (b t) k)
        (scaledDeviance (s t) φ (geneOnlySpace (g t) (b t) k))
      pValue := pv t
      adjustedPValue := bhAdjustedPValue pv t
      nullHypothesis := InteractionNull (γ t)
      geneNullHypothesis := GeneInteractionNull (γ t)
      geneRejectsNull := fun k => referencePValue (geneDegreesOfFreedom (g t) (b t) k)
        (scaledDeviance (s t) φ (geneOnlySpace (g t) (b t) k)) ≤ q
      rejectsNull := pv t ≤ q
      heterogeneous := pv t ≤ q * stepUpIndex (fun k => q * k / m) pv / m },
   fun t => by
    have hφ : 0 ≤ φ := zero_le_one.trans (hmodel t).1
    have hb₂ : 2 ≤ b t := (s t).two_samples
    have hg₀ : 0 < g t := by have := hg t; omega
    have hb₀ : 0 < b t := by omega
    have hdf : ∀ k, 0 < geneDegreesOfFreedom (g t) (b t) k := fun k =>
      Nat.sub_pos_of_lt (finrank_mainEffectSpace_lt (hg t) hb₂ k)
    refine ⟨by simp, finrank_mainEffectSpace hg₀ hb₀, finrank_quotient_mainEffectSpace hg₀ hb₀,
      fun r v hv => ?_, Iff.rfl, fun k => Iff.rfl, rfl,
      scaledDeviance_nonneg (s t) hφ (Set.subset_univ _),
      fun k => ⟨rfl, scaledDeviance_nonneg (s t) hφ (mainEffectSpace_subset_geneOnlySpace _ _ k),
        hdf k, rfl, referencePValue_mem_Icc (hdf k) _, Iff.rfl⟩,
      rfl, hpv t, Iff.rfl, ⟨1, one_mem_bhRejectionLevels hm pv (fun u => (hpv u).2) t⟩, rfl,
      Iff.rfl⟩
    simpa [finrank_quotient_mainEffectSpace hg₀ hb₀] using hv.fintype_card_le_finrank⟩

end WantedExt.Biology.BinomialGLMInteractionWanted

end
