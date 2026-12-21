/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

namespace WantedExt.Biology.VBQTLJointModelWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-- Gene-by-individual expression arrays. -/
abbrev Expression (G J : ℕ) := Fin G × Fin J → ℝ

/-- Gene, known-factor and hidden-factor precisions, in that order. -/
abbrev Precisions (G C K : ℕ) :=
  (Fin G → ℝ) × (Fin C → ℝ) × (Fin K → ℝ)

/-- Association indicators and genetic effects, indexed by SNP and gene. -/
abbrev Genetics (G N : ℕ) :=
  (Fin N × Fin G → Bool) × (Fin N × Fin G → ℝ)

/-- Known-factor weights and hidden-factor loadings. -/
abbrev Loadings (G C K : ℕ) :=
  (Fin G × Fin C → ℝ) × (Fin G × Fin K → ℝ)

/-- Independent prior blocks: precisions, genetics and hidden-factor values. -/
abbrev Roots (G J N C K : ℕ) :=
  Precisions G C K × Genetics G N × (Fin K × Fin J → ℝ)

/-- Latent variables, including the three noisy expression components. -/
abbrev Latent (G J N C K : ℕ) :=
  Roots G J N C K × (Loadings G C K × (Fin 3 → Expression G J))

/-- Complete latent and observed state. All coordinates have their product Borel spaces. -/
abbrev State (G J N C K : ℕ) := Latent G J N C K × Expression G J

instance instStandardBorelSpaceLatent (G J N C K : ℕ) : StandardBorelSpace (Latent G J N C K) := by
  have : StandardBorelSpace (Precisions G C K) := inferInstance
  have : StandardBorelSpace (Genetics G N) := inferInstance
  have : StandardBorelSpace (Loadings G C K) := inferInstance
  have : StandardBorelSpace (Roots G J N C K) := inferInstance
  infer_instance

/-- Gaussian law with precision `t`; nonpositive inputs are totalized to zero variance. -/
noncomputable def precisionNormal (m t : ℝ) : Measure ℝ :=
  gaussianReal m (Real.toNNReal t⁻¹)

/-- Independent Gamma, Bernoulli and standard-normal prior blocks. Gamma parameters
are shape and rate; `true` has association probability `pAss`. -/
noncomputable def rootLaw (G J N C K : ℕ)
    (aτ bτ aα bα aβ bβ : ℝ) (pAss : unitInterval) : Measure (Roots G J N C K) :=
  ((Measure.pi fun _ : Fin G => gammaMeasure aτ bτ).prod
    ((Measure.pi fun _ : Fin C => gammaMeasure aα bα).prod
      (Measure.pi fun _ : Fin K => gammaMeasure aβ bβ))).prod
    (((Measure.pi fun _ : Fin N × Fin G => bernoulliMeasure true false pAss).prod
      (Measure.pi fun _ : Fin N × Fin G => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin K × Fin J => gaussianReal 0 1))

/-- Conditional law of the loadings given the prior blocks: independent centred Gaussians (via
`precisionNormal`), the weight of each gene on known factor `c` with the `c`-th known-factor
precision, and the loading of each gene on hidden factor `k` with the `k`-th hidden-factor
precision. -/
noncomputable def loadingLaw (G J N C K : ℕ) (r : Roots G J N C K) :
    Measure (Loadings G C K) :=
  (Measure.pi fun gc : Fin G × Fin C => precisionNormal 0 (r.1.2.1 gc.2)).prod
    (Measure.pi fun gk : Fin G × Fin K => precisionNormal 0 (r.1.2.2 gk.2))

/-- Linear predictors at gene `g` and individual `j`, for genotypes `s` (SNP × individual) and known
covariates `f` (factor × individual): for `i = 0` the genetic term
`∑ n, 1[association n g] * effect n g * s (n, j)`, for `i = 1` the known-factor term
`∑ c, weight g c * f (c, j)`, and for `i = 2` the hidden-factor term `∑ k, loading g k * x k j`,
where `x` are the hidden-factor values. -/
noncomputable def predictor (G J N C K : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (r : Roots G J N C K) (l : Loadings G C K) (i : Fin 3) (gj : Fin G × Fin J) : ℝ :=
  if i = 0 then
    ∑ n : Fin N, (if r.2.1.1 (n, gj.1) then 1 else 0) *
      r.2.1.2 (n, gj.1) * s (n, gj.2)
  else if i = 1 then
    ∑ c : Fin C, l.1 (gj.1, c) * f (c, gj.2)
  else
    ∑ k : Fin K, l.2 (gj.1, k) * r.2.2 (k, gj.2)

/-- Conditional law of the three component arrays given genotypes `s`, covariates `f`, the prior
blocks and the loadings: all entries independent; entry `(g, j)` of component `i` is Gaussian (via
`precisionNormal`) with mean `predictor G J N C K s f r l i (g, j)` and precision the noise
precision of gene `g`, the same for the three components. -/
noncomputable def componentLaw (G J N C K : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (r : Roots G J N C K) (l : Loadings G C K) : Measure (Fin 3 → Expression G J) :=
  Measure.pi fun i : Fin 3 => Measure.pi fun gj : Fin G × Fin J =>
    precisionNormal (predictor G J N C K s f r l i gj) (r.1.1 gj.1)

/-- Conditional law of the observed expression given the latent variables: entries independent;
entry `(g, j)` is Gaussian (via `precisionNormal`) with mean the sum of the three components at
`(g, j)` and precision the noise precision of gene `g`. -/
noncomputable def observationLaw (G J N C K : ℕ) (z : Latent G J N C K) :
    Measure (Expression G J) :=
  Measure.pi fun gj : Fin G × Fin J =>
    precisionNormal (∑ i : Fin 3, z.2.2 i gj) (z.1.1.1 gj.1)

/-- Variational laws: probability measures `Q` on the latent variables that are products of five
block laws, on the precisions, the genetics (association indicators and effects jointly), the
hidden-factor values, the loadings, and the three components, and under which, almost surely, every
gene has at most one SNP whose association indicator is `true` (the one-SNP restriction). The
genetic block may keep dependence between indicators, so this restriction constrains the
approximation only, not the independent Bernoulli priors. Finer factorizations are the special cases
with product measures inside these blocks. -/
def VariationalLaw (G J N C K : ℕ) :=
  {Q : ProbabilityMeasure (Latent G J N C K) //
    (∃ (qP : ProbabilityMeasure (Precisions G C K))
      (qBΘ : ProbabilityMeasure (Genetics G N))
      (qX : ProbabilityMeasure (Fin K × Fin J → ℝ))
      (qL : ProbabilityMeasure (Loadings G C K))
      (qY : ProbabilityMeasure (Fin 3 → Expression G J)),
      (Q : Measure (Latent G J N C K)) =
        ((qP : Measure (Precisions G C K)).prod
          ((qBΘ : Measure (Genetics G N)).prod (qX : Measure (Fin K × Fin J → ℝ)))).prod
          ((qL : Measure (Loadings G C K)).prod (qY : Measure (Fin 3 → Expression G J)))) ∧
    (∀ᵐ z ∂(Q : Measure (Latent G J N C K)), ∀ g : Fin G,
      ∀ n m : Fin N, z.1.2.1.1 (n, g) = true → z.1.2.1.1 (m, g) = true → n = m)}

/-- **VBQTL joint model and variational inference problem.** For finite numbers of genes,
individuals, SNPs, known covariates and hidden factors, and fixed genotype and known-covariate
arrays, construct a joint probability law and its reverse-KL variational objective.
All six Gamma shape/rate hyperparameters are positive. The independent priors are
`τ_g ~ Gamma(aτ,bτ)`, `b_ng ~ Bernoulli(pAss)`, `θ_ng ~ N(0,1)`,
`α_c ~ Gamma(aα,bα)`, `β_k ~ Gamma(aβ,bβ)` and `x_kj ~ N(0,1)`.
Conditional weights have laws `v_gc ~ N(0,α_c⁻¹)` and `w_gk ~ N(0,β_k⁻¹)`.
Each component has variance `τ_g⁻¹` around its genetic, known-factor or hidden-factor
linear predictor. The observation has mean equal to the sum of the three components and
variance `τ_g⁻¹`. Product conditional laws specify independence within each sampling layer.

The Gamma loading-precision priors implement automatic relevance determination: a large
precision shrinks its factor's weights, so `K` is an upper bound, without requiring exactly
zero weights. `pAss` controls prior association odds and thus the significance preference.
Inference minimizes reverse KL to the conditional latent posterior over `VariationalLaw`;
its factorization and at-most-one-associated-SNP-per-gene support restriction concern the
approximation. No global optimizer or convergence claim is made. The objective is specified
almost everywhere in the observed law, as regular conditional distributions are determined
only almost everywhere.

Source: O. Stegle, L. Parts, R. Durbin and J. Winn, "A Bayesian framework to account for
complex non-genetic factors in gene expression levels greatly increases power in eQTL
studies", PLoS Computational Biology 6 (2010), e1000770, Methods, equations (1)–(11)
and Figure 2a, https://doi.org/10.1371/journal.pcbi.1000770. -/
def_wanted vbqtl_joint_model (G J N C K : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (aτ bτ aα bα aβ bβ : ℝ) (pAss : unitInterval)
    (haτ : 0 < aτ) (hbτ : 0 < bτ) (haα : 0 < aα) (hbα : 0 < bα)
    (haβ : 0 < aβ) (hbβ : 0 < bβ) :
    Σ P : ProbabilityMeasure (State G J N C K),
      {objective : Expression G J → VariationalLaw G J N C K → ℝ≥0∞ //
        HasLaw (fun z : State G J N C K => z.1.1)
          (rootLaw G J N C K aτ bτ aα bα aβ bβ pAss) (P : Measure (State G J N C K)) ∧
        (∀ᵐ z ∂(P : Measure (State G J N C K)),
          (∀ g : Fin G, 0 < z.1.1.1.1 g) ∧
          (∀ c : Fin C, 0 < z.1.1.1.2.1 c) ∧
          (∀ k : Fin K, 0 < z.1.1.1.2.2 k)) ∧
        (condDistrib (fun z : State G J N C K => z.1.2.1) (fun z => z.1.1)
            (P : Measure (State G J N C K)) =ᵐ[
              (P : Measure (State G J N C K)).map (fun z => z.1.1)]
          loadingLaw G J N C K) ∧
        (condDistrib (fun z : State G J N C K => z.1.2.2)
            (fun z => (z.1.1, z.1.2.1)) (P : Measure (State G J N C K)) =ᵐ[
              (P : Measure (State G J N C K)).map (fun z => (z.1.1, z.1.2.1))]
          fun rl => componentLaw G J N C K s f rl.1 rl.2) ∧
        (condDistrib (fun z : State G J N C K => z.2) Prod.fst
            (P : Measure (State G J N C K)) =ᵐ[
              (P : Measure (State G J N C K)).map Prod.fst]
          observationLaw G J N C K) ∧
        (∀ᵐ y ∂(P : Measure (State G J N C K)).map Prod.snd,
          ∀ Q : VariationalLaw G J N C K,
            objective y Q = InformationTheory.klDiv
              (Q.1 : Measure (Latent G J N C K))
              (condDistrib Prod.fst Prod.snd (P : Measure (State G J N C K)) y))}

end WantedExt.Biology.VBQTLJointModelWanted
