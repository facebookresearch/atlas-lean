/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-!
# Ancestry validation coefficient for expression differences

Expression differences between two ancestral populations are heritable to the extent that admixed
individuals show them in proportion to their ancestry. In the validation model the expression of
gene `g` in sample `s` is `a g * θ s` plus noise for unadmixed samples and `c * a g * θ s` plus
noise for admixed ones, where `θ s` is the genome-wide ancestry proportion, `a g` the mean
difference between the populations and `c` one coefficient shared by all genes. The cis–trans
extension splits the admixed slope into a local-ancestry (cis) and a genome-wide (trans) part.

## Main definitions

* `IsValidationModel`: the validation model of expression in unadmixed and admixed samples.
* `validationCoefficient`: the coefficient `c` in its regression form.
* `IsCisTransModel`: the cis–trans extension of the model for admixed samples.
* `cisProportion`: the proportion `π_cis` of heritable population differences due to cis
  variants.
* `qst`: the quantity `Q_ST = F / (2 - F)` comparable to `F_ST`.

## Conventions

* Genes and samples are indexed by types `G` and `S`, and the admixed samples form a set
  `A : Set S`.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.AncestryValidation

/-- **Ancestry validation model.** Let $e_{gs}$ be the normalized expression of gene $g$ in sample
$s$, and $\theta_s \in [0, 1]$ the genome-wide proportion of ancestry from population 1
($\theta_s = 1$ for samples of population 1, $0$ for population 2, fractional for admixed samples).
The validation model is

$$e_{gs} = a_g \theta_s + \nu_{gs} \ \ (\text{unadmixed samples}), \qquad
  e_{gs} = c\, a_g \theta_s + \nu_{gs} \ \ (\text{admixed samples}),$$

where $a_g$ is the mean expression difference between the two populations and $c$ is a single
coefficient shared by all genes.

The admixed samples form the set $A$. The page's conditions on $\theta$, $\theta_s \in [0, 1]$ for
every sample, $\theta_s \in \{0, 1\}$ for the unadmixed samples and $0 < \theta_s < 1$ for the
admixed ones, are kept as hypotheses that the predicate does not use; reading "fractional" as
strictly between $0$ and $1$ is introduced here. The page puts no condition on the noise
$\nu_{gs}$, so the predicate fixes only the decomposition of $e_{gs}$.

Source: as defined on the repository page *Ancestry validation coefficient for expression
differences* (`ancestry-validation-coefficient-for-expression-differences.md` in
`ancestry-effects-on-gene-expression` under `functional-interpretation-of-association-signals`
in `rare-variant-admixture-family-and-liability-tests` under `bayesian-rare-variant-detection`
in `graph/roadmap/Biology/statistical-genetics/association-tests`), which credits
[A. L. Price et al., *Effects of cis and trans genetic ancestry on gene expression in African
Americans* (Materials and Methods, the validation coefficient $c$)][price2008effects]
(not read; unverified). -/
def IsValidationModel {G S : Type*} (e ν : G → S → ℝ) (θ : S → ℝ) (A : Set S) (a : G → ℝ)
    (c : ℝ) (_hθ : ∀ s, θ s ∈ Set.Icc (0 : ℝ) 1) (_hθu : ∀ s ∉ A, θ s = 0 ∨ θ s = 1)
    (_hθA : ∀ s ∈ A, θ s ∈ Set.Ioo (0 : ℝ) 1) : Prop :=
  (∀ g, ∀ s ∉ A, e g s = a g * θ s + ν g s) ∧ ∀ g, ∀ s ∈ A, e g s = c * a g * θ s + ν g s

/-- **Validation coefficient (regression form).** The coefficient $c$ of the validation model is
estimated by regressing the per-gene admixed slopes $\tilde a_{g,\mathrm{adm}}$ on the per-gene
population differences $\tilde a_{g,\mathrm{pop}}$ with a sampling-error correction to
$\sum_g \tilde a_{g,\mathrm{pop}}^2$:

$$\hat c = \frac{\sum_g \tilde a_{g,\mathrm{adm}}\, \tilde a_{g,\mathrm{pop}}}
  {\sum_g \tilde a_{g,\mathrm{pop}}^2 - \kappa},$$

where $\kappa$ is the correction.

The page specifies neither the correction nor how it enters; taking it as a parameter $\kappa$
subtracted from $\sum_g \tilde a_{g,\mathrm{pop}}^2$, so that it removes the inflation that sampling
noise in $\tilde a_{g,\mathrm{pop}}$ causes, is introduced here. The quotient needs a nonzero
corrected sum, which the page leaves implicit; it is kept as a hypothesis that the formula does not
use. Only the regression form is defined here, not the page's alternative fit of the validation
model by alternating least squares in $a_g$ and $c$.

Source: as defined on the repository page *Ancestry validation coefficient for expression
differences* (`ancestry-validation-coefficient-for-expression-differences.md` in
`ancestry-effects-on-gene-expression` under `functional-interpretation-of-association-signals`
in `rare-variant-admixture-family-and-liability-tests` under `bayesian-rare-variant-detection`
in `graph/roadmap/Biology/statistical-genetics/association-tests`), which credits
[A. L. Price et al., *Effects of cis and trans genetic ancestry on gene expression in African
Americans* (Materials and Methods, the validation coefficient $c$)][price2008effects]
(not read; unverified). -/
noncomputable def validationCoefficient {G : Type*} [Fintype G] (aAdm aPop : G → ℝ) (κ : ℝ)
    (_hden : ∑ g, aPop g ^ 2 - κ ≠ 0) : ℝ :=
  (∑ g, aAdm g * aPop g) / (∑ g, aPop g ^ 2 - κ)

/-- **Cis–trans ancestry model.** With $e_{gs}$ the normalized expression of gene $g$ in sample
$s$, $\theta_s \in [0, 1]$ the genome-wide proportion of ancestry from population 1, $a_g$ the mean
expression difference between the two populations and $\gamma_{gs}$ the local ancestry of sample
$s$ at gene $g$, the cis–trans extension of the validation model for admixed samples is

$$e_{gs} = c_{\mathrm{cis}}\, a_g \gamma_{gs} + c_{\mathrm{trans}}\, a_g \theta_s + \nu_{gs}.$$

The admixed samples form the set $A$. The page's conditions on $\theta$, $\theta_s \in [0, 1]$ for
every sample, $\theta_s \in \{0, 1\}$ for the unadmixed samples and $0 < \theta_s < 1$ for the
admixed ones, are kept as hypotheses that the predicate does not use; reading "fractional" as
strictly between $0$ and $1$ is introduced here. The page puts no condition on the noise
$\nu_{gs}$, so the predicate fixes only the decomposition of $e_{gs}$.

Source: as defined on the repository page *Ancestry validation coefficient for expression
differences* (`ancestry-validation-coefficient-for-expression-differences.md` in
`ancestry-effects-on-gene-expression` under `functional-interpretation-of-association-signals`
in `rare-variant-admixture-family-and-liability-tests` under `bayesian-rare-variant-detection`
in `graph/roadmap/Biology/statistical-genetics/association-tests`), which credits
[A. L. Price et al., *Effects of cis and trans genetic ancestry on gene expression in African
Americans* (Materials and Methods, cis and trans ancestry)][price2008effects]
(not read; unverified). -/
def IsCisTransModel {G S : Type*} (e ν γ : G → S → ℝ) (θ : S → ℝ) (A : Set S) (a : G → ℝ)
    (ccis ctrans : ℝ) (_hθ : ∀ s, θ s ∈ Set.Icc (0 : ℝ) 1) (_hθu : ∀ s ∉ A, θ s = 0 ∨ θ s = 1)
    (_hθA : ∀ s ∈ A, θ s ∈ Set.Ioo (0 : ℝ) 1) : Prop :=
  ∀ g, ∀ s ∈ A, e g s = ccis * a g * γ g s + ctrans * a g * θ s + ν g s

/-- **Cis proportion of heritable population differences.** In the cis–trans extension of the
validation model, with coefficients $c_{\mathrm{cis}}$ and $c_{\mathrm{trans}}$, the proportion of
heritable population differences due to cis variants is
$\pi_{\mathrm{cis}} = c_{\mathrm{cis}} / (c_{\mathrm{cis}} + c_{\mathrm{trans}})$.

The quotient needs $c_{\mathrm{cis}} + c_{\mathrm{trans}} \ne 0$, which the page leaves implicit; it
is kept as a hypothesis that the formula does not use.

Source: as defined on the repository page *Ancestry validation coefficient for expression
differences* (`ancestry-validation-coefficient-for-expression-differences.md` in
`ancestry-effects-on-gene-expression` under `functional-interpretation-of-association-signals`
in `rare-variant-admixture-family-and-liability-tests` under `bayesian-rare-variant-detection`
in `graph/roadmap/Biology/statistical-genetics/association-tests`), which credits
[A. L. Price et al., *Effects of cis and trans genetic ancestry on gene expression in African
Americans* (Materials and Methods, cis and trans ancestry)][price2008effects]
(not read; unverified). -/
noncomputable def cisProportion (ccis ctrans : ℝ) (_h : ccis + ctrans ≠ 0) : ℝ :=
  ccis / (ccis + ctrans)

/-- **$Q_{ST}$ of expression differences.** If $F$ is the proportion of expression variance due to
population differences, the quantity comparable to $F_{ST}$ for an additive trait is
$Q_{ST} = F / (2 - F)$.

The page's range of $F$, a proportion in $[0, 1]$, is kept as a hypothesis that the formula does not
use; it keeps $2 - F$ positive.

Source: as defined on the repository page *Ancestry validation coefficient for expression
differences* (`ancestry-validation-coefficient-for-expression-differences.md` in
`ancestry-effects-on-gene-expression` under `functional-interpretation-of-association-signals`
in `rare-variant-admixture-family-and-liability-tests` under `bayesian-rare-variant-detection`
in `graph/roadmap/Biology/statistical-genetics/association-tests`), which credits
[A. L. Price et al., *Effects of cis and trans genetic ancestry on gene expression in African
Americans* (Materials and Methods, the computation of $Q_{ST}$)][price2008effects]
(not read; unverified). -/
noncomputable def qst (F : ℝ) (_hF : F ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  F / (2 - F)

end Domains.Biology.StatisticalGenetics.AncestryValidation
