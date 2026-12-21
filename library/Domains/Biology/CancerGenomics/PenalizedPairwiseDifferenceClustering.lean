/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Penalized pairwise-difference clustering of cellular prevalence

The CliP estimates of the cellular prevalences of a tumour's variants: for each tuning parameter
in a finite set, the fits (`IsClipFit`) of the penalized profile likelihood that a supplied
selection rule keeps, each with the final partition obtained by moving every cluster that holds
fewer than 1% of the variants into a nearest cluster holding at least 1% (`IsSmallClusterMerge`).
The read model, the objective and the fit are those of
`Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering`.

## Reference

S. C. Dentro, I. Leshchiner, K. Haase et al., “Characterizing genetic intra-tumor
heterogeneity across 2,658 human cancer genomes”, *Cell* 184(8) (2021), 2239–2254.e39,
<https://doi.org/10.1016/j.cell.2021.03.009>. STAR Methods, “CliP (Clonal structure
identification through Penalizing on pairwise difference)”.
-/

@[expose] public section

namespace WantedExt.Biology.PenalizedPairwiseDifferenceClusteringWanted

open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
  MathlibExt.Biology.CancerGenomics.DetectionPower

/-- For every real $\omega$, $\operatorname{sigmoid}(\omega) = e^{\omega}/(1 + e^{\omega})$, where
$\operatorname{sigmoid}(\omega) = 1/(1 + e^{-\omega})$. -/
theorem sigmoid_eq_exp_ratio (ω : ℝ) :
    Real.sigmoid ω = Real.exp ω / (1 + Real.exp ω) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- The initial cluster containing variant `i`, defined by equality of fitted logits. -/
noncomputable def fittedCluster {N : ℕ} (ω : Fin N → ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => ω j = ω i

/-- For purity $\rho$, variants $v_i = (n_i, r_i, C_i)$ and logits $\omega_i$, the sum over $i$ of
$\log\big(\binom{n_i}{r_i}\theta_i^{r_i}(1-\theta_i)^{n_i-r_i}\big)$, where $\theta_i$ is
`expectedVAF` at $\rho$, $v_i$ and $\omega_i$, and $\log$ is Lean's total real logarithm
($\log 0 = 0$ and $\log x = \log\lvert x\rvert$ for $x < 0$). -/
noncomputable def binomialLogLikelihood {N : ℕ} (ρ : ℝ) (v : Fin N → Variant)
    (ω : Fin N → ℝ) : ℝ :=
  ∑ i, Real.log (binomPmf (v i).depth (expectedVAF ρ (v i) (ω i)) (v i).reads)

/-- Simultaneous merging into surviving initial clusters. Clusters with at least 1% of
variants retain their fitted prevalence. Smaller clusters move as a whole to a nearest
surviving cluster, using absolute differences of fitted cellular prevalences; ties are allowed. -/
def IsSmallClusterMerge {N : ℕ} (ω : Fin N → ℝ) (merge : Fin N → Fin N) : Prop :=
  (∀ i j, ω i = ω j → ω (merge i) = ω (merge j)) ∧
  (∀ i, N ≤ 100 * (fittedCluster ω i).card → ω (merge i) = ω i) ∧
  (∀ i, 100 * (fittedCluster ω i).card < N →
    N ≤ 100 * (fittedCluster ω (merge i)).card ∧
    ∀ j, N ≤ 100 * (fittedCluster ω j).card →
      |Real.sigmoid (ω i) - Real.sigmoid (ω (merge i))| ≤
        |Real.sigmoid (ω i) - Real.sigmoid (ω j)|)

-- The hypotheses are the source's standing assumptions, kept in the type as stated; the
-- construction itself does not need them.
set_option linter.unusedVariables false in
/-- CliP estimates as the set of admissible tuning-parameter, fitted-logit, and final-partition
triples. For each candidate `lam ∈ Λ`, fitting minimizes half the sum of
`nᵢ(θᵢ-rᵢ/nᵢ)^2/(θᵢ(1-θᵢ))` plus `∑ᵢ<ⱼ pen lam |ωᵢ-ωⱼ|`. The existing multiplicity is
`max 1 (round ((rᵢ/nᵢ)(ρ Cᵢ + 2(1-ρ))/ρ))`, and
`θᵢ = sigmoid(ωᵢ) mᵢ / (ρ Cᵢ + 2(1-ρ))`. The working read model is independent binomial,
with log likelihood `binomialLogLikelihood`. The penalty family is supplied, nonnegative on
nonnegative arguments and zero at zero. Zero at zero makes the diagonal terms in
`clipObjective` vanish.

`select lam ω` is a supplied predicate deciding which pairs of a tuning parameter `lam ∈ Λ`
and a fit `ω` for it are kept; the declaration fixes no selection rule.

Equal fitted logits form initial clusters. The final partition merges clusters holding
strictly fewer than 1% of variants into a nearest surviving larger cluster. Explicit
conventions are half-integer rounding upwards, simultaneous merging into initial clusters
of size at least 1%, and absolute cellular-prevalence distance. Ties are retained. Interior
variant allele fractions are required by `IsClipFit` for its variance denominator to be
positive. No existence or uniqueness of a fit or surviving cluster is asserted: the set
may be empty.

Source: S. C. Dentro, I. Leshchiner, K. Haase et al., "Characterizing genetic intra-tumor
heterogeneity across 2,658 human cancer genomes", Cell 184 (2021), STAR Methods, "CliP
(Clonal structure identification through Penalizing on pairwise difference)",
https://doi.org/10.1016/j.cell.2021.03.009. -/
def clipEstimates (N : ℕ) (ρ : ℝ) (v : Fin N → Variant) (Λ : Finset ℝ)
    (pen : ℝ → ℝ → ℝ) (select : ℝ → (Fin N → ℝ) → Prop)
    (hN : 0 < N) (hρ : ρ ∈ Set.Ioc 0 1) (hΛ : Λ.Nonempty)
    (hLam : ∀ lam ∈ Λ, 0 ≤ lam)
    (hpenZero : ∀ lam ∈ Λ, pen lam 0 = 0)
    (hpenNonneg : ∀ lam ∈ Λ, ∀ t : ℝ, 0 ≤ t → 0 ≤ pen lam t) :
    {result : Set (ℝ × (Fin N → ℝ) × Setoid (Fin N)) //
      ∀ (lam : ℝ) (ω : Fin N → ℝ) (partition : Setoid (Fin N)),
        (lam, ω, partition) ∈ result ↔
          lam ∈ Λ ∧ IsClipFit ρ v (pen lam) ω ∧ select lam ω ∧
          ∃ merge : Fin N → Fin N,
            IsSmallClusterMerge ω merge ∧ partition = Setoid.ker (ω ∘ merge)} :=
  ⟨{x | x.1 ∈ Λ ∧ IsClipFit ρ v (pen x.1) x.2.1 ∧ select x.1 x.2.1 ∧
      ∃ merge : Fin N → Fin N,
        IsSmallClusterMerge x.2.1 merge ∧ x.2.2 = Setoid.ker (x.2.1 ∘ merge)},
    fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.PenalizedPairwiseDifferenceClusteringWanted
