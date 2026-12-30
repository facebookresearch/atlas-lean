/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MLSupertree.TreeSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The maximum-likelihood supertree experiment

`MLSupertree.Attainment` proves `exists_mle` for this model. The uniform risk bound
(`uniform_risk_tail`), convergence rate (`mle_rate`), and consistency (`mle_consistent`)
remain in `WantedExt.Biology.MLSupertreeWanted`.
-/

open Finset MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

@[expose] public section

namespace Domains.Biology.Phylogenetics.MLSupertree

variable {S : Type} [Fintype S] [DecidableEq S]
variable [∀ A : Finset S, MeasurableSpace (Tree A)]
variable {g₀ : ℝ}

/-- A family of laws for gene trees on every leaf subset, with densities relative to a fixed
reference measure for each subset. Densities have mass one. The reference measure can be
counting measure for discrete observations or a reference for continuous branch lengths.
No marginal consistency between different leaf sets is imposed.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2 and Remark 2.1](https://arxiv.org/abs/2105.01723v1). -/
structure Model (S : Type) [Fintype S] [DecidableEq S]
    [∀ A : Finset S, MeasurableSpace (Tree A)] (g₀ : ℝ) where
  /-- The common dominating measure on the gene-tree space of a particular leaf set. -/
  base : (A : Finset S) → Measure (Tree A)
  /-- Reference measures may be infinite but are sigma-finite. -/
  sigmaFinite_base : ∀ A, SigmaFinite (base A)
  /-- Conditional density of the observed gene tree under a candidate species tree. -/
  density : BoundedTree (univ : Finset S) g₀ → (A : Finset S) → Tree A → ℝ≥0∞
  /-- Each density is measurable in the observed tree. -/
  measurable_density : ∀ T A, Measurable (density T A)
  /-- Each density integrates to one. -/
  normalizes : ∀ T A, ∫⁻ x, density T A x ∂base A = 1

/-- The condition that all displayed densities are positive and finite. The latter records
that the source takes an ordinary real logarithm at each tree.

Source: Ho and Dinh, [arXiv:2105.01723v1, Assumption 2.3(a)(i)](https://arxiv.org/abs/2105.01723v1). -/
def Model.Positive (M : Model S g₀) : Prop :=
  ∀ T A x, 0 < M.density T A x ∧ M.density T A x < ⊤

/-- Conditional distribution of a gene tree on the given leaf set.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Model.law (M : Model S g₀) (T : BoundedTree (univ : Finset S) g₀)
    (A : Finset S) : Measure (Tree A) := (M.base A).withDensity (M.density T A)

instance (M : Model S g₀) (T : BoundedTree (univ : Finset S) g₀) (A : Finset S) :
    IsProbabilityMeasure (M.law T A) where
  measure_univ := by
    rw [Model.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact M.normalizes T A

/-- A sample of `k` trees allows a different fixed leaf set in each coordinate.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1). -/
abbrev Sample (L : ℕ → Finset S) (k : ℕ) := (i : Fin k) → Tree (L i.val)

/-- Product law of independent observed gene trees at the candidate species tree `T`.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Model.sampleLaw (M : Model S g₀) (T : BoundedTree (univ : Finset S) g₀)
    (L : ℕ → Finset S) (k : ℕ) : Measure (Sample L k) :=
  Measure.pi (fun i : Fin k => M.law T (L i.val))

/-- Log density of one observed tree. The real logarithm has its usual statistical meaning
under `Model.Positive`.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2, log-likelihood formula](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Model.logDensity (M : Model S g₀) (T : BoundedTree (univ : Finset S) g₀)
    (A : Finset S) (y : Tree A) : ℝ := Real.log (M.density T A y).toReal

/-- Log likelihood on the joint sample: add the log densities of its independent coordinates.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2, log-likelihood formula](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Model.logLikelihood (M : Model S g₀) (T : BoundedTree (univ : Finset S) g₀)
    {L : ℕ → Finset S} {k : ℕ} (y : Sample L k) : ℝ :=
  ∑ i, M.logDensity T (L i.val) (y i)

/-- An ML supertree maximizes the log likelihood over the bounded species-tree space.
This captures any choice of maximizer at a tie.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2, definition of the ML supertree](https://arxiv.org/abs/2105.01723v1). -/
def Model.IsMLE (M : Model S g₀) {L : ℕ → Finset S} {k : ℕ} (y : Sample L k)
    (T : BoundedTree (univ : Finset S) g₀) : Prop :=
  ∀ U : BoundedTree (univ : Finset S) g₀, M.logLikelihood U y ≤ M.logLikelihood T y

/-- Number of coordinates among the first `k` observations whose leaf sets contain a quartet.

Source: Ho and Dinh, [arXiv:2105.01723v1, Assumption 2.1](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def coverageCount (L : ℕ → Finset S) (A : Finset S) (k : ℕ) : ℕ := by
  classical
  exact ((range k).filter (fun i => A ⊆ L i)).card

/-- Weak coverage at exponent `γ`: every quartet occurs at least `c₁ k^γ` times for all
sufficiently large sample sizes, and `γ > 1/2`.

Source: Ho and Dinh, [arXiv:2105.01723v1, Assumption 2.1](https://arxiv.org/abs/2105.01723v1). -/
def WeakCover (L : ℕ → Finset S) (γ : ℝ) : Prop :=
  1 / 2 < γ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℕ, 0 < K ∧
    ∀ A : Finset S, A.card = 4 → ∀ k ≥ K, c₁ * (k : ℝ) ^ γ ≤ coverageCount L A k

/-- Identifiability is local to a leaf subset: a different restricted species tree entails
positive KL divergence of the two gene-tree laws for that subset.

Source: Ho and Dinh, [arXiv:2105.01723v1, Assumption 2.2](https://arxiv.org/abs/2105.01723v1). -/
def Model.Identifiable (M : Model S g₀) (R : Restrictions S)
    (truth : BoundedTree (univ : Finset S) g₀) : Prop :=
  ∀ A T, 0 < (R.restrict A truth.val).bhvDistance (R.restrict A T.val) →
    0 < klDiv (M.law truth A) (M.law T A)

/-- Local Lipschitz bounds for log density in the candidate-tree argument, uniform in the
observed gene tree. The radius and constant may depend on the center and the leaf set.

Source: Ho and Dinh, [arXiv:2105.01723v1, Assumption 2.3(a)(ii)](https://arxiv.org/abs/2105.01723v1). -/
def Model.LocalLogLipschitz (M : Model S g₀) : Prop :=
  ∀ (A : Finset S) (T : BoundedTree (univ : Finset S) g₀), ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ U V : BoundedTree (univ : Finset S) g₀,
      T.val.bhvDistance U.val < ε → T.val.bhvDistance V.val < ε → ∀ y : Tree A,
      |M.logDensity U A y - M.logDensity V A y| ≤ C * U.val.bhvDistance V.val

/-- Near the truth, every observed leaf subset has KL divergence bounded below by a fixed
positive multiple of the restricted distance to the power `m`. This uses the weaker version
of the assumption on the observed sequence only; `m` is independent of the sample size.

Source: Ho and Dinh, [arXiv:2105.01723v1, Assumption 2.3(b) and Remark 2.3](https://arxiv.org/abs/2105.01723v1). -/
def Model.KLGrowth (M : Model S g₀) (R : Restrictions S)
    (truth : BoundedTree (univ : Finset S) g₀) (L : ℕ → Finset S) (m : ℝ) : Prop :=
  2 ≤ m ∧ ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧
    ∀ T : BoundedTree (univ : Finset S) g₀, truth.val.bhvDistance T.val ≤ c₂ → ∀ i : ℕ,
      ENNReal.ofReal (c₃ * ((R.restrict (L i) truth.val).bhvDistance
        (R.restrict (L i) T.val)) ^ m) ≤
        klDiv (M.law truth (L i)) (M.law T (L i))

end Domains.Biology.Phylogenetics.MLSupertree
