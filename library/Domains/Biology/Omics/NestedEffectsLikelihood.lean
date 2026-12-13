/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# P-value mixture likelihood of a nested effects model

A nested effects model explains the p-values of E-genes under knockdowns of signaling genes by a
network on the signaling genes and an attachment of each E-gene to one signaling gene. This file
defines the model's densities, likelihood, Laplace edge prior and posterior, and proves the
statement collected in `marginalLikelihood_regularization_closure`: the marginal likelihood
factorizes over E-genes, the log posterior is the log likelihood minus the edge penalty, closure-
invariant attachment weights make the likelihood and posterior depend only on the transitive
closure and attain their maxima at closed networks, and a three-gene chain example shows that a
graph-dependent attachment prior and a Laplace prior centred on the chain make the chain, which is
not transitively closed, a maximum a posteriori network.

## Main definitions

* `closure`, `Predicts`, `ClosureInvariant`: positive-length transitive closure and reachability.
* `observationDensity`, `jointDensity`, `marginalDensity`, `likelihood`: the densities.
* `graphPrior`, `edgePenalty`, `evidence`, `posteriorWithPrior`, `posterior`: the edge prior and the
  posterior.
* `chain`, `shortcut`, `rawAttachmentPrior`, `RawGraphCounterexample`: the three-gene example.

## Main results

* `marginalLikelihood_regularization_closure_of_nonneg`: the statement without the hypotheses its
  proof does not use.
* `marginalLikelihood_regularization_closure`.

## References

* H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka, T. Beißbarth, "Large scale statistical
  inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
  sections "Generalized Inference Framework" and "Regularization",
  https://doi.org/10.1186/1471-2105-8-386.
-/

@[expose] public section

namespace WantedExt.Biology.NestedEffectsLikelihoodWanted

open scoped BigOperators

/-- A network hypothesis on `n` signaling genes (S-genes): `Φ a b = true` when the edge `a → b` is
present.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (a network
hypothesis `Φ ∈ {0,1}^(n × n)`). -/
abbrev Network (n : ℕ) := Fin n → Fin n → Bool

/-- An attachment of each of `m` effect genes (E-genes) to a single S-gene: `θ i = j` when E-gene
`i` is attached to S-gene `j`.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (the model parameter
`Θ = {θ_i}`). -/
abbrev Attachments (n m : ℕ) := Fin m → Fin n

/-- Attachment weights that may depend on the network: `w Φ i j` is the weight of attaching E-gene
`i` to S-gene `j` under the network `Φ`, in the role of the probability `P(θ_i = j | Φ)`. No sign or
normalization condition is part of the type.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (`P(θ_i = j | Φ)`).
-/
abbrev AttachmentPrior (n m : ℕ) := Network n → Fin m → Fin n → ℝ

/-- Positive-length transitive closure; self-reachability does not add a raw diagonal edge. -/
noncomputable def closure {n : ℕ} (Φ : Network n) : Network n := by
  classical
  exact fun k j => decide (Relation.TransGen (fun a b => Φ a b = true) k j)

/-- `Predicts Φ k j`: S-gene `j` is reachable from S-gene `k` along a path of edges of `Φ` of length
zero or more, so that knocking down `k` is predicted to affect the E-genes attached to `j`. Every
S-gene predicts itself.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (knocking down `S_k`
affects the E-genes attached to `S_k` and to all S-genes depending on `S_k`). -/
def Predicts {n : ℕ} (Φ : Network n) (k j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => Φ a b = true) k j

/-- Attachment weights that depend on the network only through its positive-length transitive
closure: networks with equal `closure` get equal weights. This condition is introduced here; the
source does not use it. -/
def ClosureInvariant {n m : ℕ} (w : AttachmentPrior n m) : Prop :=
  ∀ Φ Ψ, closure Φ = closure Ψ → w Φ = w Ψ

/-- The density `f₁(p) = π + (1 - π) · Beta(p; 1, β)` of a p-value under the alternative hypothesis:
a mixture of the `Beta(1, β)` density and a uniform component of weight `π`. The Beta density is
Mathlib's `ProbabilityTheory.betaPDFReal 1 β`, which is zero outside the open interval `(0, 1)`.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Generalized Inference Framework" (`f₁(D_ik) = π_k + (1 - π_k) Beta(D_ik, 1, β_k)`). -/
noncomputable def effectDensity (π β p : ℝ) : ℝ :=
  π + (1 - π) * ProbabilityTheory.betaPDFReal 1 β p

/-- The density of the p-value `p` of knockdown `k` for an E-gene attached to S-gene `j` under the
network `Φ`: `effectDensity (π k) (β k) p` when `Φ` predicts an effect of `k` on `j`, and `1`
otherwise.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Generalized Inference Framework" (`P(D_ik | Φ, θ_i) = f₁(D_ik)` if `Φ` predicts an effect
and `1` otherwise). -/
noncomputable def observationDensity {n : ℕ} (Φ : Network n)
    (π β : Fin n → ℝ) (k j : Fin n) (p : ℝ) : ℝ := by
  classical
  exact if Predicts Φ k j then effectDensity (π k) (β k) p else 1

/-- The joint density factors over independent attachments, rows, and knockdowns. -/
noncomputable def jointDensity {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (Φ : Network n)
    (θ : Attachments n m) : ℝ :=
  (∏ i, w Φ i (θ i)) *
    ∏ i, ∏ k, observationDensity Φ π β k (θ i) (D i k)

/-- The marginal density of the data `D` under the network `Φ`: the sum of `jointDensity` over all
attachments of the E-genes.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (`P(D | Φ) = ∫ P(D |
Φ, Θ) P(Θ | Φ) dΘ`). -/
noncomputable def marginalDensity {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (Φ : Network n) : ℝ :=
  ∑ θ : Attachments n m, jointDensity D π β w Φ θ

/-- The likelihood of the network `Φ`: the product over E-genes `i` of the sum over S-genes `j` of
`w Φ i j` times the product over knockdowns `k` of `observationDensity Φ π β k j (D i k)`.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (`P(D | Φ) = ∏_i ∑_j
P(D_i | Φ, θ_i = j) P(θ_i = j | Φ)`) and section "Generalized Inference Framework" (`P(D_i | Φ, θ_i)
= ∏_k P(D_ik | Φ, θ_i)`). -/
noncomputable def likelihood {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (Φ : Network n) : ℝ :=
  ∏ i, ∑ j, w Φ i j * ∏ k, observationDensity Φ π β k j (D i k)

/-- The value `1` of a present edge and `0` of an absent one.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Regularization" (`Φ_ij ∈ {0,1}`). -/
def edgeValue (e : Bool) : ℝ := if e then 1 else 0

/-- The total absolute difference `∑ a, ∑ b, |Φ_ab - belief a b|` between the edges of `Φ`, as
values `0` and `1`, and the edge beliefs.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Regularization" (the difference of each edge `Φ_ij` from the prior assumptions). -/
noncomputable def edgePenalty {n : ℕ} (Φ : Network n)
    (belief : Fin n → Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, |edgeValue (Φ a b) - belief a b|

/-- Unnormalized independent Laplace edge factors, restricted to binary edges. -/
noncomputable def graphPrior {n : ℕ} (lam : ℝ)
    (belief : Fin n → Fin n → ℝ) (Φ : Network n) : ℝ :=
  ∏ a, ∏ b, Real.exp (-lam * |edgeValue (Φ a b) - belief a b|)

/-- The normalizing constant of the posterior under the Laplace edge prior: the sum over all
networks of `marginalDensity` times `graphPrior lam belief`.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (`P(Φ | D) ∝ P(D |
Φ) P(Φ)`) and section "Regularization". -/
noncomputable def evidence {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (lam : ℝ)
    (belief : Fin n → Fin n → ℝ) : ℝ :=
  ∑ Φ : Network n, marginalDensity D π β w Φ * graphPrior lam belief Φ

/-- The posterior weight of the network `Φ` for a weight function `prior` on networks:
`marginalDensity D π β w Φ * prior Φ` divided by its sum over all networks, with Lean's convention
that division by zero gives zero.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Statistical Inference Framework for Signaling Pathways from RNAi Data" (`P(Φ | D) ∝ P(D |
Φ) P(Φ)`). -/
noncomputable def posteriorWithPrior {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m)
    (prior : Network n → ℝ) (Φ : Network n) : ℝ :=
  marginalDensity D π β w Φ * prior Φ /
    ∑ Ψ : Network n, marginalDensity D π β w Ψ * prior Ψ

/-- The posterior weight of the network `Φ` under the Laplace edge prior `graphPrior lam belief`.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale statistical
inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
section "Regularization" (the posterior with the Laplace prior on the edges). -/
noncomputable def posterior {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (lam : ℝ)
    (belief : Fin n → Fin n → ℝ) (Φ : Network n) : ℝ :=
  posteriorWithPrior D π β w (graphPrior lam belief) Φ

/-- The network `0 → 1 → 2` on three S-genes, of the chain example `RawGraphCounterexample`. The
example is introduced here; the source does not use it. -/
def chain : Network 3 :=
  fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))

/-- The network on three S-genes with the edges `0 → 1`, `1 → 2` and `0 → 2`: `chain` with the edge
`0 → 2` added, of the chain example `RawGraphCounterexample`. The example is introduced here; the
source does not use it. -/
def shortcut : Network 3 :=
  fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2))

/-- Attachment prior on three S-genes and one E-gene: the E-gene is attached to S-gene `0` with
weight one under the network `chain`, and to S-gene `2` with weight one under every other network.
-/
noncomputable def rawAttachmentPrior : AttachmentPrior 3 1 := by
  classical
  exact fun Φ _ j => if j = (if Φ = chain then 0 else 2) then 1 else 0

/-- The proposition collecting the three-gene chain example. Take one E-gene, every p-value `1/4`,
`π = 0`, `β = 3`, edge beliefs equal to the edges of `chain` (`0 → 1 → 2`) and `r = 27/16`. The
closure of `chain` is `shortcut` (`chain` with `0 → 2` added), which is its own closure and differs
from `chain`; `rawAttachmentPrior` is nonnegative, sums to one over S-genes and is not
closure-invariant; the alternative density at `1/4` is `r`; under `rawAttachmentPrior`, `chain` has
likelihood `r` and `shortcut` likelihood `r ^ 3`, with `r < r ^ 3`, and for every `lam > 2 * log r`
the log posterior of `shortcut` is below that of `chain`, `chain` is not transitively closed, and
`chain` maximizes the posterior; under the uniform attachment prior `1/3`, `chain` and `shortcut`
both have likelihood `(r + r ^ 2 + r ^ 3) / 3`, and for every `lam > 2 * log r` the log posterior of
`shortcut` is below that of `chain` and `chain` maximizes the posterior. Indices `0,1,2` represent
the three signaling genes. -/
noncomputable def RawGraphCounterexample : Prop :=
  let D : Fin 1 → Fin 3 → ℝ := fun _ _ => 1 / 4
  let π : Fin 3 → ℝ := fun _ => 0
  let β : Fin 3 → ℝ := fun _ => 3
  let belief : Fin 3 → Fin 3 → ℝ := fun a b => edgeValue (chain a b)
  let r : ℝ := 27 / 16
  let uniform : AttachmentPrior 3 1 := fun _ _ _ => 1 / 3
  closure chain = shortcut ∧ closure shortcut = shortcut ∧ chain ≠ shortcut ∧
    (∀ Φ i j, 0 ≤ rawAttachmentPrior Φ i j) ∧
    (∀ Φ i, ∑ j, rawAttachmentPrior Φ i j = 1) ∧
    ¬ ClosureInvariant rawAttachmentPrior ∧
    effectDensity 0 3 (1 / 4) = r ∧
    likelihood D π β rawAttachmentPrior chain = r ∧
    likelihood D π β rawAttachmentPrior shortcut = r ^ 3 ∧
    r < r ^ 3 ∧
    (∀ lam : ℝ, 2 * Real.log r < lam →
      Real.log (posterior D π β rawAttachmentPrior lam belief shortcut) <
        Real.log (posterior D π β rawAttachmentPrior lam belief chain) ∧
      closure chain ≠ chain ∧
      ∀ Φ, posterior D π β rawAttachmentPrior lam belief Φ ≤
        posterior D π β rawAttachmentPrior lam belief chain) ∧
    likelihood D π β uniform chain = (r + r ^ 2 + r ^ 3) / 3 ∧
    likelihood D π β uniform shortcut = (r + r ^ 2 + r ^ 3) / 3 ∧
    (∀ lam : ℝ, 2 * Real.log r < lam →
      Real.log (posterior D π β uniform lam belief shortcut) <
        Real.log (posterior D π β uniform lam belief chain) ∧
      ∀ Φ, posterior D π β uniform lam belief Φ ≤
        posterior D π β uniform lam belief chain)


/-! ### Proofs -/

section Proofs

variable {n m : ℕ}

/-! #### Densities -/

private theorem betaPDFReal_nonneg {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    0 ≤ ProbabilityTheory.betaPDFReal 1 β p := by
  unfold ProbabilityTheory.betaPDFReal
  split_ifs with h
  · have hb := ProbabilityTheory.beta_pos one_pos hβ
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h.1.le _))
      (Real.rpow_nonneg (by linarith [h.2]) _)
  · exact le_refl 0

private theorem effectDensity_nonneg {π β : ℝ} (hπ : π ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 < β)
    (p : ℝ) : 0 ≤ effectDensity π β p := by
  unfold effectDensity
  have := betaPDFReal_nonneg hβ p
  nlinarith [hπ.1, hπ.2]

private theorem observationDensity_nonneg {Φ : Network n} {π β : Fin n → ℝ}
    (hπ : ∀ k, π k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, 0 < β k) (k j : Fin n) (p : ℝ) :
    0 ≤ observationDensity Φ π β k j p := by
  unfold observationDensity
  split_ifs
  · exact effectDensity_nonneg (hπ k) (hβ k) p
  · exact zero_le_one

private theorem likelihood_nonneg {D : Fin m → Fin n → ℝ} {π β : Fin n → ℝ}
    (hπ : ∀ k, π k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, 0 < β k) {w : AttachmentPrior n m}
    (hw : ∀ Φ i j, 0 ≤ w Φ i j) (Φ : Network n) : 0 ≤ likelihood D π β w Φ :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hw _ _ _) (Finset.prod_nonneg fun _ _ => observationDensity_nonneg hπ hβ _ _ _)

private theorem marginalDensity_eq_likelihood (D : Fin m → Fin n → ℝ) (π β : Fin n → ℝ)
    (w : AttachmentPrior n m) (Φ : Network n) :
    marginalDensity D π β w Φ = likelihood D π β w Φ := by
  unfold marginalDensity likelihood jointDensity
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.prod_mul_distrib]

private theorem graphPrior_eq (lam : ℝ) (belief : Fin n → Fin n → ℝ) (Φ : Network n) :
    graphPrior lam belief Φ = Real.exp (-lam * edgePenalty Φ belief) := by
  unfold graphPrior edgePenalty
  simp only [Finset.mul_sum, Real.exp_sum]

private theorem graphPrior_pos (lam : ℝ) (belief : Fin n → Fin n → ℝ) (Φ : Network n) :
    0 < graphPrior lam belief Φ := by
  rw [graphPrior_eq]
  exact Real.exp_pos _

/-! #### Closures -/

private theorem closure_apply (Φ : Network n) (k j : Fin n) :
    closure Φ k j = true ↔ Relation.TransGen (fun a b => Φ a b = true) k j := by
  simp [closure]

private theorem closure_closure (Φ : Network n) : closure (closure Φ) = closure Φ := by
  funext k j
  apply Bool.eq_iff_iff.2
  rw [closure_apply, closure_apply]
  have : (fun a b => closure Φ a b = true) = Relation.TransGen (fun a b => Φ a b = true) := by
    funext a b
    exact propext (closure_apply Φ a b)
  rw [this]
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ h ih => exact ih.trans h
  · exact Relation.TransGen.single

private theorem predicts_iff_of_closure_eq {Φ Ψ : Network n} (h : closure Φ = closure Ψ)
    (k j : Fin n) : Predicts Φ k j ↔ Predicts Ψ k j := by
  unfold Predicts
  rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
    ← closure_apply, ← closure_apply, h]

private theorem observationDensity_eq_of_closure_eq {Φ Ψ : Network n} (h : closure Φ = closure Ψ)
    (π β : Fin n → ℝ) (k j : Fin n) (p : ℝ) :
    observationDensity Φ π β k j p = observationDensity Ψ π β k j p := by
  unfold observationDensity
  by_cases hp : Predicts Φ k j
  · rw [ite_eq_left hp, ite_eq_left ((predicts_iff_of_closure_eq h k j).1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun h' => hp ((predicts_iff_of_closure_eq h k j).2 h'))]

private theorem likelihood_eq_of_closure_eq (D : Fin m → Fin n → ℝ) (π β : Fin n → ℝ)
    {w : AttachmentPrior n m} (hw : ClosureInvariant w) {Φ Ψ : Network n}
    (h : closure Φ = closure Ψ) : likelihood D π β w Φ = likelihood D π β w Ψ := by
  unfold likelihood
  rw [hw Φ Ψ h]
  simp only [observationDensity_eq_of_closure_eq h]

private theorem exists_closed_isMax (f : Network n → ℝ)
    (hf : ∀ Φ Ψ, closure Φ = closure Ψ → f Φ = f Ψ) :
    ∃ Φ, closure Φ = Φ ∧ ∀ Ψ, f Ψ ≤ f Φ := by
  obtain ⟨Φ₀, -, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨closure Φ₀, closure_closure Φ₀, fun Ψ => ?_⟩
  rw [hf (closure Φ₀) Φ₀ (closure_closure Φ₀)]
  exact hmax Ψ (Finset.mem_univ _)

end Proofs

/-! #### The three-gene chain example -/

section ChainExample

private theorem chain_lt {a b : Fin 3} (h : chain a b = true) : a < b := by
  revert a b h
  decide

private theorem shortcut_lt {a b : Fin 3} (h : shortcut a b = true) : a < b := by
  revert a b h
  decide

private theorem transGen_lt {R : Fin 3 → Fin 3 → Prop} (hR : ∀ a b, R a b → a < b) {a b : Fin 3}
    (h : Relation.TransGen R a b) : a < b := by
  induction h with
  | single h => exact hR _ _ h
  | tail _ h ih => exact ih.trans (hR _ _ h)

private theorem transGen_chain_iff (a b : Fin 3) :
    Relation.TransGen (fun a b => chain a b = true) a b ↔ a < b := by
  refine ⟨transGen_lt fun _ _ h => chain_lt h, fun h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp at h
  · exact Relation.TransGen.single (by decide)
  · exact Relation.TransGen.tail (Relation.TransGen.single (b := 1) (by decide)) (by decide)
  · exact Relation.TransGen.single (by decide)

private theorem transGen_shortcut_iff (a b : Fin 3) :
    Relation.TransGen (fun a b => shortcut a b = true) a b ↔ a < b := by
  refine ⟨transGen_lt fun _ _ h => shortcut_lt h, fun h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp at h <;> exact Relation.TransGen.single (by decide)

private theorem shortcut_iff (a b : Fin 3) : shortcut a b = true ↔ a < b := by
  revert a b
  decide

private theorem closure_chain : closure chain = shortcut := by
  funext a b
  exact Bool.eq_iff_iff.2 ((closure_apply _ a b).trans
    ((transGen_chain_iff a b).trans (shortcut_iff a b).symm))

private theorem closure_shortcut : closure shortcut = shortcut := by
  funext a b
  exact Bool.eq_iff_iff.2 ((closure_apply _ a b).trans
    ((transGen_shortcut_iff a b).trans (shortcut_iff a b).symm))

private theorem chain_ne_shortcut : chain ≠ shortcut := by
  intro h
  have := congrFun (congrFun h 0) 2
  revert this
  decide

private theorem predicts_shortcut_iff (k j : Fin 3) : Predicts shortcut k j ↔ k ≤ j := by
  unfold Predicts
  rw [Relation.reflTransGen_iff_eq_or_transGen, transGen_shortcut_iff, le_iff_lt_or_eq]
  tauto

private theorem predicts_chain_iff (k j : Fin 3) : Predicts chain k j ↔ k ≤ j := by
  rw [predicts_iff_of_closure_eq (closure_chain.trans closure_shortcut.symm),
    predicts_shortcut_iff]

private theorem effectDensity_example : effectDensity 0 3 (1 / 4) = 27 / 16 := by
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hb : ProbabilityTheory.beta 1 3 = 1 / 3 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, h3, show (1 : ℝ) + 3 = 4 by norm_num, h4]
    norm_num
  unfold effectDensity ProbabilityTheory.betaPDFReal
  rw [ite_eq_left (by norm_num), hb, sub_self, Real.rpow_zero,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
  norm_num

private theorem observationDensity_example {Φ : Network 3}
    (hΦ : ∀ k j, Predicts Φ k j ↔ k ≤ j) (k j : Fin 3) :
    observationDensity Φ (fun _ => 0) (fun _ => 3) k j (1 / 4) =
      if k ≤ j then 27 / 16 else 1 := by
  unfold observationDensity
  by_cases h : k ≤ j
  · rw [ite_eq_left ((hΦ k j).2 h), ite_eq_left h, effectDensity_example]
  · rw [ite_eq_right (fun h' => h ((hΦ k j).1 h')), ite_eq_right h]

end ChainExample

/-! #### Likelihoods and posteriors in the chain example -/

section ChainPosterior

private theorem rawAttachmentPrior_nonneg (Φ : Network 3) (i : Fin 1) (j : Fin 3) :
    0 ≤ rawAttachmentPrior Φ i j := by
  unfold rawAttachmentPrior
  split_ifs <;> norm_num

private theorem rawAttachmentPrior_sum (Φ : Network 3) (i : Fin 1) :
    ∑ j, rawAttachmentPrior Φ i j = 1 := by
  unfold rawAttachmentPrior
  by_cases h : Φ = chain <;> simp [h]

private theorem not_closureInvariant_raw : ¬ ClosureInvariant rawAttachmentPrior := by
  intro h
  have := congrFun (congrFun (h chain shortcut (closure_chain.trans closure_shortcut.symm)) 0) 0
  simp [rawAttachmentPrior, chain_ne_shortcut.symm] at this

private theorem likelihood_raw_chain :
    likelihood (fun _ _ => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3) rawAttachmentPrior chain =
      27 / 16 := by
  unfold likelihood
  simp only [Fin.prod_univ_one, Fin.sum_univ_three, Fin.prod_univ_three,
    observationDensity_example predicts_chain_iff]
  simp [rawAttachmentPrior]

private theorem likelihood_raw_shortcut :
    likelihood (fun _ _ => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3) rawAttachmentPrior shortcut =
      (27 / 16) ^ 3 := by
  unfold likelihood
  simp only [Fin.prod_univ_one, Fin.sum_univ_three, Fin.prod_univ_three,
    observationDensity_example predicts_shortcut_iff]
  simp [rawAttachmentPrior, chain_ne_shortcut.symm]
  norm_num

private theorem likelihood_uniform {Φ : Network 3} (hΦ : ∀ k j, Predicts Φ k j ↔ k ≤ j) :
    likelihood (fun (_ : Fin 1) (_ : Fin 3) => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3)
      (fun _ _ _ => 1 / 3) Φ =
      (27 / 16 + (27 / 16) ^ 2 + (27 / 16) ^ 3) / 3 := by
  unfold likelihood
  simp only [Fin.prod_univ_one, Fin.sum_univ_three, Fin.prod_univ_three,
    observationDensity_example hΦ]
  norm_num

private theorem likelihood_example_le (w : AttachmentPrior 3 1) (hw : ∀ Φ i j, 0 ≤ w Φ i j)
    (hw1 : ∀ Φ i, ∑ j, w Φ i j = 1) (Φ : Network 3) :
    likelihood (fun _ _ => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3) w Φ ≤ (27 / 16) ^ 3 := by
  have hπ : ∀ k : Fin 3, (fun _ => (0 : ℝ)) k ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ => ⟨le_rfl, zero_le_one⟩
  have hβ : ∀ k : Fin 3, 0 < (fun _ => (3 : ℝ)) k := fun _ => by norm_num
  have hobs : ∀ k j, observationDensity Φ (fun _ => 0) (fun _ => 3) k j (1 / 4) ≤ 27 / 16 := by
    intro k j
    unfold observationDensity
    split_ifs
    · rw [effectDensity_example]
    · norm_num
  have hprod : ∀ j, ∏ k, observationDensity Φ (fun _ => 0) (fun _ => 3) k j (1 / 4) ≤
      (27 / 16) ^ 3 := by
    intro j
    calc ∏ k, observationDensity Φ (fun _ => 0) (fun _ => 3) k j (1 / 4)
        ≤ ∏ _k : Fin 3, (27 / 16 : ℝ) :=
          Finset.prod_le_prod₀ (fun k _ => observationDensity_nonneg hπ hβ k j _)
            (fun k _ => hobs k j)
      _ = (27 / 16) ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold likelihood
  rw [Fin.prod_univ_one]
  calc ∑ j, w Φ 0 j * ∏ k, observationDensity Φ (fun _ => 0) (fun _ => 3) k j (1 / 4)
      ≤ ∑ j, w Φ 0 j * (27 / 16) ^ 3 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hprod j) (hw _ _ _)
    _ = (27 / 16) ^ 3 := by rw [← Finset.sum_mul, hw1, one_mul]

private theorem edgePenalty_chain :
    edgePenalty chain (fun a b => edgeValue (chain a b)) = 0 := by
  simp [edgePenalty]

private theorem edgePenalty_shortcut :
    edgePenalty shortcut (fun a b => edgeValue (chain a b)) = 1 := by
  simp [edgePenalty, Fin.sum_univ_three, chain, shortcut, edgeValue]

private theorem one_le_edgePenalty {Φ : Network 3} (h : Φ ≠ chain) :
    1 ≤ edgePenalty Φ (fun a b => edgeValue (chain a b)) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, Φ a b ≠ chain a b := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h (funext fun a => funext fun b => hc a b)
  have h1 : |edgeValue (Φ a b) - edgeValue (chain a b)| = 1 := by
    cases h1 : Φ a b <;> cases h2 : chain a b <;> simp_all [edgeValue]
  unfold edgePenalty
  calc (1 : ℝ) = |edgeValue (Φ a b) - edgeValue (chain a b)| := h1.symm
    _ ≤ ∑ b', |edgeValue (Φ a b') - edgeValue (chain a b')| :=
        Finset.single_le_sum (f := fun b' => |edgeValue (Φ a b') - edgeValue (chain a b')|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a', ∑ b', |edgeValue (Φ a' b') - edgeValue (chain a' b')| :=
        Finset.single_le_sum
          (f := fun a' => ∑ b', |edgeValue (Φ a' b') - edgeValue (chain a' b')|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)

private theorem graphPrior_le_of_ne {lam : ℝ} (hlam : 0 ≤ lam) {Φ : Network 3}
    (h : Φ ≠ chain) :
    graphPrior lam (fun a b => edgeValue (chain a b)) Φ ≤ Real.exp (-lam) := by
  rw [graphPrior_eq]
  apply Real.exp_le_exp.2
  have := one_le_edgePenalty h
  nlinarith

private theorem log_ratio_pos : 0 < 2 * Real.log (27 / 16 : ℝ) := by
  have := Real.log_pos (show (1 : ℝ) < 27 / 16 by norm_num)
  linarith

private theorem cube_exp_lt {lam : ℝ} (hlam : 2 * Real.log (27 / 16) < lam) :
    (27 / 16 : ℝ) ^ 3 * Real.exp (-lam) < 27 / 16 := by
  have h1 : Real.exp (-lam) < Real.exp (-(2 * Real.log (27 / 16))) :=
    Real.exp_lt_exp.2 (by linarith)
  have h2 : Real.exp (-(2 * Real.log (27 / 16 : ℝ))) = ((27 / 16 : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg, show 2 * Real.log (27 / 16 : ℝ) = Real.log ((27 / 16) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  rw [h2] at h1
  calc (27 / 16 : ℝ) ^ 3 * Real.exp (-lam) < (27 / 16) ^ 3 * ((27 / 16) ^ 2)⁻¹ :=
        mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 27 / 16 := by norm_num

/- Comparing posteriors through their numerators. -/
private theorem posterior_le_posterior {n m : ℕ} {D : Fin m → Fin n → ℝ} {π β : Fin n → ℝ}
    {w : AttachmentPrior n m} {lam : ℝ} {belief : Fin n → Fin n → ℝ} {Φ Ψ : Network n}
    (hZ : 0 < ∑ Ψ, marginalDensity D π β w Ψ * graphPrior lam belief Ψ)
    (h : likelihood D π β w Φ * graphPrior lam belief Φ ≤
      likelihood D π β w Ψ * graphPrior lam belief Ψ) :
    posterior D π β w lam belief Φ ≤ posterior D π β w lam belief Ψ := by
  unfold posterior posteriorWithPrior
  rw [marginalDensity_eq_likelihood, marginalDensity_eq_likelihood]
  exact div_le_div_of_nonneg_right h hZ.le

private theorem log_posterior_lt {n m : ℕ} {D : Fin m → Fin n → ℝ} {π β : Fin n → ℝ}
    {w : AttachmentPrior n m} {lam : ℝ} {belief : Fin n → Fin n → ℝ} {Φ Ψ : Network n}
    (hZ : 0 < ∑ Ψ, marginalDensity D π β w Ψ * graphPrior lam belief Ψ)
    (h0 : 0 < likelihood D π β w Φ * graphPrior lam belief Φ)
    (h : likelihood D π β w Φ * graphPrior lam belief Φ <
      likelihood D π β w Ψ * graphPrior lam belief Ψ) :
    Real.log (posterior D π β w lam belief Φ) < Real.log (posterior D π β w lam belief Ψ) := by
  unfold posterior posteriorWithPrior
  rw [marginalDensity_eq_likelihood, marginalDensity_eq_likelihood]
  exact Real.log_lt_log (div_pos h0 hZ) (div_lt_div_of_pos_right h hZ)

private theorem evidenceSum_pos {n m : ℕ} {D : Fin m → Fin n → ℝ} {π β : Fin n → ℝ}
    {w : AttachmentPrior n m} {lam : ℝ} {belief : Fin n → Fin n → ℝ}
    (hnn : ∀ Ψ, 0 ≤ likelihood D π β w Ψ) {Φ : Network n}
    (hΦ : 0 < likelihood D π β w Φ) :
    0 < ∑ Ψ, marginalDensity D π β w Ψ * graphPrior lam belief Ψ := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun Ψ => marginalDensity D π β w Ψ * graphPrior lam belief Ψ)
    (fun Ψ _ => mul_nonneg ((marginalDensity_eq_likelihood D π β w Ψ).symm ▸ hnn Ψ)
      (graphPrior_pos lam belief Ψ).le) (Finset.mem_univ Φ))
  rw [marginalDensity_eq_likelihood]
  exact mul_pos hΦ (graphPrior_pos lam belief Φ)

end ChainPosterior

/-! #### The counterexample -/

private theorem rawGraphCounterexample_holds : RawGraphCounterexample := by
  unfold RawGraphCounterexample
  dsimp only
  have hπ : ∀ k : Fin 3, (fun _ => (0 : ℝ)) k ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ => ⟨le_rfl, zero_le_one⟩
  have hβ : ∀ k : Fin 3, 0 < (fun _ => (3 : ℝ)) k := fun _ => by norm_num
  have hpc : ∀ k j, Predicts chain k j ↔ k ≤ j := predicts_chain_iff
  have hps : ∀ k j, Predicts shortcut k j ↔ k ≤ j := predicts_shortcut_iff
  have hprior_chain : ∀ lam : ℝ,
      graphPrior lam (fun a b => edgeValue (chain a b)) chain = 1 := by
    intro lam
    rw [graphPrior_eq, edgePenalty_chain, mul_zero, Real.exp_zero]
  have hprior_shortcut : ∀ lam : ℝ,
      graphPrior lam (fun a b => edgeValue (chain a b)) shortcut = Real.exp (-lam) := by
    intro lam
    rw [graphPrior_eq, edgePenalty_shortcut, mul_one]
  have hU0 : ∀ (Φ : Network 3) (i : Fin 1) (j : Fin 3),
      0 ≤ (fun (_ : Network 3) (_ : Fin 1) (_ : Fin 3) => (1 : ℝ) / 3) Φ i j :=
    fun _ _ _ => by norm_num
  have hU1 : ∀ (Φ : Network 3) (i : Fin 1),
      ∑ j, (fun (_ : Network 3) (_ : Fin 1) (_ : Fin 3) => (1 : ℝ) / 3) Φ i j = 1 :=
    fun _ _ => by simp
  refine ⟨closure_chain, closure_shortcut, chain_ne_shortcut, rawAttachmentPrior_nonneg,
    rawAttachmentPrior_sum, not_closureInvariant_raw, effectDensity_example, likelihood_raw_chain,
    likelihood_raw_shortcut, by norm_num, ?_, likelihood_uniform hpc, likelihood_uniform hps, ?_⟩
  · intro lam hlam
    have hlam0 : 0 ≤ lam := by linarith [log_ratio_pos]
    have hZ := evidenceSum_pos (lam := lam) (belief := fun a b => edgeValue (chain a b))
      (likelihood_nonneg hπ hβ rawAttachmentPrior_nonneg)
      (show 0 < likelihood (fun _ _ => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3)
        rawAttachmentPrior chain by rw [likelihood_raw_chain]; norm_num)
    refine ⟨log_posterior_lt hZ ?_ ?_, ?_, fun Φ => ?_⟩
    · rw [likelihood_raw_shortcut, hprior_shortcut]
      positivity
    · rw [likelihood_raw_shortcut, hprior_shortcut, likelihood_raw_chain, hprior_chain, mul_one]
      exact cube_exp_lt hlam
    · rw [closure_chain]
      exact chain_ne_shortcut.symm
    · apply posterior_le_posterior hZ
      by_cases hΦ : Φ = chain
      · rw [hΦ]
      rw [likelihood_raw_chain, hprior_chain, mul_one]
      refine le_trans ?_ (cube_exp_lt hlam).le
      exact mul_le_mul
        (likelihood_example_le _ rawAttachmentPrior_nonneg rawAttachmentPrior_sum Φ)
        (graphPrior_le_of_ne hlam0 hΦ) (graphPrior_pos _ _ _).le (by positivity)
  · intro lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le log_ratio_pos hlam.le
    have hL : (0 : ℝ) < (27 / 16 + (27 / 16) ^ 2 + (27 / 16) ^ 3) / 3 := by norm_num
    have hZ := evidenceSum_pos (lam := lam) (belief := fun a b => edgeValue (chain a b))
      (likelihood_nonneg hπ hβ hU0)
      (show 0 < likelihood (fun _ _ => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3)
        (fun _ _ _ => 1 / 3) chain by rw [likelihood_uniform hpc]; exact hL)
    refine ⟨log_posterior_lt hZ ?_ ?_, fun Φ => ?_⟩
    · rw [likelihood_uniform hps, hprior_shortcut]
      positivity
    · rw [likelihood_uniform hps, hprior_shortcut, likelihood_uniform hpc, hprior_chain]
      have he : Real.exp (-lam) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.2 (by linarith)
      exact mul_lt_mul_of_pos_left he hL
    · apply posterior_le_posterior hZ
      by_cases hΦ : Φ = chain
      · rw [hΦ]
      rw [likelihood_uniform hpc, hprior_chain, mul_one]
      refine le_trans ?_ (le_trans (cube_exp_lt hlam).le (by norm_num))
      exact mul_le_mul (likelihood_example_le _ hU0 hU1 Φ)
        (graphPrior_le_of_ne hlam0.le hΦ) (graphPrior_pos _ _ _).le (by positivity)

/-- The nested effects model statement of `marginalLikelihood_regularization_closure` without the
hypotheses that its proof does not use. For `n > 0` signaling genes, null mixture weights
`π k ∈ [0, 1]`, Beta parameters `β k > 0` and nonnegative attachment weights `w`, and for arbitrary
observations `D`, attachment-weight sums, edge beliefs and real `lam`: knockdown `k` affects an
E-gene attached to `j` exactly when `j` is reflexively reachable from `k`; marginalizing the
attachments gives the product of row-wise mixtures; the local likelihood ratio exceeds one exactly
when the alternative density does; the Laplace edge prior is the exponential of `-lam` times the
edge penalty; wherever the likelihood is positive, the evidence is positive and the log posterior is
the log likelihood minus `lam` times the edge penalty minus the log evidence; transitive closure is
idempotent; for closure-invariant attachment weights the likelihood is constant on closure classes
and has a maximum at a closed network; uniform attachment weights are closure-invariant and sum to
one; for closure-invariant attachment weights and graph prior the posterior is constant on closure
classes and has a maximum at a closed network; and the three-gene chain example
`RawGraphCounterexample` holds. This form, without the hypotheses that the observations lie in
`[0, 1]`, that the attachment weights sum to one, that the edge beliefs lie in `[0, 1]` and that
`lam` is nonnegative, is derived here.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka, T. Beißbarth,
"Large scale statistical inference of signaling pathways from RNAi and microarray data",
BMC Bioinformatics 8 (2007), 386, sections "Generalized Inference Framework" and
"Regularization", https://doi.org/10.1186/1471-2105-8-386. -/
public theorem marginalLikelihood_regularization_closure_of_nonneg
    (n m : ℕ) (hn : 0 < n) (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (hπ : ∀ k, π k ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ k, 0 < β k) (w : AttachmentPrior n m)
    (hw : ∀ Φ i j, 0 ≤ w Φ i j)
    (belief : Fin n → Fin n → ℝ) (lam : ℝ) :
    (∀ (Φ : Network n) (θ : Attachments n m) (i : Fin m) (k : Fin n),
      (Predicts Φ k (θ i) → observationDensity Φ π β k (θ i) (D i k) =
        effectDensity (π k) (β k) (D i k)) ∧
      (¬ Predicts Φ k (θ i) → observationDensity Φ π β k (θ i) (D i k) = 1)) ∧
    (∀ Φ : Network n, marginalDensity D π β w Φ = likelihood D π β w Φ) ∧
    (∀ i k, effectDensity (π k) (β k) (D i k) / 1 > 1 ↔
      effectDensity (π k) (β k) (D i k) > 1) ∧
    (∀ Φ : Network n, graphPrior lam belief Φ = Real.exp (-lam * edgePenalty Φ belief)) ∧
    (∀ Φ : Network n, 0 < likelihood D π β w Φ →
      0 < evidence D π β w lam belief ∧
      Real.log (posterior D π β w lam belief Φ) =
        Real.log (likelihood D π β w Φ) - lam * edgePenalty Φ belief -
          Real.log (evidence D π β w lam belief)) ∧
    (∀ Φ : Network n, closure (closure Φ) = closure Φ) ∧
    (ClosureInvariant w →
      (∀ Φ Ψ, closure Φ = closure Ψ →
        likelihood D π β w Φ = likelihood D π β w Ψ) ∧
      (∀ Φ, likelihood D π β w (closure Φ) = likelihood D π β w Φ) ∧
      ∃ Φ, closure Φ = Φ ∧ ∀ Ψ, likelihood D π β w Ψ ≤ likelihood D π β w Φ) ∧
    (ClosureInvariant (fun (_ : Network n) (_ : Fin m) (_ : Fin n) => 1 / (n : ℝ)) ∧
      ∀ (_ : Network n) (_ : Fin m), ∑ _j : Fin n, (1 / (n : ℝ)) = 1) ∧
    (∀ prior : Network n → ℝ,
      (∀ Φ, 0 ≤ prior Φ) →
      (∃ Φ, 0 < marginalDensity D π β w Φ * prior Φ) →
      (ClosureInvariant w ∧ ∀ Φ Ψ, closure Φ = closure Ψ → prior Φ = prior Ψ) →
      (∀ Φ Ψ, closure Φ = closure Ψ →
        posteriorWithPrior D π β w prior Φ = posteriorWithPrior D π β w prior Ψ) ∧
      ∃ Φ, closure Φ = Φ ∧
        ∀ Ψ, posteriorWithPrior D π β w prior Ψ ≤ posteriorWithPrior D π β w prior Φ) ∧
    RawGraphCounterexample := by
  have hnn : ∀ Φ, 0 ≤ likelihood D π β w Φ := likelihood_nonneg hπ hβ hw
  refine ⟨?_, marginalDensity_eq_likelihood D π β w, ?_, graphPrior_eq lam belief, ?_,
    closure_closure, ?_, ?_, ?_, rawGraphCounterexample_holds⟩
  · intro Φ θ i k
    refine ⟨fun h => ?_, fun h => ?_⟩
    · unfold observationDensity
      rw [ite_eq_left h]
    · unfold observationDensity
      rw [ite_eq_right h]
  · intro i k
    rw [div_one]
  · intro Φ hΦ
    have hZ := evidenceSum_pos (lam := lam) (belief := belief) hnn hΦ
    refine ⟨hZ, ?_⟩
    have hev : (∑ Ψ, marginalDensity D π β w Ψ * graphPrior lam belief Ψ) =
        evidence D π β w lam belief := rfl
    have hpos := graphPrior_pos lam belief Φ
    unfold posterior posteriorWithPrior
    rw [hev, marginalDensity_eq_likelihood, Real.log_div (mul_pos hΦ hpos).ne' (hev ▸ hZ).ne',
      Real.log_mul hΦ.ne' hpos.ne', graphPrior_eq, Real.log_exp]
    ring
  · intro hw'
    have hlik : ∀ Φ Ψ, closure Φ = closure Ψ →
        likelihood D π β w Φ = likelihood D π β w Ψ :=
      fun Φ Ψ h => likelihood_eq_of_closure_eq D π β hw' h
    exact ⟨hlik, fun Φ => hlik _ _ (closure_closure Φ), exists_closed_isMax _ hlik⟩
  · refine ⟨fun _ _ _ => rfl, fun _ _ => ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  · rintro prior - - ⟨hw', hprior⟩
    have hpost : ∀ Φ Ψ, closure Φ = closure Ψ →
        posteriorWithPrior D π β w prior Φ = posteriorWithPrior D π β w prior Ψ := by
      intro Φ Ψ h
      unfold posteriorWithPrior
      rw [marginalDensity_eq_likelihood, marginalDensity_eq_likelihood,
        likelihood_eq_of_closure_eq D π β hw' h, hprior Φ Ψ h]
    exact ⟨hpost, exists_closed_isMax _ hpost⟩

/-- Marginalizing exactly-one signaling-gene attachments in a nested effects model gives
the product of row-wise mixtures of independent knockdown densities. Knockdown `k` affects
an E-gene attached to `j` precisely when `j` is reflexively reachable from `k`. The alternative
is a mixture of the uniform null and `Beta(1, β k)`; all expressions are density evaluations,
not probabilities of singleton observations. The local effect/null likelihood ratio exceeds
one exactly when the alternative density does.

Independent Laplace priors on raw binary edges give the stated log posterior wherever the
likelihood is positive, with a graph-independent normalizing constant. The regularization
parameter is nonnegative. The source's choice of this parameter by minimizing AIC is
methodological context; no AIC-fitting or selection assumptions are imposed here.

Attachment priors depending only on positive-length transitive closure give equal likelihood
for equal closures and allow a likelihood maximum among closed representatives. Uniform
attachments are an instance. The analogous posterior restriction holds when the graph prior is
closure-invariant as well. In the chain counterexample, a graph-dependent attachment prior gives
different likelihoods within one closure class, and for `lam > 2 * log r` the Laplace edge prior
centred on the chain makes the chain, which is not transitively closed, a maximum a posteriori
network.

The observation domain includes both endpoints of `[0,1]`. Mathlib's Beta density uses zero
at those endpoints, a valid density representative. Positivity is therefore required only
for the real-log identity, rather than silently assuming it at every admissible observation.

The hypotheses that the observations lie in `[0, 1]`, that each E-gene's attachment weights sum to
one, that the edge beliefs lie in `[0, 1]` and that `lam` is nonnegative restate the source's
setting; the proof does not use them.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka, T. Beißbarth,
"Large scale statistical inference of signaling pathways from RNAi and microarray data",
BMC Bioinformatics 8 (2007), 386, sections "Generalized Inference Framework" and
"Regularization", https://doi.org/10.1186/1471-2105-8-386. -/
public theorem marginalLikelihood_regularization_closure
    (n m : ℕ) (hn : 0 < n) (D : Fin m → Fin n → ℝ)
    (_hD : ∀ i k, D i k ∈ Set.Icc (0 : ℝ) 1)
    (π β : Fin n → ℝ) (hπ : ∀ k, π k ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ k, 0 < β k) (w : AttachmentPrior n m)
    (hw : ∀ Φ i j, 0 ≤ w Φ i j) (_hw_sum : ∀ Φ i, ∑ j, w Φ i j = 1)
    (belief : Fin n → Fin n → ℝ)
    (_hbelief : ∀ a b, belief a b ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) (_hlam : 0 ≤ lam) :
    (∀ (Φ : Network n) (θ : Attachments n m) (i : Fin m) (k : Fin n),
      (Predicts Φ k (θ i) → observationDensity Φ π β k (θ i) (D i k) =
        effectDensity (π k) (β k) (D i k)) ∧
      (¬ Predicts Φ k (θ i) → observationDensity Φ π β k (θ i) (D i k) = 1)) ∧
    (∀ Φ : Network n, marginalDensity D π β w Φ = likelihood D π β w Φ) ∧
    (∀ i k, effectDensity (π k) (β k) (D i k) / 1 > 1 ↔
      effectDensity (π k) (β k) (D i k) > 1) ∧
    (∀ Φ : Network n, graphPrior lam belief Φ = Real.exp (-lam * edgePenalty Φ belief)) ∧
    (∀ Φ : Network n, 0 < likelihood D π β w Φ →
      0 < evidence D π β w lam belief ∧
      Real.log (posterior D π β w lam belief Φ) =
        Real.log (likelihood D π β w Φ) - lam * edgePenalty Φ belief -
          Real.log (evidence D π β w lam belief)) ∧
    (∀ Φ : Network n, closure (closure Φ) = closure Φ) ∧
    (ClosureInvariant w →
      (∀ Φ Ψ, closure Φ = closure Ψ →
        likelihood D π β w Φ = likelihood D π β w Ψ) ∧
      (∀ Φ, likelihood D π β w (closure Φ) = likelihood D π β w Φ) ∧
      ∃ Φ, closure Φ = Φ ∧ ∀ Ψ, likelihood D π β w Ψ ≤ likelihood D π β w Φ) ∧
    (ClosureInvariant (fun (_ : Network n) (_ : Fin m) (_ : Fin n) => 1 / (n : ℝ)) ∧
      ∀ (_ : Network n) (_ : Fin m), ∑ _j : Fin n, (1 / (n : ℝ)) = 1) ∧
    (∀ prior : Network n → ℝ,
      (∀ Φ, 0 ≤ prior Φ) →
      (∃ Φ, 0 < marginalDensity D π β w Φ * prior Φ) →
      (ClosureInvariant w ∧ ∀ Φ Ψ, closure Φ = closure Ψ → prior Φ = prior Ψ) →
      (∀ Φ Ψ, closure Φ = closure Ψ →
        posteriorWithPrior D π β w prior Φ = posteriorWithPrior D π β w prior Ψ) ∧
      ∃ Φ, closure Φ = Φ ∧
        ∀ Ψ, posteriorWithPrior D π β w prior Ψ ≤ posteriorWithPrior D π β w prior Φ) ∧
    RawGraphCounterexample :=
  marginalLikelihood_regularization_closure_of_nonneg n m hn D π β hπ hβ w hw belief lam

end WantedExt.Biology.NestedEffectsLikelihoodWanted
