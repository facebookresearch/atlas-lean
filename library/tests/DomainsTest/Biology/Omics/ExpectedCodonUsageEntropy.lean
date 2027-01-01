/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ExpectedCodonUsageEntropy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for expected codon-usage entropy

The first client copies the statement's hypotheses and conclusion verbatim, including the
product-law independence hypothesis, and applies the theorem by its full name, with every hypothesis
passed by name and without unfolding any imported definition. The second client specializes the
discrete formula when every amino-acid atom has two codons; the expected deficit is `log 2 - 1/2`
regardless of the positive amino-acid weights. Its harmonic-number and weighted-sum calculation is
explicit.
-/

open MeasureTheory ProbabilityTheory
open Chemistry.FiniteEnsembles (shannonEntropy)
open Domains.Biology.Omics.CodonUsageEntropyDeficit (entropyDeficit)
open WantedExt.Biology.ExpectedCodonUsageEntropyWanted (expected_codon_usage_entropy)
open scoped BigOperators

namespace DomainsTest.Biology.Omics.ExpectedCodonUsageEntropy

-- The statement word for word, with no changed name, hypothesis or conclusion.
example
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    (s : Finset I) (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → I → ℝ)
    (hP : ∀ᵐ ω ∂μ,
      (∀ i ∈ s, 0 ≤ P ω i) ∧ (∑ i ∈ s, P ω i = 1) ∧
        ∀ A : α.parts, ∑ i ∈ A.1, P ω i = q A)
    (n : α.parts → ℕ) (e : ∀ A : α.parts, Fin (n A + 1) ≃ ↥A.1)
    (hdirichlet : ∀ A : α.parts,
      HasLaw (fun ω j => P ω (e A j).1 / q A)
        (dirichletMeasure (fun _ : Fin (n A + 1) => (1 : ℝ))) μ)
    (hindep : iIndepFun (fun (A : α.parts) ω j => P ω (e A j).1 / q A) μ) :
    let r : Ω → β.parts → ℝ := fun ω B => ∑ i ∈ B.1, P ω i
    let C : ℝ := ∑ A : α.parts, q A * (harmonic A.1.card : ℝ)
    let R : ℝ := ∑ A : α.parts, q A / (A.1.card : ℝ) *
      ∑ B : β.parts with B.1 ⊆ A.1, (B.1.card : ℝ) * (harmonic B.1.card : ℝ)
    let U : ℝ := ∑ A : α.parts, q A * Real.log (entropyDeficit.atomCount β A.1)
    (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) = C - R ∧
    (∫ ω, shannonEntropy (r ω) ∂μ) = shannonEntropy q + C - R ∧
    (∫ ω, entropyDeficit α β q (r ω) ∂μ) = U - C + R ∧
    (β = ⊥ → (∫ ω, entropyDeficit α β q (r ω) ∂μ) =
      ∑ A : α.parts, q A * (Real.log (A.1.card : ℝ) - (harmonic A.1.card : ℝ) + 1)) :=
  WantedExt.Biology.ExpectedCodonUsageEntropyWanted.expected_codon_usage_entropy
    (s := s) (α := α) (β := β) (hβα := hβα) (q := q) (hq := hq) (hq1 := hq1) (μ := μ) (P := P)
    (hP := hP) (n := n) (e := e) (hdirichlet := hdirichlet) (hindep := hindep)

example
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    (s : Finset I) (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → I → ℝ)
    (hP : ∀ᵐ ω ∂μ,
      (∀ i ∈ s, 0 ≤ P ω i) ∧ (∑ i ∈ s, P ω i = 1) ∧
        ∀ A : α.parts, ∑ i ∈ A.1, P ω i = q A)
    (n : α.parts → ℕ) (e : ∀ A : α.parts, Fin (n A + 1) ≃ ↥A.1)
    (hdirichlet : ∀ A : α.parts,
      HasLaw (fun ω j => P ω (e A j).1 / q A)
        (dirichletMeasure (fun _ : Fin (n A + 1) => (1 : ℝ))) μ)
    (hindep : iIndepFun (fun (A : α.parts) ω j => P ω (e A j).1 / q A) μ)
    (hβ : β = ⊥) (hcard : ∀ A : α.parts, A.1.card = 2) :
    (∫ ω, entropyDeficit α β q (fun B => ∑ i ∈ B.1, P ω i) ∂μ) =
      Real.log 2 - 1 / 2 := by
  have h2 : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic_succ, harmonic_zero]
  calc
    _ = ∑ A : α.parts,
        q A * (Real.log (A.1.card : ℝ) - (harmonic A.1.card : ℝ) + 1) :=
      (expected_codon_usage_entropy s α β hβα q hq hq1 μ P hP n e hdirichlet hindep).2.2.2 hβ
    _ = (∑ A : α.parts, q A) * (Real.log 2 - 3 / 2 + 1) := by
      simp_rw [hcard, h2]
      exact (Finset.sum_mul _ _ _).symm
    _ = Real.log 2 - 1 / 2 := by
      rw [hq1]
      ring

-- No refinement: the conditional entropy is independently zero because aggregation gives q.
-- Comparing that value with the theorem exercises its full-atom branch.
example
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    (s : Finset I) (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → I → ℝ)
    (hP : ∀ᵐ ω ∂μ,
      (∀ i ∈ s, 0 ≤ P ω i) ∧ (∑ i ∈ s, P ω i = 1) ∧
        ∀ A : α.parts, ∑ i ∈ A.1, P ω i = q A)
    (n : α.parts → ℕ) (e : ∀ A : α.parts, Fin (n A + 1) ≃ ↥A.1)
    (hdirichlet : ∀ A : α.parts,
      HasLaw (fun ω j => P ω (e A j).1 / q A)
        (dirichletMeasure (fun _ : Fin (n A + 1) => (1 : ℝ))) μ)
    (hindep : iIndepFun (fun (A : α.parts) ω j => P ω (e A j).1 / q A) μ)
    (hβ : β = α) :
    (∑ A : α.parts, q A * (harmonic A.1.card : ℝ)) -
      (∑ A : α.parts, q A / (A.1.card : ℝ) *
        ∑ B : β.parts with B.1 ⊆ A.1, (B.1.card : ℝ) * (harmonic B.1.card : ℝ)) = 0 := by
  subst β
  have hmain :=
    (expected_codon_usage_entropy s α α hβα q hq hq1 μ P hP n e hdirichlet hindep).1
  have hae : (fun ω => shannonEntropy (fun A : α.parts => ∑ i ∈ A.1, P ω i) -
      shannonEntropy q) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hP] with ω hω
    have hrq : (fun A : α.parts => ∑ i ∈ A.1, P ω i) = q :=
      funext (fun A => hω.2.2 A)
    rw [hrq, sub_self]
  have hz : (∫ ω, shannonEntropy (fun A : α.parts => ∑ i ∈ A.1, P ω i) -
      shannonEntropy q ∂μ) = 0 := by
    rw [integral_congr_ae hae, integral_zero]
  exact hmain.symm.trans hz

#print axioms expected_codon_usage_entropy

end DomainsTest.Biology.Omics.ExpectedCodonUsageEntropy
