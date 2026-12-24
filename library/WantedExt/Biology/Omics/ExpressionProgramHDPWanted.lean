/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ExpressionProgramHDP
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Shared atoms in the expression program hierarchy

The target is simultaneous sharing of the corpus atoms by all group and sample mixtures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.Omics

universe u

/-- **Shared atoms of the three-level expression program model.** Suppose the program parameter
space is standard Borel. In the hierarchical model with positive concentrations, almost surely
there is one countable set of programs on which the corpus, every group and every sample
concentrate all their mass, and each of these measures assigns positive mass to each program
in the set. This allows a finite set of atoms, including when the program base is a point mass.

Source: [G. K. Gerber et al., *Automated discovery of functional generality of human gene
expression programs* (Results, Figure 3 and Protocol S1)][gerber2007generality]
(not read; unverified). -/
theorem_wanted IsExpressionProgramHDP.ae_sharedAtoms
    {Ω : Type*} {Θ L X : Type u} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [MeasurableSpace L] [MeasurableSpace X] {D : ℕ}
    {P : Measure Ω} {n : Fin D → ℕ} {γ α₀ α₁ δ : ℝ}
    {hγ : 0 < γ} {h₀ : 0 < α₀} {h₁ : 0 < α₁} {hδ : 0 < δ}
    {H : Measure Θ} [IsProbabilityMeasure H] {B : Measure L} [IsProbabilityMeasure B]
    {emit : Kernel Θ X} [IsMarkovKernel emit]
    {corpus : Ω → Measure Θ} [∀ ω, IsProbabilityMeasure (corpus ω)]
    {prior : Ω → Measure L} [∀ ω, IsProbabilityMeasure (prior ω)] {label : Ω → Fin D → L}
    {groups : Ω → ℕ → Measure Θ} [∀ ω g, IsProbabilityMeasure (groups ω g)]
    {samples : Ω → Fin D → Measure Θ} [∀ ω d, IsProbabilityMeasure (samples ω d)]
    {program : Ω → (Σ d, Fin (n d)) → Θ} {obs : Ω → (Σ d, Fin (n d)) → X}
    (h : IsExpressionProgramHDP P n γ α₀ α₁ δ hγ h₀ h₁ hδ H B emit corpus prior label
      groups samples program obs) :
    ∀ᵐ ω ∂P, ∃ S : Set Θ, S.Countable ∧
      (corpus ω Sᶜ = 0 ∧ ∀ θ ∈ S, 0 < corpus ω {θ}) ∧
      (∀ g, groups ω g Sᶜ = 0 ∧ ∀ θ ∈ S, 0 < groups ω g {θ}) ∧
      (∀ d, samples ω d Sᶜ = 0 ∧ ∀ θ ∈ S, 0 < samples ω d {θ})

end Domains.Biology.Omics
