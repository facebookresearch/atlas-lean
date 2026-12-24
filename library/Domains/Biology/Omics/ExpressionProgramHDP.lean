/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasCondDistrib
public import MathlibExt.Probability.DirichletProcess

/-!
# Three-level hierarchical Dirichlet process for expression programs

`IsExpressionProgramHDP` specifies the joint sampling model, including the latent partition
of the samples and the two draws at each observation. It does not specify a posterior algorithm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.Omics

universe u

variable {Ω : Type*} {Θ L X : Type u} [MeasurableSpace Ω] [MeasurableSpace Θ]
  [MeasurableSpace L] [MeasurableSpace X] {D : ℕ}

/-- **Three-level hierarchical Dirichlet process for expression programs.** On the probability
space with law `P`, the corpus mixture and the latent group-label distribution are independent
Dirichlet processes with respective positive concentrations `γ`, `δ` and probability bases `H`
on program parameters and `B` on labels. The `D` samples draw labels independently from the
latter distribution. Equal labels identify a group, indexed from zero by its first sample.
Equality of labels is measurable. The label base may be diffuse or have atoms.

Given the preceding draws, the countably many group mixtures are independent Dirichlet
processes with concentration `α₀ > 0` and the corpus mixture as base. Each sample then draws
its own mixture independently with concentration `α₁ > 0` and its group's mixture as base.
Random measures are probability-valued versions, with the Giry σ-algebra on measures.

Sample `d` has `n d` observation slots, possibly none. Each slot independently draws a program
from its sample mixture, then an observation from the program's Markov kernel `emit`.
An observation can be a gene or a gene paired with a qualitative temporal pattern. Distinct
programs need not give disjoint gene distributions. All conditional laws are given the full
history up to that stage and hold almost surely.

Source: [G. K. Gerber et al., *Automated discovery of functional generality of human gene
expression programs* (Results, Figure 3 and Protocol S1)][gerber2007generality]
(not read; unverified). -/
def IsExpressionProgramHDP (P : Measure Ω) (n : Fin D → ℕ)
    (γ α₀ α₁ δ : ℝ) (hγ : 0 < γ) (h₀ : 0 < α₀) (h₁ : 0 < α₁) (hδ : 0 < δ)
    (H : Measure Θ) [IsProbabilityMeasure H] (B : Measure L) [IsProbabilityMeasure B]
    (emit : Kernel Θ X) [IsMarkovKernel emit]
    (corpus : Ω → Measure Θ) [∀ ω, IsProbabilityMeasure (corpus ω)]
    (prior : Ω → Measure L) [∀ ω, IsProbabilityMeasure (prior ω)] (label : Ω → Fin D → L)
    (groups : Ω → ℕ → Measure Θ) [∀ ω g, IsProbabilityMeasure (groups ω g)]
    (samples : Ω → Fin D → Measure Θ) [∀ ω d, IsProbabilityMeasure (samples ω d)]
    (program : Ω → (Σ d, Fin (n d)) → Θ) (obs : Ω → (Σ d, Fin (n d)) → X) : Prop :=
  -- A version of the conditional law need only agree on realised histories. This avoids
  -- evaluating a Dirichlet process at a non-probability measure off the support.
  let givenLaw {A C : Type u} [MeasurableSpace A] [MeasurableSpace C]
      (past : Ω → A) (Y : Ω → C) (law : Ω → Measure C) : Prop :=
    ∃ κ : Kernel A C, IsMarkovKernel κ ∧ HasCondDistrib Y past κ P ∧
      ∀ᵐ ω ∂P, κ (past ω) = law ω
  let groupIndex (l : Fin D → L) (d : Fin D) : ℕ := by
    classical
    exact (Finset.univ.filter fun i ↦ l i = l d).min' ⟨d, by simp⟩ |>.val
  let roots := fun ω ↦ (corpus ω, prior ω)
  let partition := fun ω ↦ (roots ω, label ω)
  let grouped := fun ω ↦ (partition ω, groups ω)
  let mixtures := fun ω ↦ (grouped ω, samples ω)
  IsProbabilityMeasure P ∧ MeasurableEq L ∧
  HasLaw roots ((dirichletProcess γ hγ H).prod (dirichletProcess δ hδ B)) P ∧
  givenLaw roots label (fun ω ↦ Measure.infinitePi fun _ : Fin D ↦ prior ω) ∧
  givenLaw partition groups (fun ω ↦ Measure.infinitePi fun _ : ℕ ↦
    dirichletProcess α₀ h₀ (corpus ω)) ∧
  givenLaw grouped samples (fun ω ↦ Measure.infinitePi fun d ↦
    dirichletProcess α₁ h₁ (groups ω (groupIndex (label ω) d))) ∧
  givenLaw mixtures program (fun ω ↦ Measure.infinitePi fun i : Σ d, Fin (n d) ↦
    samples ω i.1) ∧
  givenLaw (fun ω ↦ (mixtures ω, program ω)) obs (fun ω ↦
    Measure.infinitePi fun i ↦ emit (program ω i))

end Domains.Biology.Omics
