/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.NNNorm

@[expose] public section

namespace MathlibExt.GroupTheory.NormedAndDualGroupModulesWanted

universe u v

abbrev NormedGroupModule (Γ : Type u) (V : Type v) [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Γ →* (V ≃ₗᵢ[ℝ] V)

abbrev BanachGroupModule (Γ : Type u) (V : Type v) [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  {_ρ : NormedGroupModule Γ V // CompleteSpace V}

abbrev BoundedGroupMorphism {Γ : Type u} {V W : Type v} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : NormedGroupModule Γ V) (σ : NormedGroupModule Γ W) :=
  {α : V →L[ℝ] W // ∀ (g : Γ) (v : V), α (ρ g v) = σ g (α v)}

noncomputable def boundedGroupMorphismNorm {Γ : Type u} {V W : Type v} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : NormedGroupModule Γ V} {σ : NormedGroupModule Γ W}
    (α : BoundedGroupMorphism ρ σ) : ℝ :=
  ‖α.val‖

structure GroupModuleDefinitions (Γ : Type u) (V W E : Type v) [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : NormedGroupModule Γ V) (σ : NormedGroupModule Γ W) where
  normedModule : Type (max u v)
  banachModule : Type (max u v)
  boundedMorphism : Type v
  morphismNorm : BoundedGroupMorphism ρ σ → ℝ
  dualAction : NormedGroupModule Γ (StrongDual ℝ E)

/-- **Normed and dual group modules.** For a group `Γ`, regarded as discrete,
this definition packages the following defining data on real normed spaces `V`, `W`,
and `E`, with actions `ρ`, `σ`, and `τ` by linear isometries.
The normed-module type is `Γ →* (V ≃ₗᵢ[ℝ] V)`, so `g · v = ρ g v` and
`‖ρ g v‖ = ‖v‖`. The Banach-module type is
`{ρ : NormedGroupModule Γ V // CompleteSpace V}`.
The bounded-morphism type consists of continuous real-linear maps `α : V →L[ℝ] W`
with `α (ρ g v) = σ g (α v)`. Its norm is the finite operator norm
`‖α‖ = sup {‖α v‖ | ‖v‖ ≤ 1}`.
The dual module is `StrongDual ℝ E = (E →L[ℝ] ℝ)` with its operator norm and
an action `τ' : Γ →* (StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E)` satisfying
`(τ' g φ) e = φ (τ g⁻¹ e)`.

Source: Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys
and Monographs 227, AMS (2017), Chapter 1, §1.4 and Chapter 3, §3.3,
[DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227),
[arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2). -/
public def_wanted normedAndDualGroupModules (Γ : Type u) (V W E : Type v) [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : NormedGroupModule Γ V) (σ : NormedGroupModule Γ W)
    (τ : NormedGroupModule Γ E) :
    {data : GroupModuleDefinitions Γ V W E ρ σ //
      data.normedModule = NormedGroupModule Γ V ∧
      data.banachModule = BanachGroupModule Γ V ∧
      data.boundedMorphism = BoundedGroupMorphism ρ σ ∧
      (∀ α : BoundedGroupMorphism ρ σ,
        data.morphismNorm α = boundedGroupMorphismNorm α) ∧
      ∀ (g : Γ) (φ : StrongDual ℝ E) (e : E),
        (data.dualAction g φ) e = φ (τ g⁻¹ e)}

end MathlibExt.GroupTheory.NormedAndDualGroupModulesWanted
