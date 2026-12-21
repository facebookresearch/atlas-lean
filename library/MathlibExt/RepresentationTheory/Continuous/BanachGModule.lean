/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# Banach modules and coefficient modules

In continuous bounded cohomology the group is usually locally compact, second countable
and Hausdorff. The definitions only use a topology on the group when discussing continuity.
`ContRepresentation` makes each operator continuous, not necessarily each orbit map.
For a coefficient module it is the action on the predual that must be jointly continuous.

## References

* [N. Monod, *Continuous Bounded Cohomology of Locally Compact Groups*][monod2001continuous]
  (not read; unverified).
* [N. Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*
  (§§3.A, 3.C, Definition 3.11)][monod2010bounded] (not read; unverified).
-/

@[expose] public section

open TopologicalSpace

universe u v

/-- A real Banach space with a representation of `G` by linear isometries. The inverse
operator is given by the inverse group element. No continuity in `G` is required.

Source: [N. Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups
and products* (§3.A)][monod2010bounded] (not read; unverified). -/
structure BanachGModule (G : Type v) [Group G] where
  /-- The underlying real space. -/
  space : Type u
  [normedAddCommGroup : NormedAddCommGroup space]
  [normedSpace : NormedSpace ℝ space]
  [completeSpace : CompleteSpace space]
  /-- The action by bounded linear operators. -/
  ρ : ContRepresentation ℝ G space
  /-- Each operator preserves distances. -/
  isometry (g : G) : Isometry (ρ g)

attribute [instance] BanachGModule.normedAddCommGroup BanachGModule.normedSpace
  BanachGModule.completeSpace

namespace BanachGModule

variable {G : Type*} [Group G] [TopologicalSpace G] (V : BanachGModule G)

/-- Continuity of a Banach `G`-module means joint continuity of the action in the group
and vector variables, with the norm topology on the space. -/
def IsContinuous : Prop := Continuous fun p : G × V.space => V.ρ p.1 p.2

/-- A Banach `G`-module is continuous if and only if each orbit map is norm-continuous. -/
theorem isContinuous_iff_continuous_orbit :
    V.IsContinuous ↔ ∀ x : V.space, Continuous fun g : G => V.ρ g x := by
  constructor
  · exact fun h x => Continuous.comp h (continuous_id.prodMk continuous_const)
  intro h
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have horbit : Continuous (fun q : G × V.space => V.ρ q.1 p.2) :=
    (h p.2).comp continuous_fst
  apply (horbit.tendsto p).congr_dist
  simp only [Isometry.dist_eq (V.isometry _)]
  have hdist : Continuous fun q : G × V.space => dist p.2 q.2 :=
    continuous_const.dist continuous_snd
  simpa only [dist_self] using hdist.tendsto p

end BanachGModule

/-- A Banach `G`-module identified by a linear isometry onto the continuous dual of a
chosen separable continuous Banach `G`-module. The action on the dual is contragredient:
acting by `g` precomposes a functional with the predual action of `g⁻¹`.

Source: [N. Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups
and products* (§3.A)][monod2010bounded] (not read; unverified). -/
structure CoefficientGModule (G : Type v) [Group G] [TopologicalSpace G]
    extends BanachGModule.{u} G where
  /-- The chosen predual and its action. -/
  predual : BanachGModule.{u} G
  /-- The predual is separable in norm. -/
  separable_predual : SeparableSpace predual.space
  /-- The action on the predual is jointly continuous. -/
  continuous_predual : predual.IsContinuous
  /-- The isometric duality identification. -/
  duality : space ≃ₗᵢ[ℝ] StrongDual ℝ predual.space
  /-- The pairing intertwines the action with the contragredient action. -/
  duality_apply (g : G) (x : space) (w : predual.space) :
    duality (ρ g x) w = duality x (predual.ρ g⁻¹ w)

namespace CoefficientGModule

variable {G : Type*} [Group G] [TopologicalSpace G] (V : CoefficientGModule.{u} G)

/-- A bounded equivariant linear map is a dual morphism if it is the transpose of a
bounded equivariant linear map in the reverse direction on the chosen preduals. -/
def IsDualMorphism (U : CoefficientGModule G) (f : ContIntertwiningMap V.ρ U.ρ) : Prop :=
  ∃ t : ContIntertwiningMap U.predual.ρ V.predual.ρ,
    ∀ x : V.space, ∀ w : U.predual.space, U.duality (f x) w = V.duality x (t w)

/-- Semi-separability asks for an injective dual `G`-morphism into a coefficient module
whose underlying Banach space is itself norm-separable. The map need not be an isometry.

Source: [N. Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups
and products* (§3.C, Definition 3.11)][monod2010bounded] (not read; unverified). -/
def IsSemiSeparable : Prop :=
  ∃ U : CoefficientGModule.{u} G, SeparableSpace U.space ∧
    ∃ f : ContIntertwiningMap V.ρ U.ρ, Function.Injective f ∧ V.IsDualMorphism U f

end CoefficientGModule
