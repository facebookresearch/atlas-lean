/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- AI-assisted original formalization; responsible human author: @toskua.
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.Topology.Instances.Discrete

/-!
# Functorial discrete realization of representations

For a fixed discrete group, an ordinary representation becomes a continuous
representation by putting the discrete topology on its carrier.  Equivariant
linear maps become continuous automatically, giving `Rep.discreteTopFunctor`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory Representation ContRepresentation

universe u v w x

namespace Rep

variable {k : Type u} {G : Type v}
variable [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Discrete topological packaging of an ordinary representation. -/
noncomputable def discreteTopRep (A : Rep.{w} k G) : TopRep.{w} k G :=
  letI : TopologicalSpace A.V := ⊥
  haveI : DiscreteTopology A.V := ⟨rfl⟩
  letI : ContinuousSMul k A.V := ⟨continuous_of_discreteTopology⟩
  TopRep.of
    { toMonoidHom :=
      { toFun := fun g =>
          { toLinearMap := A.ρ g
            cont := continuous_of_discreteTopology }
        map_one' := by
          apply ContinuousLinearMap.ext
          intro a
          exact congrArg (fun f : A.V →ₗ[k] A.V => f a) (map_one A.ρ)
        map_mul' := fun g h => by
          apply ContinuousLinearMap.ext
          intro a
          exact congrArg (fun f : A.V →ₗ[k] A.V => f a) (map_mul A.ρ g h) } }

/-- A morphism of ordinary representations, regarded as a continuous
equivariant map after both carriers are made discrete. -/
noncomputable def discreteTopHom {A B : Rep.{w} k G} (φ : A ⟶ B) :
    A.discreteTopRep ⟶ B.discreteTopRep := by
  letI : DiscreteTopology (A.discreteTopRep : Type w) := ⟨rfl⟩
  letI : DiscreteTopology (B.discreteTopRep : Type w) := ⟨rfl⟩
  let F : A.discreteTopRep →L[k] B.discreteTopRep :=
    { toLinearMap := φ.hom.toLinearMap
      cont := continuous_of_discreteTopology }
  exact ConcreteCategory.ofHom (C := TopRep k G)
    ⟨F, fun g => by
      apply ContinuousLinearMap.ext
      intro a
      exact Rep.hom_comm_apply φ g a⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
@[simp]
theorem discreteTopHom_apply {A B : Rep.{w} k G} (φ : A ⟶ B) (a : A) :
    (discreteTopHom φ).hom a = φ.hom a := by
  rfl

/-- Discrete realization as a functor for a fixed coefficient ring and
acting group. -/
noncomputable def discreteTopFunctor (k : Type u) (G : Type v)
    [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] :
    Rep.{w} k G ⥤ TopRep.{w} k G where
  obj A := A.discreteTopRep
  map φ := discreteTopHom φ
  map_id A := by
    apply TopRep.hom_ext
    rfl
  map_comp φ ψ := by
    apply TopRep.hom_ext
    rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
@[simp]
theorem discreteTopFunctor_obj (A : Rep.{w} k G) :
    (discreteTopFunctor k G).obj A = A.discreteTopRep := rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
@[simp]
theorem discreteTopFunctor_map_apply {A B : Rep.{w} k G}
    (φ : A ⟶ B) (a : A) :
    TopRep.Hom.hom (A := A.discreteTopRep) (B := B.discreteTopRep)
      ((discreteTopFunctor k G).map φ) a = φ.hom a := rfl

end Rep

namespace ContinuousCohomology

/-- Continuous cohomology as a functor of the coefficient representation for
a fixed topological group. -/
noncomputable def functor (k G : Type)
    [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    TopRep k G ⥤ TopModuleCat k where
  obj X := continuousCohomology n X
  map {X Y} φ := map (X := X) (Y := Y) (ContinuousMonoidHom.id G) φ n
  map_id X := map_id X n
  map_comp φ ψ := by
    simp only [← HomologicalComplex.homologyMap_comp]
    rw [← cochainsMap_comp
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) φ ψ]
    rfl

/-- Continuous cohomology of the discrete realization of an ordinary
representation, as a functor of the coefficients. -/
noncomputable def discreteFunctor (k G : Type)
    [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [DiscreteTopology G] (n : ℕ) :
    Rep k G ⥤ ModuleCat k :=
  Rep.discreteTopFunctor k G ⋙ functor k G n ⋙
    forget₂ (TopModuleCat k) (ModuleCat k)

end ContinuousCohomology

namespace groupCohomology

variable {k : Type u} {G : Type v} {H : Type x}
variable [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable [Group H] [TopologicalSpace H] [DiscreteTopology H]

/-- To prove naturality of a comparison defined on a quotient, it suffices to
prove it after a chosen surjective presentation. -/
theorem finiteDiscreteComparison_naturality_of_surjective
    {C X Y X' Y' : Type*}
    (π : C → X) (hπ : Function.Surjective π)
    (ordinaryMap : X → Y) (sourceComparison : X → X')
    (targetComparison : Y → Y') (continuousMap : X' → Y')
    (h : ∀ c, targetComparison (ordinaryMap (π c)) =
      continuousMap (sourceComparison (π c))) (x : X) :
    targetComparison (ordinaryMap x) = continuousMap (sourceComparison x) := by
  obtain ⟨c, rfl⟩ := hπ x
  exact h c

/-- A homomorphism between discrete groups, regarded as continuous. -/
def discreteContinuousMonoidHom (f : G →* H) : G →ₜ* H :=
  ContinuousMonoidHom.mk f continuous_of_discreteTopology

@[simp]
theorem discreteContinuousMonoidHom_id :
    discreteContinuousMonoidHom (MonoidHom.id G) =
      ContinuousMonoidHom.id G := rfl

/-- A coefficient morphism over a group homomorphism, regarded as a continuous
coefficient morphism after discrete realization. -/
noncomputable def discreteTopRepHom {A : Rep.{w} k H} {B : Rep.{w} k G}
    (f : G →* H) (φ : Rep.res f A ⟶ B) :
    TopRep.res (discreteContinuousMonoidHom f) A.discreteTopRep ⟶
      B.discreteTopRep := by
  letI : DiscreteTopology (A.discreteTopRep : Type w) := ⟨rfl⟩
  letI : DiscreteTopology (B.discreteTopRep : Type w) := ⟨rfl⟩
  let F : A.discreteTopRep →L[k] B.discreteTopRep :=
    { toLinearMap := φ.hom.toLinearMap
      cont := continuous_of_discreteTopology }
  exact ConcreteCategory.ofHom (C := TopRep k G)
    ⟨F, fun g => by
      apply ContinuousLinearMap.ext
      intro a
      exact Rep.hom_comm_apply φ g a⟩

omit [DiscreteTopology H] in
@[simp]
theorem discreteTopRepHom_apply {A : Rep.{w} k H} {B : Rep.{w} k G}
    (f : G →* H) (φ : Rep.res f A ⟶ B) (a : A) :
    (discreteTopRepHom f φ).hom a = φ.hom a := by
  rfl

@[simp]
theorem discreteTopRepHom_id {A B : Rep.{w} k G} (φ : A ⟶ B) :
    discreteTopRepHom (MonoidHom.id G) φ = Rep.discreteTopHom φ := by
  apply TopRep.hom_ext
  rfl

end groupCohomology
