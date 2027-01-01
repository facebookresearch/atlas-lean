/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Continuous complex representations in finite dimension

We use a compatible norm on the vector space. In finite dimension the operator norm gives
the usual topology on endomorphisms. Continuity is required in the group variable, not just
in the vector argument of each endomorphism.
-/

@[expose] public section

namespace ContinuousMatrices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- An invertible endomorphism of a finite-dimensional complex normed space, viewed as a
continuous linear operator via `LinearMap.toContinuousLinearMap`. -/
noncomputable def op (g : (Module.End ℂ V)ˣ) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap (g.val : V →ₗ[ℂ] V)

/-- The subspace topology on the general linear group of a finite-dimensional complex
normed space, induced by its inclusion into the space of continuous linear operators. -/
noncomputable abbrev glTopology (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : TopologicalSpace (Module.End ℂ V)ˣ :=
  TopologicalSpace.induced op inferInstance

/-- **Finite-dimensional continuous complex representation.** Let $G$ be a topological group
and $V$ a finite-dimensional complex vector space with a compatible norm. A group homomorphism
$\rho : G \to \mathrm{GL}(V)$ is a continuous representation if it is continuous for the
subspace topology on the invertible operators in $\operatorname{End}(V)$. The hypothesis
`_hG` specifies the topological group setting; the continuity test uses only the topology on $G$.

Source: [C. Teleman, *Representation Theory* (Lent 2005, Definition 1.5 and §1.6, p. 2,
Definition 19.1, p. 43)][teleman2005representation] (not read; unverified) -/
def continuousRep {G : Type*} [Group G] [TopologicalSpace G] [_hG : IsTopologicalGroup G]
    (ρ : G →* (Module.End ℂ V)ˣ) : Prop :=
  @Continuous G _ _ (glTopology V) ρ

/-- For a homomorphism from a topological group into the general linear group of a
finite-dimensional complex normed space, `op` is injective, products act by composition,
and the identity fixes every vector. Continuity of the representation is equivalent to
continuity of the operator-valued map and implies continuity of each orbit map.

These assertions use `Units.val_injective`, `LinearMap.toContinuousLinearMap`, `map_mul`,
`map_one`, `continuous_induced_rng`, and `Continuous.clm_apply`. -/
theorem rules {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : G →* (Module.End ℂ V)ˣ) :
    Function.Injective (op (V := V)) ∧
    (∀ g h : G, ∀ x : V, op (ρ (g * h)) x = op (ρ g) (op (ρ h) x)) ∧
    (∀ x : V, op (ρ 1) x = x) ∧
    (continuousRep ρ ↔ Continuous (fun g => op (ρ g))) ∧
    (continuousRep ρ → ∀ x : V, Continuous (fun g => (ρ g).val x)) := by
  have test : continuousRep ρ ↔ Continuous (fun g => op (ρ g)) := continuous_induced_rng
  refine ⟨?_, ?_, ?_, test, fun h x => (test.mp h).clm_apply (continuous_const (y := x))⟩
  · exact LinearMap.toContinuousLinearMap.injective.comp Units.val_injective
  · intro g h x
    rw [map_mul]
    rfl
  · intro x
    rw [map_one]
    rfl

end ContinuousMatrices
