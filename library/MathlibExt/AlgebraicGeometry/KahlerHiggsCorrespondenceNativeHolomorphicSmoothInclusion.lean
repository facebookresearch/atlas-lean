/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Inclusion of holomorphic functions into smooth complex-valued functions

At each point of an open set, restrict scalars in the holomorphic chart expression and
compose with the chart. This gives real smoothness of the original function on the open set,
so the inclusion commutes with restriction and the ring operations by definition.
-/

open TopologicalSpace Set
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]

/-- Native smooth-function inclusion preserves every actual holomorphic function value. -/
public noncomputable def native_holomorphic_smooth_inclusion :
    HolomorphicSmoothInclusionSource (n := n) (M := M) := by
  have smooth (U : Opens M) (f : HolomorphicScalars (n := n) U) :
      ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ f.val := by
    intro x
    let e := extChartAt 𝓘(ℂ, Coordinates n) x.val
    let s : Set U := Subtype.val ⁻¹' e.source
    have hs : s ∈ 𝓝 x := continuous_subtype_val.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℂ, Coordinates n)) x.val)
    have hmap : MapsTo (e ∘ Subtype.val) s (chartDomain ℂ (Coordinates n) M U x.val) := by
      intro y hy
      refine ⟨e.map_source hy, ?_⟩
      change e.symm (e y.val) ∈ (U : Set M)
      rw [e.left_inv hy]
      exact y.property
    have he : ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ (e ∘ Subtype.val) x :=
      contMDiffAt_subtype_iff.mpr contMDiffAt_extChartAt
    have hx := mem_of_mem_nhds hs
    have hg := ((f.property x.val).restrict_scalars ℝ).contMDiffOn
    refine (((hg _ (hmap hx)).comp x he.contMDiffWithinAt hmap).congr_of_mem ?_ hx).contMDiffAt hs
    intro y hy
    rw [Function.comp_apply, chartFunction, dite_eq_left (hmap hy)]
    exact congrArg f.val (Subtype.ext (e.left_inv hy).symm)
  let incl (U : Opens M) : HolomorphicScalars (n := n) U →+*
      C^∞⟮𝓘(ℝ, Coordinates n), U; 𝓘(ℝ, ℂ), ℂ⟯ :=
    { toFun f := ⟨f.val, smooth U f⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  exact {
    map.hom.app U := RingCat.ofHom (incl U.unop)
    map.hom.naturality _ _ _ := rfl
    normalized _ _ _ := rfl }
