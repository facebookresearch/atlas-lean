/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
public import MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluation
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.AnodyneWeakEquivalence

/-!
# Kan complexes from sized homotopy limits

`sized_space_homotopy_limit_kan` extends horns in a limit by lifting constant
diagrams against the injectively fibrant replacement.
-/

@[expose] public section

open CategoryTheory Limits
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms

universe u v w

/-- The actual limit of the specified injectively fibrant space diagram is Kan. -/
public theorem sized_space_homotopy_limit_kan (J : Type v) [Category.{w} J]
    (D : J ⥤ SSet.{max u v w}) (R : SpaceDiagramReplacement.{u, v, w} D) :
  SSet.KanComplex (Limits.limit R.diagram)
    := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨a, ha⟩ := hf.exists_desc
  let t := (Functor.const J).map (SSet.horn.{max u v w} (n + 1) i).ι
  obtain ⟨g, hg⟩ := R.fibrant _ _ t (fun _ => ⟨inferInstance,
    SSet.Realization.weakEquivalence_of_anodyne (SSet.anodyneExtensions.horn_ι (n := n + 1) i)⟩)
    ((Functor.const J).map a ≫ (limit.cone R.diagram).π)
  refine ⟨limit.lift R.diagram ⟨_, g⟩, fun j hj => ?_⟩
  rw [← ha j hj, ← SSet.horn.ι_ι i j hj, Category.assoc]
  congr 1
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limit.lift_π]
  exact NatTrans.congr_app hg k
