/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LocalSystemStalkCoordinates

/-! Tests for the stalk coordinates of a local coefficient frame. -/

open Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels

variable {M : Type} [TopologicalSpace M] {G : CoefficientSheaf (M := M)}
  {U : Opens M} {r : ℕ} (F : LocalCoefficientFrame G U r) (x : M) (hx : x ∈ U)

-- The inverse takes the germ of the section with constant coordinates.
example (v : FiberCoordinates r) :
    (native_local_system_stalk_coordinates G U r F x hx).iso.symm v =
      (TopCat.Presheaf.germ (X := TopCat.of M) G.obj U x hx).hom
        ((F.coordinates U le_rfl).symm (LocallyConstant.const U v)) := rfl

-- Sections over different neighbourhoods have equal germs exactly when their values agree.
example {V W : Opens M} (a : V ≤ U) (b : W ≤ U) (hV : x ∈ V) (hW : x ∈ W)
    (s : G.obj.obj (op V)) (t : G.obj.obj (op W)) :
    (TopCat.Presheaf.germ (X := TopCat.of M) G.obj V x hV).hom s =
      (TopCat.Presheaf.germ (X := TopCat.of M) G.obj W x hW).hom t ↔
      F.coordinates V a s ⟨x, hV⟩ = F.coordinates W b t ⟨x, hW⟩ := by
  let C := native_local_system_stalk_coordinates G U r F x (a hV)
  rw [← C.normalized V a hV s, ← C.normalized W b hW t]
  exact C.iso.injective.eq_iff.symm
