/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.Modules.IsoLocus
import MathlibExt.AlgebraicGeometry.Modules.LocalRetract
import Mathlib.Tactic

/-!
# Tests for the locus where a morphism of sheaves of modules is an isomorphism

The locus of an isomorphism is the whole scheme; the locus of the zero endomorphism of the structure
sheaf of a nonempty scheme is not. Every sheaf of modules is a retract of itself.
-/

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)

universe u

namespace MathlibExtTest.AlgebraicGeometry.Modules.IsoLocus

variable {X : Scheme.{u}}

example (M : X.Modules) : isoLocus (𝟙 M) = ⊤ :=
  top_unique (le_isoLocus_iff.mpr fun _ _ ↦ Function.bijective_id)

example [Nonempty X] : isoLocus (0 : structureModule X ⟶ structureModule X) ≠ ⊤ := fun h ↦ by
  have h1 : IsIso ((Scheme.Modules.pullback (𝟙 X)).map
      (0 : structureModule X ⟶ structureModule X)) :=
    (isIsoOn_isoLocus _).isIso_pullback (𝟙 X) fun _ ↦ h ▸ trivial
  rw [Functor.map_zero] at h1
  refine not_isZero_pullback_structureModule (𝟙 X) ((IsZero.iff_id_eq_zero _).mpr ?_)
  exact (isIsoZeroEquiv _ _ h1).1

example (M : X.Modules) (U : X.Opens) : IsRetractOn M M U :=
  ⟨1, fun _ ↦ 𝟙 M, fun _ ↦ 𝟙 _, by simp⟩

end MathlibExtTest.AlgebraicGeometry.Modules.IsoLocus
