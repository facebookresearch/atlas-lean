/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HolomorphicPoincare
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Cohomology of the holomorphic de Rham complex

Let `X` be a complex scheme with `AnalyticManifold X d` and let `D : HolomorphicDeRhamData X d`.
Then `D.complexUnit` induces an isomorphism on degree-zero cohomology, and `D.complex` is exact
in every positive degree.
-/

noncomputable section

open CategoryTheory HomologicalComplex MathlibExt.AlgebraicGeometry
open AnalyticRealization HolomorphicDeRham
open WantedExt.AlgebraicGeometry.HodgeRealizationWanted

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] (D : HolomorphicDeRhamData X d)

example : IsIso (homologyMap D.complexUnit 0) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (holomorphic_poincare X d D) 0)

example (n : ℕ) : D.complex.ExactAt ((n : ℤ) + 1) := by
  apply (quasiIsoAt_iff_exactAt D.complexUnit _ (exactAt_single_obj _ _ _ _ (by omega))).mp
  exact (quasiIso_iff _).mp (holomorphic_poincare X d D) _
