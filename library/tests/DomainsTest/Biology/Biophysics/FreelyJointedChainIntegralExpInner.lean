/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FreelyJointedChainIntegralExpInner

/-!
# Single-segment partition function tests

A coordinate unit direction exercises the area normalization at zero and the hyperbolic
sine quotient at positive and negative parameters.

Sources: W. Kuhn and F. Grün, "Beziehungen zwischen elastischen Konstanten und
Dehnungsdoppelbrechung hochelastischer Stoffe", Kolloid-Z. 101 (1942) 248–271; the derivation
as stated in A. Tokmakoff, *Concepts in Biophysical Chemistry* (open textbook, University of
Chicago), Section 9.3.
-/

namespace DomainsTest.Biology.Biophysics.FreelyJointedChainIntegralExpInner

open MeasureTheory WantedExt.Biology.Biophysics.FreelyJointedChainWanted
open scoped RealInnerProductSpace

example : (∫ u : Sphere,
    Real.exp ((0 : ℝ) * ⟪(u : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 2 1⟫)
      ∂sigma) = 4 * Real.pi := by
  simpa [sinhc] using integral_exp_inner (EuclideanSpace.single 2 1) (by simp) 0

example : (∫ u : Sphere,
    Real.exp ((1 : ℝ) * ⟪(u : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 2 1⟫)
      ∂sigma) = 4 * Real.pi * Real.sinh 1 := by
  simpa [sinhc] using integral_exp_inner (EuclideanSpace.single 2 1) (by simp) 1

example : (∫ u : Sphere,
    Real.exp ((-1 : ℝ) * ⟪(u : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 2 1⟫)
      ∂sigma) = 4 * Real.pi * Real.sinh 1 := by
  simpa [sinhc] using integral_exp_inner (EuclideanSpace.single 2 1) (by simp) (-1)

end DomainsTest.Biology.Biophysics.FreelyJointedChainIntegralExpInner
