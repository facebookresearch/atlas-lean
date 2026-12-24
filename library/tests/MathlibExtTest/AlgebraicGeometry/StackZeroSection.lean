/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.StackZeroSection

/-!
# Tests for the zero section on stacks

The inputs are just the stack and the vector bundle, without a prior choice of section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackCycleRelations StackFibreModels StackAffineModules StackVectorBundles
open WantedExt.AlgebraicGeometry.StackFirstChernOperatorsWanted

variable {S : Scheme.{0}} (X : Stack S) (E : VectorBundle X)

example (T : Over S) (x : X.Fibre T) :
    (component E.projection T).obj ((component (stackZeroSection X E).map T).obj x) ≅ x :=
  ((stackZeroSection X E).overBase.app T).app x

-- Read the actual module value, including the transport in the affine comparison.
example (a : AffinePoint X) :
    let p := (E.comparison.functor.obj ((affineMap (stackZeroSection X E).map).obj a)).unop
    p.val = (0 : E.module.val.presheaf.obj p.obj) := by
  let f := ((stackZeroSection X E).normalized.hom.app a).unop
  have h := f.map_val
  change E.module.val.presheaf.presheaf.map f.hom 0 = _ at h
  rw [map_zero] at h
  exact h.symm

-- Closedness applies to every scheme-valued point, not only affine tests.
example (T : Over S) (t : E.total.Fibre T) :
    ∃ m : SchemeFibreModel (stackZeroSection X E).map T t, IsClosedImmersion m.scheme.hom :=
  (stackZeroSection X E).closed T t
