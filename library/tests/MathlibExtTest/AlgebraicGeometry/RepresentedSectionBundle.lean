/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RepresentedSectionBundle

/-!
# Tests for represented section bundles
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackVectorBundles

variable {S : Scheme.{0}} {X : Stack S}

open Sections

variable {r : ℕ} (M : VectorModule X r)

example : (representedBundle M.val M.property).val.module.val = M.val :=
  (representedBundle M.val M.property).property.2

example (T : Over S) (x : X.Fibre T) :
    SchemeFibreModel (representedBundle M.val M.property).val.projection T x :=
  (representedBundle M.val M.property).val.fibres T x
