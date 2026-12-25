/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SectionStackDescent

/-!
# Tests for fppf descent of sections
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackVectorBundles

variable {S : Scheme.{0}} {X : Stack S}

open Sections

variable (M : VectorModule X 1)

example : (pairs M.val).IsStack (Scheme.fppfTopology.over S) :=
  (sectionStack M.property).isStack

example (T : Over S) (x : X.Fibre T) (s : Sections M.val (point T x)) :
    (component (bundleProjection M.property) T).obj (⟨x, s⟩ : Pair M.val T) = x := rfl
