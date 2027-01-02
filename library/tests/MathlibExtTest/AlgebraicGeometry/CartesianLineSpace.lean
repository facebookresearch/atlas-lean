/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CartesianLineSpace

/-!
# Tests for the glued scheme of sections
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackVectorBundles

variable {S : Scheme.{0}} {X : Stack S}

open Sections

variable (M : VectorModule X 1) {t u : Total X}

example (f : u ⟶ t) :
    IsPullback ((sectionSpace M.property u).map (sectionSpace M.property t) f)
      (sectionSpace M.property u).proj (sectionSpace M.property t).proj f.base.left :=
  Representation.isPullback _ _ f

example (f : u ⟶ t) (g : u.base.left ⟶ (sectionSpace M.property t).space)
    (w : g ≫ (sectionSpace M.property t).proj = f.base.left) :
    ∃! s, (sectionSpace M.property t).coord f s = g := by
  obtain ⟨s, hs⟩ := (sectionSpace M.property t).surj f g w
  exact ⟨s, hs, fun r hr => (sectionSpace M.property t).inj f (hr.trans hs.symm)⟩
