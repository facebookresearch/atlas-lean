/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SectionCoordinates

/-!
# Tests for scheme coordinates on stack points
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackVectorBundles

variable {S : Scheme.{0}} {X : Stack S}

open Sections

variable {M : FPModule X} {t u v : Total X}

example (A : AffineRepresentation M t) (f : u ⟶ t) (g : v ⟶ u) (s : Sections M u) :
    g.base.left ≫ A.extend.coord f s = A.extend.coord (g ≫ f) (res g s) :=
  A.extend.natural g f s

example (A : Representation M t) : A.map A (𝟙 t) = 𝟙 _ := by
  apply A.map_ext
  intro v g s
  rw [A.coord_map, Category.comp_id, Category.comp_id]
