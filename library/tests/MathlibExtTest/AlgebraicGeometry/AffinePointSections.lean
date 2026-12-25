/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AffinePointSections

/-!
# Tests for affine-test sections
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackVectorBundles

variable {S : Scheme.{0}} {X : Stack S}

example (M : FPModule X) {a b : AffinePoint X} (k : a ⟶ b) (m : M.presheaf.obj (op b)) :
    Sections.eval M a (Sections.res k.hom ((Sections.eval M b).symm m)) =
      M.presheaf.restrictₛₗ k.op m := by
  rw [Sections.eval_res, Equiv.apply_symm_apply]

example {t u : Total X} (f : u ⟶ t) :
    ∃! h : u ⟶ u, h.base.left = 𝟙 _ ∧ h ≫ f = f :=
  Sections.factor f f (𝟙 _) (Category.id_comp _)
