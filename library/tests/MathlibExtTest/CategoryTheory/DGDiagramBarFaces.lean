/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGDiagramBarFaces

open CategoryTheory MathlibExt.CategoryTheory.DGModuleBarDiagramModels

universe u

variable {J : Type u} [Category.{u} J] {x y j : J}

example (a : x ⟶ y) (b : y ⟶ j) :
    ((BasedChain.base (⟨ComposableArrows.mk₀ y, b⟩ : BarChain J 0 j)).append.face
      (Fin.last 1)).pre a =
      (BasedChain.base (⟨ComposableArrows.mk₀ y, b⟩ : BarChain J 0 j)).pre a := by
  rw [BasedChain.append_face_last]

example (c : BasedChain x 1 j) :
    c.append.face 1 = (c.face 1).append := BasedChain.append_face c 1

example (c : BasedChain x 0 j) :
    c.append.face 0 = BasedChain.vertex (c.start ≫ c.path.terminal) :=
  BasedChain.append_face_zero c

example (c : BasedChain x 2 j) {A : Type*} [AddCommGroup A] (f : BasedChain x 0 j → A) :
    ∑ i : Fin 3, (-1 : ℤ) ^ i.val • ∑ t : Fin 2, (-1 : ℤ) ^ t.val • f ((c.face i).face t) = 0 :=
  BasedChain.sum_face_face c f
