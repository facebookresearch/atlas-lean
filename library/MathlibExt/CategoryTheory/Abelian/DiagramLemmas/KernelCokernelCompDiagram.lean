/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompNaturality

/-!
# Original diagrams of native six-term kernel-cokernel sequences

Two natural transformations between three original diagrams give a diagram of
actual native six-term sequences. Every arrow retains the original three maps
and their two naturality squares. Exactness at each object is the original
native kernel-cokernel composition theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uA vA uC vC

namespace CategoryTheory

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (X Y Z : A ⥤ C) (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The original two diagram maps give the entire actual native six-term sequence functor. -/
def kernelCokernelCompDiagram : A ⥤ ComposableArrows C 5 where
  obj a := kernelCokernelCompSequence (f.app a) (g.app a)
  map {a b} h := kernelCokernelCompSequenceMap (X.map h) (Y.map h) (Z.map h)
    (f.naturality h).symm (g.naturality h).symm
  map_id a := by
    simp only [X.map_id, Y.map_id, Z.map_id]
    exact kernelCokernelCompSequenceMap_id (f.app a) (g.app a)
  map_comp {a b c} h k := by
    simp only [X.map_comp, Y.map_comp, Z.map_comp]
    exact (kernelCokernelCompSequenceMap_comp
      (X.map h) (Y.map h) (Z.map h) (X.map k) (Y.map k) (Z.map k)
      (f.naturality h).symm (g.naturality h).symm
      (f.naturality k).symm (g.naturality k).symm).symm

/-- The diagram object is the entire original native sequence of the two component maps. -/
@[simp]
lemma kernelCokernelCompDiagram_obj (a : A) :
    (kernelCokernelCompDiagram X Y Z f g).obj a =
      kernelCokernelCompSequence (f.app a) (g.app a) := rfl

/-- Every diagram arrow is the native sequence map of the original three component arrows. -/
@[simp]
lemma kernelCokernelCompDiagram_map {a b : A} (h : a ⟶ b) :
    (kernelCokernelCompDiagram X Y Z f g).map h =
      kernelCokernelCompSequenceMap (X.map h) (Y.map h) (Z.map h)
        (f.naturality h).symm (g.naturality h).symm := rfl

/-- The actual native sequence is exact at every original diagram object. -/
theorem kernelCokernelCompDiagram_obj_exact (a : A) :
    ((kernelCokernelCompDiagram X Y Z f g).obj a).Exact :=
  kernelCokernelCompSequence_exact (f.app a) (g.app a)

end CategoryTheory
