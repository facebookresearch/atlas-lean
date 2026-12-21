/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import CSLibExt.Logics.DisjointiveAssociativeFrame

/-!
# Tests for disjointive associative frames and models

Addition of natural numbers, with complement as the disjointive operation, gives a frame and a
model; its composition is associative in the sense of ternary frames; and the disjointive law
separates a set from its image.
-/

namespace DisjointiveAssociativeFrameTest

open Cslib.Logic.BI

/-- The frame on $\mathbb{N}$ whose composition sends $x$ and $y$ to $\{x + y\}$ and whose
disjointive operation is complement. -/
def addFrame : DisjointiveAssociativeFrame ℕ where
  comp x y := {x + y}
  neg X := Xᶜ
  assoc x y z := by
    ext w
    simp [AssociativeModalLogic.Frame.diamond, AssociativeModalLogic.Frame.rel,
      AssociativeModalLogic.Frame.ofRelation, AssociativeModalLogic.inputs, add_assoc]
  inter_neg X := Set.inter_compl_self X

/-- A model on the addition frame, valuing each letter $p$ at $\{p\}$. -/
example : DisjointiveAssociativeModel ℕ ℕ :=
  ⟨addFrame, fun p => {p}⟩

/-- The composition of two singletons is the composition of their points. -/
example (x z : ℕ) : setComp addFrame.comp {x} {z} = {x + z} := by
  ext w
  simp [addFrame, AssociativeModalLogic.Frame.diamond, AssociativeModalLogic.Frame.rel,
    AssociativeModalLogic.Frame.ofRelation, AssociativeModalLogic.inputs]

/-- The addition frame is associative as a frame for one binary diamond. -/
example : AssociativeModalLogic.Frame.IsAssociative
    (AssociativeModalLogic.Frame.ofRelation fun w u z => w ∈ addFrame.comp u z) :=
  (setComp_assoc_iff_isAssociative addFrame.comp).1 addFrame.assoc

/-- In any disjointive associative frame, a point of $N(X)$ is not a point of $X$. -/
example {S : Type*} (F : DisjointiveAssociativeFrame S) (X : Set S) (s : S) (hs : s ∈ F.neg X) :
    s ∉ X := fun hX => by
  have h : s ∈ X ∩ F.neg X := ⟨hX, hs⟩
  rw [F.inter_neg X] at h
  exact h

end DisjointiveAssociativeFrameTest
