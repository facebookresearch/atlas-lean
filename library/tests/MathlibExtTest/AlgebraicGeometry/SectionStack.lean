/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SectionStack

/-!
# Tests for the pseudofunctor of pairs
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackVectorBundles

variable {S : Scheme.{0}} {X : Stack S}

open Sections

variable (M : FPModule X) {T U : Over S}

example (x : Pair M T) (f : U ⟶ T) :
    ((reindex M f).obj x).val = res (cart f x.obj) x.val := rfl

example (T : Over S) : IsGroupoid ((pairs M).obj ⟨op T⟩) :=
  inferInstanceAs (IsGroupoid (Pair M T))

example (x : Pair M T) :
    ((projection M).app ⟨op T⟩).toFunctor.obj x = x.obj := rfl
