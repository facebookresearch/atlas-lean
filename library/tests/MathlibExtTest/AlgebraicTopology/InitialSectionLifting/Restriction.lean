/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialSectionLifting.Restriction

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology.InitialSectionLifting
open scoped Simplicial

universe u

example {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋1⦌) (h : Transports p b) :
    Transports ((E.fullEnhancedSubcategory (fun _ ↦ True)).ι ≫ p) b :=
  restrict_transport p _ b h fun _ _ _ _ ↦ trivial
