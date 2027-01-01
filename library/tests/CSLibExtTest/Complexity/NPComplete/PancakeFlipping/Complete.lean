/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Complete

/-!
# NP-completeness of the prefix reversal language

Check both the membership and universal reduction statements on the
decision problem over bitstrings.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : pancakeFlippingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP →
        Cslib.CookLevin.PolyManyOneRed L pancakeFlippingDec :=
  pancakeFlipping_npComplete
