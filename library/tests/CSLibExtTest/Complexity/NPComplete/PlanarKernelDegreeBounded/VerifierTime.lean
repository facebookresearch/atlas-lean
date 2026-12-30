/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
open Cslib.Complexity.PolynomialEncoding

example : planarKernelDegreeBoundedDec ∈ MetaMathlibExt.ComplexityTheory.NP := mem_np

example : Test fun x : MetaMathlibExt.Complexity.NPComplete.Kernel.KernelInstance =>
    Accepts x [] :=
  poly_accepts.pre (PolyRaw.id.pair (PolyRaw.const []))

example : Test fun l : List ℕ => ∀ n ∈ l, n ≤ 3 := by
  apply Test.all PolyRaw.id
  exact Test.le PolyRaw.snd (PolyRaw.const 3)
