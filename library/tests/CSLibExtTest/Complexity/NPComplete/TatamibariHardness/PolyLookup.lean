/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.PolyLookup

open MetaMathlibExt.Complexity.NPComplete.Tatamibari Block
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding

-- An arbitrary polynomial-time bit stream, with the same bit at each index.
example {n r c : List Bool → ℕ} {b : List Bool → Bool} (hn : PolyCount n)
    (hr : PolyCount r) (hc : PolyCount c) (hb : IsPolyTime b) :
    IsPolyTime fun w =>
      (framedAt (n w) (polarity (n w) (fun _ => b w)) (r w / 18) (c w / 26)).mark
        (r w % 18) (c w % 26) :=
  mark_poly (bit := fun w _ => b w) hn (fun _ => hb) hr hc
