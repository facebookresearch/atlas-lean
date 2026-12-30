/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Counts

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.ComplexityTheory

-- Division is total, including the empty header case.
example {a : List Bool → ℕ} (ha : PolyCount a) : PolyCount (fun w => a w / 0) :=
  ha.div (PolyCount.const 0)

-- The local position within a block and the physical row use different divisors.
example {a n : List Bool → ℕ} (ha : PolyCount a) (hn : PolyCount n) :
    PolyCount (fun w => a w / 26376 / n w) ∧ PolyCount (fun w => a w % 26376) :=
  ⟨(ha.div (PolyCount.const _)).div hn, ha.mod (PolyCount.const _)⟩

-- The address can exceed the length of the bitstring.
example {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun w => (f w).getD ((f w).length + 1) false) :=
  ((PolyCount.length hf).add (PolyCount.const _)).bit hf
