/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Arithmetic

open Cslib.Complexity.PolynomialEncoding

-- Splitting a row into its clause number and offset uses a variable denominator.
example {a b : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun w => (a w - 1) / b w) ∧ PolyCount (fun w => (a w - 1) % b w) :=
  ⟨(ha.sub (.const 1)).div hb, (ha.sub (.const 1)).mod hb⟩

-- Both operations remain total on zero denominators.
example {a : List Bool → ℕ} (ha : PolyCount a) :
    PolyCount (fun w => a w / 0) ∧ PolyCount (fun w => a w % 0) :=
  ⟨ha.div (.const 0), ha.mod (.const 0)⟩
