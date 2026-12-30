/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Selection

open MetaMathlibExt.Complexity.NPComplete.Tatamibari
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding

-- Every single-tile mark table can be read by two reduced coordinates.
example {r c : List Bool → ℕ} (hr : PolyCount r) (hc : PolyCount c)
    (marks : ℕ → ℕ → Bool) : IsPolyTime fun w => marks (r w % 18) (c w % 26) :=
  (Selects.table marks (hr.mod (.const 18)) (hc.mod (.const 26)) 18 26
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))).test

-- The return type of a selection need not have any encoding.
example {α : Type} (i j : α) {r c : List Bool → ℕ} (hr : PolyCount r) (hc : PolyCount c) :
    Selects (fun w => if r w < c w then i else j) :=
  .lt hr hc (.const i) (.const j)
