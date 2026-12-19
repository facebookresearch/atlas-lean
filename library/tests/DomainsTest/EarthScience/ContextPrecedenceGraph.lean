/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.ContextPrecedenceGraph

/-!
# Regression checks for context precedence graphs

One observation row "context 1 lies over context 0" gives the single edge `0 → 1`.
-/

open WantedExt.EarthScience

-- A register of two contexts and one accepted row (younger `1`, older `0`).
example :
    let r := (context_precedence_graph (Fin 2) Unit String (fun _ => (1, 0, "contact"))
      (fun _ => by decide)).1
    r.2.1.Adj 0 1 ∧ ¬ r.2.1.Adj 1 0 := by
  intro r
  refine ⟨⟨(), rfl, rfl⟩, ?_⟩
  rintro ⟨_, h, -⟩
  exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
