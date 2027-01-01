/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.CrossingParity

namespace MetaMathlibExt.FiveColor.HamiltonianBook

-- Negative winding counts use the same parity convention.
example {V : Type} {G : SimpleGraph V} (D : Drawing G) (a b : V) (τ : V → V → ℝ) :
    pageAt D τ (fun _ _ => -1) a b = 1 ∧ pageAt D τ (fun _ _ => -2) a b = 0 := by
  constructor <;> apply Fin.ext <;> simp [pageAt]

end MetaMathlibExt.FiveColor.HamiltonianBook
