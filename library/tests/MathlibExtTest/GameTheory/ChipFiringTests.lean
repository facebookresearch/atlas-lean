/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ChipFiring
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the chip-firing game

The examples take the triangle, the complete graph on $3$ vertices, with $m = 3$ edges and $n = 3$
vertices. From the start $(2, 0, 0)$, with $2 < m$ chips, every play is finite. From the start
$(2, 1, 1)$, with $4 > 2m - n = 3$ chips, no play ends, and firing the vertex $0$ gives $(0, 2, 2)$.
No example assumes a hypothesis.
-/

namespace MetaMathlibExt.ChipFiring

open Finset SimpleGraph

/-- On the triangle, firing the vertex $0$ in $(2, 1, 1)$ gives $(0, 2, 2)$. -/
example : fire (⊤ : SimpleGraph (Fin 3)) ![2, 1, 1] 0 = ![0, 2, 2] := by
  decide

/-- On the triangle, from the start $(2, 0, 0)$ every play is finite. -/
example : ¬ ∃ s : ℕ → Fin 3 → ℕ, s 0 = ![2, 0, 0] ∧
    ∀ t, Fires (⊤ : SimpleGraph (Fin 3)) (s t) (s (t + 1)) :=
  not_infinite_play (⊤ : SimpleGraph (Fin 3)) connected_top (c := ![2, 0, 0]) (by decide)

/-- On the triangle, from the start $(2, 1, 1)$ no play ends. -/
example (c : Fin 3 → ℕ)
    (h : Relation.ReflTransGen (Fires (⊤ : SimpleGraph (Fin 3))) ![2, 1, 1] c) :
    ∃ c', Fires (⊤ : SimpleGraph (Fin 3)) c c' :=
  exists_fires (⊤ : SimpleGraph (Fin 3)) connected_top (c := ![2, 1, 1]) (by decide) c h

end MetaMathlibExt.ChipFiring
