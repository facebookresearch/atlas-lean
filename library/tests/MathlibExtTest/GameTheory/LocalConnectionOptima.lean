/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionOptima
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the social optima of the local connection game

* On four vertices with edge price `3`, the star at `0` has network cost `3 · 3 + 2 · 3² = 27`
  and is an optimum, while the complete graph is not one.
* On four vertices with edge price `1`, the complete graph is the only optimum, so the star at
  `0` is not one.
* Without vertices, the empty graph is an optimum for every edge price, but no star exists: the
  hypothesis that the vertex set is nonempty cannot be dropped from the description of the optima
  for an edge price above `2`.
-/

open MathlibExt.GameTheory.LocalConnection SimpleGraph
open scoped NNReal ENNReal

example : networkCost 3 (starGraph (0 : Fin 4)) = 27 := by
  rw [(networkCost_optima (V := Fin 4) 3).1 0]
  simp only [Fintype.card_fin]
  norm_num

example (G : SimpleGraph (Fin 4)) : networkCost 3 (starGraph (0 : Fin 4)) ≤ networkCost 3 G :=
  (networkCost_optima 3).2.1 (by norm_num) 0 G

example :
    ¬∀ H : SimpleGraph (Fin 4), networkCost 3 (⊤ : SimpleGraph (Fin 4)) ≤ networkCost 3 H := by
  rw [(networkCost_optima 3).2.2.2.2.2.2.1 (by norm_num) ⊤]
  rintro ⟨c, hc⟩
  have h := congrArg (fun G : SimpleGraph (Fin 4) => G.Adj (c + 1) (c + 2)) hc
  fin_cases c <;> simp at h

example :
    ¬∀ H : SimpleGraph (Fin 4), networkCost 1 (starGraph (0 : Fin 4)) ≤ networkCost 1 H := by
  rw [(networkCost_optima 1).2.2.2.2.2.1 (by norm_num) (starGraph 0)]
  intro hc
  have h := congrArg (fun G : SimpleGraph (Fin 4) => G.Adj 1 2) hc
  simp at h

example (α : ℝ≥0) :
    (∀ H : SimpleGraph (Fin 0), networkCost α (⊥ : SimpleGraph (Fin 0)) ≤ networkCost α H) ∧
      ¬∃ c : Fin 0, (⊥ : SimpleGraph (Fin 0)) = starGraph c := by
  refine ⟨fun H => le_of_eq (congrArg _ ?_), fun ⟨c, _⟩ => c.elim0⟩
  ext u
  exact u.elim0
