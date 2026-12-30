/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CliquesMinorFree

open MathlibExt.GraphTheory.CliquesMinorFreeOpenGardenProblem37081Wanted

-- The empty clique does not contribute, even on the empty vertex type.
example : numCliques (⊤ : SimpleGraph (Fin 0)) = 0 := by
  unfold numCliques
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

-- Both singletons count whether or not the two vertices are adjacent.
example : numCliques (⊥ : SimpleGraph (Fin 2)) = 2 := by
  unfold numCliques
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

example : numCliques (⊤ : SimpleGraph (Fin 2)) = 3 := by
  unfold numCliques
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

example : cliquesMinorFree := cliquesMinorFree_holds
