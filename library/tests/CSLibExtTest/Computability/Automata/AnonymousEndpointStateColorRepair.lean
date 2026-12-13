/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.AnonymousEndpointStateColorRepair
public meta import CSLibExt.Computability.Automata.AnonymousEndpointStateColorRepair

import Mathlib.Tactic
open StateDye
private def w : Fin 3 → Fin 3 := ![0,1,0]
private def L : Fin 3 → Fin 3 := ![0,1,0]
private def R : Fin 3 → Fin 3 := ![1,2,2]
-- Flipping the entire alternating path keeps both path cameras but damages the closing edge.
example : ∃ v : Fin 3 → Fin 3,v 0≠w 0 ∧ ∀ j : Fin 3,
    (¬same (w (L j)) (w (R j)) (v (L j)) (v (R j))) ↔ j=2 := by
  refine ⟨![1,0,1],by decide,?_⟩; simp only [same,Sym2.rel_iff]; decide
