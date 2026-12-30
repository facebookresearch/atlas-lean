/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.FourRegularCubicSubgraph
import Mathlib.Data.Set.Card

open MathlibExt.GraphTheory.RegularSubgraphCubicErdosProblem715Wanted

example : fourRegularContainsCubicSubgraph := fourRegularContainsCubicSubgraph_holds

-- The complete graph on five vertices has all degrees `4`.
example : ∃ H : (⊤ : SimpleGraph (Fin 5)).Subgraph,
    H.verts.Nonempty ∧ ∀ v ∈ H.verts, (H.neighborSet v).ncard = 3 :=
  fourRegularContainsCubicSubgraph_holds (Fin 5) ⊤ fun v => by
    rw [Set.ncard_eq_toFinset_card']
    revert v
    decide

-- The vertex set has to be nonempty: without vertices the degree condition holds vacuously, but no
-- subgraph has a vertex.
example : (∀ v, ((⊥ : SimpleGraph Empty).neighborSet v).ncard = 4) ∧
    ¬ ∃ H : (⊥ : SimpleGraph Empty).Subgraph, H.verts.Nonempty :=
  ⟨fun v => v.elim, fun ⟨_, v, _⟩ => v.elim⟩
