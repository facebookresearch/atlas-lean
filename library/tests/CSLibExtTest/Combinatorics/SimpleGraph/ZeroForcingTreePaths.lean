/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Combinatorics.SimpleGraph.ZeroForcingTreePaths

open SimpleGraph.ForcingPaths
open MetaMathlibExt.Complexity.NPComplete.GraphColoring
open MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

-- The bridge uses the encoded graph and its actual bound, not an unconstrained graph parameter.
example (i : GraphColoringInstance) (acyclic : (Graph i).IsAcyclic) :
    ZeroForcingNumberFeasible i ↔ pathNumber (Graph i) ≤ i.2.2 :=
  (feasible_iff_cover i acyclic).trans (pathNumber_le_iff (Graph i) i.2.2).symm

example {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∀ v, Forced G S v) ↔ ∃ l, Plays G S l Finset.univ :=
  (wins_iff_forced G S).symm.trans (wins_iff_schedule G S)
