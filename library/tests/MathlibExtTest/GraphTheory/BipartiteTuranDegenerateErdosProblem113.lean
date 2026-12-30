/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem146
import MathlibExt.GraphTheory.BipartiteTuranDegenerateErdosProblem113

open MathlibExt.GraphTheory.BipartiteTuranDegenerateErdosProblem113Wanted
open MathlibExt.Combinatorics.ErdosProblem146Wanted.DegenerateExtremalClaim_refuted

-- The refutation applies to the equivalence with the two-colour formulation of bipartiteness.
example (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsBipartite →
    (G.IsDegenerate 2 ↔ Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)))) :
    False :=
  bipartiteTuranThreeHalvesIffDegenerate_refuted fun V _ G hG => (h V G hG).symm

-- Even with no initial vertices, the finite pair-layer model is defined.
example : Fintype.card (PairVertex 0 0) = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨?_⟩
  rintro ⟨i, x⟩
  obtain rfl : i = 0 := by omega
  exact Fin.elim0 x
