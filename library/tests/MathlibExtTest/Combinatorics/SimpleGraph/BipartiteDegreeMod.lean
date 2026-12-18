/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteDegreeMod
import MathlibExt.Combinatorics.SimpleGraph.CompleteBipartite

/-!
# Tests for degrees modulo `q` in finite bipartite graphs

* In `K_{1,3}`, the centre has odd degree `3`, and the lemma gives another vertex of odd degree;
  for `q = 0`, a leaf has nonzero degree, and the lemma gives another vertex of nonzero degree.
* In `K₅` without the edges `01`, `23` and `40`, the vertex `0` is the only vertex whose degree is
  not a multiple of `3`: the bipartite hypothesis cannot be dropped, and the lemma shows that this
  graph is not bipartite.
-/

open SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.BipartiteDegreeMod

/-! ### Complete bipartite graphs -/

example : ∃ w, w ≠ Sum.inl 0 ∧ ¬2 ∣ (completeBipartiteGraph (Fin 1) (Fin 3)).degree w :=
  (IsBipartite.completeBipartiteGraph (Fin 1) (Fin 3)).exists_ne_not_dvd_degree (by decide)

example : ∃ w, w ≠ Sum.inr 0 ∧ ¬0 ∣ (completeBipartiteGraph (Fin 1) (Fin 3)).degree w :=
  (IsBipartite.completeBipartiteGraph (Fin 1) (Fin 3)).exists_ne_not_dvd_degree (by decide)

/-! ### The bipartite hypothesis cannot be dropped -/

-- The pairs of distinct vertices of `Fin 5` other than `01`, `23` and `40`.
private def kept (a b : Fin 5) : Prop :=
  s(a, b) ∉ ({s(0, 1), s(2, 3), s(4, 0)} : Finset (Sym2 (Fin 5)))

private instance : DecidableRel kept := fun a b => by
  unfold kept
  infer_instance

/-- `K₅` without the edges `01`, `23` and `40`. -/
private def k5Minus : SimpleGraph (Fin 5) := fromRel kept

private instance : DecidableRel k5Minus.Adj := inferInstanceAs (DecidableRel (fromRel kept).Adj)

-- The vertex `0` has degree `2`, and every other vertex has degree `3`.
example : k5Minus.degree 0 = 2 := by decide

example : ∀ w : Fin 5, w ≠ 0 → k5Minus.degree w = 3 := by decide

example : ¬k5Minus.IsBipartite := fun hG => by
  obtain ⟨w, hw, hdvd⟩ := hG.exists_ne_not_dvd_degree (q := 3) (v := 0) (by decide)
  revert w
  decide

end MathlibExtTest.Combinatorics.SimpleGraph.BipartiteDegreeMod
