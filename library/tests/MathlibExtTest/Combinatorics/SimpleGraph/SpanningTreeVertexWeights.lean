/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SpanningTreeVertexWeights
import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import Mathlib.Tactic.NormNum

open SimpleGraph Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree)
open MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted (weighted_matrix_tree)

-- On the triangle assign -1, 2, 3 to edges 01, 02, 12. The three trees
-- contribute -2, -3 and 6. Neither the Laplacian nor the perturbation is
-- required to be positive: choosing vectors with sums 3 and -2 gives det -6.
private abbrev K := (⊤ : SimpleGraph (Fin 3))
private def cost (e : Sym2 (Fin 3)) : ℝ := if e = s(0, 1) then -1 else if e = s(0, 2) then 2 else 3
private noncomputable abbrev L := EndpointMapMultigraph.laplacian (fun d : K.Dart => d.fst)
  (fun d => d.snd) (fun d => cost d.edge / 2)
private abbrev I := {v : Fin 3 // v ≠ 2}

private lemma triangle : (∑ᶠ T : {T : K.Subgraph // IsSpanningTree T},
    ∏ᶠ e ∈ T.val.edgeSet, cost e) = 1 := by
  rw [weighted_matrix_tree K cost (2 : Fin 3)]
  let f (i : Fin 2) : I := ⟨i.castSucc, (by decide : ∀ i : Fin 2, i.castSucc ≠ 2) i⟩
  let e := Equiv.ofBijective f (by
    dsimp [Function.Bijective, Function.Injective, Function.Surjective, f]; decide +kernel)
  change (L.submatrix (Subtype.val : I → Fin 3) (Subtype.val : I → Fin 3)).det = 1
  rw [← det_submatrix_equiv_self e, det_fin_two]
  have n0 : K.neighborFinset 0 = {1, 2} := by decide
  have n1 : K.neighborFinset 1 = {0, 2} := by decide
  change L 0 0 * L 1 1 - L 0 1 * L 1 0 = 1
  simp only [L, EndpointMapMultigraph.laplacian_dart_apply, n0, n1]
  norm_num [K, cost, Sym2.eq_iff]

example : (L + vecMulVec ![1, 0, 2] ![0, -1, -1]).det = -6 := by
  have h := K.det_weightedLaplacian_add_vecMulVec cost
    (![1, 0, 2] : Fin 3 → ℝ) (![0, -1, -1] : Fin 3 → ℝ)
  rw [triangle] at h; exact h.trans (by norm_num [Fin.sum_univ_succ])
