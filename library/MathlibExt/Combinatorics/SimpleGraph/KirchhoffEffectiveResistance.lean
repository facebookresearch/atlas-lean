/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.EffectiveResistance
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree

import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Kirchhoff's effective resistance formula

The fraction of spanning trees containing an edge is the effective resistance across that edge
in a finite connected simple graph with unit conductances. Grounding the Laplacian at one
endpoint turns edge deletion into a change to a single diagonal entry, so Cramer's rule
and the matrix-tree theorem give the fraction.
-/

namespace MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted

open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
open Matrix

/-- For a simple graph `G` on a finite vertex set and any set `S` of unordered pairs of vertices,
the number of spanning trees of `G` with no edge in `S` is the number of spanning trees of
`G.deleteEdges S`. -/
private theorem card_trees_disjoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set (Sym2 V)) [DecidableRel (G.deleteEdges S).Adj] :
    Nat.card {T : {T : G.Subgraph // IsSpanningTree T} // Disjoint T.1.edgeSet S} =
      numSpanningTrees (G.deleteEdges S) := by
  rw [numSpanningTrees_eq_card_trees]
  refine Nat.card_congr (((spanningTreeSubgraphEquiv G).subtypeEquiv
    (q := fun K => Disjoint K.1.edgeSet S) fun _ => Iff.rfl).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun K : SimpleGraph V => Disjoint K.edgeSet S).trans
        (Equiv.subtypeEquivRight fun K => ?_)))
  rw [SimpleGraph.deleteEdges, le_sdiff, SimpleGraph.disjoint_fromEdgeSet, and_right_comm]

private theorem card_trees_delete_edge_add {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v : V) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    Nat.card {T : G.Subgraph // IsSpanningTree T ∧ T.Adj u v} +
        numSpanningTrees (G.deleteEdges {s(u, v)}) = numSpanningTrees G := by
  classical
  rw [← card_trees_disjoint, ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (IsSpanningTree (G := G)) fun T => T.Adj u v), ← Nat.card_sum]
  simp only [Set.disjoint_singleton_right, SimpleGraph.Subgraph.mem_edgeSet]
  exact Nat.card_congr (Equiv.sumCompl fun T : {T : G.Subgraph // IsSpanningTree T} => T.1.Adj u v)

private theorem det_grounded_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.lapMatrix ℝ).submatrix (Subtype.val : {x : V // x ≠ v} → V) Subtype.val).det =
      (numSpanningTrees G : ℝ) := by
  have hmap : (G.lapMatrix ℤ).map (Int.castRingHom ℝ) = G.lapMatrix ℝ := by
    ext x y
    simp only [Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, map_sub,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  have hdet := congrArg (Int.castRingHom ℝ) (kirchhoff_matrix_tree_lapMatrix G v)
  rw [RingHom.map_det_submatrix, hmap] at hdet
  simpa using hdet

section WeightedMatrixTree

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a square real matrix `M` with a finite index type, real vectors `u` and `v` and a real
number `t`, the determinant of `M + t • u vᵀ` is `det M` plus `t` times the determinant of `M`
bordered by the column `-u`, the row `v` and the corner entry `0`. In particular it is affine in
`t`. -/
private theorem det_add_smul_vecMulVec_eq_border {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : ι → ℝ) (t : ℝ) :
    (M + t • vecMulVec u v).det =
      M.det + t * (fromBlocks M (replicateCol Unit (-u)) (replicateRow Unit v) 0).det := by
  let N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := fromBlocks M 0 (replicateRow Unit v) 1
  have h₀ : N.updateCol (.inr ()) (Sum.elim 0 1) = N := by
    ext (i | i) (j | j) <;> simp [N]
  have h₁ : N.updateCol (.inr ()) (Sum.elim (-u) 0) =
      fromBlocks M (replicateCol Unit (-u)) (replicateRow Unit v) 0 := by
    ext (i | i) (j | j) <;> simp [N]
  have h : fromBlocks M (replicateCol Unit (t • -u)) (replicateRow Unit v) 1 =
      N.updateCol (.inr ()) ((Sum.elim 0 1 : ι ⊕ Unit → ℝ) + t • Sum.elim (-u) 0) := by
    ext (i | i) (j | j) <;> simp [N]
  have := congrArg det h
  rwa [det_updateCol_add, det_updateCol_smul, h₀, h₁, det_fromBlocks_one₂₂, ← vecMulVec_eq,
    smul_neg, neg_vecMulVec, smul_vecMulVec, sub_neg_eq_add, det_fromBlocks_zero₁₂, det_one,
    mul_one] at this

/-- The reduced weighted Laplacian: the dart-multigraph Laplacian with the row and
column of `x` removed. -/
private noncomputable def reducedWeightedLaplacian (c : Sym2 V → ℝ) (x : V) :
    Matrix {y : V // y ≠ x} {y : V // y ≠ x} ℝ :=
  (EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d : G.Dart => d.snd)
    (fun d => c d.edge / 2)).submatrix (Subtype.val : {y : V // y ≠ x} → V)
    (Subtype.val : {y : V // y ≠ x} → V)

/-- Let `H` be a graph on the finite vertex set of `G` such that every edge of `H` is an edge of
`G`. If the conductances `c` are `1` on the edges of `H` and `0` on the other edges of `G`, then the
weighted Laplacian of `G` with the row and column of `x` removed is the Laplacian matrix of `H` with
the same row and column removed. -/
private theorem reducedWeightedLaplacian_eq_lapMatrix (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → ℝ) (x : V)
    (hH : ∀ u v, (if G.Adj u v then c s(u, v) else 0) = if H.Adj u v then 1 else 0) :
    reducedWeightedLaplacian G c x = (H.lapMatrix ℝ).submatrix Subtype.val Subtype.val := by
  rw [reducedWeightedLaplacian, EndpointMapMultigraph.laplacian_dart_eq_diagonal_sub]
  simp only [hH, ← SimpleGraph.degree_eq_sum_if_adj]
  rfl

/-- For a dart `d` of the finite graph `G`, changing the conductance of the edge under `d` from `0`
to a real number `t` adds `t • w wᵀ` to the reduced weighted Laplacian. Here `w` is the column of
`d` in the oriented incidence matrix, `1` at `d.fst` and `-1` at `d.snd`, with the entry of `x`
removed. -/
private theorem reducedWeightedLaplacian_update (c : Sym2 V → ℝ) (d : G.Dart) (x : V) (t : ℝ) :
    reducedWeightedLaplacian G (Function.update c d.edge t) x =
      reducedWeightedLaplacian G (Function.update c d.edge 0) x +
        t • vecMulVec (fun i => (if d.fst = i.1 then 1 else 0) - if d.snd = i.1 then 1 else 0)
          (fun i => (if d.fst = i.1 then 1 else 0) - if d.snd = i.1 then 1 else 0) := by
  ext i j
  rw [Matrix.add_apply, ← sub_eq_iff_eq_add']
  simp only [reducedWeightedLaplacian, submatrix_apply, EndpointMapMultigraph.laplacian_apply,
    EndpointMapMultigraph.orientedIncidence_apply, ← Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_add d d.symm d.symm_ne.symm]
  · simp [vecMulVec_apply]
    ring
  · rintro e ⟨h, h'⟩
    rw [Function.update_of_ne, Function.update_of_ne, sub_self] <;>
      simp [SimpleGraph.dart_edge_eq_iff, h, h']

/-- The determinant of the reduced weighted Laplacian is affine in each
conductance. -/
private theorem det_reducedWeightedLaplacian_update_affine (c : Sym2 V → ℝ) (e₀ : Sym2 V)
    (x : V) (t : ℝ) :
    (reducedWeightedLaplacian G (Function.update c e₀ t) x).det
      = (reducedWeightedLaplacian G (Function.update c e₀ 0) x).det
        + t * ((reducedWeightedLaplacian G (Function.update c e₀ 1) x).det
          - (reducedWeightedLaplacian G (Function.update c e₀ 0) x).det) := by
  by_cases he : e₀ ∈ G.edgeSet
  · obtain ⟨d, rfl⟩ : ∃ d : G.Dart, d.edge = e₀ := by
      induction e₀ using Sym2.ind with
      | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩
    rw [reducedWeightedLaplacian_update G c d x t, reducedWeightedLaplacian_update G c d x 1,
      det_add_smul_vecMulVec_eq_border, det_add_smul_vecMulVec_eq_border]
    ring
  · have h (s : ℝ) : reducedWeightedLaplacian G (Function.update c e₀ s) x =
        reducedWeightedLaplacian G c x := by
      have hd (d : G.Dart) : d.edge ≠ e₀ := fun h => he (h ▸ d.edge_mem)
      simp only [reducedWeightedLaplacian, Function.update_of_ne (hd _)]
    simp only [h, sub_self, mul_zero, add_zero]

open Classical in
/-- On the finite vertex set `V`, the weighted spanning-tree sum of `G` with conductances `c` is a
`Finset` sum of `Finset` products. -/
private theorem weightedTreeSum_eq_sum (c : Sym2 V → ℝ) :
    (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.1.edgeSet, c e) =
      ∑ T : {T : G.Subgraph // IsSpanningTree T}, ∏ e ∈ T.1.edgeSet.toFinset, c e := by
  simp only [finsum_eq_sum_of_fintype, finprod_mem_eq_toFinset_prod]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The weighted spanning-tree sum is affine in each conductance. -/
private theorem weightedTreeSum_update_affine [Finite V] (c : Sym2 V → ℝ) (e₀ : Sym2 V)
    (t : ℝ) :
    (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T},
        ∏ᶠ e ∈ T.1.edgeSet, (Function.update c e₀ t) e)
      = (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T},
          ∏ᶠ e ∈ T.1.edgeSet, (Function.update c e₀ 0) e)
        + t * ((∑ᶠ T : {T : G.Subgraph // IsSpanningTree T},
            ∏ᶠ e ∈ T.1.edgeSet, (Function.update c e₀ 1) e)
          - (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T},
            ∏ᶠ e ∈ T.1.edgeSet, (Function.update c e₀ 0) e)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp only [weightedTreeSum_eq_sum]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : e₀ ∈ T.1.edgeSet.toFinset
  · simp only [Finset.prod_update_of_mem h]
    ring
  · simp only [Finset.prod_update_of_notMem h]
    ring

/-- The weighted matrix-tree theorem for `0`/`1` conductances: the spanning-tree sum
counts the spanning trees of the subgraph of edges of conductance `1`, and the
determinant is its number by the unweighted matrix-tree theorem. -/
private theorem weightedTreeSum_eq_det_of_bool (c : Sym2 V → ℝ) (x : V)
    (hc : ∀ e, c e = 0 ∨ c e = 1) :
    (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.1.edgeSet, c e)
      = (reducedWeightedLaplacian G c x).det := by
  classical
  have hprod (T : G.Subgraph) : ∏ e ∈ T.edgeSet.toFinset, c e =
      if Disjoint T.edgeSet {e | c e = 0} then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun e he => (hc e).resolve_left
        (Set.disjoint_left.mp h (Set.mem_toFinset.mp he))
    · obtain ⟨e, he, h0⟩ := Set.not_disjoint_iff.mp h
      exact Finset.prod_eq_zero (Set.mem_toFinset.mpr he) h0
  rw [weightedTreeSum_eq_sum, reducedWeightedLaplacian_eq_lapMatrix G
    (G.deleteEdges {e | c e = 0}) c x, det_grounded_lapMatrix, ← card_trees_disjoint,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  · exact Finset.sum_congr rfl fun T _ => hprod T.1
  · intro u v
    rcases hc s(u, v) with h | h <;> simp [h]

/-- Two functions of the conductances, each affine in each coordinate and equal
on `0`/`1` conductances, are equal everywhere. -/
private theorem eq_of_affine_of_bool {E : Type*} [Finite E] [DecidableEq E]
    (F Gc : (E → ℝ) → ℝ)
    (hF : ∀ (c : E → ℝ) (e : E) (t : ℝ), F (Function.update c e t)
      = F (Function.update c e 0) + t * (F (Function.update c e 1) - F (Function.update c e 0)))
    (hG : ∀ (c : E → ℝ) (e : E) (t : ℝ), Gc (Function.update c e t)
      = Gc (Function.update c e 0) + t * (Gc (Function.update c e 1) - Gc (Function.update c e 0)))
    (h01 : ∀ c : E → ℝ, (∀ e, c e = 0 ∨ c e = 1) → F c = Gc c) :
    ∀ c, F c = Gc c := by
  classical
  have key (s : Finset E) : ∀ c : E → ℝ, (∀ e ∉ s, c e = 0 ∨ c e = 1) → F c = Gc c := by
    induction s using Finset.induction_on with
    | empty => exact fun c hc => h01 c fun e => hc e (Finset.notMem_empty e)
    | insert a s _ ih =>
      intro c hc
      have h (r : ℝ) (hr : r = 0 ∨ r = 1) :
          F (Function.update c a r) = Gc (Function.update c a r) := by
        refine ih _ fun e he => ?_
        by_cases hea : e = a
        · rwa [hea, Function.update_self]
        · rw [Function.update_of_ne hea]
          exact hc e (by simp [hea, he])
      rw [← Function.update_eq_self a c, hF, hG, h 0 (.inl rfl), h 1 (.inr rfl)]
  have := Fintype.ofFinite E
  exact fun c => key Finset.univ c fun e he => absurd (Finset.mem_univ e) he

end WeightedMatrixTree

private theorem grounded_lapMatrix_delete_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    let A : Matrix {x : V // x ≠ v} {x : V // x ≠ v} ℝ :=
      (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val
    let i : {x : V // x ≠ v} := ⟨u, huv.ne⟩
    (((G.deleteEdges {s(u, v)}).lapMatrix ℝ).submatrix
      (Subtype.val : {x : V // x ≠ v} → V) Subtype.val) =
        A.updateCol i ((fun x => A x i) - Pi.single i 1) := by
  classical
  dsimp only
  have h := reducedWeightedLaplacian_update G 1 ⟨(u, v), huv⟩ v 1
  rw [reducedWeightedLaplacian_eq_lapMatrix G G _ v
      fun a b => by simp [Function.update_apply],
    reducedWeightedLaplacian_eq_lapMatrix G (G.deleteEdges {s(u, v)}) _ v
      fun a b => by by_cases hab : s(a, b) = s(u, v) <;> simp [hab]] at h
  rw [eq_sub_of_add_eq h.symm]
  ext x y
  by_cases hy : y = ⟨u, huv.ne⟩
  · subst hy
    simp [vecMulVec_apply, Pi.single_apply, Subtype.ext_iff, x.2.symm, huv.ne', eq_comm]
  · have hy' : u ≠ y := fun h => hy (Subtype.ext h.symm)
    simp [vecMulVec_apply, hy, hy', y.2.symm]

private theorem exists_grounded_potential {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    ∃ f : V → ℝ, f v = 0 ∧
      G.lapMatrix ℝ *ᵥ f = Pi.single u 1 - Pi.single v 1 := by
  let d : G.Dart := ⟨(u, v), huv⟩
  let a : G.Dart → V := fun d => d.fst
  let b : G.Dart → V := fun d => d.snd
  have hmem : Pi.single u 1 - Pi.single v 1 ∈ LinearMap.range (G.lapMatrix ℝ).mulVecLin := by
    rw [← EndpointMapMultigraph.laplacian_dart_eq_lapMatrix,
      EndpointMapMultigraph.range_laplacian_eq_range_orientedIncidence _ _
        (fun _ => show (0 : ℝ) < 1 / 2 by norm_num) (fun d => d.adj.ne)]
    refine ⟨Pi.single d 1, ?_⟩
    change EndpointMapMultigraph.orientedIncidence a b *ᵥ Pi.single d 1 = _
    rw [Matrix.mulVec_single_one]
    ext x
    simp [a, b, d, EndpointMapMultigraph.orientedIncidence_apply, Pi.single_apply, eq_comm]
  obtain ⟨f, hf⟩ := hmem
  refine ⟨f - f v • 1, by simp, ?_⟩
  change G.lapMatrix ℝ *ᵥ f = _ at hf
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero,
    sub_zero, hf]

public section

/-- **Kirchhoff's effective resistance formula.** In a finite connected simple graph `G`, for
every edge `uv` the fraction of spanning trees of `G` that contain `uv` equals the effective
resistance between `u` and `v` with unit conductances, that is
`P[uv ∈ T] = R_eff(u, v)` for a uniform spanning tree `T` (R. Lyons and Y. Peres, *Probability on
Trees and Networks*, Cambridge University Press 2016, corrected online version of
19 August 2026, Section 4.2, Kirchhoff's Effective Resistance Formula, with `c ≡ 1`). The
effective resistance is that of the multigraph of darts of `G` with conductance `1/2` on each
dart, whose Laplacian is `SimpleGraph.lapMatrix ℝ G`
(`EndpointMapMultigraph.laplacian_dart_eq_lapMatrix`), so that each edge of `G` is one unit
resistor. -/
theorem card_spanningTree_adj_div_numSpanningTrees {V : Type*} [Fintype V]
    [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {u v : V}
    (huv : G.Adj u v) :
    (Nat.card {T : G.Subgraph // IsSpanningTree T ∧ T.Adj u v} : ℝ) / numSpanningTrees G =
      EndpointMapMultigraph.effectiveResistance (fun d : G.Dart => d.fst)
        (fun d : G.Dart => d.snd) (fun _ => (1 / 2 : ℝ)) u v := by
  classical
  let H := G.deleteEdges {s(u, v)}
  let : DecidableRel H.Adj := Classical.decRel _
  let A : Matrix {x : V // x ≠ v} {x : V // x ≠ v} ℝ :=
    (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val
  let i : {x : V // x ≠ v} := ⟨u, huv.ne⟩
  let b : {x : V // x ≠ v} → ℝ := Pi.single i 1
  obtain ⟨f, hfv, hf⟩ := exists_grounded_potential huv
  have hr := (EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec
    (fun d : G.Dart => d.fst) (fun d => d.snd)
    (show 0 ≤ (fun _ : G.Dart => (1 / 2 : ℝ)) from fun _ => by norm_num) huv.ne
    (by rwa [EndpointMapMultigraph.laplacian_dart_eq_lapMatrix])).1
  rw [hfv, sub_zero] at hr
  let g : {x : V // x ≠ v} → ℝ := fun x => f x
  have hground : A *ᵥ g = b := by
    ext x
    have hx := congrFun hf x.1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ v, hfv, mul_zero,
      zero_add] at hx
    simpa [A, g, b, i, Matrix.mulVec, dotProduct, Pi.single_apply, x.2, Subtype.ext_iff]
      using hx
  have hcramer : A.cramer b i = A.det * f u := by
    rw [← hground, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hdelete : (numSpanningTrees H : ℝ) = A.det - A.cramer b i := by
    rw [← det_grounded_lapMatrix H v]
    change _ = A.det - (A.updateCol i b).det
    rw [grounded_lapMatrix_delete_edge huv]
    have hcol : (fun x => A x i) - b = (fun x => A x i) + (-1 : ℝ) • b := by
      simp [sub_eq_add_neg]
    rw [hcol, Matrix.det_updateCol_add, Matrix.updateCol_eq_self, Matrix.det_updateCol_smul]
    ring
  have hcount := card_trees_delete_edge_add (G := G) u v
  have hcountR := congrArg (Nat.cast : ℕ → ℝ) hcount
  push_cast at hcountR
  have hdet : A.det = (numSpanningTrees G : ℝ) := det_grounded_lapMatrix G v
  have hpos : 0 < numSpanningTrees G := by
    rw [numSpanningTrees_eq_card_trees]
    obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
    let : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨⟨T, hle, hT⟩⟩
    exact Nat.card_pos
  rw [hr, div_eq_iff (by exact_mod_cast hpos.ne')]
  rw [hcramer, hdet] at hdelete
  linarith

/-- **Weighted matrix-tree theorem.** In a finite simple graph `G` with conductances `c` on its
edges, the weighted spanning-tree sum `Ξ(G) = ∑_T ∏_{e ∈ T} c(e)` equals `det Δ_G^{(x)}` for every
vertex `x`, where `Δ_G` is the network Laplacian (`c(x, y)` summed into the diagonal, `-c(x, y)`
off it) and `Δ_G^{(x)}` strikes the row and column of `x` (R. Lyons and Y. Peres, *Probability on
Trees and Networks*, Cambridge University Press 2016, corrected online version of
19 August 2026, Section 4.4, the paragraph before Exercise 4.16, stated there for simple networks;
the network Laplacian is that of Exercise 2.62). The network Laplacian is the Laplacian of the
dart multigraph with conductance `c(d.edge) / 2` on the dart `d`. -/
theorem weighted_matrix_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) (x : V) :
    (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.1.edgeSet, c e) =
      ((EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d : G.Dart => d.snd)
        (fun d => c d.edge / 2)).submatrix (Subtype.val : {y : V // y ≠ x} → V)
          (Subtype.val : {y : V // y ≠ x} → V)).det := by
  change (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.1.edgeSet, c e) =
      (reducedWeightedLaplacian G c x).det
  exact eq_of_affine_of_bool
    (F := fun cc => ∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.1.edgeSet, cc e)
    (Gc := fun cc => (reducedWeightedLaplacian G cc x).det)
    (fun cc e t => weightedTreeSum_update_affine (G := G) cc e t)
    (fun cc e t => det_reducedWeightedLaplacian_update_affine (G := G) cc e x t)
    (fun cc hc => weightedTreeSum_eq_det_of_bool (G := G) cc x hc) c

end
end MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted
