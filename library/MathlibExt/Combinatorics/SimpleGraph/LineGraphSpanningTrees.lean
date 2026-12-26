/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.KirchhoffEffectiveResistance
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp

/-!
# Spanning trees in a line graph

Give the two incidences of every edge weights, and eliminate either side of the bipartite
incidence network. The two grounded Schur complements produce tree sums on the original
vertex and edge sets. Taking every incidence at a vertex to have weight equal to its degree
gives the ordinary line-graph count of Dong and Yan.
-/

namespace SimpleGraph.LineTree

open Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
open MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted (weighted_matrix_tree)

private noncomputable abbrev lap {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (c : Sym2 I → ℝ) : Matrix I I ℝ := EndpointMapMultigraph.laplacian
      (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => c d.edge / 2)

private abbrev minor {I : Type*} (M : Matrix I I ℝ) (r : I) :
    Matrix {i : I // i ≠ r} {i : I // i ≠ r} ℝ :=
  M.submatrix (Subtype.val : {i : I // i ≠ r} → I) Subtype.val

-- A symmetric matrix with zero row sums is the Laplacian of its (possibly signed)
-- off-diagonal weights on the complete graph, so its principal cofactors are equal.
private lemma cof_eq {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (sym : ∀ i j, M i j = M j i) (rows : ∀ i, ∑ j, M i j = 0) (r s : I) :
    (minor M r).det = (minor M s).det := by
  let K : SimpleGraph I := ⊤
  let c := Sym2.lift ⟨fun i j => -M i j, fun i j => congrArg Neg.neg (sym i j)⟩
  have eq : lap K c = M := by
    ext i j; rw [lap, EndpointMapMultigraph.laplacian_dart_apply]
    by_cases h : i = j
    · subst j; simp only [ite_true, c, Sym2.lift_mk, sum_neg_distrib]
      have e : K.neighborFinset i = univ.erase i := by ext; simp [K, ne_comm]
      rw [e]; have p := sum_erase_add univ (M i) (mem_univ i); rw [rows] at p; linarith
    · simp [K, h, c, Sym2.lift_mk]
  rw [← eq]; exact (weighted_matrix_tree K c r).symm.trans (weighted_matrix_tree K c s)

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private abbrev cross (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :=
  Matrix.fromBlocks (diagonal a) (-W) (-Wᵀ) (diagonal b)

private def keep (s : Y) : X ⊕ {j : Y // j ≠ s} ≃ {z : X ⊕ Y // z ≠ .inr s} :=
  let l := (Equiv.subtypeUnivEquiv (p := fun x : X => (Sum.inl x : X ⊕ Y) ≠ .inr s) (by simp)).symm
  let r := Equiv.subtypeEquivRight (p := fun j : Y => j ≠ s)
    (q := fun j : Y => (Sum.inr j : X ⊕ Y) ≠ .inr s) (by simp)
  (l.sumCongr r).trans (Equiv.subtypeSum (p := fun z : X ⊕ Y => z ≠ .inr s)).symm

private lemma elim_y (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) (ha : ∀ i, a i ≠ 0) (s : Y) :
    (minor (cross W a b) (.inr s)).det = (∏ i, a i) *
      (minor (diagonal b - Wᵀ * diagonal (fun i => (a i)⁻¹) * W) s).det := by
  classical
  let P := W.submatrix id (Subtype.val : {j : Y // j ≠ s} → Y)
  let e := keep (X := X) s
  have reduce : (minor (cross W a b) (.inr s)).submatrix e e =
      fromBlocks (diagonal a) (-P) (-Pᵀ) (diagonal (fun j => b j.val)) := by
    ext (i|i) (j|j) <;> first | rfl |
      change (diagonal b) i.val j.val = diagonal (fun j : {t : Y // t ≠ s} => b j.val) i j
      simp [diagonal_apply, Subtype.ext_iff]
  let _ : Invertible (diagonal a) := invertibleOfIsUnitDet _ (by
    rw [det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)))
  have inv : ⅟(diagonal a) = diagonal (fun i => (a i)⁻¹) := by
    apply invOf_eq_right_inv; rw [diagonal_mul_diagonal]; simp [ha]
  rw [← det_submatrix_equiv_self e, reduce, det_fromBlocks₁₁, det_diagonal, inv, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  congr 2; ext i j; simp [minor, P, Matrix.mul_apply, diagonal_apply, Subtype.ext_iff]

-- Use the same elimination lemma with the two colors swapped.
private lemma elim_x (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) (hb : ∀ j, b j ≠ 0) (r : X) :
    (minor (cross W a b) (.inl r)).det = (∏ j, b j) *
      (minor (diagonal a - W * diagonal (fun j => (b j)⁻¹) * Wᵀ) r).det := by
  classical
  let e : {z : Y ⊕ X // z ≠ .inr r} ≃ {z : X ⊕ Y // z ≠ .inl r} :=
    (Equiv.sumComm Y X).subtypeEquiv (by intro z; cases z <;> simp)
  rw [← det_submatrix_equiv_self e]
  have eq : (minor (cross W a b) (.inl r)).submatrix e e = minor (cross Wᵀ b a) (.inr r) := by
    ext ⟨i|i, _⟩ ⟨j|j, _⟩ <;> rfl
  rw [eq]; exact elim_y Wᵀ b a hb r

/-- **Eliminating either side of a bipartite weighted network gives the same tree cofactor.**
Let $W$ be a real rectangular weight matrix with nonzero row and column sums $a_i, b_j$.
Eliminating the rows or the columns gives two Laplacians. Their principal cofactors,
multiplied respectively by the products of the eliminated diagonal entries, are equal.
Weights need not be positive, provided none of these divisors vanish.

Sources:
- Teufl and Wagner,
  [*Determinant identities for Laplace matrices*, Theorem 10](https://doi.org/10.1016/j.laa.2009.08.028),
  for the tree-weight ratio when an electrically equivalent subnetwork replaces another and the
  stated tree masses are nonzero.
- Gong and Jin,
  [*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
  JGT 88 (2018), 294–301, for the electrical line-graph application. The identity for a signed
  rectangular matrix with nonzero row and column sums is deduced here by Schur complementation; it
  does not require a positive network. -/
public theorem bipartite_cofactor_elimination (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ)
    (row : ∀ i, ∑ j, W i j = a i) (col : ∀ j, ∑ i, W i j = b j)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) (r : X) (s : Y) :
    (∏ i, a i) * ((diagonal b - Wᵀ * diagonal (fun i => (a i)⁻¹) * W).submatrix
      (Subtype.val : {j : Y // j ≠ s} → Y) Subtype.val).det =
    (∏ j, b j) * ((diagonal a - W * diagonal (fun j => (b j)⁻¹) * Wᵀ).submatrix
      (Subtype.val : {i : X // i ≠ r} → X) Subtype.val).det := by
  rw [← elim_y W a b ha s, ← elim_x W a b hb r]
  apply cof_eq
  · rintro (i|i) (j|j) <;> simp [cross, diagonal_apply, eq_comm] <;> split <;> simp_all
  · rintro (i|j) <;> rw [Fintype.sum_sum_type] <;> simp [cross, diagonal_apply, row, col]

-- The row sums of the Schur complement vanish. Off-diagonal entries therefore
-- determine the entire matrix, even when there are no incident edges elsewhere.
private lemma kill (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ)
    (row : ∀ i, ∑ j, W i j = a i) (col : ∀ j, ∑ i, W i j = b j) (ha : ∀ i, a i ≠ 0) :
    (diagonal b - Wᵀ * diagonal (fun i => (a i)⁻¹) * W) *ᵥ 1 = 0 := by
  have h₁ : W *ᵥ 1 = a := funext fun i => by simpa [mulVec, dotProduct] using row i
  have h₂ : Wᵀ *ᵥ 1 = b := funext fun j => by simpa [mulVec, dotProduct] using col j
  have h₃ : diagonal (fun i => (a i)⁻¹) *ᵥ a = 1 := by ext i; simp [mulVec_diagonal, ha]
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h₁, h₃, h₂]; ext j; simp [mulVec_diagonal]

private lemma eq_by_off {I : Type*} [Fintype I] {M N : Matrix I I ℝ}
    (hM : M *ᵥ 1 = 0) (hN : N *ᵥ 1 = 0) (off : ∀ i j, i ≠ j → M i j = N i j) : M = N := by
  classical
  ext i j; by_cases h : i = j
  · subst j
    have m := congrFun hM i; have n := congrFun hN i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at m n
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at m n
    have eq : (∑ j : {x : I // x ≠ i}, M i j.val) = ∑ j : {x : I // x ≠ i}, N i j.val :=
      sum_congr rfl (fun j _ => off i j.val j.prop.symm)
    rw [eq] at m; linarith
  · exact off i j h

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Weight of an edge from its endpoint loads.** For a real function $h$ on the vertices,
the sum $h(u)+h(v)$ is independent of the ordering of the edge $uv$.

Source: Gong and Jin,
[*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
JGT 88 (2018), 294–301. Their versioned manuscript ([arXiv:1507.06389v1, §2, (9)–(10), p.
4](https://arxiv.org/pdf/1507.06389v1#page=4)) gives the factor $a+b$ when two series conductances
are combined. Applying it with independent endpoint loads gives the sum here. -/
@[expose] public noncomputable def endLoad (h : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => h u + h v, fun _ _ => add_comm ..⟩

/-- **Series conductance assigned to an original edge.** At $uv$ this is
$h(u)h(v)/(h(u)+h(v))$, the weight obtained by eliminating the edge node between the two
incidences. The identity for spanning trees will assume positive endpoint loads.

Source: Gong and Jin,
[*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
JGT 88 (2018), 294–301. The series rule in
[arXiv:1507.06389v1, §2, (9)–(10), p. 4](https://arxiv.org/pdf/1507.06389v1#page=4) sends $a,b$ to
$ab/(a+b)$. Their versioned
[Theorem 3.1, (11), (13)–(15), pp. 4–5](https://arxiv.org/pdf/1507.06389v1#page=4), uses the
endpoint degrees as conductances. Here the loads may be chosen independently. -/
@[expose] public noncomputable def seriesWeight (h : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => h u * h v / (h u + h v), fun u v => by dsimp; rw [mul_comm, add_comm]⟩

/-- **Line-edge conductance from a shared vertex.** On a pair of original edges, sum
$h(v)/d(v)$ over the vertices incident with both. Distinct simple edges share at most
one vertex, so on a line-graph edge this gives a single term.

Source: Gong and Jin,
[*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
JGT 88 (2018), 294–301. In
[arXiv:1507.06389v1, §2, (9)–(10), p. 4](https://arxiv.org/pdf/1507.06389v1#page=4), a clique on $c$
vertices of edge weight $w$ is replaced by a star with spoke weight $cw$. Taking $c=d_v$ and
$w=h_v/d_v$ gives the shared-vertex weights used here; their degree specialization occurs in the
proof of [Theorem 3.1 in v1, pp. 4–5](https://arxiv.org/pdf/1507.06389v1#page=4). -/
@[expose] public noncomputable def sharedWeight (h : V → ℝ) : Sym2 G.edgeSet → ℝ :=
  Sym2.lift ⟨fun e f => ∑ v, if v ∈ e.val ∧ v ∈ f.val then h v / G.degree v else 0,
    fun e f => by simp only [and_comm]⟩

private noncomputable abbrev inc (h : V → ℝ) : Matrix V G.edgeSet ℝ :=
  Matrix.of fun v e => G.incMatrix ℝ v e.val * h v

omit [Fintype V] in
private lemma inc_entry (h : V → ℝ) (v : V) (e : G.edgeSet) :
    inc G h v e = if v ∈ e.val then h v else 0 := by
  simp [inc, incMatrix_apply', edge_mem_incidenceSet_iff, ite_mul]

private lemma inc_card (v : V) :
    (univ.filter (fun e : G.edgeSet => v ∈ e.val)).card = G.degree v := by
  rw [← Finset.card_map (f := Function.Embedding.subtype (· ∈ G.edgeSet))]
  convert G.card_incidenceFinset_eq_degree v using 1; congr 1; ext e
  rw [mem_incidenceFinset]; simp [incidenceSet, and_comm]

private lemma inc_row (h : V → ℝ) (v : V) : ∑ e, inc G h v e = G.degree v * h v := by
  simp_rw [inc_entry]; rw [← Finset.sum_filter]; simp only [sum_const, nsmul_eq_mul]; congr 1
  exact_mod_cast inc_card G v

private lemma inc_col (h : V → ℝ) (e : G.edgeSet) : ∑ v, inc G h v e = endLoad h e.val := by
  obtain ⟨e, he⟩ := e; induction e using Sym2.ind with
  | mk u v =>
    have ne : u ≠ v := (show G.Adj u v from he).ne
    simp_rw [inc_entry]; change (∑ x, if x ∈ s(u, v) then h x else 0) = h u + h v
    rw [← Finset.sum_filter]
    have pair : univ.filter (fun x => x ∈ s(u, v)) = {u, v} := by ext; simp [Sym2.mem_iff]
    rw [pair, Finset.sum_pair ne]

private lemma triple {I J K : Type*} [Fintype J] [DecidableEq J] (U : Matrix I J ℝ)
    (d : J → ℝ) (W : Matrix J K ℝ) (i : I) (k : K) :
    (U * diagonal d * W) i k = ∑ j, U i j * d j * W j k := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]

private lemma line_schur (h : V → ℝ) (hn : ∀ i, h i ≠ 0) (dn : ∀ i, G.degree i ≠ 0)
    [DecidableRel G.lineGraph.Adj] :
    diagonal (fun e : G.edgeSet => endLoad h e.val) - (inc G h)ᵀ *
        diagonal (fun v => ((G.degree v : ℝ) * h v)⁻¹) * inc G h =
      lap G.lineGraph (sharedWeight G h) := by
  apply eq_by_off (kill _ _ _ (inc_row G h) (inc_col G h)
    (fun i => mul_ne_zero (by exact_mod_cast dn i) (hn i)))
    (EndpointMapMultigraph.laplacian_mulVec_one ..)
  intro e f ne; rw [EndpointMapMultigraph.laplacian_dart_apply]
  simp only [Matrix.sub_apply, diagonal_apply_ne _ ne, zero_sub, ne, ite_false,
    triple, transpose_apply, inc_entry]
  have eq : (∑ i, (if i ∈ e.val then h i else 0) * ((G.degree i : ℝ) * h i)⁻¹ *
      (if i ∈ f.val then h i else 0)) = sharedWeight G h s(e, f) := by
    change _ = ∑ i, if i ∈ e.val ∧ i ∈ f.val then h i / G.degree i else 0
    apply sum_congr rfl; intro i _; by_cases ie : i ∈ e.val <;> by_cases jf : i ∈ f.val <;>
      simp [ie, jf, _root_.mul_inv_rev, div_eq_mul_inv, hn, mul_comm, mul_left_comm]
  rw [eq]; by_cases adj : G.lineGraph.Adj e f
  · simp [adj]
  · have no (i : V) : ¬(i ∈ e.val ∧ i ∈ f.val) := fun both =>
        adj (lineGraph_adj_iff_exists.mpr ⟨ne, i, both⟩)
    simp [adj, sharedWeight, Sym2.lift_mk, no]

private lemma vert_schur (h : V → ℝ) (hb : ∀ e : G.edgeSet, endLoad h e.val ≠ 0) :
    diagonal (fun v => (G.degree v : ℝ) * h v) - inc G h *
      diagonal (fun e : G.edgeSet => (endLoad h e.val)⁻¹) * (inc G h)ᵀ =
        lap G (seriesWeight h) := by
  apply eq_by_off (kill (inc G h)ᵀ _ _ (inc_col G h) (inc_row G h) hb)
    (EndpointMapMultigraph.laplacian_mulVec_one ..)
  intro u v ne; rw [EndpointMapMultigraph.laplacian_dart_apply]; simp only [Matrix.sub_apply,
    diagonal_apply_ne _ ne, zero_sub, ne, ite_false, triple, transpose_apply, inc_entry]
  by_cases adj : G.Adj u v
  · simp only [adj, ite_true]; rw [Fintype.sum_eq_single (⟨s(u, v), adj⟩ : G.edgeSet)]
    · simp [Sym2.mem_iff, seriesWeight, endLoad, Sym2.lift_mk, div_eq_mul_inv]; ring
    · intro e diff; by_cases eu : u ∈ e.val
      · have ev : v ∉ e.val := fun hv => diff (Subtype.ext ((Sym2.mem_and_mem_iff ne).mp ⟨eu, hv⟩))
        simp [eu, ev]
      · simp [eu]
  · simp only [adj, ite_false]; apply neg_eq_zero.mpr; apply sum_eq_zero; intro e _
    by_cases eu : u ∈ e.val
    · have ev : v ∉ e.val := fun hv => adj (show s(u, v) ∈ G.edgeSet by
        rw [← (Sym2.mem_and_mem_iff ne).mp ⟨eu, hv⟩]; exact e.prop)
      simp [ev]
    · simp [eu]

/-- **Weighted line-graph tree sum by endpoint elimination.** In a finite simple graph
without isolated vertices and with at least one edge, attach a positive real load $h_v$ to
each vertex. A line-graph edge meeting at $v$ has weight $h_v/d_v$. In the original graph
an edge $uv$ has weight $h_u h_v/(h_u+h_v)$. The two spanning-tree sums are related by
the products of the eliminated diagonal entries. Disconnected graphs are allowed.

Sources:
- Gong and Jin,
  [*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
  JGT 88 (2018), 294–301, for the degree-specialized electrical calculation:
  [arXiv:1507.06389v1, §2, (9)–(10), p. 4](https://arxiv.org/pdf/1507.06389v1#page=4) gives the
  series and mesh–star rules, and
  [arXiv:1507.06389v1, Theorem 3.1, (11) and (13)–(15), pp. 4–5](https://arxiv.org/pdf/1507.06389v1#page=4)
  uses the incidence network to compute the tree sum.
- Dong and Yan, [Theorem 1.1, (1.4)–(1.5), pp. 2–3](https://arxiv.org/pdf/1507.08022v3#page=3), for
  the unweighted complementary-edge count. The independent-load formula here follows by taking spoke
  weight $h_v$, eliminating either side, and applying the weighted matrix-tree theorem. The cofactor
  argument also allows disconnected graphs with no isolated vertex. -/
public theorem weighted_line_tree_identity (s : G.edgeSet) (dn : ∀ v, G.degree v ≠ 0)
    (h : V → ℝ) (hp : ∀ v, 0 < h v) :
    (∏ v, ((G.degree v : ℝ) * h v)) *
      (∑ᶠ T : {T : G.lineGraph.Subgraph // IsSpanningTree T},
        ∏ᶠ e ∈ T.val.edgeSet, sharedWeight G h e) =
    (∏ e : G.edgeSet, endLoad h e.val) *
      (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.val.edgeSet, seriesWeight h e) := by
  classical
  have he (e : G.edgeSet) : endLoad h e.val ≠ 0 := by
    obtain ⟨⟨a, b⟩, _⟩ := e; exact (add_pos (hp a) (hp b)).ne'
  let r := s.val.out.1
  have eq := bipartite_cofactor_elimination (inc G h) _ _ (inc_row G h) (inc_col G h)
    (fun v => mul_ne_zero (by exact_mod_cast dn v) (hp v).ne') he r s
  rw [line_schur G h (fun v => (hp v).ne') dn, vert_schur G h he] at eq
  rw [weighted_matrix_tree G _ r, weighted_matrix_tree G.lineGraph _ s]; exact eq

private lemma common_one {e f : G.edgeSet} (adj : G.lineGraph.Adj e f) :
    sharedWeight G (fun v => G.degree v) s(e, f) = 1 := by
  obtain ⟨ne, z, hz, hf⟩ := lineGraph_adj_iff_exists.mp adj
  change (∑ i, if i ∈ e.val ∧ i ∈ f.val then (G.degree i : ℝ) / G.degree i else 0) = 1
  rw [Fintype.sum_eq_single z]
  · have pos : 0 < G.degree z := by
      rw [← G.card_incidenceFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨e.val, mem_incidenceFinset.mpr ⟨e.prop, hz⟩⟩
    simp [hz, hf, pos.ne']
  · intro i iz; apply ite_eq_right_iff.mpr; intro pair; exfalso
    exact ne (Subtype.ext (Sym2.eq_of_ne_mem iz pair.1 hz pair.2 hf))

omit [DecidableEq X] in
private lemma unit_tree_sum (H : SimpleGraph X) [DecidableRel H.Adj] (f : Sym2 X → ℝ)
    (one : ∀ e ∈ H.edgeSet, f e = 1) :
    (∑ᶠ T : {T : H.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.val.edgeSet, f e) =
      numSpanningTrees H := by
  classical
  let _ := Fintype.ofFinite {T : H.Subgraph // IsSpanningTree T}
  rw [finsum_eq_sum_of_fintype]
  have eq (T : {T : H.Subgraph // IsSpanningTree T}) : (∏ᶠ e ∈ T.val.edgeSet, f e) = 1 := by
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
    exact Finset.prod_eq_one fun e he =>
      one e (T.val.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he))
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp [numSpanningTrees, Nat.card_eq_fintype_card]

omit [DecidableEq V] in
private lemma degree_identity [Nontrivial V] (conn : G.Connected) [DecidableRel G.lineGraph.Adj] :
    (∏ v, (G.degree v : ℝ) * G.degree v) * (numSpanningTrees G.lineGraph : ℝ) =
      (∏ e : G.edgeSet, endLoad (fun v => G.degree v) e.val) *
        ∑ᶠ T : {T : G.Subgraph // IsSpanningTree T},
          ∏ᶠ e ∈ T.val.edgeSet, seriesWeight (fun v => G.degree v) e := by
  classical
  have pos (i : V) := conn.preconnected.degree_pos_of_nontrivial i
  obtain ⟨r⟩ := conn.nonempty
  obtain ⟨v, edge⟩ := (G.degree_pos_iff_exists_adj r).mp (pos r)
  have core := weighted_line_tree_identity G ⟨s(r, v), edge⟩ (fun i => (pos i).ne')
    (fun v => (G.degree v : ℝ)) (fun i => Nat.cast_pos.mpr (pos i))
  have one (e : Sym2 G.edgeSet) (he : e ∈ G.lineGraph.edgeSet) :
      sharedWeight G (fun v => G.degree v) e = 1 := by
    induction e using Sym2.ind with | mk a b => exact common_one G he
  rwa [unit_tree_sum _ _ one] at core

private noncomputable abbrev endProd (h : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => h u * h v, fun _ _ => mul_comm ..⟩

omit [DecidableEq V] in
private lemma product_ends (h : V → ℝ) :
    (∏ e : G.edgeSet, endProd h e.val) = ∏ v, h v ^ G.degree v := by
  classical
  have ends (e : G.edgeSet) : endProd h e.val = ∏ v, if v ∈ e.val then h v else 1 := by
    obtain ⟨⟨u, v⟩, he⟩ := e; change h u * h v = ∏ i, if i ∈ s(u, v) then h i else 1
    rw [← Finset.prod_filter]
    have pair : univ.filter (fun x => x ∈ s(u, v)) = {u, v} := by ext; simp [Sym2.mem_iff]
    rw [pair, Finset.prod_pair (show G.Adj u v from he).ne]
  simp_rw [ends]; rw [Finset.prod_comm]; apply prod_congr rfl; intro v _
  rw [← Finset.prod_filter, Finset.prod_const, inc_card G v]

omit [DecidableEq V] in
private lemma trees_to_cotrees (h : V → ℝ) (hp : ∀ v, 0 < h v) :
    (∏ e : G.edgeSet, endLoad h e.val) *
      (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.val.edgeSet, seriesWeight h e) =
    (∏ v, h v ^ G.degree v) *
      (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ G.edgeSet \ T.val.edgeSet,
        endLoad (fun v => (h v)⁻¹) e) := by
  classical
  let _ := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  rw [← product_ends G h, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl; intro T _
  let B := (Set.toFinite T.val.edgeSet).toFinset
  have sub : B ⊆ G.edgeFinset := fun e he =>
    mem_edgeFinset.mpr (T.val.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he))
  have comp : (Set.toFinite (G.edgeSet \ T.val.edgeSet)).toFinset = G.edgeFinset \ B := by
    ext; simp [B]
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _),
    finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _), comp,
    ← Finset.prod_subtype G.edgeFinset (fun _ => mem_edgeFinset) (endLoad h),
    ← Finset.prod_subtype G.edgeFinset (fun _ => mem_edgeFinset) (endProd h)]
  change (∏ e ∈ G.edgeFinset, _) * (∏ e ∈ B, _) = (∏ e ∈ G.edgeFinset, _) * _
  rw [← Finset.prod_sdiff sub (f := endLoad h), ← Finset.prod_sdiff sub (f := endProd h)]
  have t (e : Sym2 V) : endLoad h e * seriesWeight h e = endProd h e := by
    induction e using Sym2.ind with | mk u v =>
      change (h u + h v) * (h u * h v / (h u + h v)) = h u * h v
      field_simp [(add_pos (hp u) (hp v)).ne']
  have nt (e : Sym2 V) : endProd h e * endLoad (fun v => (h v)⁻¹) e = endLoad h e := by
    induction e using Sym2.ind with | mk u v =>
      change h u * h v * ((h u)⁻¹ + (h v)⁻¹) = h u + h v
      field_simp [(hp u).ne', (hp v).ne']; ring
  have prod_t := Finset.prod_congr (rfl : B = B) (fun e _ => t e)
  have prod_n := Finset.prod_congr (rfl : G.edgeFinset \ B = _) (fun e _ => nt e)
  rw [Finset.prod_mul_distrib] at prod_t prod_n
  rw [mul_assoc, prod_t, ← prod_n]; ring

omit [DecidableEq V] in
/-- **Dong–Yan spanning-tree formula for the line graph.** For a connected finite simple
graph with at least two vertices, the number of spanning trees of $L(G)$ is the sum over
spanning trees $T$ of the original graph of $\prod_{uv\notin T}(1/d_u+1/d_v)$ (over edges
of $G$), times $\prod_v d_v^{d_v-2}$. Negative exponents at leaves are integer exponents.

Sources:
- F. Dong and W. Yan, *Expression for the Number of Spanning Trees of Line Graphs of Arbitrary
  Connected Graphs*, [Theorem 1.1, (1.4), p. 2](https://arxiv.org/pdf/1507.08022v3#page=2); its
  $r=0$ case is [(1.5), p. 3](https://arxiv.org/pdf/1507.08022v3#page=3). The source allows loopless
  multigraphs and subdivisions; the formula here is for an unsubdivided simple graph.
- Gong and Jin,
  [*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
  JGT 88 (2018), 294–301, for the equivalent electrical expression; see
  [arXiv:1507.06389v1, Theorem 3.1, (11) and (13)–(15), pp. 4–5](https://arxiv.org/pdf/1507.06389v1#page=4).
  Factoring the endpoint products yields the stated complementary-edge form. -/
public theorem lineGraph_spanningTrees [Nontrivial V] (conn : G.Connected)
    [DecidableRel G.lineGraph.Adj] :
    (numSpanningTrees G.lineGraph : ℝ) = (∏ v, (G.degree v : ℝ) ^ ((G.degree v : ℤ) - 2)) *
      (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ G.edgeSet \ T.val.edgeSet,
        endLoad (fun v => (G.degree v : ℝ)⁻¹) e) := by
  classical
  let d (v : V) := (G.degree v : ℝ)
  have hp (v : V) : 0 < d v := by
    dsimp [d]; exact_mod_cast conn.preconnected.degree_pos_of_nontrivial v
  have core := degree_identity G conn
  rw [trees_to_cotrees G d hp] at core
  have factor : (∏ v, d v * d v) * (∏ v, d v ^ ((G.degree v : ℤ) - 2)) = ∏ v, d v ^ G.degree v := by
    rw [← Finset.prod_mul_distrib]; apply prod_congr rfl; intro i _
    rw [zpow_sub₀ (hp i).ne']; simp [sq]; field_simp [(hp i).ne']
  apply mul_left_cancel₀ (a := ∏ v, d v * d v)
    (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hp i).ne' (hp i).ne')
  rw [← mul_assoc, factor]; exact core

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma tree_edges [Finite V] (T : {T : G.Subgraph // IsSpanningTree T}) :
    T.val.edgeSet.ncard + 1 = Nat.card V := by
  have tr := ((T.val.spanningCoeEquivCoeOfSpanning T.prop.1).isTree_iff).mpr T.prop.2
  simpa only [Subgraph.edgeSet_spanningCoe, Nat.card_coe_set_eq] using tr.ncard_edgeSet_add_one

omit [DecidableEq V] in
private lemma const_tree_sum (k : ℝ) :
    (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ _ ∈ T.val.edgeSet, k) =
      (numSpanningTrees G : ℝ) * k ^ (Nat.card V - 1) := by
  classical
  let _ := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  rw [finsum_eq_sum_of_fintype]
  have each (T : {T : G.Subgraph // IsSpanningTree T}) :
      (∏ᶠ _ ∈ T.val.edgeSet, k) = k ^ (Nat.card V - 1) := by
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _), Finset.prod_const]
    congr 1; rw [← Set.ncard_eq_toFinset_card]; have eq := tree_edges G T; omega
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [numSpanningTrees, Nat.card_eq_fintype_card]

omit [DecidableEq V] in
/-- **Regular-graph line-tree count, without division.** If $G$ is a connected $k$-regular
simple graph on $n\ge2$ vertices and $m$ edges, then
$k^{n+1}\tau(L(G))=2^{m+1-n}k^m\tau(G)$. This is an equality of natural numbers and
also covers degree one and cycles, without truncating a negative exponent on $k$.

Source: Dong and Yan, [§1, (1.1), p. 2](https://arxiv.org/pdf/1507.08022v3#page=2),
crediting Vahovskii, then Kelmans, and Cvetković, Doob and Sachs for the regular formula.
The identity is written here after clearing the denominator. -/
public theorem regular_lineGraph_count [Nontrivial V] [DecidableRel G.lineGraph.Adj]
    (conn : G.Connected) {k : ℕ} (reg : G.IsRegularOfDegree k) :
    k ^ (Nat.card V + 1) * numSpanningTrees G.lineGraph =
      2 ^ (Nat.card G.edgeSet + 1 - Nat.card V) * k ^ Nat.card G.edgeSet * numSpanningTrees G := by
  classical
  obtain ⟨u⟩ := conn.nonempty
  have pos : 0 < k := reg u ▸ conn.preconnected.degree_pos_of_nontrivial u
  have kr : (k : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have core := degree_identity G conn
  simp_rw [show ∀ i, G.degree i = k from reg] at core
  have loads (e : G.edgeSet) : endLoad (fun _ : V => (k : ℝ)) e.val = 2 * k := by
    obtain ⟨⟨_, _⟩, _⟩ := e; change (k : ℝ) + k = _; ring
  have series : seriesWeight (fun _ : V => (k : ℝ)) = fun _ => (k : ℝ)/2 := by
    funext p; induction p using Sym2.ind with | mk a b =>
      change (k : ℝ) * k / (k + k) = k / 2; have kp : (0 : ℝ) < k := by exact_mod_cast pos
      field_simp [(by positivity : (k : ℝ) + k ≠ 0)]; ring
  rw [series, const_tree_sum] at core
  simp only [loads] at core
  simp only [prod_const, card_univ, ← Nat.card_eq_fintype_card] at core
  let n := Nat.card V; let m := Nat.card G.edgeSet; let q := m+1-n; let p := n-1
  have hn : n = p + 1 := by have := Nat.card_pos (α := V); dsimp [p, n]; omega
  have hm : m = q + p := by
    have := conn.card_vert_le_card_edgeSet_add_one; dsimp [n, m, p, q] at *; omega
  change ((k : ℝ) * k) ^ n * (numSpanningTrees G.lineGraph : ℝ) =
    (2*k) ^ m * ((numSpanningTrees G : ℝ) * ((k : ℝ)/2)^p) at core
  suffices goal : (k : ℝ) ^ (n+1) * numSpanningTrees G.lineGraph =
      (2 : ℝ)^q * (k : ℝ)^m * numSpanningTrees G by exact_mod_cast goal
  rw [hn, hm] at core ⊢
  simp only [mul_pow, pow_add, pow_one, div_pow] at core ⊢
  field_simp at core
  linear_combination (k : ℝ)^p * core

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma tree_full (tr : G.IsTree) (T : {T : G.Subgraph // IsSpanningTree T}) :
    T.val.edgeSet = G.edgeSet := by
  have ht := ((T.val.spanningCoeEquivCoeOfSpanning T.prop.1).isTree_iff).mpr T.prop.2
  have eq := le_antisymm T.val.spanningCoe_le
    ((isTree_iff_minimal_connected.mp tr).2 ht.connected T.val.spanningCoe_le)
  rw [← Subgraph.edgeSet_spanningCoe, eq]

omit [DecidableEq V] in
private lemma num_tree (tr : G.IsTree) : numSpanningTrees G = 1 := by
  rw [numSpanningTrees_eq_card_trees]; let _ : Unique {H : SimpleGraph V // H ≤ G ∧ H.IsTree} := {
    default := ⟨G, le_rfl, tr⟩
    uniq := fun H => Subtype.ext (le_antisymm H.prop.1
      ((isTree_iff_minimal_connected.mp tr).2 H.prop.2.connected H.prop.1)) }
  exact Nat.card_unique

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma tree_cotree_sum [Finite V] (tr : G.IsTree) (c : Sym2 V → ℝ) :
    (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ G.edgeSet \ T.val.edgeSet, c e) = 1 := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  have ct (T : {T : G.Subgraph // IsSpanningTree T}) :
      (∏ᶠ e ∈ G.edgeSet \ T.val.edgeSet, c e) = 1 := by rw [tree_full G tr T]; simp
  have card : Fintype.card {T : G.Subgraph // IsSpanningTree T} = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact num_tree G tr
  rw [finsum_eq_sum_of_fintype]; simp only [ct, sum_const, card_univ, card, one_nsmul]

omit [DecidableEq V] in
/-- **Line graph of a tree: a product of local Cayley factors.** A finite tree on at least
two vertices has a line graph with exactly $\prod_v d_v^{d_v-2}$ spanning trees. In this
natural-number version a leaf contributes $1^0=1$; the one-edge case is included.

Source: Dong and Yan, [§1, (1.5), p. 3](https://arxiv.org/pdf/1507.08022v3#page=3),
specialized to a tree, whose unique spanning tree has empty edge complement. -/
public theorem tree_lineGraph_count [Nontrivial V] [DecidableRel G.lineGraph.Adj] (tr : G.IsTree) :
    numSpanningTrees G.lineGraph = ∏ v, G.degree v ^ (G.degree v - 2) := by
  classical
  have core := lineGraph_spanningTrees G tr.connected
  rw [tree_cotree_sum G tr, mul_one] at core
  have each (v : V) : (G.degree v : ℝ) ^ ((G.degree v : ℤ) - 2) =
      (G.degree v : ℝ) ^ (G.degree v - 2) := by
    have pos := tr.connected.preconnected.degree_pos_of_nontrivial v
    by_cases h : 2 ≤ G.degree v
    · rw [← zpow_natCast, Nat.cast_sub h]; norm_num
    · have eq : G.degree v = 1 := by omega
      simp [eq]
  simp_rw [each] at core; exact_mod_cast core

/-- **One vertex-sized determinant for the line-graph tree count.** For a finite connected
simple graph with at least two vertices, delete any vertex $r$ from the original weighted
Laplacian with edge conductance $d_u d_v/(d_u+d_v)$. Its determinant times the product of
$d_u+d_v$ over edges is the line-graph tree count times the product of the squared degrees.
This uses a determinant of order $|V|-1$, without enumerating trees of either graph.

Sources:
- Gong and Jin,
  [*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
  JGT 88 (2018), 294–301, for the electrical tree sum on the original graph with conductance
  $d_ud_v/(d_u+d_v)$ and the two prefactors; see
  [arXiv:1507.06389v1, Theorem 3.1, (11) and (13)–(15), pp. 4–5](https://arxiv.org/pdf/1507.06389v1#page=4).
- Dong and Yan, [Theorem 1.1, (1.4)–(1.5), pp. 2–3](https://arxiv.org/pdf/1507.08022v3#page=3), for
  the complementary-edge count. Applying the weighted matrix-tree theorem to the original tree sum
  gives the displayed determinant of order $|V|-1$. -/
public theorem lineGraph_tree_cofactor [Nontrivial V] [DecidableRel G.lineGraph.Adj]
    (conn : G.Connected) (r : V) :
    (∏ v, (G.degree v : ℝ)^2) * (numSpanningTrees G.lineGraph : ℝ) =
      (∏ e : G.edgeSet, endLoad (fun v => G.degree v) e.val) *
        (Matrix.of fun (i j : {v : V // v ≠ r}) =>
          if i.val = j.val then ∑ k ∈ G.neighborFinset i.val,
            seriesWeight (fun v => G.degree v) s(i.val, k)
          else if G.Adj i.val j.val then -seriesWeight (fun v => G.degree v) s(i.val, j.val)
          else 0).det := by
  classical
  have core := degree_identity G conn
  rw [weighted_matrix_tree G _ r] at core
  simp only [sq]; refine core.trans ?_; congr 2; ext i j
  exact EndpointMapMultigraph.laplacian_dart_apply G _ i.val j.val

/-- **Weighted line graph of a tree with independent vertex loads.** Give each vertex
$v$ of a finite nontrivial tree a positive load $h_v$. Give a line edge meeting at $v$
weight $h_v/d_v$. Then its spanning-tree weight sum multiplied by $\prod_v d_v h_v$
is exactly $\prod_v h_v^{d_v}$. Thus the distribution of shared-vertex factors is a
single monomial, rather than an arbitrary homogeneous polynomial.

Sources:
- Gong and Jin,
  [*A simple formula for the number of spanning trees of line graphs*](https://doi.org/10.1002/jgt.22212),
  JGT 88 (2018), 294–301, for the series and mesh–star tree-weight rules ([arXiv:1507.06389v1, §2,
  (9)–(10), p. 4](https://arxiv.org/pdf/1507.06389v1#page=4)).
- Dong and Yan, [Theorem 1.1, (1.4)–(1.5), pp. 2–3](https://arxiv.org/pdf/1507.08022v3#page=3), for
  the unweighted count. The arbitrary positive-load monomial on a tree is deduced here since the
  original tree has no complementary edges. -/
public theorem weighted_tree_lineGraph [Nontrivial V] (tr : G.IsTree) (h : V → ℝ)
    (hp : ∀ v, 0 < h v) :
    (∏ v, (G.degree v : ℝ) * h v) *
      (∑ᶠ T : {T : G.lineGraph.Subgraph // IsSpanningTree T},
        ∏ᶠ e ∈ T.val.edgeSet, sharedWeight G h e) = ∏ v, h v ^ G.degree v := by
  classical
  obtain ⟨r⟩ := tr.connected.nonempty
  have pos (i : V) := tr.connected.preconnected.degree_pos_of_nontrivial i
  obtain ⟨v, edge⟩ := (G.degree_pos_iff_exists_adj r).mp (pos r)
  have core := weighted_line_tree_identity G ⟨s(r, v), edge⟩ (fun i => (pos i).ne') h hp
  rw [trees_to_cotrees G h hp] at core
  rwa [tree_cotree_sum G tr, mul_one] at core

end SimpleGraph.LineTree
