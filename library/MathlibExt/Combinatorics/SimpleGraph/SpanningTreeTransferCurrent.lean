/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.KirchhoffEffectiveResistance
public import MathlibExt.Combinatorics.EndpointMapMultigraph.DartLaplacian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# Transfer currents in the weighted spanning-tree measure

Perturb conductances on a specified list of distinct edges. In the reduced Laplacian the
perturbation factors through the edge-indexed incidence matrix. The rectangular determinant
lemma turns the weighted matrix-tree identity into a generating function for edge events.
-/

namespace SimpleGraph

open Matrix Finset EndpointMapMultigraph
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
open MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted

variable {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype ι] [DecidableEq ι]

private abbrev incidence (d : G.Dart) (v : V) : ℝ :=
  orientedIncidence (fun t : G.Dart => t.fst) (fun t => t.snd) v d

private noncomputable abbrev ground (c : Sym2 V → ℝ) (o : V) :=
  (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => c d.edge / 2)).submatrix
    (fun v : {v : V // v ≠ o} => v.val) (fun v : {v : V // v ≠ o} => v.val)

private abbrev cols (o : V) (e : ι → G.Dart) : Matrix {v : V // v ≠ o} ι ℝ :=
  fun v i => incidence G (e i) v.val

/-- **Transfer-current matrix on marked edges.** In a finite simple network with conductances
$c$, choose a ground vertex and edge orientations. Let $A$ be the Laplacian with the ground
row and column removed and $B$ the restricted signed incidence columns of the marked edges.
The transfer matrix is $B^{\mathsf T}A^{-1}B\operatorname{diag}(c_e)$; for a connected network
with positive conductances its $(i,j)$ entry is the transfer current from edge $i$ to edge $j$.

Source: A. Kassel and W. Wu, *Transfer current and pattern fields in spanning trees*,
[§1, p. 2](https://arxiv.org/pdf/1312.2946v2#page=2), for the Green-function formula with the
conductance of the second edge. Here the Green operator is grounded at one vertex. -/
@[expose] public noncomputable def transferCurrentMatrix (c : Sym2 V → ℝ) (o : V)
    (e : ι → G.Dart) : Matrix ι ι ℝ :=
  let A := (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
    (fun d => c d.edge / 2)).submatrix (fun v : {v : V // v ≠ o} => v.val)
      (fun v : {v : V // v ≠ o} => v.val)
  let B : Matrix {v : V // v ≠ o} ι ℝ := fun v i =>
    orientedIncidence (fun t : G.Dart => t.fst) (fun t => t.snd) v.val (e i)
  Bᵀ * A⁻¹ * (B * diagonal (fun i => c (e i).edge))

private abbrev Tree := {T : G.Subgraph // IsSpanningTree T}
private noncomputable abbrev wt (c : Sym2 V → ℝ) (T : Tree G) : ℝ := ∏ᶠ f ∈ T.val.edgeSet, c f
private noncomputable abbrev Z (c : Sym2 V → ℝ) : ℝ := ∑ᶠ T : Tree G, wt G c T

open Classical in
/-- **Weighted spanning-tree event probability.** For a finite connected simple graph with
positive edge conductances, sum the products of conductances of trees satisfying the event
and divide by the corresponding sum over all spanning trees.

Source: A. Kassel and W. Wu, *Transfer current and pattern fields in spanning trees*,
[§4.1, p. 12](https://arxiv.org/pdf/1312.2946v2#page=12), for the weighted spanning-tree law.
The quotient is intended as a probability only under these hypotheses. -/
@[expose] public noncomputable def spanningTreeEventProb (c : Sym2 V → ℝ)
    (event : G.Subgraph → Prop) : ℝ :=
  (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T},
    if event T.val then ∏ᶠ f ∈ T.val.edgeSet, c f else 0) /
    (∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ f ∈ T.val.edgeSet, c f)

private lemma det_pos (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) : 0 < (ground G c o).det := by
  classical
  rw [← weighted_matrix_tree G c o]
  let := Fintype.ofFinite (Tree G)
  obtain ⟨H, le, tr⟩ := hg.exists_isTree_le
  let T := (spanningTreeSubgraphEquiv G).symm ⟨H, le, tr⟩
  rw [finsum_eq_sum_of_fintype]; apply sum_pos _ ⟨T, mem_univ _⟩
  intro S _; rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite S.val.edgeSet)]
  exact prod_pos fun f hf => hc f (S.val.edgeSet_subset (S.val.edgeSet.toFinite.mem_toFinset.mp hf))

-- Opposite darts have opposite incidence columns, hence identical rank-one matrices.
private lemma dart_pair (d : G.Dart) (u v : V) (k : ℝ) :
    (∑ t : G.Dart, (if t.edge = d.edge then k else 0) / 2 * incidence G t u * incidence G t v) =
      k * incidence G d u * incidence G d v := by
  classical
  rw [← sum_subset (subset_univ ({d, d.symm} : Finset G.Dart))]
  · rw [sum_pair d.symm_ne.symm]
    have rev (x) : incidence G d.symm x = -incidence G d x := by
      exact (neg_sub _ _).symm
    rw [rev, rev, d.edge_symm]; simp; ring
  · intro t _ out; have ne : t.edge ≠ d.edge := by simpa [dart_edge_eq_iff] using out
    simp [ne]

private abbrev tweaked (c : Sym2 V → ℝ) (e : ι → G.Dart) (r : ι → ℝ) (f : Sym2 V) :=
  c f + ∑ i, if f = (e i).edge then r i * c (e i).edge else 0

private lemma ground_tweaked (o : V) (c : Sym2 V → ℝ) (e : ι → G.Dart) (r : ι → ℝ) :
    ground G (tweaked G c e r) o = ground G c o + (cols G o e * diagonal (fun i => c (e i).edge)) *
      (diagonal r * (cols G o e)ᵀ) := by
  classical
  ext u v
  simp only [ground, submatrix_apply, laplacian_apply, tweaked, add_mul, sum_add_distrib,
    div_eq_mul_inv, sum_mul, Matrix.add_apply, Matrix.mul_apply,
    transpose_apply, cols]
  congr 1
  rw [sum_comm]; apply sum_congr rfl; intro i _
  convert dart_pair G (e i) u.val v.val (r i * c (e i).edge) using 1
  · apply sum_congr rfl; intro t _
    by_cases h : t.edge = (e i).edge <;> simp [h, incidence]; ring_nf; simp
  · simp [diagonal]; ring

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq ι] in
open Classical in
private lemma per_tree [Finite V] (c : Sym2 V → ℝ) (e : ι → G.Dart)
    (distinct : Function.Injective fun i => (e i).edge) (r : ι → ℝ) (T : Tree G) :
    wt G (tweaked G c e r) T =
      wt G c T * ∏ i, if (e i).edge ∈ T.val.edgeSet then 1 + r i else 1 := by
  classical
  have formula (f) : tweaked G c e r f = c f * ∏ i, if f = (e i).edge then 1 + r i else 1 := by
    by_cases ex : ∃ i, f = (e i).edge
    · obtain ⟨i, rfl⟩ := ex
      have eq (j) : (e i).edge = (e j).edge ↔ j = i := distinct.eq_iff.trans eq_comm
      simp [tweaked, eq]; ring
    · push Not at ex; simp [tweaked, ex]
  simp only [wt, finprod_mem_eq_finite_toFinset_prod _ T.val.edgeSet.toFinite, formula,
    prod_mul_distrib]
  congr 1
  rw [prod_comm]; apply prod_congr rfl; intro i _; simp

open Classical in
private lemma biased_det (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) (e : ι → G.Dart)
    (distinct : Function.Injective fun i => (e i).edge) (r : ι → ℝ) :
    (∑ᶠ T : Tree G, wt G c T * ∏ i, if (e i).edge ∈ T.val.edgeSet then 1 + r i else 1) =
      Z G c * (1 + diagonal r * transferCurrentMatrix G c o e).det := by
  classical
  have eq := weighted_matrix_tree G (tweaked G c e r) o
  change Z G (tweaked G c e r) = (ground G (tweaked G c e r) o).det at eq
  rw [ground_tweaked, det_add_mul _ _ (isUnit_iff_ne_zero.mpr (det_pos G o c hg hc).ne')] at eq
  calc
    _ = Z G (tweaked G c e r) := finsum_congr fun T => (per_tree G c e distinct r T).symm
    _ = _ := by rw [eq, show Z G c = (ground G c o).det from weighted_matrix_tree G c o]
                simp only [transferCurrentMatrix, ground, Matrix.mul_assoc]

open Classical in
private noncomputable abbrev marked (c : Sym2 V → ℝ) (e : ι → G.Dart) (a b : ι → ℝ) : ℝ :=
  ∑ᶠ T : Tree G, wt G c T * ∏ i, if (e i).edge ∈ T.val.edgeSet then a i else b i

private lemma marked_ne_zero (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) (e : ι → G.Dart)
    (distinct : Function.Injective fun i => (e i).edge) (a b : ι → ℝ) (nz : ∀ i, b i ≠ 0) :
    marked G c e a b =
      Z G c * (diagonal b + diagonal (a - b) * transferCurrentMatrix G c o e).det := by
  classical
  -- Scale the tree weights; the diagonal factors b recover both markers from their ratio.
  let r (i : ι) := a i / b i - 1
  let K := transferCurrentMatrix G c o e
  have scalar (i) : r i * b i = a i - b i := by
    dsimp [r]; rw [sub_mul, div_mul_cancel₀ _ (nz i), one_mul]
  have matrix : diagonal b * (1 + diagonal r * K) = diagonal b + diagonal (a - b) * K := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    have vec : (fun i => b i * r i) = a - b := funext fun i => (mul_comm ..).trans (scalar i)
    rw [vec]
  have lemmaT (T : Tree G) : (wt G c T * ∏ i, if (e i).edge ∈ T.val.edgeSet then a i else b i) =
      (∏ i, b i) * (wt G c T * ∏ i, if (e i).edge ∈ T.val.edgeSet then 1 + r i else 1) := by
    rw [mul_left_comm, ← prod_mul_distrib]; congr 1; apply prod_congr rfl; intro i _
    by_cases present : (e i).edge ∈ T.val.edgeSet
    · simp [present, r, mul_comm (b i), nz]
    · simp [present]
  let := Fintype.ofFinite (Tree G)
  rw [marked, finsum_eq_sum_of_fintype]; simp_rw [lemmaT]
  rw [← mul_sum, ← finsum_eq_sum_of_fintype,
    biased_det G o c hg hc e distinct r, ← matrix, Matrix.det_mul, det_diagonal]; ring

private lemma marked_all (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) (e : ι → G.Dart)
    (distinct : Function.Injective fun i => (e i).edge) (a b : ι → ℝ) (nonneg : ∀ i, 0 ≤ b i) :
    marked G c e a b =
      Z G c * (diagonal b + diagonal (a - b) * transferCurrentMatrix G c o e).det := by
  classical
  let := Fintype.ofFinite (Tree G)
  -- At zero an absent-edge marker may vanish. Shift every such marker by z>0 and extend
  -- the determinant identity to z=0 by continuity of both finite expressions.
  let B (z : ℝ) (i : ι) := b i + z
  let L (z : ℝ) := marked G c e a (B z)
  let R (z : ℝ) := Z G c * (diagonal (B z) + diagonal (a - B z) * transferCurrentMatrix G c o e).det
  have lcont : Continuous L := by
    simp only [L, marked, finsum_eq_sum_of_fintype]
    apply continuous_finsetSum; intro T _; apply Continuous.const_mul; apply continuous_finsetProd
    intro i _; by_cases h : (e i).edge ∈ T.val.edgeSet
    · simp only [h, ite_true]; exact continuous_const
    · simp only [h, ite_false, B]; fun_prop
  have rcont : Continuous R := by
    apply Continuous.const_mul; apply Continuous.matrix_det; apply continuous_matrix
    intro i j; simp only [Matrix.add_apply, Matrix.diagonal_mul, Pi.sub_apply, diagonal_apply, B]
    split_ifs <;> fun_prop
  have agree : Set.EqOn L R (Set.Ioi 0) := fun z hz =>
    marked_ne_zero G o c hg hc e distinct a (B z)
      (fun i => (add_pos_of_nonneg_of_pos (nonneg i) hz).ne')
  have boundary := agree.closure lcont rcont
    (show (0 : ℝ) ∈ closure (Set.Ioi 0) by simp [closure_Ioi])
  simpa [L, R, B] using boundary

open Classical in
/-- **Transfer-current determinant for joint edge inclusion.** Draw a spanning tree of a
finite connected simple graph with probability proportional to the product of its positive
edge conductances. For any family of distinct undirected edges, the probability that every
one belongs to the tree equals the determinant of their transfer-current matrix. The edges
may share vertices; choose any orientation for each and any vertex as ground.

Source: A. Kassel and W. Wu, *Transfer current and pattern fields in spanning trees*,
[§4.1, p. 12](https://arxiv.org/pdf/1312.2946v2#page=12), for the Burton–Pemantle transfer-current
theorem for distinct edges of a finite connected weighted graph. -/
public theorem spanningTree_all_edges_div (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) (e : ι → G.Dart)
    (distinct : Function.Injective fun i => (e i).edge) :
    G.spanningTreeEventProb c (fun T => ∀ i, (e i).edge ∈ T.edgeSet) =
      (transferCurrentMatrix G c o e).det := by
  classical
  unfold spanningTreeEventProb
  have id := marked_all G o c hg hc e distinct (fun _ => 1) (fun _ => 0) (fun _ => le_rfl)
  have lhs (T : Tree G) : (wt G c T * ∏ i, if (e i).edge ∈ T.val.edgeSet then (1 : ℝ) else 0) =
      @ite ℝ (∀ i, (e i).edge ∈ T.val.edgeSet) (Classical.propDecidable _) (wt G c T) 0 := by
    by_cases all : ∀ i, (e i).edge ∈ T.val.edgeSet
    · simp [all]
    · obtain ⟨i, miss⟩ := not_forall.mp all
      rw [ite_eq_right all, prod_eq_zero (mem_univ i) (ite_eq_right miss), mul_zero]
  simp only [marked, lhs] at id
  have mat : (diagonal (fun _ : ι => 0) + diagonal ((fun _ => (1 : ℝ)) - fun _ => 0) *
      transferCurrentMatrix G c o e) = transferCurrentMatrix G c o e := by
    simp [show ((fun _ : ι => (1 : ℝ)) - fun _ => 0) = 1 by ext; simp]
  have part : Z G c = (ground G c o).det := weighted_matrix_tree G c o
  have pos : 0 < Z G c := by rw [part]; exact det_pos G o c hg hc
  rw [div_eq_iff pos.ne']; simpa only [mat, mul_comm (Z G c)] using id

open Classical in
/-- **A mixed presence-and-absence pattern in a spanning tree.** For distinct marked edges
of a finite connected simple graph with positive conductances, prescribe which marked edges
are present in the weighted random spanning tree. The probability of that exact pattern is
the determinant with rows from the transfer matrix $K$ for present edges and from $I-K$
for absent edges. Unmarked edges are unrestricted.

Source: A. Kassel and W. Wu, *Transfer current and pattern fields in spanning trees*,
[§4.1, p. 12](https://arxiv.org/pdf/1312.2946v2#page=12), for the joint inclusion determinants,
and [§5.2, eq. (6), p. 19](https://arxiv.org/pdf/1312.2946v2#page=19) with
[§5.6, p. 26](https://arxiv.org/pdf/1312.2946v2#page=26), for the determinant of a pattern of
present and absent edges, which takes rows of $K-I$ for the absent edges. The form with rows of
$I-K$, which changes the determinant by the sign $(-1)^{a}$ for $a$ absent edges, is derived
here. -/
public theorem spanningTree_pattern_div (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) (e : ι → G.Dart)
    (distinct : Function.Injective fun i => (e i).edge) (required : Finset ι) :
    let K := G.transferCurrentMatrix c o e
    G.spanningTreeEventProb c (fun T => ∀ i, (e i).edge ∈ T.edgeSet ↔ i ∈ required) =
      (Matrix.of fun i j => if i ∈ required then K i j else (1 - K) i j).det := by
  classical
  intro K
  let a (i : ι) : ℝ := if i ∈ required then 1 else 0
  let b (i : ι) : ℝ := if i ∈ required then 0 else 1
  have id := marked_all G o c hg hc e distinct a b
    (fun i => by by_cases h : i ∈ required <;> simp [b, h])
  have per (T : Tree G) : (wt G c T * ∏ i, if (e i).edge ∈ T.val.edgeSet then a i else b i) =
      @ite ℝ (∀ i, (e i).edge ∈ T.val.edgeSet ↔ i ∈ required)
        (Classical.propDecidable _) (wt G c T) 0 := by
    have step (i) : (if (e i).edge ∈ T.val.edgeSet then a i else b i) =
        if (e i).edge ∈ T.val.edgeSet ↔ i ∈ required then 1 else 0 := by
      by_cases h : (e i).edge ∈ T.val.edgeSet <;> by_cases k : i ∈ required <;> simp [a, b, h, k]
    simp_rw [step]; by_cases all : ∀ i, (e i).edge ∈ T.val.edgeSet ↔ i ∈ required
    · simp [all]
    · obtain ⟨i, miss⟩ := not_forall.mp all
      rw [ite_eq_right all, prod_eq_zero (mem_univ i) (ite_eq_right miss), mul_zero]
  have mat : diagonal b + diagonal (a - b) * K = Matrix.of (fun i j =>
      if i ∈ required then K i j else (1 - K) i j) := by
    ext i j; by_cases hi : i ∈ required <;> by_cases hij : i = j <;>
      simp_all [Matrix.diagonal_mul, a, b, sub_eq_add_neg]
  have part : Z G c = (ground G c o).det := weighted_matrix_tree G c o
  have nz : Z G c ≠ 0 := by rw [part]; exact (det_pos G o c hg hc).ne'
  unfold spanningTreeEventProb; rw [div_eq_iff nz]
  change marked G c e a b = Z G c * (diagonal b + diagonal (a - b) * K).det at id
  simpa only [marked, per, mat, mul_comm (Z G c)] using id

private lemma entry (c : Sym2 V → ℝ) (o : V) (e : ι → G.Dart) (i j : ι) :
    G.transferCurrentMatrix c o e i j = (∑ v, (∑ u, incidence G (e i) u.val *
      (ground G c o)⁻¹ u v) * incidence G (e j) v.val) * c (e j).edge := by
  change ((cols G o e)ᵀ * (ground G c o)⁻¹ *
    (cols G o e * diagonal (fun k => c (e k).edge))) i j = _
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal]; rfl

private lemma marginal (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) (e : ι → G.Dart) (i : ι) :
    G.spanningTreeEventProb c (fun T => (e i).edge ∈ T.edgeSet) =
      G.transferCurrentMatrix c o e i i := by
  let f := fun _ : Fin 1 => e i
  have one := spanningTree_all_edges_div G o c hg hc f (fun _ _ _ => Subsingleton.elim ..)
  simpa only [f, Fin.forall_fin_one, Matrix.det_fin_one, entry] using one

/-- **Negative correlation of two weighted spanning-tree edges.** For two distinct marked
edges of a finite connected simple graph with positive conductances, the probability of
including both is at most the product of the two marginal probabilities. Equality holds
exactly when the transfer current between the oriented edges is zero.

Sources:
- A. Kassel and W. Wu, *Transfer current and pattern fields in spanning trees*,
  [§1, p. 2 and §4.1, p. 12](https://arxiv.org/pdf/1312.2946v2#page=12), for weighted reciprocity
  and the joint inclusion determinant. With $k=2$, the proof of Theorem 2 there gives the
  covariance identity $\mathrm{Cov}(e_1,e_2)=-T(e_1,e_2)\,T(e_2,e_1)$, which
  [§5.2, p. 20](https://arxiv.org/pdf/1312.2946v2#page=20) also states. The weighted inequality and
  its equality criterion follow from that identity and reciprocity.
- A. Abdi and N. Olver, *MA431 Spectral Graph Theory*, [Lecture 7, §13, p. 1](https://ahmadabdi.com/ma431/Lecture_7.pdf),
  for the two-edge inequality for uniform spanning trees. -/
public theorem spanningTree_two_edges_neg_corr (o : V) (c : Sym2 V → ℝ) (hg : G.Connected)
    (hc : ∀ f ∈ G.edgeSet, 0 < c f) (e : Fin 2 → G.Dart)
    (distinct : Function.Injective fun i => (e i).edge) :
    let p := fun i => G.spanningTreeEventProb c (fun T => (e i).edge ∈ T.edgeSet)
    let both := G.spanningTreeEventProb c (fun T => ∀ i, (e i).edge ∈ T.edgeSet)
    both ≤ p 0 * p 1 ∧ (both = p 0 * p 1 ↔ G.transferCurrentMatrix c o e 0 1 = 0) := by
  dsimp only
  rw [spanningTree_all_edges_div G o c hg hc e distinct, marginal G o c hg hc e 0,
    marginal G o c hg hc e 1, Matrix.det_fin_two]
  let A := ground G c o
  let B := cols G o e
  let H := Bᵀ * A⁻¹ * B
  have sym : A.IsSymm := (show Matrix.IsSymm (laplacian (fun t : G.Dart => t.fst)
    (fun t => t.snd) (fun t => c t.edge / 2)) from laplacian_transpose ..).submatrix _
  have symH : Hᵀ = H := by
    simp only [H, Matrix.transpose_mul, transpose_transpose, sym.inv.eq, Matrix.mul_assoc]
  have entries (i j) : G.transferCurrentMatrix c o e i j = H i j * c (e j).edge := by
    change (Bᵀ * A⁻¹ * (B * diagonal (fun k => c (e k).edge))) i j = _
    rw [← Matrix.mul_assoc, Matrix.mul_diagonal]
  have swap : H 1 0 = H 0 1 := congrFun (congrFun symH 0) 1
  have c₁ := hc _ (e 1).edge_mem; have c₀ := hc _ (e 0).edge_mem
  have product : 0 ≤ (H 0 1 * c (e 1).edge) * (H 0 1 * c (e 0).edge) := by
    nlinarith only [mul_nonneg (sq_nonneg (H 0 1)) (mul_pos c₀ c₁).le]
  rw [entries 0 1, entries 1 0, swap]
  refine ⟨sub_le_self _ product, ?_⟩
  simp [sub_eq_self, mul_eq_zero, c₀.ne', c₁.ne']

end SimpleGraph
