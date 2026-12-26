/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import MathlibExt.Combinatorics.SimpleGraph.OddClosedWalkAlternating
import MathlibExt.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import MathlibExt.LinearAlgebra.Matrix.Determinant.TotallyUnimodularSigning
import MathlibExt.LinearAlgebra.Matrix.RankManifold

/-!
# Total unimodularity of directed and undirected incidence matrices

The signed vertex–arc incidence matrix of a finite directed graph is totally unimodular, and the
unsigned vertex–edge incidence matrix of a finite simple graph is totally unimodular exactly when
the graph is bipartite.

The directed graph has arc identifiers: maps `tail head : A → V` from a finite arc set to a
finite vertex set, so that parallel arcs and loops are allowed. Its incidence matrix is
`MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix tail head`, with entry `1` at `(v, a)`
if `a` enters `v` and does not leave it, `-1` if `a` leaves `v` and does not enter it, and `0`
otherwise, so that a loop gives a zero column. The
undirected incidence matrix is Mathlib's `SimpleGraph.incMatrix`, whose columns are indexed by
all of `Sym2 V`, restricted to the columns of the edges of the graph. Both matrices are real.

## Main results

* `isTotallyUnimodular_incidenceMatrix_and_incMatrix_iff_isBipartite`: both statements.

## Implementation notes

The directed matrix, with all row signs `1`, and the matrix of a bipartite graph, with the signs
`1` and `-1` on the two colour classes, satisfy `Matrix.isTotallyUnimodular_of_signing`.

Conversely, a graph that is not bipartite has a connected component with a closed walk of odd
length (`SimpleGraph.colorable_iff_forall_connectedComponent`,
`SimpleGraph.isBipartite_iff_forall_walk_even_length`). The incidence matrix of the component is a
submatrix of that of the graph. On the component, a function `x` with `x u + x v = 0` along every
edge vanishes (`SimpleGraph.eq_zero_of_add_eq_zero_of_odd_closed_walk`), so its edge-by-vertex
incidence matrix has full column rank and an invertible square submatrix on all of its columns
(`Matrix.exists_isUnit_det_submatrix_of_rank_eq`). That submatrix takes the vector with all
entries `1 / 2` to the vector with all entries `1`, as each edge has two endpoints in the
component; a nonsingular totally unimodular system with integer right-hand side has only integer
solutions (`Matrix.IsTotallyUnimodular.exists_int_vec`), so the incidence matrix is not totally
unimodular.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of March 23,
  2017, §8.3 (Theorem 8.3, p. 139) and §8.4 (the incidence matrix (44), p. 143, and
  Theorem 8.4, p. 144). The matrix (44) has entry `1` for an arc leaving `v` and `-1` for an arc
  entering it, so it is the negative of the matrix here, and each of its columns has exactly one
  `1` and one `-1`.
-/

public section

namespace MathlibExt.Combinatorics.Graph

open Matrix SimpleGraph

-- The signed vertex–arc incidence matrix of a directed graph is totally unimodular.
private theorem isTotallyUnimodular_arcIncidenceMatrix {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (tail head : A → V) :
    (ArcNetwork.incidenceMatrix tail head).IsTotallyUnimodular := by
  have hent : ∀ v a, ArcNetwork.incidenceMatrix tail head v a =
      (if head a = v then (1 : ℝ) else 0) - (if tail a = v then 1 else 0) := fun _ _ => rfl
  have hmem : ∀ v a, ArcNetwork.incidenceMatrix tail head v a ≠ 0 →
      (head a = v ∧ tail a ≠ v) ∨ (tail a = v ∧ head a ≠ v) := by
    intro v a h
    rw [hent] at h
    by_cases h₁ : head a = v <;> by_cases h₂ : tail a = v <;> simp_all
  refine isTotallyUnimodular_of_signing (s := fun _ => 1) (fun _ => Or.inl rfl) ?_ ?_ ?_
  · intro v a
    rw [hent]
    split_ifs
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩]
  · intro a v₁ v₂ v₃ h₁ h₂ h₃
    rcases hmem v₁ a h₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases hmem v₂ a h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases hmem v₃ a h₃ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · intro a v₁ v₂ hne h₁ h₂
    simp only [hent, one_mul]
    rcases hmem v₁ a h₁ with ⟨e₁, n₁⟩ | ⟨e₁, n₁⟩ <;> rcases hmem v₂ a h₂ with ⟨e₂, n₂⟩ | ⟨e₂, n₂⟩
    · exact absurd (e₁.symm.trans e₂) hne
    · rw [ite_eq_left e₁, ite_eq_right n₁, ite_eq_right n₂, ite_eq_left e₂]
      ring
    · rw [ite_eq_right n₁, ite_eq_left e₁, ite_eq_left e₂, ite_eq_right n₂]
      ring
    · exact absurd (e₁.symm.trans e₂) hne

-- Three elements of an unordered pair: two of them are equal.
private theorem eq_or_eq_or_eq_of_mem_sym2 {α : Type*} {z : Sym2 α} {a b c : α} (ha : a ∈ z)
    (hb : b ∈ z) (hc : c ∈ z) : a = b ∨ a = c ∨ b = c := by
  induction z using Sym2.ind with
  | mk x y =>
    rw [Sym2.mem_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

-- The entries of the edge-restricted unsigned incidence matrix.
private theorem incMatrix_submatrix_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    (G.incMatrix ℝ).submatrix id ((↑) : G.edgeSet → Sym2 V) v e =
      if v ∈ (e : Sym2 V) then 1 else 0 := by
  rw [submatrix_apply, id]
  by_cases h : v ∈ (e : Sym2 V)
  · rw [ite_eq_left h, G.incMatrix_of_mem_incidenceSet ⟨e.2, h⟩]
  · rw [ite_eq_right h, G.incMatrix_of_notMem_incidenceSet fun h' => h h'.2]

-- The unsigned incidence matrix of a bipartite graph is totally unimodular.
private theorem isTotallyUnimodular_incMatrix_of_isBipartite {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    ((G.incMatrix ℝ).submatrix id ((↑) : G.edgeSet → Sym2 V)).IsTotallyUnimodular := by
  obtain ⟨C⟩ := hG
  have hmem : ∀ v (e : G.edgeSet),
      (G.incMatrix ℝ).submatrix id ((↑) : G.edgeSet → Sym2 V) v e ≠ 0 → v ∈ (e : Sym2 V) := by
    intro v e h
    by_contra h'
    rw [incMatrix_submatrix_apply, ite_eq_right h'] at h
    exact h rfl
  refine isTotallyUnimodular_of_signing (s := fun v => if C v = 0 then 1 else -1)
    (fun v => by by_cases h : C v = 0 <;> simp [h]) ?_ ?_ ?_
  · intro v e
    rw [incMatrix_submatrix_apply]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  · intro e v₁ v₂ v₃ h₁ h₂ h₃
    exact eq_or_eq_or_eq_of_mem_sym2 (hmem v₁ e h₁) (hmem v₂ e h₂) (hmem v₃ e h₃)
  · intro e v₁ v₂ hne h₁ h₂
    have m₁ := hmem v₁ e h₁
    have m₂ := hmem v₂ e h₂
    have hadj : G.Adj v₁ v₂ := by
      rw [← SimpleGraph.mem_edgeSet, ← (Sym2.mem_and_mem_iff hne).mp ⟨m₁, m₂⟩]
      exact e.2
    have hc := C.valid hadj
    rw [incMatrix_submatrix_apply, incMatrix_submatrix_apply, ite_eq_left m₁, ite_eq_left m₂]
    have key : ∀ x y : Fin 2, x ≠ y → (x = 0 ↔ ¬y = 0) := by decide
    by_cases h : C v₁ = 0
    · have h' : ¬C v₂ = 0 := (key _ _ hc).mp h
      simp [h, h']
    · have h' : C v₂ = 0 := by
        by_contra h'
        exact h ((key _ _ hc).mpr h')
      simp [h, h']

-- The edge-restricted unsigned incidence matrix of a preconnected graph with a closed walk of
-- odd length is not totally unimodular.
private theorem not_isTotallyUnimodular_of_odd_closed_walk {W : Type*} [Finite W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Preconnected) {v₀ : W}
    (p : H.Walk v₀ v₀) (hodd : Odd p.length) :
    ¬((H.incMatrix ℝ).submatrix id ((↑) : H.edgeSet → Sym2 W)).IsTotallyUnimodular := by
  classical
  have := Fintype.ofFinite W
  intro hTU
  set N : Matrix H.edgeSet W ℝ := ((H.incMatrix ℝ).submatrix id ((↑) : H.edgeSet → Sym2 W))ᵀ
    with hNdef
  have hN : N.IsTotallyUnimodular := hTU.transpose
  have hNapply : ∀ (e : H.edgeSet) (w : W), N e w = H.incMatrix ℝ w e := fun _ _ => rfl
  -- A vector in the kernel of `N` is an alternating function on the vertices, hence zero.
  have hker : ∀ x : W → ℝ, N *ᵥ x = 0 → x = 0 := by
    intro x hx
    funext w
    refine eq_zero_of_add_eq_zero_of_odd_closed_walk H hconn v₀ p hodd x (fun u v huv => ?_) w
    have he : s(u, v) ∈ H.edgeSet := huv
    have h := congrFun hx ⟨s(u, v), he⟩
    simp only [mulVec, dotProduct, Pi.zero_apply] at h
    rw [Fintype.sum_eq_add u v (H.ne_of_adj huv) fun a ha => ?_] at h
    · rw [hNapply, hNapply, H.incMatrix_of_mem_incidenceSet ⟨he, Sym2.mem_mk_left u v⟩,
        H.incMatrix_of_mem_incidenceSet ⟨he, Sym2.mem_mk_right u v⟩, one_mul, one_mul] at h
      exact h
    · rw [hNapply, H.incMatrix_of_notMem_incidenceSet fun h' => ?_, zero_mul]
      rcases Sym2.mem_iff.mp h'.2 with h'' | h''
      exacts [ha.1 h'', ha.2 h'']
  have hinj : Function.Injective N.mulVecLin := by
    intro x y hxy
    have hxy' : N *ᵥ (x - y) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hker _ hxy')
  have hrank : N.rank = Fintype.card W := by
    rw [← N.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card]
  obtain ⟨r, c, hdet⟩ := exists_isUnit_det_submatrix_of_rank_eq N hrank
  have hc : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, by simp⟩
  -- Each edge has its two endpoints among the selected columns, so the vector `1 / 2` solves
  -- the square system with right-hand side `1`.
  have hhalf : N.submatrix r c *ᵥ (fun _ => (1 / 2 : ℝ)) = fun _ => ((1 : ℤ) : ℝ) := by
    funext i
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [← Finset.sum_mul, hc.sum_comp (N (r i))]
    simp only [hNapply]
    rw [H.sum_incMatrix_apply_of_mem_edgeSet (r i).2]
    norm_num
  obtain ⟨z, hz⟩ := (hN.submatrix r c).exists_int_vec hdet.ne_zero (fun _ => 1) hhalf
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have h₁ := hz ⟨0, hpos⟩
  have h₂ : ((2 * z ⟨0, hpos⟩ : ℤ) : ℝ) = 1 := by
    push_cast
    rw [h₁]
    norm_num
  have h₃ : 2 * z ⟨0, hpos⟩ = 1 := by exact_mod_cast h₂
  omega

-- A graph whose unsigned incidence matrix is totally unimodular is bipartite.
private theorem isBipartite_of_isTotallyUnimodular_incMatrix {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTU : ((G.incMatrix ℝ).submatrix id ((↑) : G.edgeSet → Sym2 V)).IsTotallyUnimodular) :
    G.IsBipartite := by
  classical
  by_contra hG
  obtain ⟨c, hc⟩ : ∃ c : G.ConnectedComponent, ¬c.toSimpleGraph.IsBipartite := by
    by_contra! h
    exact hG (colorable_iff_forall_connectedComponent.mpr h)
  obtain ⟨v₀, p, hp⟩ : ∃ (v : c) (p : c.toSimpleGraph.Walk v v), ¬Even p.length := by
    by_contra! h
    exact hc (isBipartite_iff_forall_walk_even_length.mpr h)
  refine not_isTotallyUnimodular_of_odd_closed_walk c.toSimpleGraph
    c.connected_toSimpleGraph.preconnected p (Nat.not_even_iff_odd.mp hp) ?_
  have hsub : (c.toSimpleGraph.incMatrix ℝ).submatrix id
      ((↑) : c.toSimpleGraph.edgeSet → Sym2 c) =
      ((G.incMatrix ℝ).submatrix id ((↑) : G.edgeSet → Sym2 V)).submatrix (fun u : c => u.1)
        (fun e => ⟨e.1.map c.toSimpleGraph_hom, c.toSimpleGraph_hom.map_mem_edgeSet e.2⟩) := by
    ext u e
    simp only [submatrix_apply, id]
    by_cases hu : u ∈ (e : Sym2 c)
    · rw [c.toSimpleGraph.incMatrix_of_mem_incidenceSet ⟨e.2, hu⟩,
        G.incMatrix_of_mem_incidenceSet (a := (u : V))
          ⟨c.toSimpleGraph_hom.map_mem_edgeSet e.2, Sym2.mem_map.mpr ⟨u, hu, rfl⟩⟩]
    · rw [c.toSimpleGraph.incMatrix_of_notMem_incidenceSet fun h => hu h.2,
        G.incMatrix_of_notMem_incidenceSet fun h => ?_]
      obtain ⟨a, ha, hau⟩ := Sym2.mem_map.mp h.2
      exact hu (by rwa [show a = u from Subtype.ext hau] at ha)
  rw [hsub]
  exact hTU.submatrix _ _

/-- **Arc incidence matrices are totally unimodular, edge ones exactly for bipartite graphs.**
Let $D$ be a finite directed graph with vertex set $V$ and arc set $A$, given by maps
$\mathrm{tail}, \mathrm{head} : A \to V$, so that parallel arcs and loops are allowed, and let
$M_D$ be the real $V \times A$ matrix with entry $1$ at $(v, a)$ if $a$ enters $v$ and does not
leave it, $-1$ if $a$ leaves $v$ and does not enter it, and $0$ otherwise, so that a loop gives a
zero column (`ArcNetwork.incidenceMatrix tail head`). Then $M_D$ is totally unimodular. Let $G$
be a simple graph on a finite vertex set $W$, and let $M_G$ be the real $W \times E(G)$ matrix
with entry $1$ at $(v, e)$ if $v \in e$ and $0$ otherwise (`SimpleGraph.incMatrix` restricted to
the columns of the edges of $G$). Then $M_G$ is totally unimodular if and only if $G$ is
bipartite. A matrix is totally unimodular when each of its square submatrices has determinant
$0$, $1$ or $-1$.

Source: A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of
March 23, 2017: Theorem 8.4 (§8.4, p. 144) for $M_D$, stated there for the incidence matrix (44)
of p. 143, which has entry $1$ where an arc leaves $v$ and $-1$ where it enters $v$, and each of
whose columns has exactly one $1$ and one $-1$, so that it is $-M_D$ for a directed graph
without loops; and Theorem 8.3 (§8.3, p. 139) for $M_G$. Loops, whose columns in $M_D$ are zero,
are covered here, derived here. -/
theorem isTotallyUnimodular_incidenceMatrix_and_incMatrix_iff_isBipartite {V A W : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (tail head : A → V) [Finite W]
    [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    (ArcNetwork.incidenceMatrix tail head).IsTotallyUnimodular ∧
      (((G.incMatrix ℝ).submatrix id ((↑) : G.edgeSet → Sym2 W)).IsTotallyUnimodular ↔
        G.IsBipartite) :=
  ⟨isTotallyUnimodular_arcIncidenceMatrix tail head,
    isBipartite_of_isTotallyUnimodular_incMatrix, isTotallyUnimodular_incMatrix_of_isBipartite⟩

end MathlibExt.Combinatorics.Graph
