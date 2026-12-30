/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

/-!
# Matrix-tree and Cayley landmarks

Records Kirchhoff's matrix-tree theorem and Cayley's formula.
-/

/-- **Integer Laplacian of a graph.** For a simple graph $G$ on a finite vertex set $V$, the integer
Laplacian of $G$ is the $V \times V$ integer matrix $L$ with $L_{uu} = \deg u$ for every vertex
$u$, $L_{uv} = -1$ when $u \ne v$ are adjacent, and $L_{uv} = 0$ when $u \ne v$ are not adjacent.
-/
def laplacianInt {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℤ :=
  Matrix.of fun u v => if u = v then (G.degree u : ℤ) else if G.Adj u v then -1 else 0

/-- **Reduced Laplacian.** For a simple graph $G$ on a finite vertex set $V$ and a vertex
$r \in V$, the reduced Laplacian of $G$ at $r$ is the integer Laplacian of $G$ with the row and
the column of $r$ deleted, a matrix indexed by the vertices of $G$ other than $r$. -/
def reducedLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (root : V) :
    Matrix { v : V // v ≠ root } { v : V // v ≠ root } ℤ :=
  Matrix.of fun ⟨u, _⟩ ⟨v, _⟩ => laplacianInt G u v

/-- **Spanning tree.** A subgraph $T$ of a simple graph $G$ is a spanning tree of $G$ if it contains
every vertex of $G$ and, regarded as a graph on its own vertex set, it is a tree (connected and
acyclic). -/
def IsSpanningTree {V : Type*} {G : _root_.SimpleGraph V} (T : G.Subgraph) : Prop :=
  T.IsSpanning ∧ T.coe.IsTree

/-- **Number of spanning trees.** For a simple graph $G$ on a finite vertex set, the number of
spanning trees of $G$ is the number of subgraphs of $G$ that are spanning trees, that is,
subgraphs that contain every vertex of $G$ and are trees. -/
noncomputable def numSpanningTrees {V : Type*} (G : _root_.SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : ℕ :=
  Nat.card { T : G.Subgraph // IsSpanningTree T }

/-- **The integer Laplacian is degree minus adjacency.** For a simple graph $G$ on a finite vertex
set, the integer Laplacian of $G$ equals $D - A$, where $D$ is the diagonal matrix of vertex
degrees and $A$ is the adjacency matrix of $G$, both with integer entries. -/
theorem laplacianInt_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    laplacianInt G = G.lapMatrix ℤ := by
  apply Matrix.ext
  intro u v
  simp only [laplacianInt, Matrix.of_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ite_false]
    by_cases hadj : G.Adj u v <;> simp [hadj]

/-- **The reduced Laplacian is a principal submatrix.** Let $G$ be a simple graph on a finite vertex
set $V$ and let $L = D - A$ be its Laplacian matrix over $\mathbb{Z}$, where $D$ is the diagonal
matrix of vertex degrees and $A$ is the adjacency matrix of $G$. For every vertex $r \in V$, the
reduced Laplacian of $G$ at $r$ equals the submatrix of $L$ obtained by deleting the row and the
column of $r$. -/
theorem reducedLaplacian_eq_lapMatrix_submatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    reducedLaplacian G root =
      (G.lapMatrix ℤ).submatrix Subtype.val Subtype.val := by
  apply Matrix.ext
  intro v w
  rw [Matrix.submatrix_apply, ← laplacianInt_eq_lapMatrix]
  obtain ⟨u, _⟩ := v
  obtain ⟨w, _⟩ := w
  rfl

/-! ## Helpers for the matrix-tree proof (blueprint nodes N0–N13). -/

/-- N0: extend a parent map on non-root vertices to all vertices. -/
private def parentExt {V : Type*} [DecidableEq V] (root : V)
    (f : { v : V // v ≠ root } → V) : V → V :=
  fun x => if h : x = root then root else f ⟨x, h⟩

/-- N0: rooted map: fixes the root and admits a rank function. -/
private def IsRootedMap {V : Type*} (root : V) (g : V → V) : Prop :=
  g root = root ∧ ∃ h : V → ℕ, ∀ x, x ≠ root → h (g x) < h x

/-- N0: parent matrix with `1` on the diagonal minus the parent indicator. -/
private def parentMatrix {V : Type*} [Fintype V] [DecidableEq V] (root : V)
    (f : { v : V // v ≠ root } → V) :
    Matrix { v : V // v ≠ root } { v : V // v ≠ root } ℤ :=
  Matrix.of fun v w => (if w = v then (1 : ℤ) else 0) - (if (w : V) = f v then 1 else 0)

@[simp] private theorem parentExt_root {V : Type*} [DecidableEq V] (root : V)
    (f : { v : V // v ≠ root } → V) : parentExt root f root = root := by
  simp [parentExt]

@[simp] private theorem parentExt_apply {V : Type*} [DecidableEq V] (root : V)
    (f : { v : V // v ≠ root } → V) (v : { v : V // v ≠ root }) :
    parentExt root f (v : V) = f v := by
  simp [parentExt, v.2]

/-- N1 entry lemma: the reduced Laplacian unfolds to the full Laplacian. -/
private theorem reducedLaplacian_entry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V)
    (v w : { v : V // v ≠ root }) :
    reducedLaplacian G root v w = laplacianInt G (v : V) (w : V) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  rfl

/-- N1: each row of the reduced Laplacian is a sum over neighbours. -/
private theorem reducedLaplacian_eq_of_sum_rows {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    reducedLaplacian G root =
      Matrix.of (fun (v : { v : V // v ≠ root }) =>
        ∑ u ∈ G.neighborFinset (v : V),
          (fun (w : { v : V // v ≠ root }) =>
            ((if w = v then (1 : ℤ) else 0) - (if (w : V) = u then 1 else 0)))) := by
  ext v w
  by_cases h : (w : V) = v
  · simp [reducedLaplacian_entry, laplacianInt, Finset.sum_sub_distrib, Subtype.ext_iff, h]
  · simp [reducedLaplacian_entry, laplacianInt, Subtype.ext_iff, h, Ne.symm h, neg_ite]

/-- N2: det of the reduced Laplacian expands as a sum over parent maps. -/
private theorem det_reducedLaplacian_eq_sum_parentMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    (reducedLaplacian G root).det =
      ∑ f ∈ Fintype.piFinset (fun v : { v : V // v ≠ root } => G.neighborFinset (v : V)),
        (parentMatrix root f).det := by
  rw [reducedLaplacian_eq_of_sum_rows]
  exact Matrix.detRowAlternating.toMultilinearMap.map_sum_finset
    (fun (v : { v : V // v ≠ root }) (u : V) (w : { v : V // v ≠ root }) =>
      (if w = v then (1 : ℤ) else 0) - (if (w : V) = u then 1 else 0)) _

/-- N5: rooted parent maps give determinant one. -/
private theorem det_parentMatrix_of_isRootedMap {V : Type*} [Fintype V] [DecidableEq V]
    (root : V) (f : { v : V // v ≠ root } → V)
    (hroot : IsRootedMap root (parentExt root f)) :
    (parentMatrix root f).det = 1 := by
  obtain ⟨-, hrank, hlt⟩ := hroot
  have hdrop (v : { v : V // v ≠ root }) : hrank (f v) < hrank v := by
    simpa using hlt v v.2
  have hone (i : { v : V // v ≠ root }) : parentMatrix root f i i = 1 := by
    have h : (i : V) ≠ f i := fun h => (hdrop i).ne' (congrArg hrank h)
    simp [parentMatrix, h]
  have hzero (i j : { v : V // v ≠ root }) (hij : j ≠ i) (hle : hrank i ≤ hrank j) :
      parentMatrix root f i j = 0 := by
    have h : (j : V) ≠ f i := fun h => ((hdrop i).trans_le hle).ne' (congrArg hrank h)
    simp [parentMatrix, hij, h]
  have htri : (parentMatrix root f).BlockTriangular fun v => OrderDual.toDual (hrank v) :=
    fun i j hij => hzero i j (by rintro rfl; exact hij.false) (OrderDual.toDual_lt_toDual.mp hij).le
  have hblock (a : ℕᵒᵈ) :
      (parentMatrix root f).toSquareBlock (fun v => OrderDual.toDual (hrank v)) a = 1 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp [Matrix.toSquareBlock_def, hone]
    · rw [Matrix.one_apply_ne hij]
      exact hzero i j (fun h => hij (Subtype.ext h.symm))
        (OrderDual.toDual.injective (i.2.trans j.2.symm)).le
  rw [htri.det]
  exact Finset.prod_eq_one fun a _ => by rw [hblock, Matrix.det_one]

/-- N3: reachability to the root yields a rank function. -/
private theorem isRootedMap_of_forall_iterate {V : Type*} [Finite V]
    (root : V) (g : V → V) (hroot : g root = root)
    (hreach : ∀ x : V, ∃ k : ℕ, (g^[k]) x = root) : IsRootedMap root g := by
  have := Fintype.ofFinite V
  classical
  refine ⟨hroot, ?_⟩
  classical
  refine ⟨fun x => Nat.find (hreach x), fun x hx => ?_⟩
  have h0 : Nat.find (hreach x) ≠ 0 := by
    intro hz
    have hspec := Nat.find_spec (hreach x)
    rw [hz] at hspec
    simp only [Function.iterate_zero, id_eq]at hspec
    exact hx hspec
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hspec : (g^[Nat.find (hreach x)]) x = root := Nat.find_spec (hreach x)
  rw [hm] at hspec
  rw [Function.iterate_succ_apply] at hspec
  have hle : Nat.find (hreach (g x)) ≤ m := Nat.find_min' (hreach (g x)) hspec
  change Nat.find (hreach (g x)) < Nat.find (hreach x)
  omega

/-- Induction along a rooted map: if `g` is a rooted map with root `root`, `P root` holds, and
`P (g x)` implies `P x` for every `x ≠ root`, then `P x` holds for every `x`. -/
private theorem IsRootedMap.induction {V : Type*} {root : V} {g : V → V}
    (h : IsRootedMap root g) {P : V → Prop} (hroot : P root)
    (hstep : ∀ x : V, x ≠ root → P (g x) → P x) : ∀ x : V, P x := by
  obtain ⟨_, hrank, hrank_lt⟩ := h
  suffices hsuff : ∀ (n : ℕ) (y : V), hrank y = n → P y from
    fun y => hsuff (hrank y) y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hy
    by_cases hyr : y = root
    · subst hyr
      exact hroot
    · have hlt : hrank (g y) < hrank y := hrank_lt y hyr
      rw [hy] at hlt
      exact hstep y hyr (ih (hrank (g y)) hlt (g y) rfl)

/-- N4: a rank function yields reachability to the root. -/
private theorem forall_iterate_of_isRootedMap {V : Type*} [Finite V]
    (rt : V) (g : V → V) (h : IsRootedMap rt g) :
    ∀ x : V, ∃ k : ℕ, (g^[k]) x = rt := by
  refine h.induction ⟨0, by simp⟩ fun y _ ⟨k, hk⟩ => ?_
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- N6: non-rooted parent maps give determinant zero. -/
private theorem det_parentMatrix_eq_zero_of_not_reach {V : Type*} [Fintype V] [DecidableEq V]
    (root : V) (f : { v : V // v ≠ root } → V)
    (hnot : ¬ ∀ x : V, ∃ k : ℕ, ((parentExt root f)^[k]) x = root) :
    (parentMatrix root f).det = 0 := by
  classical
  -- the indicator of the vertices that never reach the root is a kernel vector
  set x : V → ℤ := fun w => if ∃ k : ℕ, ((parentExt root f)^[k]) w = root then 0 else 1 with hx
  have hxroot : x root = 0 := ite_eq_left ⟨0, rfl⟩
  have hxf (v : { v : V // v ≠ root }) : x (f v) = x v := by
    have h : (∃ k : ℕ, ((parentExt root f)^[k]) (v : V) = root) ↔
        ∃ k : ℕ, ((parentExt root f)^[k]) (f v) = root := by
      rw [← Nat.or_exists_add_one]
      simp [v.2]
    simp only [hx, h]
  have hsum (u : V) : ∑ w : { v : V // v ≠ root }, (if (w : V) = u then x w else 0) = x u := by
    by_cases hu : u = root
    · subst hu
      simpa [hxroot] using Finset.sum_eq_zero fun w _ => ite_eq_right w.2
    · lift u to { v : V // v ≠ root } using hu
      simp [Subtype.coe_inj]
  obtain ⟨y, hy⟩ := not_forall.mp hnot
  have hxy : x y = 1 := ite_eq_right hy
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun w => x w, fun h => ?_, funext fun v => ?_⟩
  · have hyroot : y ≠ root := by
      rintro rfl
      exact hy ⟨0, rfl⟩
    simpa [hxy] using congrFun h ⟨y, hyroot⟩
  · simp [parentMatrix, Matrix.mulVec, dotProduct, sub_mul, ite_mul, Finset.sum_sub_distrib, hsum,
      hxf]

open Classical in
private theorem det_reducedLaplacian_eq_card_rooted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    (reducedLaplacian G root).det =
      (((Fintype.piFinset (fun v : { v : V // v ≠ root } => G.neighborFinset (v : V))).filter
        (fun f => IsRootedMap root (parentExt root f))).card : ℤ) := by
  classical
  rw [det_reducedLaplacian_eq_sum_parentMatrix]
  have hterm : ∀ f ∈ Fintype.piFinset
      (fun v : { v : V // v ≠ root } => G.neighborFinset (v : V)),
      (parentMatrix root f).det =
        (if IsRootedMap root (parentExt root f) then (1 : ℤ) else 0) := by
    intro f _
    by_cases h : IsRootedMap root (parentExt root f)
    · rw [det_parentMatrix_of_isRootedMap root f h]
      simp [h]
    · have hnot : ¬ ∀ x : V, ∃ k : ℕ, ((parentExt root f)^[k]) x = root := by
        intro hall
        apply h
        exact isRootedMap_of_forall_iterate root _ (parentExt_root root f) hall
      rw [det_parentMatrix_eq_zero_of_not_reach root f hnot]
      simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

private theorem isTree_fromRel_of_isRootedMap {V : Type*} [Finite V]
    (root : V) (g : V → V) (h : IsRootedMap root g) :
    (SimpleGraph.fromRel (fun u w => g u = w)).IsTree := by
  obtain ⟨hroot, d, hd⟩ := h
  exact MetaMathlibExt.TreewidthDuality.ParentTree.isTree ⟨V, root, g, d, hroot, hd⟩

private theorem fromRel_injective_on_rooted {V : Type*} [Finite V]
    (root : V) (g₁ g₂ : V → V) (h₁ : g₁ root = root) (h₂ : IsRootedMap root g₂)
    (heq : SimpleGraph.fromRel (fun u w => g₁ u = w) =
      SimpleGraph.fromRel (fun u w => g₂ u = w)) : g₁ = g₂ := by
  have := Fintype.ofFinite V
  classical
  funext x
  refine h₂.induction (P := fun y => g₁ y = g₂ y) (by rw [h₁, h₂.1])
    (fun y hyr hih => ?_) x
  obtain ⟨_, hrank, hrank_lt⟩ := h₂
  have hne : g₂ y ≠ y := by
    intro hcon
    have hlt := hrank_lt y hyr
    rw [hcon] at hlt
    exact lt_irrefl _ hlt
  have hadj2 : (SimpleGraph.fromRel (fun u w => g₂ u = w)).Adj y (g₂ y) := by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨Ne.symm hne, Or.inl rfl⟩
  have hadj1 : (SimpleGraph.fromRel (fun u w => g₁ u = w)).Adj y (g₂ y) := by
    rw [heq]
    exact hadj2
  rw [SimpleGraph.fromRel_adj] at hadj1
  obtain ⟨_, hor⟩ := hadj1
  cases hor with
  | inl h => exact h
  | inr h =>
    set z := g₂ y with hz
    have hzroot : z ≠ root := by
      intro hcon
      apply hyr
      rw [← h, hcon, h₁]
    have hlt : hrank z < hrank y := hrank_lt y hyr
    have hgz : g₂ z = y := by
      rw [← hih]
      exact h
    have hlt2 : hrank (g₂ z) < hrank z := hrank_lt z hzroot
    rw [hgz] at hlt2
    omega

/-- If `g` fixes `root` and every vertex `x ≠ root` is adjacent in `H` to `g x`, then the simple
graph with edges `{x, g x}` for `x ≠ root` is a subgraph of `H`. -/
private theorem fromRel_le_of_adj {V : Type*} (root : V) (g : V → V) (hgroot : g root = root)
    (H : SimpleGraph V) (hadj : ∀ x : V, x ≠ root → H.Adj x (g x)) :
    SimpleGraph.fromRel (fun u w => g u = w) ≤ H := by
  rw [SimpleGraph.le_iff_adj]
  intro v w hadjvw
  rw [SimpleGraph.fromRel_adj] at hadjvw
  obtain ⟨hne, hor⟩ := hadjvw
  cases hor with
  | inl h =>
    have hvne : v ≠ root := by
      intro hcon
      subst hcon
      rw [hgroot] at h
      exact hne h
    rw [← h]
    exact hadj v hvne
  | inr h =>
    have hwne : w ≠ root := by
      intro hcon
      subst hcon
      rw [hgroot] at h
      exact hne h.symm
    have h2 : H.Adj w (g w) := hadj w hwne
    rw [h] at h2
    exact SimpleGraph.Adj.symm h2

private theorem exists_rootedMap_of_isTree {V : Type*} [Finite V]
    (root : V) (H : SimpleGraph V) (hH : H.IsTree) :
    ∃ g : V → V, IsRootedMap root g ∧ (∀ x : V, x ≠ root → H.Adj x (g x)) ∧
      SimpleGraph.fromRel (fun u w => g u = w) ≤ H := by
  have := Fintype.ofFinite V
  classical
  have hconn := SimpleGraph.IsTree.connected hH
  have hex : ∀ x : V, x ≠ root → ∃ y : V, H.Adj x y ∧ H.dist y root < H.dist x root := by
    intro x hx
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x root
    have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hx
    refine ⟨p.snd, SimpleGraph.Walk.adj_snd hnil, ?_⟩
    have htail := SimpleGraph.dist_le p.tail
    have hlen := SimpleGraph.Walk.length_tail_add_one hnil
    rw [hp] at hlen
    have hpos := hconn.pos_dist_of_ne hx
    omega
  have hex2 : ∀ x : V, ∃ y : V, (x = root → y = root) ∧
      (x ≠ root → H.Adj x y ∧ H.dist y root < H.dist x root) := by
    intro x
    by_cases hx : x = root
    · exact ⟨root, fun _ => rfl, fun hcon => absurd hx hcon⟩
    · obtain ⟨y, hadj, hlt⟩ := hex x hx
      exact ⟨y, fun hcon => absurd hcon hx, fun _ => ⟨hadj, hlt⟩⟩
  choose g hg using hex2
  have hgroot : g root = root := (hg root).1 rfl
  have hadj : ∀ x : V, x ≠ root → H.Adj x (g x) := fun x hx => ((hg x).2 hx).1
  have hdist : ∀ x : V, x ≠ root → H.dist (g x) root < H.dist x root :=
    fun x hx => ((hg x).2 hx).2
  refine ⟨g, ⟨hgroot, fun x => H.dist x root, fun x hx => hdist x hx⟩, hadj, ?_⟩
  exact fromRel_le_of_adj root g hgroot H hadj

open Classical in
private theorem card_rooted_eq_card_trees_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    ((Fintype.piFinset (fun v : { v : V // v ≠ root } => G.neighborFinset (v : V))).filter
      (fun f => IsRootedMap root (parentExt root f))).card =
    ((Finset.univ.filter (fun H : SimpleGraph V => H ≤ G ∧ H.IsTree))).card := by
  classical
  apply Finset.card_bij
    (fun f _ => SimpleGraph.fromRel (fun u w => parentExt root f u = w))
  · intro f hf
    have hfrooted : IsRootedMap root (parentExt root f) := (Finset.mem_filter.mp hf).2
    have hfmem0 : f ∈ Fintype.piFinset
        (fun v : { v : V // v ≠ root } => G.neighborFinset (v : V)) :=
      (Finset.mem_filter.mp hf).1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · -- the fromRel graph lies below G
      have hfmem : ∀ (a : { v : V // v ≠ root }), f a ∈ G.neighborFinset (a : V) :=
        Fintype.mem_piFinset.mp hfmem0
      refine fromRel_le_of_adj root (parentExt root f) (parentExt_root root f) G
        fun x hx => ?_
      rw [parentExt_apply root f ⟨x, hx⟩]
      exact (SimpleGraph.mem_neighborFinset G _ _).mp (hfmem ⟨x, hx⟩)
    · show (SimpleGraph.fromRel (fun u w => parentExt root f u = w)).IsTree
      exact isTree_fromRel_of_isRootedMap root _ hfrooted
  · intro f₁ hf₁ f₂ hf₂ heq
    have hflt2 : IsRootedMap root (parentExt root f₂) :=
      (Finset.mem_filter.mp hf₂).2
    have hpar := fromRel_injective_on_rooted root _ _ (parentExt_root root f₁) hflt2 heq
    funext v
    have e1 := parentExt_apply root f₁ v
    have e2 := parentExt_apply root f₂ v
    rw [← e1, ← e2, hpar]
  · intro H hH
    rw [Finset.mem_filter] at hH
    obtain ⟨_, hleG, hHt⟩ := hH
    obtain ⟨g, hg_rooted, hadj_spec, hleH⟩ := exists_rootedMap_of_isTree root H hHt
    have htree : (SimpleGraph.fromRel (fun u w => g u = w)).IsTree :=
      isTree_fromRel_of_isRootedMap root g hg_rooted
    have hHeq : SimpleGraph.fromRel (fun u w => g u = w) = H :=
      (SimpleGraph.isTree_iff_minimal_connected.mp hHt).eq_of_le htree.connected hleH
    have hpar : parentExt root (fun v : { v : V // v ≠ root } => g (v : V)) = g := by
      funext x
      by_cases hx : x = root
      · rw [hx, parentExt_root]
        exact hg_rooted.1.symm
      · exact parentExt_apply root _ ⟨x, hx⟩
    refine ⟨fun v : { v : V // v ≠ root } => g (v : V), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro v
        show g (v : V) ∈ G.neighborFinset (v : V)
        rw [SimpleGraph.mem_neighborFinset]
        exact (SimpleGraph.le_iff_adj.mp hleG) _ _ (hadj_spec (v : V) v.2)
      · exact hpar.symm ▸ hg_rooted
    · show SimpleGraph.fromRel
          (fun u w => parentExt root (fun v : { v : V // v ≠ root } => g (v : V)) u = w) = H
      rw [hpar]
      exact hHeq

/-- **Spanning trees as trees contained in the graph.** For a simple graph $G$ on a vertex set $V$,
there is an equivalence between the spanning trees of $G$ (subgraphs of $G$ that contain every
vertex and are trees) and the simple graphs $H$ on $V$ that are trees with $H \le G$, that is,
every edge of $H$ is an edge of $G$. It sends a spanning tree to the graph on $V$ with the same
edges. -/
def spanningTreeSubgraphEquiv {V : Type*} (G : SimpleGraph V) :
    {T : G.Subgraph // IsSpanningTree T} ≃ {H : SimpleGraph V // H ≤ G ∧ H.IsTree} := by
  classical
  refine
    { toFun := fun T => ⟨T.1.spanningCoe, T.1.spanningCoe_le, ?_⟩
      invFun := fun H => ⟨SimpleGraph.toSubgraph H.1 H.2.1,
        SimpleGraph.toSubgraph.isSpanning H.1 H.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact (SimpleGraph.Iso.isTree_iff (T.1.spanningCoeEquivCoeOfSpanning T.2.1)).mpr T.2.2
  · obtain ⟨H, hle, htreeH⟩ := H
    have hspan_eq : (SimpleGraph.toSubgraph H hle).spanningCoe = H := by
      apply SimpleGraph.ext
      funext v w
      rw [SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.toSubgraph_adj]
    have h1 : (SimpleGraph.toSubgraph H hle).spanningCoe.IsTree := hspan_eq.symm ▸ htreeH
    exact (SimpleGraph.Iso.isTree_iff
      (SimpleGraph.Subgraph.spanningCoeEquivCoeOfSpanning _
        (SimpleGraph.toSubgraph.isSpanning H hle))).mp h1
  · intro T
    obtain ⟨T, hTspan, hTtree⟩ := T
    apply Subtype.ext
    change SimpleGraph.toSubgraph T.spanningCoe T.spanningCoe_le = T
    apply SimpleGraph.Subgraph.ext
    · have hv1 : (SimpleGraph.toSubgraph T.spanningCoe T.spanningCoe_le).verts = Set.univ :=
        SimpleGraph.Subgraph.isSpanning_iff.mp (SimpleGraph.toSubgraph.isSpanning _ _)
      have hv2 : T.verts = Set.univ := SimpleGraph.Subgraph.isSpanning_iff.mp hTspan
      rw [hv1, hv2]
    · funext v w
      rw [SimpleGraph.toSubgraph_adj, SimpleGraph.Subgraph.spanningCoe_adj]
  · intro H
    obtain ⟨H, hle, htreeH⟩ := H
    apply Subtype.ext
    change (SimpleGraph.toSubgraph H hle).spanningCoe = H
    apply SimpleGraph.ext
    funext v w
    rw [SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.toSubgraph_adj]

open Classical in
private theorem numSpanningTrees_eq_card_trees_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    numSpanningTrees G =
    ((Finset.univ.filter (fun H : SimpleGraph V => H ≤ G ∧ H.IsTree))).card := by
  classical
  have hcard : Nat.card {T : G.Subgraph // IsSpanningTree T} =
      Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree} :=
    Nat.card_congr (spanningTreeSubgraphEquiv G)
  rw [show numSpanningTrees G = Nat.card {T : G.Subgraph // IsSpanningTree T} from rfl,
    hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Spanning trees as trees on the whole vertex set.** For a simple graph $G$ on a finite vertex
set $V$, the number of spanning trees of $G$ equals the number of simple graphs $H$ on $V$ such
that every edge of $H$ is an edge of $G$ and $H$ is a tree. -/
theorem numSpanningTrees_eq_card_trees {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    numSpanningTrees G = Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree} := by
  change Nat.card {T : G.Subgraph // IsSpanningTree T} = _
  exact Nat.card_congr (spanningTreeSubgraphEquiv G)

/--
**Matrix-tree theorem for a chosen root.** Let $G$ be a simple graph on a finite vertex set $V$
and let $r \in V$. Then the determinant of the reduced Laplacian of $G$ at $r$, that is, the
integer Laplacian of $G$ with the row and the column of $r$ deleted, equals the number of spanning
trees of $G$.

No separate nonemptiness hypothesis on $V$ is needed, since $r$ is a vertex.
-/
theorem kirchhoff_matrix_tree_of_root :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
      (root : V),
      (reducedLaplacian G root).det = (numSpanningTrees G : ℤ) := by
  intro V G _ _ _ root
  rw [det_reducedLaplacian_eq_card_rooted, card_rooted_eq_card_trees_le,
    numSpanningTrees_eq_card_trees_le]

/-- **Matrix-tree theorem for principal minors of the Laplacian.** Let $G$ be a simple graph on a
finite vertex set $V$, let $L = D - A$ be its Laplacian matrix over $\mathbb{Z}$, where $D$ is the
diagonal matrix of vertex degrees and $A$ is the adjacency matrix of $G$, and let $r \in V$. Then
the determinant of the submatrix of $L$ obtained by deleting the row and the column of $r$ equals
the number of spanning trees of $G$. -/
theorem kirchhoff_matrix_tree_lapMatrix :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
      (root : V),
      ((G.lapMatrix ℤ).submatrix (Subtype.val : { v : V // v ≠ root } → V)
        (Subtype.val : { v : V // v ≠ root } → V)).det
        = (numSpanningTrees G : ℤ) := by
  intro V G _ _ _ root
  rw [← reducedLaplacian_eq_lapMatrix_submatrix]
  exact kirchhoff_matrix_tree_of_root G root

/--
**Kirchhoff's matrix-tree theorem.** Let $G$ be a simple graph on a finite nonempty vertex set $V$
and let $r \in V$. Then the determinant of the reduced Laplacian of $G$ at $r$, that is, the
integer Laplacian of $G$ with the row and the column of $r$ deleted, equals the number of spanning
trees of $G$.

In particular, this determinant is $0$ when $G$ is disconnected.

Proves `Wanted` entry `kirchhoff_matrix_tree`.

Source: G. Kirchhoff, "Über die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
linearen Verteilung galvanischer Ströme geführt wird", Annalen der Physik und Chemie 72 (1847),
497–508, DOI 10.1002/andp.18471481202
-/
theorem kirchhoff_matrix_tree :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
      [Nonempty V] (root : V),
      (reducedLaplacian G root).det = (numSpanningTrees G : ℤ) := by
  intro V G _ _ _ _ root
  exact kirchhoff_matrix_tree_of_root G root

end MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
end
