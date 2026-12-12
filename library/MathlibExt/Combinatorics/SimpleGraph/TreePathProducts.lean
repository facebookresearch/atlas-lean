/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multiplicative path weights on bidirected trees

Each direction of each edge has its own label. Entries are products, not sums of lengths.
The leaf elimination works over a commutative ring, without dividing by a pivot. Its
diagonal entries give the edge factors even at singular specializations; for symmetric
weights the elimination is a congruence. The field inverse is supported on the tree.
-/

namespace SimpleGraph.TreeProduct

open Matrix Finset
universe u
variable {V : Type u} {R : Type*} {G : SimpleGraph V}

private def walkProd [Monoid R] (w : V → V → R) {i j : V} (p : G.Walk i j) :=
  (p.darts.map fun d => w d.fst d.snd).prod

/-- **Product distance matrix of a bidirected tree.** For labels in any monoid, the entry in row
$i$ and column $j$
is the product of the oriented labels encountered on the unique simple path from $i$ to
$j$, in traversal order. The empty path has product one; nonedge labels are unused.

Source: R. B. Bapat and S. Sivasubramanian, [*The product distance matrix of a tree and a bivariate zeta function of a graph*, §2, (2.1)](http://www.isid.ac.in/~rbb/expdist.pdf). -/
public noncomputable def kernel [Monoid R] (tree : G.IsTree) (w : V → V → R) : Matrix V V R :=
  .of fun i j => walkProd w (tree.existsUnique_path i j).exists.choose

private lemma along [Monoid R] (tree : G.IsTree) (w : V → V → R) {i j : V}
    (p : G.Walk i j) (hp : p.IsPath) : kernel tree w i j = walkProd w p := by
  unfold kernel; exact congrArg (walkProd w) ((tree.existsUnique_path i j).unique
    (tree.existsUnique_path i j).exists.choose_spec hp)
/-- **Reading an entry along a given simple path.** Any path certificate from $i$ to $j$
computes the same matrix entry by multiplying its dart labels in order. Even for a tree
with infinitely many vertices the path and this product are finite.

Source: Bapat and Sivasubramanian, [§2, (2.1)](http://www.isid.ac.in/~rbb/expdist.pdf),
for the oriented product along a tree path. -/
public theorem kernel_on_path [Monoid R] (t : G.IsTree) (w : V → V → R) {i j : V}
    (p : G.Walk i j) (hp : p.IsPath) :
    kernel t w i j = (p.darts.map (fun d => w d.fst d.snd)).prod :=
  along t w p hp
private lemma self [Monoid R] (tree : G.IsTree) (w : V → V → R) (i : V) : kernel tree w i i = 1 :=
  along tree w .nil .nil
private lemma single [Monoid R] (tree : G.IsTree) (w : V → V → R) {i j : V} (e : G.Adj i j) :
    kernel tree w i j = w i j := by
  rw [along tree w e.toWalk e.isPath_toWalk]; simp [walkProd, Adj.toWalk]
private lemma reverse_kernel [CommMonoid R] (tree : G.IsTree) (w : V → V → R) (i j : V) :
    kernel tree w j i = kernel tree (fun x y => w y x) i j := by
  obtain ⟨p, hp, _⟩ := tree.existsUnique_path i j
  rw [along tree _ p hp, along tree _ p.reverse hp.reverse]
  simp [walkProd, Walk.darts_reverse, List.map_reverse, List.map_map, Function.comp_def]

-- Removing a leaf does not change the unique path between retained vertices.
private abbrev Rest (a : V) := ↥({a}ᶜ : Set V)
private abbrev prune (G : SimpleGraph V) (a : V) := G.induce ({a}ᶜ : Set V)
private lemma prune_tree [Fintype V] [DecidableRel G.Adj] (t : G.IsTree) {a : V}
    (h : G.degree a = 1) : (prune G a).IsTree :=
  ⟨t.connected.induce_compl_singleton_of_degree_eq_one h, t.isAcyclic.induce _⟩
private lemma retain [Monoid R] (t : G.IsTree) {a : V} (t' : (prune G a).IsTree) (w : V → V → R)
    (i j : Rest a) : kernel t' (fun x y => w x.val y.val) i j = kernel t w i.val j.val := by
  let f := SimpleGraph.Embedding.induce (G := G) ({a}ᶜ : Set V)
  obtain ⟨p, hp, _⟩ := t'.existsUnique_path i j
  change kernel t' _ i j = kernel t w (f.toHom i) (f.toHom j)
  rw [along t' _ p hp, along t _ (p.map f.toHom) (hp.map f.injective)]
  unfold walkProd; rw [Walk.darts_map f.toHom p, List.map_map]; rfl
private lemma leaf_row [Monoid R] (t : G.IsTree) {a b : V} (edge : G.Adj a b)
    (t' : (prune G a).IsTree) (w : V → V → R) (x : Rest a) :
    kernel t w a x.val = w a b * kernel t w b x.val := by
  let f := SimpleGraph.Embedding.induce (G := G) ({a}ᶜ : Set V)
  obtain ⟨p, hp, _⟩ := t'.existsUnique_path (⟨b, edge.ne.symm⟩ : Rest a) x
  let q : G.Walk b x.val := p.map f.toHom
  have path : q.IsPath := hp.map f.injective
  have miss : a ∉ q.support := by
    intro mem; have eq := Walk.support_map f.toHom p
    obtain ⟨z, _, hz⟩ := List.mem_map.mp (eq ▸ (show a ∈ (p.map f.toHom).support from mem))
    exact z.prop hz
  rw [along t _ (q.cons edge) (path.cons miss), along t _ q path]
  simp [walkProd]

/-- **Local round-trip defect of an edge.** For the unordered pair $uv$, this is
$1 - w(u, v)w(v, u)$. Commutativity makes the quantity independent of which endpoint is
listed first; no symmetry of the two arc labels is required.

Source: Bapat and Sivasubramanian, [§2, Lemma 2.1](http://www.isid.ac.in/~rbb/expdist.pdf),
for the factors in the determinant. -/
@[expose] public def defect [CommRing R] (w : V → V → R) : Sym2 V → R :=
  Sym2.lift ⟨fun x y => 1 - w x y * w y x, fun _ _ => by dsimp; rw [mul_comm]⟩

private lemma split_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {a b : V}
    (edge : G.Adj a b) (only : ∀ c, G.Adj a c → c = b) (f : Sym2 V → ℕ) :
    ∑ e ∈ G.edgeFinset, f e = f s(a, b) + ∑ e ∈ (prune G a).edgeFinset, f (e.map Subtype.val) := by
  classical
  let em := (Function.Embedding.subtype (· ∈ ({a}ᶜ : Set V))).sym2Map
  have split : G.edgeFinset = insert s(a, b) ((prune G a).edgeFinset.map em) := by
    rw [map_edgeFinset_induce]; ext ⟨x, y⟩
    simp only [mem_edgeFinset, mem_insert, mem_inter, Finset.mk_mem_sym2_iff,
      Set.mem_toFinset, Set.mem_compl_iff, Set.mem_singleton_iff, mem_edgeSet]
    constructor
    · intro h; by_cases xa : x = a
      · subst x; exact .inl (by rw [only y h])
      by_cases ya : y = a
      · subst y; exact .inl (by rw [only x h.symm, Sym2.eq_swap])
      · exact .inr ⟨h, xa, ya⟩
    · rintro (eq | ⟨h, _, _⟩)
      · change s(x, y) = s(a, b) at eq; change s(x, y) ∈ G.edgeSet; rw [eq]; exact edge
      · exact h
  have notMem : s(a, b) ∉ (prune G a).edgeFinset.map em := by rw [map_edgeFinset_induce]; simp
  rw [split, sum_insert notMem, sum_map]; rfl

private def splitAt [DecidableEq V] (a : V) : Unit ⊕ Rest a ≃ V :=
  ((Equiv.Set.singleton a).symm.sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl {a})

private lemma leaf_split [Fintype V] [DecidableEq V] [CommRing R] (t : G.IsTree) {a b : V}
    (edge : G.Adj a b) (t' : (prune G a).IsTree) (w : V → V → R) :
    let P := transvection a b (-w a b); let Q := transvection b a (-w b a)
    (P * kernel t w * Q).submatrix (splitAt a) (splitAt a) =
      fromBlocks (diagonal (fun _ : Unit => defect w s(a, b))) 0 0
        (kernel t' (fun x y => w x.val y.val)) := by
  intro P Q; let M := kernel t w
  have col (i : Rest a) : M i.val a = M i.val b * w b a := by
    rw [show M i.val a = _ from reverse_kernel t w a i.val, leaf_row t edge t',
      ← reverse_kernel t w b i.val, mul_comm]
  have zero : (P * M) a b = 0 := by simp [P, M, self, single t w edge]
  ext (i | i) (j | j)
  · change (P * M * transvection b a (-w b a)) a a = _
    simp [mul_transvection_apply_same, zero, P, M, self, single t w edge.symm, defect]; ring
  · change (P * M * transvection b a (-w b a)) a j.val = 0
    rw [mul_transvection_apply_of_ne b a _ j.val (show j.val ≠ a from j.prop)]
    simp [P, M, leaf_row t edge t' w j]
  · change (P * M * transvection b a (-w b a)) i.val a = 0
    rw [mul_transvection_apply_same]
    simp only [P, transvection_mul_apply_of_ne a b i.val _ (show i.val ≠ a from i.prop), col]; ring
  · change (P * M * transvection b a (-w b a)) i.val j.val = _
    rw [mul_transvection_apply_of_ne b a _ j.val (show j.val ≠ a from j.prop)]
    change (transvection a b (-w a b) * M) i.val j.val = _
    rw [transvection_mul_apply_of_ne a b i.val _ (show i.val ≠ a from i.prop)]
    exact (retain t t' w i j).symm

private lemma diagonal_counts [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [CommRing R]
    (t : G.IsTree) (w : V → V → R) : ∃ (L U : Matrix V V R) (d : V → R),
    L.det = 1 ∧ U.det = 1 ∧ L * kernel t w * U = diagonal d ∧
    ((∀ i j, G.Adj i j → w i j = w j i) → U = Lᵀ) ∧
    ∀ f : R → ℕ, ∑ i, f (d i) = f 1 + ∑ e ∈ G.edgeFinset, f (defect w e) := by
  suffices prove : ∀ n (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj] (size : Fintype.card W = n) (t : H.IsTree) (w : W → W → R),
      ∃ (L U : Matrix W W R) (d : W → R), L.det = 1 ∧ U.det = 1 ∧
      L * kernel t w * U = diagonal d ∧ ((∀ i j, H.Adj i j → w i j = w j i) → U = Lᵀ) ∧
      ∀ f : R → ℕ, ∑ i, f (d i) = f 1 + ∑ e ∈ H.edgeFinset, f (defect w e)
      from prove _ V G rfl t w
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ size tree w
    classical
    cases subsingleton_or_nontrivial W with
    | inl sub =>
      let _ : Unique W := ⟨⟨tree.nonempty.some⟩, fun _ => Subsingleton.elim ..⟩
      have empty : H.edgeFinset = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
        induction e using Sym2.ind with | _ i j => exact (H.mem_edgeFinset.mp he).ne (sub.elim i j)
      refine ⟨1, 1, fun _ => 1, det_one, det_one, ?_, by simp, ?_⟩
      · ext i j; simp [sub.elim j i, self]
      · intro f; simp [empty]
    | inr nt =>
      obtain ⟨a, ha⟩ := tree.exists_vert_degree_one_of_nontrivial
      obtain ⟨b, edge, only⟩ := H.degree_eq_one_iff_existsUnique_adj.mp ha
      let s := prune_tree tree ha; let w' (x y : Rest a) := w x.val y.val
      have lt : Fintype.card (Rest a) < n := by
        rw [← size]
        exact Fintype.card_subtype_lt (p := fun x => x ∈ ({a}ᶜ : Set W)) (x := a) (by simp)
      obtain ⟨L, U, d, dl, du, eq, symmetric, counts⟩ := ih _ lt _ _ rfl s w'
      let e := splitAt a; let δ := defect w s(a, b); let diag := Sum.elim (fun _ : Unit => δ) d
      let extM (N : Matrix (Rest a) (Rest a) R) := fromBlocks (1 : Matrix Unit Unit R) 0 0 N
      let lift (N : Matrix (Rest a) (Rest a) R) := (extM N).submatrix e.symm e.symm
      let P := transvection a b (-w a b); let Q := transvection b a (-w b a)
      have detlift (N : Matrix (Rest a) (Rest a) R) : (lift N).det = N.det := by
        change ((extM N).submatrix e.symm e.symm).det = _
        rw [det_submatrix_equiv_self, show extM N = _ from rfl,
          det_fromBlocks_zero₂₁, det_one, one_mul]
      refine ⟨lift L * P, Q * lift U, diag ∘ e.symm, ?_, ?_, ?_, ?_, ?_⟩
      · rw [det_mul, detlift, dl, det_transvection_of_ne _ _ edge.ne, one_mul]
      · rw [det_mul, detlift, du, det_transvection_of_ne _ _ edge.ne.symm, mul_one]
      · have h := leaf_split tree edge s w
        change (P * kernel tree w * Q).submatrix e e =
          fromBlocks (diagonal (fun _ : Unit => δ)) 0 0 (kernel s w') at h
        have inner : extM L * (P * kernel tree w * Q).submatrix e e * extM U = diagonal diag := by
          rw [h]; simp [extM, fromBlocks_multiply, eq, fromBlocks_diagonal, diag]
        have out := congrArg
          (fun m : Matrix (Unit ⊕ Rest a) (Unit ⊕ Rest a) R => m.submatrix e.symm e.symm) inner
        rw [← submatrix_mul_equiv _ _ e.symm e.symm e.symm,
          ← submatrix_mul_equiv _ _ e.symm e.symm e.symm] at out
        simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
          submatrix_diagonal_equiv] at out
        change lift L * (P * kernel tree w * Q) * lift U = _ at out
        simpa only [Matrix.mul_assoc] using out
      · intro sym
        have smallSym : U = Lᵀ := symmetric (fun x y h => sym x.val y.val h)
        have pt : Q = Pᵀ := by simp [P, Q, transvection, sym a b edge, Matrix.transpose_single]
        rw [transpose_mul, pt, smallSym]; congr 1
        simp [lift, extM, fromBlocks_transpose, transpose_submatrix]
      · intro f; rw [← e.sum_comp (fun i => f ((diag ∘ e.symm) i))]
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type, diag,
          Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, counts]
        rw [split_sum edge only]
        have ed : ∀ z : Sym2 (Rest a), defect w' z = defect w (z.map Subtype.val) := by
          rintro ⟨x, y⟩; rfl
        simp only [ed, δ]; ac_rfl

/-- **Division-free diagonal form for tree path products.** For a finite tree over any
commutative ring, left and right changes of basis of determinant one bring the product distance
matrix to
a diagonal whose entries, with multiplicities, are one root entry $1$ and one round-trip
defect for each edge. In particular the diagonal equivalence remains valid at zero pivots.
For symmetric arc labels the two changes of basis are transposes of one another.

Sources:
- R. B. Bapat and S. Sivasubramanian, [*The product distance matrix of a tree and a bivariate zeta function of a graph*, §2, Lemma 2.1 and (2.2)](http://www.isid.ac.in/~rbb/expdist.pdf), for the directed weights and leaf reduction.
- Bapat and Sivasubramanian, [*Product distance matrix of a tree with matrix weights*, Lemma 1, pp. 147–149](https://www.math.iitb.ac.in/~krishnan/final_product_distance_matrix_weights.pdf#page=3), for the unimodular diagonalization with one matrix weight per edge. Its scalar case gives the symmetric congruence.
- Bapat and Sivasubramanian, [*The Smith normal form of product distance matrices*, proof of Theorem 3, pp. 49–50](https://www.math.iitb.ac.in/~krishnan/Final_snf_product_distance.pdf#page=5), for paired row and column elimination of symmetric leaf blocks over a principal ideal domain. Here opposite labels may differ and the coefficient ring need not be a domain. -/
public theorem diagonal_form [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [CommRing R]
    (t : G.IsTree) (w : V → V → R) : ∃ (L U : Matrix V V R) (d : V → R),
    L.det = 1 ∧ U.det = 1 ∧ L * kernel t w * U = diagonal d ∧
    ((∀ i j, G.Adj i j → w i j = w j i) → U = Lᵀ) ∧
    univ.val.map d = 1 ::ₘ G.edgeFinset.val.map (defect w) := by
  classical
  obtain ⟨L, U, d, dl, du, eq, symmetric, counts⟩ := diagonal_counts t w
  refine ⟨L, U, d, dl, du, eq, symmetric, Multiset.ext.mpr (fun x => ?_)⟩
  have h := counts (fun y => if x = y then 1 else 0)
  simpa only [sum_boole, Multiset.count_cons, Multiset.count_map, Multiset.countP_eq_card_filter,
    ← Finset.filter_val, ← Finset.card_def, Function.comp_apply, Nat.cast_id, add_comm] using h

/-- **Determinant of the product distance matrix.** For a finite tree with independent
weights on both directions of each edge in any commutative ring, the determinant is the
product of the local round-trip defects over the unordered edges. The one-vertex tree
has determinant one. The formula does not require nonzero or invertible weights.

Source: Bapat and Sivasubramanian, [§2, Lemma 2.1](http://www.isid.ac.in/~rbb/expdist.pdf). -/
public theorem det_kernel [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [CommRing R]
    (t : G.IsTree) (w : V → V → R) : (kernel t w).det = ∏ e ∈ G.edgeFinset, defect w e := by
  obtain ⟨L, U, d, dl, du, eq, _, labels⟩ := diagonal_form t w
  have h := congrArg Matrix.det eq
  rw [det_mul, det_mul, dl, du, one_mul, mul_one, det_diagonal] at h
  rw [h, prod_eq_multiset_prod, labels, Multiset.prod_cons, one_mul, prod_eq_multiset_prod]

private lemma toward [Monoid R] (t : G.IsTree) (w : V → V → R) {i j : V} (ne : i ≠ j) :
    ∃ a, G.Adj i a ∧ kernel t w i j = w i a * kernel t w a j ∧
      ∀ b, G.Adj i b → b ≠ a → kernel t w b j = w b i * kernel t w i j := by
  obtain ⟨p, hp, _⟩ := t.existsUnique_path i j
  cases p with
  | nil => exact (ne rfl).elim
  | @cons i a j edge p =>
    have tail := hp.of_cons
    have total := along t w (p.cons edge) hp
    refine ⟨a, edge, ?_, ?_⟩
    · rw [total, along t w p tail]; simp [walkProd]
    · intro b eb diff
      have miss : b ∉ (p.cons edge).support := fun mem =>
        diff (by simpa using t.isAcyclic.eq_snd_of_adj_start hp eb mem)
      rw [along t w ((p.cons edge).cons eb.symm) (hp.cons miss), total]; simp [walkProd]

section Inverse
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Field R]

/-- **Sparse inverse candidate for a tree product matrix.** Over a field, each neighbor $j$
contributes
$w_{ij}w_{ji}/(1 - w_{ij}w_{ji})$ to the unit diagonal at $i$. The $ij$ entry on an arc is
$-w_{ij}/(1 - w_{ij}w_{ji})$, and every other off-diagonal entry vanishes. It is defined for a
finite graph; on a tree
with nonzero defects it gives the inverse.

Source: Bapat and Sivasubramanian, [§2, Theorem 2.2](http://www.isid.ac.in/~rbb/expdist.pdf). -/
@[expose] public noncomputable def precision (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → R) : Matrix V V R :=
  diagonal (fun i => 1 + ∑ b ∈ G.neighborFinset i, w i b * w b i / defect w s(i, b)) -
    Matrix.of (fun i j => if G.Adj i j then w i j / defect w s(i, j) else 0)

private lemma action (t : G.IsTree) (w : V → V → R) (i j : V) :
    (precision G w * kernel t w) i j = kernel t w i j + ∑ b ∈ G.neighborFinset i,
      (w i b * w b i / defect w s(i, b) * kernel t w i j -
        w i b / defect w s(i, b) * kernel t w b j) := by
  rw [precision, sub_mul, Matrix.sub_apply, diagonal_mul, add_mul, one_mul, Finset.sum_mul,
    sum_sub_distrib]
  have row : ((Matrix.of fun i j => if G.Adj i j then w i j / defect w s(i, j) else 0) *
      kernel t w) i j =
      ∑ b ∈ G.neighborFinset i, w i b / defect w s(i, b) * kernel t w b j := by
    rw [Matrix.mul_apply]; simp only [Matrix.of_apply, ite_mul, zero_mul, ← sum_filter]
    congr 1; ext b; simp
  rw [row]; ring

/-- **Inverse and exact singularity criterion.** For any specialization to a field, the
product distance matrix of a finite tree is invertible exactly when opposite labels on
no edge multiply to one. Under that condition its inverse is the stated sparse matrix.
In particular either or both labels may vanish.

Source: Bapat and Sivasubramanian, [§2, Lemma 2.1 and Theorem 2.2](http://www.isid.ac.in/~rbb/expdist.pdf),
for the determinant and inverse with formal arc weights. -/
public theorem inverse_formula (t : G.IsTree) (w : V → V → R) :
    (IsUnit (kernel t w) ↔ ∀ e ∈ G.edgeFinset, defect w e ≠ 0) ∧
      ((∀ e ∈ G.edgeFinset, defect w e ≠ 0) → (kernel t w)⁻¹ = precision G w) := by
  classical
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_kernel, prod_ne_zero_iff]
  · intro good; apply inv_eq_left_inv; ext i j; rw [action]
    by_cases eq : i = j
    · subst j; rw [self, Matrix.one_apply_eq, add_eq_left]
      apply sum_eq_zero; intro b hb; rw [single t w ((G.mem_neighborFinset ..).mp hb).symm]; ring
    · obtain ⟨a, edge, path, away⟩ := toward t w eq
      have ha := (G.mem_neighborFinset ..).mpr edge
      rw [sum_eq_single_of_mem a ha, Matrix.one_apply_ne eq, path]
      · have non := good s(i, a) (G.mem_edgeFinset.mpr edge)
        change 1 - w i a * w a i ≠ 0 at non
        change _ + (w i a * w a i / (1 - w i a * w a i) * _ - w i a / (1 - w i a * w a i) * _) = 0
        field_simp [non]; ring
      · intro b hb ne; rw [away b ((G.mem_neighborFinset ..).mp hb) ne]; ring

omit [DecidableRel G.Adj] in
/-- **Recovering edges from a nonsingular product matrix.** In a finite tree, if at least one
orientation of every edge has nonzero weight, two distinct vertices are adjacent exactly when
at least one of the corresponding off-diagonal inverse entries is nonzero. A weight
need not be nonzero in both directions.

Source: Bapat and Sivasubramanian, [§2, Theorem 2.2](http://www.isid.ac.in/~rbb/expdist.pdf),
for the inverse entries; the support criterion takes account of vanishing labels. -/
public theorem recover_edges (t : G.IsTree) (w : V → V → R) (inv : IsUnit (kernel t w))
    (visible : ∀ i j, G.Adj i j → w i j ≠ 0 ∨ w j i ≠ 0) {i j : V} (ne : i ≠ j) :
    G.Adj i j ↔ (kernel t w)⁻¹ i j ≠ 0 ∨ (kernel t w)⁻¹ j i ≠ 0 := by
  classical
  obtain ⟨criterion, formula⟩ := inverse_formula t w
  have good := criterion.mp inv
  rw [formula good]; by_cases adj : G.Adj i j
  · have a := good s(i, j) (G.mem_edgeFinset.mpr adj)
    have b := good s(j, i) (G.mem_edgeFinset.mpr adj.symm)
    simpa [precision, diagonal_apply, ne, Ne.symm ne, adj, adj.symm, a, b] using visible i j adj
  · simp [precision, ne, Ne.symm ne, adj, show ¬G.Adj j i from fun h => adj h.symm]

end Inverse

/-- **Constant labels give exponential graph distance.** With every oriented label equal
to $q$, the path product from $i$ to $j$ in a tree is $q^{d(i, j)}$, including one on the
diagonal. This identification requires no finiteness and no division.

Source: Bapat and Sivasubramanian, [§§1–2, (2.1)](http://www.isid.ac.in/~rbb/expdist.pdf),
following Bapat, Lal and Pati for the exponential matrix. -/
public theorem uniform_entries [Monoid R] (t : G.IsTree) (q : R) (i j : V) :
    kernel t (fun _ _ => q) i j = q ^ G.dist i j := by
  obtain ⟨p, hp, sz⟩ := t.connected.exists_path_of_dist i j
  rw [along t _ p hp, walkProd, List.map_const', List.prod_replicate, Walk.length_darts, sz]

/-- **Exponential distance determinant of a tree.** On $n$ vertices the determinant of
$(q^{d(i, j)})$ is $(1 - q ^ 2)^{n-1}$, valid as a ring identity even when this determinant
vanishes. Thus it depends only on the vertex count and not the tree shape.

Source: Bapat, Lal and Pati, as credited in Bapat and Sivasubramanian,
[§1, Theorem 1.1](http://www.isid.ac.in/~rbb/expdist.pdf). -/
public theorem uniform_det [Fintype V] [DecidableEq V] [CommRing R] (t : G.IsTree) (q : R) :
    (Matrix.of fun i j => q ^ G.dist i j).det = (1 - q ^ 2) ^ (Fintype.card V - 1) := by
  classical
  have eq : (Matrix.of fun i j => q ^ G.dist i j) = kernel t (fun _ _ => q) :=
    Matrix.ext fun i j => (uniform_entries t q i j).symm
  rw [eq, det_kernel]; have same (e : Sym2 V) : defect (fun _ _ : V => q) e = 1 - q ^ 2 := by
    induction e using Sym2.ind with | _ i j => simp [defect, pow_two]
  simp only [same, prod_const]; congr 1; have h := t.card_edgeFinset; omega

/-- **Rank at every field specialization.** For a finite tree over a field, the rank of the product
distance matrix equals one plus the number of edges whose two labels do not multiply to one.
Equivalently, each vanishing round-trip defect contributes exactly one independent kernel
dimension, even when several such edges share a vertex.

Source: Bapat and Sivasubramanian, [§2, Lemma 2.1](http://www.isid.ac.in/~rbb/expdist.pdf),
for the local determinant factors; this specializes the division-free diagonal form. -/
public theorem rank_kernel [Fintype V] [DecidableRel G.Adj] [Field R] [DecidableEq R]
    (t : G.IsTree) (w : V → V → R) :
    (kernel t w).rank = 1 + (G.edgeFinset.filter (fun e => defect w e ≠ 0)).card := by
  classical
  obtain ⟨L, U, d, dl, du, eq, symmetric, counts⟩ := diagonal_counts t w
  have rank := congrArg Matrix.rank eq
  rw [rank_mul_eq_left_of_isUnit_det U _ (du ▸ isUnit_one),
    rank_mul_eq_right_of_isUnit_det L _ (dl ▸ isUnit_one), rank_diagonal] at rank
  have h := counts (fun x => if x ≠ 0 then 1 else 0)
  simp only [Fintype.card_subtype, ne_eq] at rank; rw [rank]
  simpa only [sum_boole, one_ne_zero, not_false_eq_true, ite_true, Nat.cast_id, ne_eq] using h

/-- **Positivity of a symmetric tree product matrix.** For a finite tree with real labels equal
in both directions of each edge, the path product matrix is positive semidefinite exactly when
each edge label has absolute value at most one. It is positive definite exactly when
all those inequalities are strict. Labels on nonedges are unrestricted.

Source: Bapat and Sivasubramanian, [*Product distance matrix of a tree with matrix weights*,
Lemma 1, pp. 147–149](https://www.math.iitb.ac.in/~krishnan/final_product_distance_matrix_weights.pdf#page=3), for the congruence in the symmetric scalar case.
The real positivity criteria are the sign conditions on its diagonal entries. -/
public theorem positivity_criteria [Finite V] (t : G.IsTree) (w : V → V → ℝ)
    (sym : ∀ i j, G.Adj i j → w i j = w j i) :
    ((kernel t w).PosSemidef ↔ ∀ i j, G.Adj i j → |w i j| ≤ 1) ∧
    ((kernel t w).PosDef ↔ ∀ i j, G.Adj i j → |w i j| < 1) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨L, U, d, dl, _, eq, transpose, labels⟩ := diagonal_form t w
  have congr : L * kernel t w * Lᴴ = diagonal d := by
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose sym, eq]
  have psd : (kernel t w).PosSemidef ↔ ∀ i, 0 ≤ d i := by
    rw [← posSemidef_diagonal_iff, ← congr]
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (L.isUnit_iff_isUnit_det.mpr (dl ▸ isUnit_one))).symm
  have diag_test (p : ℝ → Prop) : (∀ i, p (d i)) ↔ p 1 ∧ ∀ e ∈ G.edgeFinset, p (defect w e) := by
    have eq := congrArg (fun l : Multiset ℝ => ∀ a ∈ l, p a) labels
    simpa only [Multiset.forall_mem_map_iff, Finset.mem_val, mem_univ, true_implies,
      Multiset.mem_cons, forall_eq_or_imp] using Iff.of_eq eq
  have entries (p : ℝ → Prop) : (∀ e ∈ G.edgeFinset, p (defect w e)) ↔
      ∀ i j, G.Adj i j → p (1 - (w i j) ^ 2) := by
    constructor
    · intro h i j edge
      simpa [defect, ← sym i j edge, pow_two] using h s(i, j) (G.mem_edgeFinset.mpr edge)
    · rintro hyp ⟨i, j⟩ he; have edge : G.Adj i j := G.mem_edgeFinset.mp he
      simpa [defect, ← sym i j edge, pow_two] using hyp i j edge
  have sem : (kernel t w).PosSemidef ↔ ∀ i j, G.Adj i j → |w i j| ≤ 1 := by
    rw [psd, diag_test, entries]; simp only [zero_le_one, true_and]
    apply forall_congr'; intro i; apply forall_congr'; intro j; apply imp_congr_right; intro _
    rw [sub_nonneg, sq_le_one_iff_abs_le_one]
  refine ⟨sem, ?_⟩
  constructor
  · intro pd i j edge; have cap := sem.mp pd.posSemidef i j edge
    have non := (entries (· ≠ 0)).mp ((inverse_formula t w).1.mp pd.isUnit) i j edge
    apply lt_of_le_of_ne cap; intro h; apply non; rw [← sq_abs, h]; norm_num
  · intro h; have semi := sem.mpr fun i j e => (h i j e).le
    apply semi.posDef_iff_isUnit.mpr; apply (inverse_formula t w).1.mpr; apply (entries (· ≠ 0)).mpr
    intro i j e; exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (h i j e))).ne'

/-- **Nullity counts singular edges.** For a finite tree over a field, the kernel dimension of the
path product operator is the number of unordered edges whose two oriented labels multiply
to one. Edges with product one are counted separately, even within the same subtree.

Source: Bapat and Sivasubramanian, [§2, Lemma 2.1](http://www.isid.ac.in/~rbb/expdist.pdf),
for the defect factors; the nullity is a consequence of the diagonal form. -/
public theorem nullity_kernel [Fintype V] [DecidableRel G.Adj] [Field R] [DecidableEq R]
    (t : G.IsTree) (w : V → V → R) : Module.finrank R (kernel t w).mulVecLin.ker =
      (G.edgeFinset.filter (fun e => defect w e = 0)).card := by
  have dim := (kernel t w).mulVecLin.finrank_range_add_finrank_ker
  change (kernel t w).rank + _ = _ at dim
  rw [rank_kernel, Module.finrank_fintype_fun_eq_card] at dim
  have counts := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e => defect w e = 0)
  have size := t.card_edgeFinset
  change (G.edgeFinset.filter (fun e => defect w e = 0)).card +
    (G.edgeFinset.filter (fun e => defect w e ≠ 0)).card = G.edgeFinset.card at counts
  rw [← size, ← counts] at dim; omega

end SimpleGraph.TreeProduct
