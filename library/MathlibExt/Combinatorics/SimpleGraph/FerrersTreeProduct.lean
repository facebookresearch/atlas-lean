/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreeVertexWeights
import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Spanning trees of chain graphs

Assume nested row neighborhoods on labeled edge pairs. A rank-one update of
the weighted Laplacian becomes triangular when rows are ordered by neighborhood size and
columns are inserted just before the smallest row using them.
-/

open Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree numSpanningTrees)

namespace SimpleGraph

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
variable (F : Finset (P × Q))

/-- **Bipartite graph of a labeled edge board.** For a finite set of allowed row–column
pairs, create one vertex for each row and each column, keeping the two vertex types disjoint.
Only the listed pairs give edges; unused labels remain isolated.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[§1, pp. 1–2](https://arxiv.org/pdf/0706.2918#page=2), for Ferrers boards. The construction
here also allows boards without nested neighborhoods. -/
@[expose] public def edgeBoardGraph : SimpleGraph (P ⊕ Q) where
  Adj
    | .inl i, .inr j | .inr j, .inl i => (i, j) ∈ F
    | _, _ => False
  symm := ⟨by rintro (i | i) (j | j) h <;> exact h⟩
  loopless := ⟨by rintro (i | i) h <;> exact h⟩

public instance edgeBoardDecidableAdj : DecidableRel (edgeBoardGraph F).Adj := by
  rintro (i | i) (j | j) <;> dsimp [edgeBoardGraph] <;> infer_instance

private abbrev board := edgeBoardGraph F
private abbrev rowN (i : P) := univ.filter (fun j : Q => (i, j) ∈ F)
private abbrev colN (j : Q) := univ.filter (fun i : P => (i, j) ∈ F)

-- Number rows weakly below the current row, and rows not using a specified column.
-- Doubling and interleaving these two ranks gives a strict comparison for every
-- mixed pair; no arbitrary ordering of equal neighborhoods is required.
private def level : P ⊕ Q → ℕ
  | .inl i => 2 * (univ.filter (fun k => rowN F k ⊆ rowN F i)).card
  | .inr j => 2 * (univ.filter (fun k : P => (k, j) ∉ F)).card + 1

private lemma compare_level
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F))
    (i : P) (j : Q) :
    ((i, j) ∈ F → level F (.inr j) < level F (.inl i)) ∧
      ((i, j) ∉ F → level F (.inl i) < level F (.inr j)) := by
  let low := univ.filter (fun k => rowN F k ⊆ rowN F i)
  let miss := univ.filter (fun k : P => (k, j) ∉ F)
  change (_ → 2 * miss.card + 1 < 2 * low.card) ∧ (_ → 2 * low.card < 2 * miss.card + 1)
  constructor
  · intro hit
    have subset : miss ⊆ low := by
      intro k hk; have no : (k, j) ∉ F := (mem_filter.mp hk).2
      apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      rcases chain k i with h | h
      · intro t ht; simpa [rowN] using h t (show (k, t) ∈ F from (mem_filter.mp ht).2)
      · exact False.elim (no (h _ hit))
    have lt : miss.card < low.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset, fun eq => by
      have hi : i ∈ low := mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
      rw [← eq] at hi; exact (mem_filter.mp hi).2 hit⟩)
    omega
  · intro no; have sub : low ⊆ miss := by
      intro k hk; refine mem_filter.mpr ⟨mem_univ _, fun hit => no ?_⟩
      exact (mem_filter.mp ((mem_filter.mp hk).2 (mem_filter.mpr ⟨mem_univ _, hit⟩))).2
    have := card_le_card sub; omega

variable (x : P → ℝ) (y : Q → ℝ)
private abbrev w := Sum.elim x y
private abbrev cost (e : Sym2 (P ⊕ Q)) := (e.map (w x y)).mul
private noncomputable abbrev net := EndpointMapMultigraph.laplacian
  (fun d : (board F).Dart => d.fst) (fun d => d.snd) (fun d => cost x y d.edge / 2)
private abbrev a : P ⊕ Q → ℝ := Sum.elim x (fun _ => 0)
private abbrev b : P ⊕ Q → ℝ := Sum.elim (fun _ => 0) y
private noncomputable abbrev M := net F x y + vecMulVec (a (Q := Q) x) (b (P := P) y)

private lemma triangular
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F))
    {i j : P ⊕ Q} (ne : i ≠ j)
    (back : level F j ≤ level F i) : M F x y i j = 0 := by
  have entry := EndpointMapMultigraph.laplacian_dart_apply (board F) (cost x y) i j
  change net F x y i j + a x i * b y j = 0
  rw [show net F x y i j = _ from entry, ite_eq_right ne]
  cases i with
  | inl i => cases j with
    | inl j => simp [board, edgeBoardGraph, b]
    | inr j =>
      have hit : (i, j) ∈ F := by
        by_contra no; exact (not_lt_of_ge back) ((compare_level F chain i j).2 no)
      change (if (i, j) ∈ F then -(x i * y j) else 0) + x i * y j = 0; simp [hit]
  | inr k => cases j with
    | inl i =>
      have no : (i, k) ∉ F := fun h => (not_lt_of_ge back) ((compare_level F chain i k).1 h)
      change (if (i, k) ∈ F then -(y k * x i) else 0) + 0 * 0 = 0; simp [no]
    | inr j => simp [board, edgeBoardGraph, a]

private lemma diagonal_left (i : P) : M F x y (.inl i) (.inl i) = x i * ∑ j ∈ rowN F i, y j := by
  change net F x y _ _ + x i * 0 = _
  rw [show net F x y _ _ = _ from
    EndpointMapMultigraph.laplacian_dart_apply (board F) (cost x y) (.inl i) (.inl i)]
  simp only [↓reduceIte, mul_zero, add_zero]
  rw [show (board F).neighborFinset (.inl i) = univ.filter ((board F).Adj (.inl i)) by ext; simp]
  rw [sum_filter, Fintype.sum_sum_type]
  simp [board, edgeBoardGraph, cost, w, Sum.elim, mul_sum, mul_ite, rowN, sum_filter]

private lemma diagonal_right (j : Q) : M F x y (.inr j) (.inr j) = y j * ∑ i ∈ colN F j, x i := by
  change net F x y _ _ + 0 * y j = _
  rw [show net F x y _ _ = _ from
    EndpointMapMultigraph.laplacian_dart_apply (board F) (cost x y) (.inr j) (.inr j)]
  simp only [↓reduceIte, zero_mul, add_zero]
  rw [show (board F).neighborFinset (.inr j) = univ.filter ((board F).Adj (.inr j)) by ext; simp]
  rw [sum_filter, Fintype.sum_sum_type]
  simp [board, edgeBoardGraph, cost, w, Sum.elim, mul_sum, mul_ite, colN, sum_filter]

/-- **Ferrers spanning-tree product with vertex weights.** Take a finite bipartite graph
with at least one vertex and nested row neighborhoods. Give each edge the product of its
endpoint labels in the reals.
The weighted tree sum times the two part-weight sums equals the product of all weighted
degrees. This identity needs no division, connectivity or positivity.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[Theorem 2.1, pp. 2–3](https://arxiv.org/pdf/0706.2918#page=3), for the factored tree
enumerator without isolates. The cross-multiplied form here also covers isolates. -/
public theorem ferrers_weighted_tree_product [Nonempty (P ⊕ Q)]
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F)) :
    (∑ i, x i) * (∑ j, y j) *
      (∑ᶠ T : {T : (edgeBoardGraph F).Subgraph // IsSpanningTree T},
        ∏ᶠ e ∈ T.val.edgeSet, (e.map (Sum.elim x y)).mul) =
      (∏ i, x i * ∑ j ∈ univ.filter (fun j => (i, j) ∈ F), y j) *
        ∏ j, y j * ∑ i ∈ univ.filter (fun i => (i, j) ∈ F), x i := by
  classical
  have result := (board F).det_weightedLaplacian_add_vecMulVec (cost x y) (a x) (b y)
  change (M F x y).det = _ at result
  simp only [a, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero,
    add_zero, zero_add] at result
  rw [← result]
  let key (v : P ⊕ Q) := toLex (level F v,(Fintype.equivFin (P ⊕ Q) v).val)
  let _ : LinearOrder (P ⊕ Q) := LinearOrder.lift' key (fun i j h =>
    (Fintype.equivFin _).injective (Fin.ext (congrArg (fun t => (ofLex t).2) h)))
  have upper : (M F x y).IsUpperTriangular := by
    intro i j lt
    have strict : key j < key i := lt
    have le : level F j ≤ level F i :=
      (Prod.Lex.le_iff.mp strict.le).elim (fun h => h.le) (fun h => h.1.le)
    exact triangular F x y chain (ne_of_gt lt) le
  rw [det_of_isUpperTriangular upper, Fintype.prod_sum_type]
  simp_rw [diagonal_left, diagonal_right]


omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] in
private lemma enum_eq [Finite P] [Finite Q] {R : Type*} [CommSemiring R] (z : P ⊕ Q → R) :
    (board F).vertexTreeEnumerator z =
      ∑ᶠ T : {T : (board F).Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.val.edgeSet, (e.map z).mul := by
  classical
  let _ := Fintype.ofFinite {T : (board F).Subgraph // IsSpanningTree T}
  rw [finsum_eq_sum_of_fintype]; rfl

section Enumerator

variable {R : Type*} [CommSemiring R]

private def productForm (i₀ : P) (j₀ : Q) (z : P ⊕ Q → R) : R :=
  (∏ v, z v) * (∏ i ∈ univ.erase i₀, ∑ j ∈ rowN F i, z (.inr j)) *
    ∏ j ∈ univ.erase j₀, ∑ i ∈ colN F j, z (.inl i)

private lemma map_form {K : Type*} [CommSemiring K] (f : R →+* K) (i₀ : P) (j₀ : Q)
    (z : P ⊕ Q → R) : f (productForm F i₀ j₀ z) = productForm F i₀ j₀ (f ∘ z) := by
  simp [productForm]

end Enumerator

private lemma positive_product
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F))
    (i₀ : P) (j₀ : Q)
    (hr : ∀ j, (i₀, j) ∈ F) (hc : ∀ i, (i, j₀) ∈ F) (z : P ⊕ Q → ℝ) (pos : ∀ v, 0 < z v) :
    (board F).vertexTreeEnumerator z = productForm F i₀ j₀ z := by
  classical
  let _ : Nonempty P := ⟨i₀⟩; let _ : Nonempty Q := ⟨j₀⟩
  let x (i : P) := z (.inl i); let y (j : Q) := z (.inr j)
  have h := ferrers_weighted_tree_product F x y chain
  have e : Sum.elim x y = z := by funext v; cases v <;> rfl
  rw [e, ← enum_eq] at h
  change (∑ i, x i) * (∑ j, y j) * (board F).vertexTreeEnumerator z =
    (∏ i, x i * ∑ j ∈ rowN F i, y j) * ∏ j, y j * ∑ i ∈ colN F j, x i at h
  rw [prod_mul_distrib, prod_mul_distrib,
    ← prod_erase_mul _ (fun i => ∑ j ∈ rowN F i, y j) (mem_univ i₀),
    ← prod_erase_mul _ (fun j => ∑ i ∈ colN F j, x i) (mem_univ j₀)] at h
  rw [show rowN F i₀ = univ by ext; simp [rowN, hr],
    show colN F j₀ = univ by ext; simp [colN, hc]] at h
  apply mul_left_cancel₀ (b := (board F).vertexTreeEnumerator z) (a := (∑ i, x i) * ∑ j, y j)
    (mul_ne_zero (sum_pos (fun i _ => pos (.inl i)) univ_nonempty).ne'
      (sum_pos (fun j _ => pos (.inr j)) univ_nonempty).ne')
  rw [h]; dsimp only [productForm]; rw [Fintype.prod_sum_type]; dsimp only [x, y]; ring

-- The identity has integer coefficients. Proving it on a Cartesian product of
-- infinite positive integer sets avoids dividing by a specialized zero part sum.
private lemma polynomial_product
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F))
    (i₀ : P) (j₀ : Q)
    (hr : ∀ j, (i₀, j) ∈ F) (hc : ∀ i, (i, j₀) ∈ F) :
    (board F).vertexTreeEnumerator (MvPolynomial.X (σ := P ⊕ Q) (R := ℤ)) =
      productForm F i₀ j₀ MvPolynomial.X := by
  classical
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℤ)) (fun _ => Set.Ioi_infinite _)
  intro z pos; rw [vertexTreeEnumerator_map, map_form]
  have ev : MvPolynomial.eval z ∘ MvPolynomial.X = z := funext (fun i => MvPolynomial.eval_X _)
  rw [ev]; apply (Int.cast_injective (α := ℝ)); change Int.castRingHom ℝ _ = Int.castRingHom ℝ _
  rw [vertexTreeEnumerator_map, map_form]; apply positive_product F chain i₀ j₀ hr hc; intro v
  change (0 : ℝ) < (z v : ℝ); exact_mod_cast (show (0 : ℤ) < z v from pos v trivial)

/-- **Ehrenborg–van Willigenburg factorization for Ferrers graphs.** Suppose the rows of
a finite bipartite edge board have nested neighborhoods. Choose a row and a column meeting
every opposite vertex. The tree enumerator is the product of all vertex labels, all row
neighbor-sums except the chosen row's, and all column neighbor-sums except the chosen column's.
The formula uses no divisions and permits any commutative semiring, even when a part-weight sum
vanishes.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[Theorem 2.1, pp. 2–3](https://arxiv.org/pdf/0706.2918#page=3), stated in vertex indeterminates.
The identity over an arbitrary commutative semiring is not stated there and is derived here by
specializing the same natural-coefficient polynomial. -/
public theorem ferrers_tree_factorization {R : Type*} [CommSemiring R]
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F))
    (i₀ : P) (j₀ : Q) (hr : ∀ j, (i₀, j) ∈ F) (hc : ∀ i, (i, j₀) ∈ F) (z : P ⊕ Q → R) :
    (edgeBoardGraph F).vertexTreeEnumerator z = (∏ v, z v) *
      (∏ i ∈ univ.erase i₀, ∑ j ∈ univ.filter (fun j => (i, j) ∈ F), z (.inr j)) *
        ∏ j ∈ univ.erase j₀, ∑ i ∈ univ.filter (fun i => (i, j) ∈ F), z (.inl i) := by
  let g := MvPolynomial.map (σ := P ⊕ Q) (Nat.castRingHom ℤ)
  have poly : (board F).vertexTreeEnumerator (MvPolynomial.X (σ := P ⊕ Q) (R := ℕ)) =
      productForm F i₀ j₀ MvPolynomial.X := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) (fun _ _ h => Int.ofNat_inj.mp h)
    rw [vertexTreeEnumerator_map, map_form, show g ∘ MvPolynomial.X = MvPolynomial.X from
      funext (fun _ => MvPolynomial.map_X ..)]
    exact polynomial_product F chain i₀ j₀ hr hc
  have h := congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom R) z) poly
  rw [vertexTreeEnumerator_map, map_form,
    show (MvPolynomial.eval₂Hom (Nat.castRingHom R) z) ∘ MvPolynomial.X = z from
    funext (fun i => MvPolynomial.eval₂Hom_X' ..)] at h; exact h

/-- **Degree product counts spanning trees of a chain graph.** For a nonempty finite vertex
set split into two parts with nested row neighborhoods, the spanning-tree count times the product
of the two part sizes is the product of all row and column degrees. Isolated vertices are allowed.

Sources:
- R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
  [Theorem 2.1, p. 3](https://arxiv.org/pdf/0706.2918#page=3), for Ferrers graphs without
  isolates, in the form omitting the universal row and column.
- Christian Go, Khwa Zhong Xuan, Xinyu Luo and Matthew T. Stamps, *Spanning tree enumeration via
  triangular rank-one perturbations of graph Laplacians*,
  [Theorem 2.10, p. 7](https://arxiv.org/pdf/2103.13596#page=7), for the count as the product of
  all degrees divided by the product of the part sizes, on Ferrers graphs.

The identity with isolated vertices is not stated there and is proved here. -/
public theorem ferrers_numSpanningTrees [Nonempty (P ⊕ Q)]
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F)) :
    Fintype.card P * Fintype.card Q * numSpanningTrees (edgeBoardGraph F) =
      (∏ i : P, (univ.filter (fun j : Q => (i, j) ∈ F)).card) *
        ∏ j : Q, (univ.filter (fun i : P => (i, j) ∈ F)).card := by
  have h := ferrers_weighted_tree_product F (fun _ => 1) (fun _ => 1) chain
  have e : Sum.elim (fun _ : P => (1 : ℝ)) (fun _ : Q => 1) = fun _ => 1 := by
    funext v; cases v <;> rfl
  rw [e, ← enum_eq, vertexTreeEnumerator_one] at h; simp only [sum_const, nsmul_eq_mul, mul_one,
    one_mul, card_univ] at h; exact_mod_cast h


open Classical in
/-- **Degree distribution at a marked row of a Ferrers spanning tree.** On a finite board
with nested rows and a universal row and column, mark a row $r$. After removing the factor
for the universal column, a column of size $d$ contributes $X+d-1$ if it sees $r$, and $d$
otherwise. Multiply by $X$ and by all row sizes except that of the chosen universal row.
The coefficient of $X^k$ counts trees in which $r$ has degree $k$.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[Theorem 2.1, pp. 2–3](https://arxiv.org/pdf/0706.2918#page=3), for the multivariate
factorization. The one-row degree distribution is not stated there and is derived here as a
specialization. -/
public theorem ferrers_row_degree_count
    (chain : ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F))
    (i₀ r : P) (j₀ : Q)
    (hr : ∀ j, (i₀, j) ∈ F) (hc : ∀ i, (i, j₀) ∈ F) (k : ℕ) :
    let d (j : Q) := (univ.filter (fun i : P => (i, j) ∈ F)).card
    let p : Polynomial ℕ := Polynomial.X *
      (∏ i ∈ univ.erase i₀, ((univ.filter (fun j : Q => (i, j) ∈ F)).card : Polynomial ℕ)) *
        ∏ j ∈ univ.erase j₀, if (r, j) ∈ F then Polynomial.X + ((d j - 1 : ℕ) : Polynomial ℕ)
          else (d j : Polynomial ℕ)
    Nat.card {T : {T : (edgeBoardGraph F).Subgraph // IsSpanningTree T} //
      T.val.spanningCoe.degree (.inl r) = k} = p.coeff k := by
  classical
  let z (v : P ⊕ Q) : Polynomial ℕ := if v = .inl r then Polynomial.X else 1
  rw [← vertexTreeEnumerator_coeff_degree]; apply congrArg (fun q : Polynomial ℕ => q.coeff k)
  change (board F).vertexTreeEnumerator z = _
  rw [ferrers_tree_factorization F chain i₀ j₀ hr hc z]
  have prod : (∏ v, z v) = Polynomial.X := by simp [z]
  have row (i : P) : (∑ j ∈ rowN F i, z (.inr j)) = ((rowN F i).card : Polynomial ℕ) := by simp [z]
  have col (j : Q) : (∑ i ∈ colN F j, z (.inl i)) =
      if (r, j) ∈ F then Polynomial.X + (((colN F j).card - 1 : ℕ) : Polynomial ℕ)
      else ((colN F j).card : Polynomial ℕ) := by
    by_cases hj : (r, j) ∈ F
    · have mem : r ∈ colN F j := mem_filter.mpr ⟨mem_univ _, hj⟩
      rw [ite_eq_left hj, ← sum_erase_add _ _ mem, add_comm]; simp only [z,↓reduceIte]
      congr 1
      calc (∑ i ∈ (colN F j).erase r, z (.inl i)) = ∑ _i ∈ (colN F j).erase r, 1 := by
              apply sum_congr rfl; intro i hi; simp [z,(mem_erase.mp hi).1]
        _ = _ := by simp [card_erase_of_mem mem]
    · rw [ite_eq_right hj]; calc _ = ∑ _i ∈ colN F j, (1 : Polynomial ℕ) := by
                                  apply sum_congr rfl; intro i hi; have ne : i ≠ r := by
                                    rintro rfl; exact hj (mem_filter.mp hi).2
                                  simp [z, ne]
                               _ = _ := by simp
  rw [prod]; simp_rw [row, col]

end SimpleGraph
