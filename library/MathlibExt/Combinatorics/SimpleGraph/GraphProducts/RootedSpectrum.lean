/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Characteristic polynomials of rooted graph products

Each base vertex carries its own pointed graph; neither the orders nor the shapes of
the attachments need agree. The base edges join just the distinguished vertices.
Compute over the fraction field to eliminate the interactions at the roots, then descend
to the integer polynomial identity and change coefficients. The determinant and polynomial
expansions are division-free; the pointwise evaluations divide or invert where the denominator
is nonzero. Uniform substitution also detects the spectrum of the base.
-/

namespace SimpleGraph.RootedProduct

open Matrix Finset Polynomial
variable {I : Type*} {W : I → Type*}

/-- **Rooted graph product with heterogeneous attachments.** Attach the graph $H_i$ at
vertex $i$ of $G$ by identifying its chosen root with $i$. The vertices are the disjoint
union of the vertex types of the attachments. Different fibers interact only at roots.

Source: C. D. Godsil and B. D. McKay, [*A new graph product and its spectrum*, Definition 1.1, p. 21](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=1). -/
@[expose] public def graph (G : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) (r : ∀ i, W i) :
    SimpleGraph (Σ i, W i) where
  Adj x y := (∃ h : x.1 = y.1, (H y.1).Adj (h ▸ x.2) y.2) ∨
    (x.2 = r x.1 ∧ y.2 = r y.1 ∧ G.Adj x.1 y.1)
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ (⟨h, e⟩ | ⟨ha, hb, e⟩)
    · change i = j at h; subst j; exact .inl ⟨rfl, e.symm⟩
    · exact .inr ⟨hb, ha, e.symm⟩⟩
  loopless := ⟨by rintro ⟨i, a⟩ (⟨_, e⟩ | ⟨_, _, e⟩) <;> exact e.ne rfl⟩

private lemma same (G : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) (r : ∀ i, W i) (i a b) :
    (graph G H r).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (H i).Adj a b := by simp [graph]
private lemma cross (G : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) (r : ∀ i, W i)
    {i j} (ne : i ≠ j) (a b) :
    (graph G H r).Adj ⟨i, a⟩ ⟨j, b⟩ ↔ a = r i ∧ b = r j ∧ G.Adj i j := by simp [graph, ne]

/-- **Adjacency test for a rooted product.** Deciding base edges, fiber edges and equality
of vertices suffices to decide adjacency in the product, without searching over roots.

Source: Godsil and McKay, [Definition 1.1, p. 21](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=1). -/
public instance decidableAdj [DecidableEq I] [∀ i, DecidableEq (W i)] (G : SimpleGraph I)
    (H : ∀ i, SimpleGraph (W i)) [DecidableRel G.Adj] [∀ i, DecidableRel (H i).Adj] (r : ∀ i, W i) :
    DecidableRel (graph G H r).Adj := by
  rintro ⟨i, a⟩ ⟨j, b⟩; by_cases eq : i = j
  · subst j; exact decidable_of_iff ((H i).Adj a b) (by simp [graph])
  · exact decidable_of_iff (a = r i ∧ b = r j ∧ G.Adj i j) (by simp [graph, eq])

/-- **The roots induce the base graph.** Sending each base vertex to its distinguished
vertex embeds the base as an induced subgraph of the rooted product.

Source: Godsil and McKay, [Definition 1.1, p. 21](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=1). -/
public def roots (G : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) (r : ∀ i, W i) :
    G ↪g graph G H r where
  toFun i := ⟨i, r i⟩
  inj' := fun _ _ h => congrArg Sigma.fst h
  map_rel_iff' := by
    intro i j; by_cases eq : i = j
    · subst j; simp
    · change (graph G H r).Adj ⟨i, r i⟩ ⟨j, r j⟩ ↔ _
      rw [cross G H r eq]; simp

/-- **The fibers are induced copies of the attachments.** Adjacency between vertices
with the same index is exactly adjacency in that rooted graph's underlying graph.

Source: Godsil and McKay, [Definition 1.1, p. 21](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=1). -/
public def fiber (G : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) (r : ∀ i, W i) (i : I) :
    H i ↪g graph G H r where
  toFun := Sigma.mk i
  inj' := fun _ _ e => by simpa using e
  map_rel_iff' := same G H r i _ _

private def port (r : ∀ i, W i) (i : I) : Σ i, W i := ⟨i, r i⟩

section Algebra
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
variable {R : Type*} [CommRing R]

private def select (r : ∀ i, W i) : Matrix (Σ i, W i) I R :=
  .of fun x i => if x = port r i then 1 else 0
private lemma squeeze (r : ∀ i, W i) (A : Matrix (Σ i, W i) (Σ i, W i) R) :
    (select r)ᵀ * A * select r = A.submatrix (port r) (port r) := by
  ext i j; simp [Matrix.mul_apply, select, ite_mul, mul_ite]

private lemma det_blocks (D : ∀ i, Matrix (W i) (W i) R) :
    (blockDiagonal' D).det = ∏ i, (D i).det := by
  let := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  rw [(blockTriangular_blockDiagonal' D).det_fintype]
  apply prod_congr rfl; intro i _
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype (β := W) i).symm]
  congr 1; ext a b; exact blockDiagonal'_apply_eq D i a b

omit [Fintype I] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] in
private lemma selected_blocks (r : ∀ i, W i) (D : ∀ i, Matrix (W i) (W i) R) :
    (blockDiagonal' D).submatrix (port r) (port r) = diagonal (fun i => D i (r i) (r i)) := by
  ext i j; by_cases eq : i = j
  · subst j; simp [port]
  · simp [port, blockDiagonal'_apply_ne _ _ _ eq, diagonal_apply_ne _ eq]

private lemma cofactor {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J R) (r : J) :
    M.adjugate r r = (M.submatrix (Subtype.val : {v : J // v ≠ r} → J) Subtype.val).det := by
  classical
  let S := univ.erase r
  have mat : M.updateRow r (Pi.single r 1) =
      Matrix.of (S.piecewise M.row (1 : Matrix J J R).row) := by
    ext i j; by_cases h : i = r <;> by_cases e : j = r <;>
      simp [S, h, e, Finset.piecewise, Matrix.row, Matrix.one_apply]; grind
  let e : S ≃ {v : J // v ≠ r} := Equiv.subtypeEquivRight (fun _ => by simp [S])
  rw [adjugate_apply, mat, det_piecewise_one_eq_submatrix_det, ← det_submatrix_equiv_self e]; rfl

end Algebra

section Factor
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
variable {K : Type*} [Field K]

private lemma block_det_update (r : ∀ i, W i) (D : ∀ i, Matrix (W i) (W i) K)
    (good : ∀ i, (D i).det ≠ 0) (B : Matrix I I K) :
    (blockDiagonal' D - select r * B * (select r)ᵀ).det =
    (diagonal (fun i => (D i).det) - diagonal (fun i => (D i).adjugate (r i) (r i)) * B).det := by
  classical
  let A := blockDiagonal' D; let E : Matrix (Σ i, W i) I K := select r
  have inv : A⁻¹ = blockDiagonal' (fun i => (D i)⁻¹) := by
    apply inv_eq_right_inv; rw [← blockDiagonal'_mul]
    simp_rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (good _))]
    exact blockDiagonal'_one
  have unit : IsUnit A.det := by
    rw [det_blocks]; exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => good i)
  have schur := det_add_mul (A := A) (-(E * B)) Eᵀ unit
  rw [Matrix.neg_mul, ← sub_eq_add_neg] at schur
  change (A - E * B * Eᵀ).det = _
  rw [schur, det_blocks, ← det_diagonal, ← det_mul]; congr 1
  dsimp only [E]
  rw [Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc, inv, squeeze, selected_blocks,
    Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2; ext i j; by_cases eq : i = j
  · subst j; simp only [diagonal_apply_eq]
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    field_simp [good i]
  · simp [diagonal_apply_ne _ eq]

end Factor

section Polynomial
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
variable {R : Type*} [CommRing R]

omit [Fintype I] [∀ i, Fintype (W i)] in
private lemma select_entry (r : ∀ i, W i) (i a j) : (select r : Matrix (Σ i, W i) I R) ⟨i, a⟩ j =
    if i = j then (if a = r i then 1 else 0) else 0 := by
  by_cases eq : i = j
  · subst j; simp [select, port]
  · have no : (⟨i, a⟩ : Σ i, W i) ≠ port r j := fun e => eq (congrArg Sigma.fst e)
    simp [select, no, eq]

omit [∀ i, Fintype (W i)] in
private lemma lift_entry (r : ∀ i, W i) (B : Matrix I I R) (i a j b) :
    ((select r : Matrix (Σ i, W i) I R) * B * (select r : Matrix (Σ i, W i) I R)ᵀ) ⟨i, a⟩ ⟨j, b⟩ =
    if a = r i ∧ b = r j then B i j else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, select_entry]
  by_cases x : a = r i <;> by_cases y : b = r j <;>
    simp [x, y, ite_mul, mul_ite]

private lemma assemble (G : SimpleGraph I) [DecidableRel G.Adj] (H : ∀ i, SimpleGraph (W i))
    [∀ i, DecidableRel (H i).Adj] (r : ∀ i, W i) :
    ((graph G H r).adjMatrix R).charmatrix =
      blockDiagonal' (fun i => ((H i).adjMatrix R).charmatrix) -
      select r * G.adjMatrix R[X] * (select r)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩ : 1
  rw [Matrix.sub_apply, lift_entry]
  by_cases eq : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    simp only [adjMatrix_apply, G.irrefl, ite_false, ite_self, sub_zero]
    by_cases ab : a = b
    · subst b; simp [charmatrix_apply_eq, adjMatrix_apply]
    · have no : (⟨i, a⟩ : Σ i, W i) ≠ ⟨i, b⟩ := by simpa
      simp [charmatrix_apply_ne _ _ _ no, charmatrix_apply_ne _ _ _ ab, adjMatrix_apply, same]
  · have no : (⟨i, a⟩ : Σ i, W i) ≠ ⟨j, b⟩ := fun e => eq (congrArg Sigma.fst e)
    rw [blockDiagonal'_apply_ne _ _ _ eq, charmatrix_apply_ne _ _ _ no];
    by_cases ar : a = r i <;> by_cases br : b = r j <;> by_cases edge : G.Adj i j <;>
      simp [adjMatrix_apply, cross G H r eq, ar, br, edge]

private lemma local_minor {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (r : U) : ((H.adjMatrix R).charmatrix).adjugate r r =
      ((H.induce ({r}ᶜ : Set U)).adjMatrix R).charpoly := by
  classical
  rw [cofactor, Matrix.charpoly]; congr 1
  change ((H.adjMatrix R).charmatrix.submatrix
    (Subtype.val : {v : U // v ∉ ({r} : Set U)} → U) Subtype.val) = _
  ext i j : 1; simp only [submatrix_apply, charmatrix_apply, diagonal_apply, adjMatrix_apply]
  congr 1
  · by_cases h : i.val = j.val
    · have e := Subtype.ext h; subst j; simp
    · have e : i ≠ j := fun g => h (congrArg Subtype.val g)
      simp only [ite_eq_right h]; exact (diagonal_apply_ne _ e).symm

private lemma sym_det (r : ∀ i, W i) [IsDomain R] (D : ∀ i, Matrix (W i) (W i) R) (B : Matrix I I R)
    (good : ∀ i, (D i).det ≠ 0) :
    (blockDiagonal' D - select r * B * (select r)ᵀ).det =
      (diagonal (fun i => (D i).det) - diagonal (fun i => (D i).adjugate (r i) (r i)) * B).det := by
  let f := algebraMap R (FractionRing R)
  apply (IsFractionRing.injective R (FractionRing R))
  have h := block_det_update r (fun i => (D i).map f) (fun i => by
    change (f.mapMatrix (D i)).det ≠ 0; rw [← f.map_det]
    intro z; apply good i
    exact (IsFractionRing.injective R (FractionRing R)) (z.trans (map_zero f).symm)) (B.map f)
  have E : (select r : Matrix (Σ i, W i) I R).map f = select r := by
    ext i j; simp [select, apply_ite f]
  change f _ = f _
  have adj (i : I) : f ((D i).adjugate (r i) (r i)) = ((D i).map f).adjugate (r i) (r i) :=
    congrFun (congrFun (f.map_adjugate (D i)) (r i)) (r i)
  simpa only [f.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub f), Matrix.map_mul,
    blockDiagonal'_map _ _ (map_zero f), diagonal_map (map_zero f), transpose_map, E, adj] using h

-- The integral-domain case will be used over the integers before base change.
private theorem domain_poly [IsDomain R] (G : SimpleGraph I) [DecidableRel G.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] (r : ∀ i, W i) :
    ((graph G H r).adjMatrix R).charpoly = (diagonal (fun i => ((H i).adjMatrix R).charpoly) -
      diagonal (fun i => (((H i).induce ({r i}ᶜ : Set (W i))).adjMatrix R).charpoly) *
        G.adjMatrix R[X]).det := by
  rw [Matrix.charpoly, assemble,
    sym_det r _ _ (fun i => ((H i).adjMatrix R).charpoly_monic.ne_zero)]
  simp only [local_minor, Matrix.charpoly]

end Polynomial

/-- **Condensed rooted-product matrix.** Given full polynomials $p_i$ and root-deleted
polynomials $q_i$, the matrix is $\operatorname{diag}(p)-\operatorname{diag}(q)A$. Thus
$q_i$ scales row $i$; the order matters when the fibers are different.

Source: Godsil and McKay, [Definition 1.2, p. 22](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=2),
for a base adjacency matrix. -/
@[expose] public def condensed {J S : Type*} [DecidableEq J] [CommRing S] (A : Matrix J J S)
    (p q : J → S) : Matrix J J S := Matrix.of fun i j => diagonal p i j - q i * A i j

private lemma condensed_eq {J S : Type*} [DecidableEq J] [Fintype J] [CommRing S] (A : Matrix J J S)
    (p q : J → S) : condensed A p q = diagonal p - diagonal q * A := by
  ext; simp [condensed, diagonal_mul]

private lemma map_adj {U S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (H : SimpleGraph U) [DecidableRel H.Adj] : (H.adjMatrix S).map f = H.adjMatrix T := by
  ext i j; by_cases h : H.Adj i j <;> simp [adjMatrix_apply, h]

private lemma poly_map {U S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) [Fintype U]
    [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] : ((H.adjMatrix S).charpoly).map f =
      (H.adjMatrix T).charpoly := by rw [← charpoly_map, map_adj]

private lemma cond_map {J S T : Type*} [DecidableEq J] [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix J J S) (p q : J → S) :
    (condensed A p q).map f = condensed (A.map f) (f ∘ p) (f ∘ q) := by
  ext i j; by_cases h : i = j <;> simp [condensed, diagonal_apply, h]

section Results
variable {R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
variable [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
variable (G : SimpleGraph I) [DecidableRel G.Adj] (H : ∀ i, SimpleGraph (W i))
variable [∀ i, DecidableRel (H i).Adj] (r : ∀ i, W i)

/-- **Godsil–McKay rooted-product polynomial over arbitrary coefficients.** The full
product characteristic polynomial is the determinant of the condensed matrix built
from each attachment and its root deletion. This identity uses no polynomial divisions;
it remains valid over commutative rings with zero divisors.

Source: Godsil and McKay, [Theorem 2.1, pp. 22–24](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=2),
for ordinary graph characteristic polynomials; base change gives the ring-valued form. -/
public theorem charpoly_eq_condensed : ((graph G H r).adjMatrix R).charpoly =
    (condensed (G.adjMatrix R[X]) (fun i => ((H i).adjMatrix R).charpoly)
      (fun i => (((H i).induce ({r i}ᶜ : Set (W i))).adjMatrix R).charpoly)).det := by
  let f := Int.castRingHom R; let φ := Polynomial.mapRingHom f
  have integral := domain_poly (R := ℤ) G H r
  rw [← condensed_eq] at integral
  have eq := congrArg φ integral
  change ((graph G H r).adjMatrix ℤ).charpoly.map f = φ _ at eq
  rw [poly_map, φ.map_det] at eq
  simp only [RingHom.mapMatrix_apply, cond_map, map_adj, Function.comp_def] at eq
  simpa only [φ, Polynomial.coe_mapRingHom, poly_map] using eq

/-- **Root-cospectral substitution in different fibers.** Replacing any or all attachments
preserves the spectrum as a characteristic polynomial if the full and root-deleted
polynomials agree at each labeled base vertex. The replacement vertex types may differ.

Source: Godsil and McKay, [Definitions 1.1–1.2 and Theorem 2.1, pp.
21–24](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=2), give the heterogeneous
rooted product and its determinant. Wang and Yeats, [Lemmas 7.1(b) and 7.2, pp.
17–18](https://arxiv.org/pdf/1811.12344v3#page=17), give the bridge-deletion and one-vertex
identification identities. Identifying one rooted attachment at a time explains preservation
under these substitutions. -/
public theorem substitute {U : I → Type*} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (J : ∀ i, SimpleGraph (U i)) [∀ i, DecidableRel (J i).Adj] (s : ∀ i, U i)
    (full : ∀ i, ((H i).adjMatrix R).charpoly = ((J i).adjMatrix R).charpoly)
    (deleted : ∀ i, (((H i).induce ({r i}ᶜ : Set (W i))).adjMatrix R).charpoly =
      (((J i).induce ({s i}ᶜ : Set (U i))).adjMatrix R).charpoly) :
    ((graph G H r).adjMatrix R).charpoly = ((graph G J s).adjMatrix R).charpoly := by
  simp only [charpoly_eq_condensed, full, deleted]

end Results

section Minors
variable {S : Type*} [CommRing S] [DecidableEq I] [Fintype I]

/-- **Principal-minor expansion of the rooted-product determinant.** Each subset $T$ of
the base vertices contributes its principal minor of $A$, multiplied by $-q_i$ on $T$
and by $p_i$ outside it. This form remains valid for singular local data.

Source: Godsil and McKay, [Definition 1.2 and Theorem 2.1, p. 22](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=2),
for the condensed matrix; this subset expansion expresses its determinant by multilinearity. -/
public theorem minor_expansion (A : Matrix I I S) (p q : I → S) :
    (condensed A p q).det = ∑ T : Finset I, (∏ i ∈ T, -q i) * (∏ i ∈ Tᶜ, p i) *
      (A.submatrix (Subtype.val : T → I) Subtype.val).det := by
  classical
  let D := (detRowAlternating : (I → S) [⋀^I]→ₗ[S] S)
  let L (i : I) := (-q i) • A.row i; let U (i : I) := p i • (1 : Matrix I I S).row i
  have rows : (condensed A p q).row = L + U := by
    funext i j; by_cases h : i = j <;> simp [condensed, L, U, Matrix.row, diagonal_apply, h]; ring
  change D (condensed A p q).row = _; rw [rows, D.map_add_univ]
  apply sum_congr rfl; intro T _
  have piece : T.piecewise L U = fun i => (if i ∈ T then -q i else p i) •
      T.piecewise A.row (1 : Matrix I I S).row i := by
    funext i; by_cases h : i ∈ T <;> simp [Finset.piecewise, h, L, U]
  rw [piece, D.map_smul_univ]; change (∏ i, (if i ∈ T then -q i else p i)) *
    (Matrix.of (T.piecewise A.row (1 : Matrix I I S).row)).det = _
  have compl : univ.filter (fun i => i ∉ T) = Tᶜ := by ext; simp
  rw [det_piecewise_one_eq_submatrix_det, Finset.prod_ite]; simp [compl]

-- Group the multilinear expansion by the number of rows chosen from the base matrix.
private lemma homogeneous (A : Matrix I I S) (p q : S) :
    (condensed A (fun _ => p) (fun _ => q)).det = ∑ k ∈ range (Fintype.card I + 1),
      A.charpoly.coeff (Fintype.card I - k) * p ^ (Fintype.card I - k) * q ^ k := by
  classical
  let n := Fintype.card I
  let term (s : Finset I) := (-q) ^ s.card * p ^ (n - s.card) *
    (A.submatrix (Subtype.val : s → I) Subtype.val).det
  rw [minor_expansion]; simp only [prod_const, Finset.card_compl]
  change ∑ s : Finset I, term s = ∑ k ∈ range (n + 1), _
  have group : ∑ k ∈ range (n + 1),
      ∑ s ∈ univ.filter (fun s : Finset I => s.card = k), term s = ∑ s, term s :=
    sum_fiberwise_of_maps_to (fun s _ => mem_range.mpr (Nat.lt_succ_of_le s.card_le_univ)) _
  rw [← group]; apply sum_congr rfl; intro k hk
  have eq : univ.filter (fun s : Finset I => s.card = k) = univ.powersetCard k := by
    ext s; simp [mem_powersetCard]
  rw [eq, charpoly_coeff_eq_sum_minors _ _ (Nat.le_of_lt_succ (mem_range.mp hk)),
    mul_assoc, mul_assoc, sum_mul, mul_sum]
  apply sum_congr rfl; intro s hs; have sz := (mem_powersetCard.mp hs).2
  unfold term; rw [sz, show -q = (-1 : S) * q by ring, mul_pow]; dsimp only [n]; ring

end Minors

section Applications
variable [Fintype I] [DecidableEq I]

/-- **Common local factors multiply.** If a polynomial $d_i$ divides both the full and
the root-deleted characteristic polynomials at vertex $i$, the product of all $d_i$
divides the characteristic polynomial of the rooted product. This includes repeated
factors from different fibers and uses no coprimality hypothesis.

Source: Godsil and McKay, [Definition 1.2 and Theorem 2.1, p. 22](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=2),
for the row formula; factoring the rows gives this divisibility. -/
public theorem local_factors_dvd {R : Type*} [CommRing R] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] (G : SimpleGraph I) [DecidableRel G.Adj] (H : ∀ i, SimpleGraph (W i))
    [∀ i, DecidableRel (H i).Adj] (r : ∀ i, W i) (d : I → R[X])
    (full : ∀ i, d i ∣ ((H i).adjMatrix R).charpoly)
    (del : ∀ i, d i ∣ (((H i).induce ({r i}ᶜ : Set (W i))).adjMatrix R).charpoly) :
    (∏ i, d i) ∣ ((graph G H r).adjMatrix R).charpoly := by
  classical
  choose p hp using full; choose q hq using del
  rw [charpoly_eq_condensed]; simp only [hp, hq]
  let A := G.adjMatrix R[X]; refine ⟨(condensed A p q).det, ?_⟩
  rw [← det_diagonal, ← det_mul]; congr 1; ext i j
  by_cases e : i = j <;> simp [condensed, diagonal_apply, diagonal_mul, e, A]

variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
variable (G : SimpleGraph I) [DecidableRel G.Adj] (H : SimpleGraph J) [DecidableRel H.Adj] (r : J)

/-- **Denominator-free Schwenk formula.** For $n$ copies of the same rooted graph,
write $p$ for its full polynomial and $q$ for its deletion polynomial. If $c_j$ is the
coefficient of degree $j$ of the base polynomial, the product polynomial is the sum of
$c_{n-k}p^{n-k}q^k$ over $0\le k\le n$. Thus the formula can be evaluated even at
zeros of $q$ and over rings where division is unavailable.

Source: Schwenk's identical-fiber formula as credited in Godsil and McKay,
[Theorem 2.1 and equation (6), pp. 22, 25](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=5),
expressed by homogeneous polynomial substitution. -/
public theorem uniform_charpoly :
    ((graph G (fun _ => H) (fun _ => r)).adjMatrix R).charpoly =
      ∑ k ∈ range (Fintype.card I + 1), C ((G.adjMatrix R).charpoly.coeff (Fintype.card I - k)) *
        (H.adjMatrix R).charpoly ^ (Fintype.card I - k) *
        ((H.induce ({r}ᶜ : Set J)).adjMatrix R).charpoly ^ k := by
  rw [charpoly_eq_condensed, homogeneous, ← poly_map (C : R →+* R[X]) G]; simp only [coeff_map]

end Applications

section Evaluate
variable {J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]
variable (G : SimpleGraph I) [DecidableRel G.Adj] (H : SimpleGraph J) [DecidableRel H.Adj] (r : J)

open Classical in
/-- **Evaluation of the rooted product at regular and exceptional parameters.** If the
deleted polynomial has value $b\ne0$ and the full polynomial value $a$, the product
value is $b^n\chi_G(a/b)$. If $b=0$, it is $a^n$ instead. This explicitly covers a
common zero and the empty base (whose polynomial is one).

Source: Godsil and McKay, [equations (5)–(6), pp. 24–25](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=5),
for the quotient substitution; at a pole we use the undivided determinant of Theorem 2.1. -/
public theorem eval_uniform (x : K) :
    let a := (H.adjMatrix K).charpoly.eval x
    let b := ((H.induce ({r}ᶜ : Set J)).adjMatrix K).charpoly.eval x
    (((graph G (fun _ => H) (fun _ => r)).adjMatrix K).charpoly).eval x =
      if b = 0 then a ^ Fintype.card I
      else b ^ Fintype.card I * (G.adjMatrix K).charpoly.eval (a / b) := by
  classical
  intro a b
  let f := Polynomial.evalRingHom x
  rw [charpoly_eq_condensed]; change f _ = _
  rw [f.map_det, RingHom.mapMatrix_apply, cond_map, map_adj]
  change (condensed (G.adjMatrix K) (fun _ => a) (fun _ => b)).det = _
  by_cases h : b = 0
  · simp [condensed_eq, h]
  · rw [ite_eq_right h, eval_charpoly, ← det_smul]; congr 1; ext i j
    by_cases e : i = j <;> simp [condensed, diagonal_apply, scalar_apply, e, div_eq_mul_inv]
    field_simp

end Evaluate

section Probes
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (H : SimpleGraph J) [DecidableRel H.Adj] (r : J)
private lemma probe_one {R : Type*} [CommRing R] :
    ((graph (⊥ : SimpleGraph Unit) (fun _ => H) (fun _ => r)).adjMatrix R).charpoly =
      (H.adjMatrix R).charpoly := by
  rw [charpoly_eq_condensed, det_unique]; simp [condensed, adjMatrix_apply]
private lemma probe_two {R : Type*} [CommRing R] :
    ((graph (⊤ : SimpleGraph (Fin 2)) (fun _ => H) (fun _ => r)).adjMatrix R).charpoly =
      (H.adjMatrix R).charpoly ^ 2 - ((H.induce ({r}ᶜ : Set J)).adjMatrix R).charpoly ^ 2 := by
  rw [charpoly_eq_condensed, det_fin_two]
  simp [condensed, adjMatrix_apply, diagonal_apply, Matrix.of_apply, pow_two]

/-- **Two base graphs detect rooted cospectrality.** Two attachments have the same
integer full and root-deleted polynomials if and only if the two uniform products are
cospectral when tested on a single vertex and on a single edge. Thus these two tests
suffice to certify substitution at any root of any finite base graph.

Source: Godsil and McKay, [Definitions 1.1–1.2 and Theorem 2.1, pp.
21–24](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=2), give the heterogeneous
rooted product and its determinant. Wang and Yeats, [Lemmas 7.1(b) and 7.2, pp.
17–18](https://arxiv.org/pdf/1811.12344v3#page=17), give the bridge-deletion and one-vertex
identification identities. The probes here have polynomials $p$ and $p^2-q^2$; monicity of the
deletion polynomials gives the converse over the integers. -/
public theorem two_probe_iff {U : Type*} [Fintype U] [DecidableEq U] (J' : SimpleGraph U)
    [DecidableRel J'.Adj] (s : U) :
    ((H.adjMatrix ℤ).charpoly = (J'.adjMatrix ℤ).charpoly ∧
      ((H.induce ({r}ᶜ : Set J)).adjMatrix ℤ).charpoly =
        ((J'.induce ({s}ᶜ : Set U)).adjMatrix ℤ).charpoly) ↔
    (((graph (⊥ : SimpleGraph Unit) (fun _ => H) (fun _ => r)).adjMatrix ℤ).charpoly =
      ((graph (⊥ : SimpleGraph Unit) (fun _ => J') (fun _ => s)).adjMatrix ℤ).charpoly ∧
     ((graph (⊤ : SimpleGraph (Fin 2)) (fun _ => H) (fun _ => r)).adjMatrix ℤ).charpoly =
      ((graph (⊤ : SimpleGraph (Fin 2)) (fun _ => J') (fun _ => s)).adjMatrix ℤ).charpoly) := by
  simp only [probe_one, probe_two]
  constructor
  · rintro ⟨a, b⟩; simp [a, b]
  · rintro ⟨a, b⟩; rw [a, sub_right_inj] at b
    refine ⟨a, (sq_eq_sq_iff_eq_or_eq_neg.mp b).resolve_right ?_⟩
    intro neg; have bad := congrArg Polynomial.leadingCoeff neg
    rw [leadingCoeff_neg] at bad
    simp only [Matrix.charpoly_monic, Monic.leadingCoeff] at bad; norm_num at bad

end Probes

-- The terms have strictly decreasing degrees because deleting the root lowers the
-- degree of a monic characteristic polynomial by exactly one.
private lemma uniform_inj (n : ℕ) (p q : ℤ[X]) (pm : p.Monic) (qm : q.Monic)
    (deg : p.natDegree = q.natDegree + 1) (a b : ℕ → ℤ)
    (eq : (∑ k ∈ range (n + 1), C (a k) * p ^ (n - k) * q ^ k) =
      ∑ k ∈ range (n + 1), C (b k) * p ^ (n - k) * q ^ k) :
    ∀ k ≤ n, a k = b k := by
  let T (k : ℕ) := p ^ (n - k) * q ^ k
  have mon (k : ℕ) : (T k).Monic := (pm.pow _).mul (qm.pow _)
  have degree (k : ℕ) (h : k ≤ n) : (T k).natDegree = n * q.natDegree + (n - k) := by
    rw [show T k = _ from rfl, natDegree_mul (pow_ne_zero _ pm.ne_zero) (pow_ne_zero _ qm.ne_zero),
      natDegree_pow, natDegree_pow, deg]
    calc (n - k) * (q.natDegree + 1) + k * q.natDegree = (n - k + k) * q.natDegree + (n - k) := by
          ring
      _ = _ := by rw [Nat.sub_add_cancel h]
  have zero : (∑ k ∈ range (n + 1), C (a k - b k) * T k) = 0 := by
    simpa only [T, map_sub, sub_mul, sum_sub_distrib, ← mul_assoc, sub_eq_zero] using eq
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; have c := congrArg (fun f : ℤ[X] => f.coeff (T k).natDegree) zero
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at c
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))] at c
    · rw [(mon k).coeff_natDegree, mul_one, sub_eq_zero] at c; exact c
    · intro j hj ne; rcases lt_or_gt_of_ne ne with lt | gt
      · simp [ih j lt (by omega)]
      · have small : (T j).natDegree < (T k).natDegree := by
          have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
          rw [degree k hk, degree j hjn]; omega
        simp [coeff_eq_zero_of_natDegree_lt small]

/-- **A fixed attachment preserves and detects base cospectrality.** With the same
nonempty rooted graph attached at every vertex, two finite bases have equal integer
adjacency characteristic polynomials exactly when the rooted products do. Neither
equality of the base orders nor coprimality of the local polynomials is assumed.

Source: Godsil and McKay, [(5)–(6), pp.
24–25](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=5), credit the
identical-attachment formula to Schwenk (1974). McLeman and McNicholas, [§4 and Corollary 13, p.
8](https://arxiv.org/pdf/1111.1200v1#page=8), record preservation of base cospectrality for
ordinary coronas, including the pendant case of Barik, Pati and Sarma. The converse for an
arbitrary fixed rooted attachment follows here by recovering the order and comparing degrees. -/
public theorem uniform_cospectral_iff {U J : Type*} [Fintype I] [DecidableEq I]
    [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J] (G : SimpleGraph I) (G' : SimpleGraph U)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (H : SimpleGraph J) [DecidableRel H.Adj] (r : J) :
    ((graph G (fun _ => H) (fun _ => r)).adjMatrix ℤ).charpoly =
      ((graph G' (fun _ => H) (fun _ => r)).adjMatrix ℤ).charpoly ↔
      (G.adjMatrix ℤ).charpoly = (G'.adjMatrix ℤ).charpoly := by
  classical
  have pos : 0 < Fintype.card J := @Fintype.card_pos J _ ⟨r⟩
  let p := (H.adjMatrix ℤ).charpoly; let q := ((H.induce ({r}ᶜ : Set J)).adjMatrix ℤ).charpoly
  constructor
  · intro eq
    have card := congrArg natDegree eq
    simp only [charpoly_natDegree_eq_dim, Fintype.card_sigma, sum_const,
      card_univ, smul_eq_mul] at card
    have size : Fintype.card I = Fintype.card U := by nlinarith
    simp only [uniform_charpoly, size] at eq
    have du : (H.adjMatrix ℤ).charpoly.natDegree = q.natDegree + 1 := by
      dsimp only [q]; rw [charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim]
      have h : Fintype.card ↥({r}ᶜ : Set J) = Fintype.card J - 1 := by
        rw [Fintype.card_compl_set]; simp
      omega
    have recover := uniform_inj (Fintype.card U) p q (Matrix.charpoly_monic _)
      (Matrix.charpoly_monic _) du
      (fun k => (G.adjMatrix ℤ).charpoly.coeff (Fintype.card U - k))
      (fun k => (G'.adjMatrix ℤ).charpoly.coeff (Fintype.card U - k)) eq
    ext j; by_cases h : j ≤ Fintype.card U
    · simpa only [Nat.sub_sub_self h] using recover (Fintype.card U - j) (Nat.sub_le ..)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim, size]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; omega)]
  · intro eq; have size := congrArg natDegree eq; simp only [charpoly_natDegree_eq_dim] at size
    simp only [uniform_charpoly, eq, size]

section Pendant
variable [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

/-- **Attaching one pendant leaf at every vertex.** Take a rooted copy of a single edge
at each vertex, with root $0$. The new nonroot vertex is adjacent only to its own root.

Source: Godsil and McKay, [Figure 1, p. 22](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=2),
illustrate this construction on a three-vertex path, and [(7), p.
25](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=5), give its characteristic
polynomial. -/
public abbrev pendant := graph G (fun _ => (⊤ : SimpleGraph (Fin 2))) (fun _ => (0 : Fin 2))

private lemma edge_polys {K : Type*} [CommRing K] :
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix K).charpoly = X ^ 2 - 1 ∧
      (((⊤ : SimpleGraph (Fin 2)).induce ({(0 : Fin 2)}ᶜ : Set (Fin 2))).adjMatrix K).charpoly =
        X := by
  constructor
  · rw [Matrix.charpoly, det_fin_two]; simp [pow_two]
  · let e : Fin 1 ≃ ↥({(0 : Fin 2)}ᶜ : Set (Fin 2)) := finSuccAboveEquiv 0
    rw [Matrix.charpoly, ← det_submatrix_equiv_self e, det_fin_one]; simp [adjMatrix_apply]

open Classical in
/-- **Spectral evaluation after adjoining pendant leaves.** At a nonzero field element
$x$, the new characteristic polynomial has value $x^n\chi_G(x-x^{-1})$. At zero its
value is $(-1)^n$, independently of the edges of the base. Thus no zero eigenvalue is
introduced, even for a singular base adjacency matrix.

Source: Godsil and McKay, [(7), p. 25](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=5), give
the quotient substitution. McLeman and McNicholas, [Theorem 2 and Proposition 6, pp.
2–5](https://arxiv.org/pdf/1111.1200v1#page=5), give the ordinary corona spectrum for a regular
attachment, crediting the regular case to Barik, Pati and Sarma. For a single-vertex corona
attachment, over a splitting field and counted with multiplicity, the two eigenvalues above each
base eigenvalue have product $-1$. The value at zero follows by evaluating the undivided
polynomial. -/
public theorem eval_pendant {K : Type*} [Field K] (x : K) :
    ((pendant G).adjMatrix K).charpoly.eval x = if x = 0 then (-1) ^ Fintype.card I
      else x ^ Fintype.card I * (G.adjMatrix K).charpoly.eval (x - x⁻¹) := by
  classical
  have eq := eval_uniform G (⊤ : SimpleGraph (Fin 2)) 0 x
  obtain ⟨p, q⟩ := edge_polys (K := K)
  simp only [p, q, eval_X, eval_sub, eval_pow, eval_one] at eq
  rw [eq]; split_ifs with hx
  · simp [hx]
  · rw [show (x ^ 2 - 1) / x = x - x⁻¹ by field_simp]

/-- **Negative-reciprocal pairing for pendant products.** At a nonzero parameter $x$,
the polynomial of a graph with one pendant leaf per base vertex satisfies
$x^{2n}P(-1/x)=(-1)^nP(x)$. In particular the two nonzero parameters are roots
together. No bipartiteness hypothesis is imposed on the base.

Source: Godsil and McKay, [(7) and (9), p.
25](https://cs.anu.edu.au/~bdm/papers/RootedProduct.pdf#page=5). Formula (7) gives the pendant
substitution. Formula (9) is positive-reciprocal symmetry for a tree, using its parity, not the
arbitrary-base identity here. McLeman and McNicholas, [Theorem 2 and Proposition 6, pp.
2–5](https://arxiv.org/pdf/1111.1200v1#page=5), give the ordinary corona spectrum for a regular
attachment, crediting the regular case to Barik, Pati and Sarma. For a single-vertex corona
attachment, over a splitting field and counted with multiplicity, the two eigenvalues above each
base eigenvalue have product $-1$. The field-valued negative-reciprocal identity follows by
substitution in (7). -/
public theorem pendant_reciprocity {K : Type*} [Field K] {x : K} (nonzero : x ≠ 0) :
    x ^ (2 * Fintype.card I) * ((pendant G).adjMatrix K).charpoly.eval (-x⁻¹) =
      (-1) ^ Fintype.card I * ((pendant G).adjMatrix K).charpoly.eval x := by
  classical
  have nz : -x⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero nonzero)
  rw [eval_pendant, eval_pendant, ite_eq_right nz, ite_eq_right nonzero]
  have same : -x⁻¹ - (-x⁻¹)⁻¹ = x - x⁻¹ := by simp; ring
  rw [same, ← mul_assoc, ← mul_assoc]; congr 1
  rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp

end Pendant
end SimpleGraph.RootedProduct
