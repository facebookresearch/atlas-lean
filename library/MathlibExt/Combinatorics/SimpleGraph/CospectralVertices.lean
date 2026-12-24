/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Cospectral vertices, closed walks and rational symmetries

The diagonal adjugate of the reversed characteristic matrix is the vertex-deleted reverse
characteristic polynomial. Its coefficients give a triangular change of coordinates between
the deletion polynomial and closed-walk counts. Reflection in a rational walk subspace
then realizes cospectrality without requiring a permutation of vertices.
-/

namespace SimpleGraph

open Matrix Polynomial Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev Rest (u : V) := {i : V // i ≠ u}
private abbrev A := G.adjMatrix ℚ
private abbrev cardAt (u : V) (k : ℕ) := Fintype.card {p : G.Walk u u // p.length = k}
private noncomputable abbrev del (u : V) := (G.induce {i | i ≠ u}).adjMatrix ℚ

/-- **Cospectral vertices by deletion.** Two vertices of a finite simple graph are
cospectral if deleting one or the other produces induced adjacency matrices with equal
characteristic polynomials. Coefficients here are rational; the adjacency entries are zero
or one. The vertices need not be distinct or in the same automorphism orbit.

Source: A. J. Schwenk, *Almost all trees are cospectral* (1973), for the deletion definition
and an example in different automorphism orbits, as reported by C. Godsil and J. Smith,
*Strongly cospectral vertices*, [§2, p. 4](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=4). -/
@[expose] public def AreCospectral (u v : V) : Prop :=
  ((G.induce {i | i ≠ u}).adjMatrix ℚ).charpoly = ((G.induce {i | i ≠ v}).adjMatrix ℚ).charpoly

private noncomputable abbrev M := (1 : Matrix V V ℚ[X]) - (X : ℚ[X]) • (A G).map C
private noncomputable abbrev P := (A G).charpolyRev
private noncomputable abbrev B := (M G).adjugate
private noncomputable abbrev coeffMat (k : ℕ) : Matrix V V ℚ := (B G).map (fun p => p.coeff k)

private lemma cofactor (u : V) : B G u u = (del G u).charpolyRev := by
  classical
  let s := univ.erase u
  have mat : (M G).updateRow u (Pi.single u 1) =
      Matrix.of (s.piecewise (M G).row (1 : Matrix V V ℚ[X]).row) := by
    ext i j; by_cases hi : i = u <;> simp [s, Finset.piecewise, updateRow_apply, Pi.single_apply,
      Matrix.row, Matrix.one_apply, hi, eq_comm]
  dsimp only [B]; rw [adjugate_apply, mat, det_piecewise_one_eq_submatrix_det]
  let e : s ≃ Rest u := Equiv.subtypeEquivRight (fun _ => by simp [s])
  let D := (1 : Matrix (Rest u) (Rest u) ℚ[X]) - (X : ℚ[X]) • (del G u).map C
  have small : (M G).submatrix (Subtype.val : s → V) Subtype.val = D.submatrix e e := by
    apply Matrix.ext; intro i j; change (1 : Matrix V V ℚ[X]) i.val j.val - X * C (A G i j) =
      (1 : Matrix (Rest u) (Rest u) ℚ[X]) (e i) (e j) - X * C (del G u (e i) (e j))
    by_cases h : i = j <;> simp [Matrix.one_apply, h, e, A, del, adjMatrix_apply]
  rw [small, det_submatrix_equiv_self]; rfl

private lemma step (k : ℕ) : coeffMat G (k+1) = coeffMat G k * A G + (P G).coeff (k+1) • 1 := by
  have h := adjugate_mul (M G)
  change B G * (1-(X : ℚ[X]) • (A G).map C) = P G • 1 at h
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at h
  ext i j; have atij := congrArg (fun m : Matrix V V ℚ[X] => (m i j).coeff (k+1)) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, coeff_sub, coeff_X_mul,
    Matrix.mul_apply, finsetSum_coeff, map_apply, coeff_mul_C] at atij
  change (B G i j).coeff (k+1) = ∑ a, (B G i a).coeff k * A G a j + _
  by_cases eq : i = j <;> simp [Matrix.one_apply, eq] at atij ⊢ <;> linarith

private lemma start : coeffMat G 0 = 1 := by
  have h := adjugate_mul (M G); change B G * (1-(X : ℚ[X]) • (A G).map C) = P G • 1 at h
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at h
  ext i j; have atij := congrArg (fun m : Matrix V V ℚ[X] => (m i j).eval 0) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eval_sub, eval_mul, eval_X,
    zero_mul, sub_zero, P, eval_charpolyRev, one_mul] at atij
  change (B G i j).coeff 0 = _; rw [coeff_zero_eq_eval_zero]
  by_cases eq : i = j <;>
    simpa only [Matrix.one_apply, eq,↓reduceIte, eval_one, eval_zero] using atij

private lemma convolution (k : ℕ) : coeffMat G k = A G ^ k +
    ∑ j ∈ range k, (P G).coeff (k-j) • A G^j := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [step, ih, Matrix.add_mul, Finset.sum_mul, pow_succ]
    simp_rw [Matrix.smul_mul, ← pow_succ]; rw [sum_range_succ']; simp [add_comm, add_left_comm]

private lemma rev_iff (u v : V) : G.AreCospectral u v ↔ B G u u = B G v v := by
  rw [cofactor, cofactor, ← reverse_charpoly, ← reverse_charpoly]; constructor
  · exact congrArg Polynomial.reverse
  · intro h
    change (del G u).charpoly = (del G v).charpoly
    have degree (i : V) : (del G i).charpoly.natDegree = Fintype.card V - 1 := by
      rw [charpoly_natDegree_eq_dim]; change Fintype.card (Rest i) = _; simp [Rest]
    rw [Polynomial.reverse, Polynomial.reverse, degree, degree] at h
    simpa only [Polynomial.reflect_reflect] using
      congrArg (Polynomial.reflect (Fintype.card V - 1)) h

private lemma conv_diag (u : V) (k : ℕ) : (B G u u).coeff k = (A G^k) u u +
    ∑ j ∈ range k, (P G).coeff (k-j) * (A G^j) u u := by
  have h := congrFun (congrFun (convolution G k) u) u
  simpa only [map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h

/-- **Recovering a vertex-deleted characteristic polynomial from walk counts.** For a
finite simple graph, reverse its adjacency characteristic polynomial and that of the graph
with vertex $u$ deleted. The coefficient of order $k$ in the latter is the convolution of
the former's coefficients with counts of closed walks at $u$. Above the degree of the
deleted polynomial this gives a homogeneous recurrence for the same walk counts.

Source: Godsil and Smith, *Strongly cospectral vertices*, [proof of Theorem 3.1, p. 5](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=5),
for the quotient of characteristic polynomials giving the walk series. This is its
coefficient form. -/
public theorem vertexDeleted_charpolyRev_coeff (u : V) (k : ℕ) :
    ((G.induce {i | i ≠ u}).adjMatrix ℚ).charpolyRev.coeff k = ∑ j ∈ range (k+1),
      (G.adjMatrix ℚ).charpolyRev.coeff (k-j) * Fintype.card {p : G.Walk u u // p.length = j} := by
  change (del G u).charpolyRev.coeff k = _
  rw [← cofactor, conv_diag, sum_range_succ, Nat.sub_self, coeff_zero_eq_eval_zero,
    eval_charpolyRev, one_mul, add_comm]
  simp only [A, adjMatrix_pow_apply_eq_card_walk]; rfl

/-- **Cospectral vertices from finitely many closed-walk counts.** In a finite simple
graph of order $n$, two vertex deletions have the same adjacency characteristic polynomial
exactly when the numbers of closed walks based at the two vertices agree at all lengths
$0\le k<n$. These equalities then hold at every length.

Sources:
- C. Godsil and J. Smith, *Strongly cospectral vertices*, [Theorem 3.1(b), (c), (e), pp. 5–6](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=5),
  for deletion, walk series and diagonal powers. The [proof of Lemma 2.1, p. 5](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=5),
  shows that the first $m$ coefficients suffice, where $m\le n$ counts the distinct eigenvalues.
- C. D. Godsil and B. D. McKay, *Feasibility conditions for the existence of walk-regular
  graphs*, [Theorem 4.1, p. 57](https://users.cecs.anu.edu.au/~bdm/papers/WalkRegular.pdf#page=7),
  give the all-vertices version for walk-regular graphs, a predecessor cited by Godsil and Smith. -/
public theorem areCospectral_iff_walks (u v : V) :
    (G.AreCospectral u v ↔ ∀ k < Fintype.card V,
      Fintype.card {p : G.Walk u u // p.length = k}=
        Fintype.card {p : G.Walk v v // p.length = k}) ∧
    (G.AreCospectral u v ↔ ∀ k : ℕ,
      Fintype.card {p : G.Walk u u // p.length = k}=
        Fintype.card {p : G.Walk v v // p.length = k}) := by
  have all (h : G.AreCospectral u v) : ∀ k, cardAt G u k = cardAt G v k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      have eq := congrArg (fun p : ℚ[X] => p.coeff k) ((rev_iff G u v).mp h)
      rw [conv_diag, conv_diag] at eq
      simp only [A, adjMatrix_pow_apply_eq_card_walk] at eq
      have sum : (∑ j ∈ range k, (P G).coeff (k-j) * (cardAt G u j : ℚ)) =
          ∑ j ∈ range k, (P G).coeff (k-j) * (cardAt G v j : ℚ) := by
        apply sum_congr rfl; intro j hj; rw [ih j (mem_range.mp hj)]
      exact_mod_cast add_right_cancel (sum ▸ eq)
  have finite (h : ∀ k < Fintype.card V, cardAt G u k = cardAt G v k) : G.AreCospectral u v := by
    apply (rev_iff G u v).mpr; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
    by_cases hk : k < Fintype.card V
    · rw [conv_diag, conv_diag]; simp only [A, adjMatrix_pow_apply_eq_card_walk]
      congr 1
      · exact_mod_cast h k hk
      · apply sum_congr rfl; intro j hj
        exact congrArg (fun n : ℕ => (P G).coeff (k-j) * (n : ℚ)) (h j ((mem_range.mp hj).trans hk))
    · have bound (i : V) : (B G i i).coeff k = 0 := by
        rw [cofactor, ← reverse_charpoly, coeff_reverse]
        have n : (del G i).charpoly.natDegree = Fintype.card V - 1 := by
          rw [charpoly_natDegree_eq_dim]; change Fintype.card (Rest i) = _; simp [Rest]
        have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
        have small : (del G i).charpoly.natDegree < k := by omega
        rw [revAt_eq_self_of_lt small]; exact coeff_eq_zero_of_natDegree_lt small
      rw [bound, bound]
  exact ⟨⟨fun h k _ => all h k, finite⟩, ⟨all, fun h => finite (fun k _ => h k)⟩⟩


private abbrev unitVec (u : V) : V → ℚ := Pi.single u 1
private abbrev diff (u v : V) := unitVec u - unitVec v
private abbrev plus (u v : V) := unitVec u + unitVec v
private noncomputable abbrev cyclic (d : V → ℚ) :=
  Submodule.span ℚ (Set.range fun k : ℕ => A G^k *ᵥ d)
private abbrev form : LinearMap.BilinForm ℚ (V → ℚ) := dotProductBilin ℚ ℚ

private lemma power_equal (u v : V) (h : G.AreCospectral u v) (k : ℕ) :
    (A G^k) u u = (A G^k) v v := by
  simp only [A, adjMatrix_pow_apply_eq_card_walk]
  exact_mod_cast ((G.areCospectral_iff_walks u v).2.mp h) k

private lemma plus_perp (u v : V) (h : G.AreCospectral u v) :
    plus u v ∈ (form (V := V)).orthogonal (cyclic G (diff u v)) := by
  intro x hx; change x ⬝ᵥ plus u v = 0
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simp only [diff, plus, mulVec_sub, dotProduct_add, unitVec, mulVec_single_one,
      dotProduct_single_one, Pi.sub_apply, Matrix.col_apply]
    rw [power_equal G u v h k, (G.isSymm_adjMatrix.pow k).apply u v]; ring
  | zero => exact zero_dotProduct _
  | add _ _ _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul c _ _ ha => rw [smul_dotProduct, ha, smul_zero]

private lemma invariant (d : V → ℚ) {x : V → ℚ} (hx : x ∈ cyclic G d) : A G *ᵥ x ∈ cyclic G d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx; rw [mulVec_mulVec, ← pow_succ']; exact Submodule.subset_span ⟨_, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [mulVec_add]; exact (cyclic G d).add_mem ha hb
  | smul c _ _ ha => rw [mulVec_smul]; exact (cyclic G d).smul_mem c ha

omit [DecidableEq V] in
private lemma sym_dot {N : Matrix V V ℚ} (hn : N.IsSymm) (x y : V → ℚ) :
    (N *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (N *ᵥ y) := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hn.eq]

private lemma reflect_exists (u v : V) (h : G.AreCospectral u v) : ∃ Q : Matrix V V ℚ,
    Q.IsSymm ∧ Q * Q = 1 ∧ Commute Q (A G) ∧ Q *ᵥ unitVec u = unitVec v ∧
      ∀ x, Q *ᵥ x = -x ↔ x ∈ cyclic G (diff u v) := by
  classical
  let W := cyclic G (diff u v); let O := (form (V := V)).orthogonal W
  have refl : (form (V := V)).IsRefl := fun x y hz => (dotProduct_comm y x).trans hz
  have dis : Disjoint W O :=
    Submodule.disjoint_def.mpr (fun x xw xo => dotProduct_self_eq_zero.mp (xo x xw))
  have comp : IsCompl W O := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint refl).mpr dis
  let p := W.projection O comp
  let r : (V → ℚ) →ₗ[ℚ] (V → ℚ) := LinearMap.id - (2 : ℚ) • p
  let Q := r.toMatrix'
  have action (x : V → ℚ) : Q *ᵥ x = r x := r.toMatrix'_mulVec x
  have left (x : V → ℚ) (hx : x ∈ W) : r x = -x := by
    change x - (2 : ℚ) • p x = _
    rw [Submodule.projection_apply_of_mem_left comp hx, two_smul]; abel
  have right (x : V → ℚ) (hx : x ∈ O) : r x = x := by
    change x - (2 : ℚ) • p x = _
    rw [Submodule.projection_apply_of_mem_right comp hx, smul_zero, sub_zero]
  have decomp (x : V → ℚ) : ∃ w ∈ W, ∃ o ∈ O, w + o = x := by
    apply Submodule.mem_sup.mp; rw [comp.sup_eq_top]; trivial
  have dot (w o : V → ℚ) (hw : w ∈ W) (ho : o ∈ O) : w ⬝ᵥ o = 0 := ho w hw
  have self (x y : V → ℚ) : (r x) ⬝ᵥ y = x ⬝ᵥ (r y) := by
    obtain ⟨w, hw, o, ho, rfl⟩ := decomp x; obtain ⟨t, ht, s, hs, rfl⟩ := decomp y
    simp only [map_add, left _ hw, left _ ht, right _ ho, right _ hs, add_dotProduct,
      dotProduct_add,
      neg_dotProduct, dotProduct_neg, dot w s hw hs,
      show o ⬝ᵥ t = 0 from
        (dotProduct_comm ..).trans (dot t o ht ho)]
    ring
  have symm : Q.IsSymm := by
    ext i j; have eq := self (unitVec i) (unitVec j)
    rw [← action, ← action] at eq
    simpa [unitVec, dotProduct_single_one, mulVec_single_one] using eq
  have sq : Q*Q = 1 := by
    apply Matrix.ext_iff_mulVec.mpr; intro x; rw [← mulVec_mulVec, action, action, one_mulVec]
    obtain ⟨w, hw, o, ho, rfl⟩ := decomp x
    simp only [map_add, left _ hw, right _ ho, map_neg, neg_neg]
  have commute : Commute Q (A G) := by
    apply Matrix.ext_iff_mulVec.mpr; intro x; rw [← mulVec_mulVec, ← mulVec_mulVec, action, action]
    obtain ⟨w, hw, o, ho, rfl⟩ := decomp x
    have ao : A G *ᵥ o ∈ O := by
      intro y hy; change y ⬝ᵥ (A G *ᵥ o) = 0
      rw [← sym_dot G.isSymm_adjMatrix]; exact dot _ _ (invariant G _ hy) ho
    rw [mulVec_add, map_add, left _ (invariant G _ hw), right _ ao, map_add, left _ hw, right _ ho,
      mulVec_add, mulVec_neg]
  have sw : diff u v ∈ W := Submodule.subset_span ⟨0, by simp⟩
  have a := left _ sw; have b := right _ (plus_perp G u v h)
  simp only [diff, plus, map_add, map_sub] at a b
  have hit : r (unitVec u) = unitVec v := by
    funext i; have f := congrFun a i; have g := congrFun b i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at f g; linarith
  refine ⟨Q, symm, sq, commute,(action _).trans hit, fun x => ?_⟩
  rw [action]; refine ⟨fun eq => ?_, left x⟩
  obtain ⟨w, hw, o, ho, rfl⟩ := decomp x
  rw [map_add, left _ hw, right _ ho] at eq
  have zero : o = 0 := by
    funext i; have e := congrFun eq i; simp only [Pi.add_apply, Pi.neg_apply] at e
    change o i = 0; linarith
  simpa [zero] using hw

private lemma symmetry_implies (u v : V) (Q : Matrix V V ℚ) (orth : Qᵀ * Q = 1)
    (comm : Commute Q (A G)) (hit : Q *ᵥ unitVec u = unitVec v) : G.AreCospectral u v := by
  apply (G.areCospectral_iff_walks u v).2.mpr; intro k
  have iso (x y : V → ℚ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec, orth, one_mulVec]
  have e := iso (unitVec u) (A G^k *ᵥ unitVec u)
  rw [mulVec_mulVec,(comm.pow_right k).eq, ← mulVec_mulVec, hit] at e
  simp only [unitVec, single_one_dotProduct, mulVec_single_one, Matrix.col_apply, A,
    adjMatrix_pow_apply_eq_card_walk] at e
  exact_mod_cast e.symm

/-- **Cospectral vertices are exchanged by a rational orthogonal involution.** For a
finite simple graph, cospectrality of two vertices is equivalent to the existence of a
rational orthogonal matrix that commutes with adjacency, squares to the identity and sends
the first coordinate vector to the second. The matrix need not be a permutation matrix.

Source: C. Godsil and J. Smith, *Strongly cospectral vertices*, [Lemma 10.1, p. 15](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=15),
characterize ordinary cospectrality by a real orthogonal involution. The rational version is
proved here by reflecting in a rational subspace. Their Theorem 10.2 requires strong
cospectrality for a polynomial involution; no such polynomial is asserted here. -/
public theorem areCospectral_iff_rational_involution (u v : V) : G.AreCospectral u v ↔
    ∃ Q : Matrix V V ℚ, Qᵀ * Q = 1 ∧ Q*Q = 1 ∧ Commute Q (G.adjMatrix ℚ) ∧
      Q *ᵥ Pi.single u 1 = Pi.single v 1 := by
  constructor
  · intro h; obtain ⟨Q, sym, sq, comm, hit, _⟩ := reflect_exists G u v h
    exact ⟨Q, by rw [sym.eq, sq], sq, comm, hit⟩
  · rintro ⟨Q, orth, _, comm, hit⟩; exact symmetry_implies G u v Q orth comm hit


/-- **Walk matrix rooted at a graph vertex.** In a finite simple graph of order $n$, column
$k$ for $0\le k<n$ lists the numbers of length-$k$ walks ending at the marked vertex, using
rational entries. Column zero is its coordinate vector.

Source: Godsil and Smith, *Strongly cospectral vertices*, [§2, p. 4](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=4). -/
@[expose] public def vertexWalkMatrix (u : V) : Matrix V (Fin (Fintype.card V)) ℚ :=
  Matrix.of fun i k => (G.adjMatrix ℚ ^ k.val) i u

private lemma gram (u : V) (i j : Fin (Fintype.card V)) :
    ((G.vertexWalkMatrix u)ᵀ * G.vertexWalkMatrix u) i j = (A G^(i.val+j.val)) u u := by
  let e := unitVec u
  have col (k : Fin (Fintype.card V)) : (G.vertexWalkMatrix u).col k = A G^k.val *ᵥ e := by
    rw [show e = (Pi.single u 1 : V → ℚ) from rfl, mulVec_single_one]; rfl
  change (G.vertexWalkMatrix u).col i ⬝ᵥ (G.vertexWalkMatrix u).col j = _
  rw [col, col, sym_dot (G.isSymm_adjMatrix.pow i.val), mulVec_mulVec, ← pow_add]
  simp [e, unitVec]

/-- **Cospectrality by equality of walk Gram matrices.** For a finite simple graph the
walk matrices rooted at two vertices have the same Gram matrix if and only if those vertices
are cospectral. The entry indexed by $i, j$ counts closed walks of length $i+j$ at the root.

Source: C. Godsil and J. Smith, *Strongly cospectral vertices*, [§2, p. 4](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=4),
for the entries of the rooted Gram matrix; [Theorem 3.1(b), (c), (e), (f), pp. 5–6](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=5),
for the equivalence of deletion, walk series, diagonal powers and Gram matrices. -/
public theorem areCospectral_iff_walkGram (u v : V) : G.AreCospectral u v ↔
    (G.vertexWalkMatrix u)ᵀ * G.vertexWalkMatrix u =
      (G.vertexWalkMatrix v)ᵀ * G.vertexWalkMatrix v := by
  constructor
  · intro h; ext i j; rw [gram, gram]; exact power_equal G u v h _
  · intro h; apply (G.areCospectral_iff_walks u v).1.mpr; intro k hk
    let i : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr ⟨u⟩⟩
    have e := congrFun (congrFun h i) (⟨k, hk⟩ : Fin (Fintype.card V))
    rw [gram, gram] at e; change (A G^(0+k)) u u = (A G^(0+k)) v v at e
    simp only [zero_add, A, adjMatrix_pow_apply_eq_card_walk] at e; exact_mod_cast e

private lemma intertwine (u v : V) {Q : Matrix V V ℚ} (comm : Commute Q (A G))
    (hit : Q *ᵥ unitVec u = unitVec v) : Q * G.vertexWalkMatrix u = G.vertexWalkMatrix v := by
  ext i j; change (Q *ᵥ (G.vertexWalkMatrix u).col j) i = _
  have col : (G.vertexWalkMatrix u).col j = A G^j.val *ᵥ unitVec u := by
    rw [unitVec, mulVec_single_one]; rfl
  rw [col, mulVec_mulVec,(comm.pow_right j.val).eq, ← mulVec_mulVec, hit, unitVec,
    mulVec_single_one]; rfl

/-- **Least negative eigenspace of a vertex-exchanging symmetry.** For cospectral vertices
of a finite simple graph, there is a symmetric rational involution commuting with adjacency
and swapping their coordinate vectors. Its minus-one eigenspace is exactly the rational span
of the adjacency iterates of their difference. Every commuting involution swapping the two
vertices negates that entire span, whether or not it is orthogonal.

Source: Godsil and Smith, *Strongly cospectral vertices*, [proof of Lemma 10.1, p. 15](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p001.pdf#page=15),
for the real reflection in the difference module. The minimality assertion here is over the
rationals and does not require orthogonality of the competing involution. -/
public theorem AreCospectral.least_reflection {u v : V} (h : G.AreCospectral u v) :
    let A := G.adjMatrix ℚ; let e (i : V) : V → ℚ := Pi.single i 1
    let W := Submodule.span ℚ (Set.range (fun k : ℕ => A^k *ᵥ (e u - e v)))
    (∃ Q : Matrix V V ℚ, Q.IsSymm ∧ Q*Q = 1 ∧ Commute Q A ∧ Q *ᵥ e u = e v ∧
      ∀ x, Q *ᵥ x = -x ↔ x ∈ W) ∧
    ∀ S : Matrix V V ℚ, S*S = 1 → Commute S A → S *ᵥ e u = e v → ∀ x ∈ W, S *ᵥ x = -x := by
  refine ⟨reflect_exists G u v h, ?_⟩; intro S sq comm hit x hx
  have back : S *ᵥ unitVec v = unitVec u := by rw [← show S *ᵥ unitVec u = unitVec v from hit,
    mulVec_mulVec, sq, one_mulVec]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [mulVec_mulVec,(comm.pow_right k).eq, ← mulVec_mulVec, mulVec_sub, hit, back,
      ← neg_sub, mulVec_neg]
  | zero => simp
  | add _ _ _ _ ha hb => rw [mulVec_add, ha, hb, neg_add]
  | smul c _ _ ha => rw [mulVec_smul, ha, smul_neg]

/-- **Controllable cospectral vertices determine their symmetry uniquely.** Suppose the
rational walk matrix rooted at $u$ has full column span in a finite simple graph. If $u$ and
$v$ are cospectral, exactly one rational matrix commutes with adjacency and takes $e_u$ to
$e_v$. This matrix is a symmetric involution and is a rational polynomial in adjacency. The
coefficients may be chosen by expressing $e_v$ in the walk columns at $u$.

Source: C. Godsil, *Controllable Subsets in Graphs*, [Lemma 4.6 and Corollary 4.7, pp. 8–9](https://arxiv.org/pdf/1010.3231#page=8),
give the conjugating matrix $W_v W_u^{-1}$ for the two controllable rooted pairs and show that
it is a rational polynomial symmetry and an involution. Here uniqueness among all commuting
matrices with the prescribed image of $e_u$, and the polynomial coefficients obtained by
expanding $e_v$ in the walk columns at $u$, are proved directly. -/
public theorem AreCospectral.controllable_interpolation {u v : V} (h : G.AreCospectral u v)
    (full : Function.Surjective (G.vertexWalkMatrix u).mulVecLin) :
    ∃ c : Fin (Fintype.card V) → ℚ,
      let p : ℚ[X] := ∑ k, C (c k) * X ^ k.val
      let Q := aeval (G.adjMatrix ℚ) p
      G.vertexWalkMatrix u *ᵥ c = Pi.single v 1 ∧ Q.IsSymm ∧ Q*Q = 1 ∧ Commute Q (G.adjMatrix ℚ) ∧
        Q *ᵥ Pi.single u 1 = Pi.single v 1 ∧
        ∀ S : Matrix V V ℚ, Commute S (G.adjMatrix ℚ) → S *ᵥ Pi.single u 1 = Pi.single v 1 →
          S = Q := by
  classical
  obtain ⟨R, symm, sq, cr, hr, _⟩ := reflect_exists G u v h
  obtain ⟨c, hc⟩ := full (unitVec v)
  let poly : ℚ[X] := ∑ k, C (c k) * X ^ k.val
  let Q := aeval (A G) poly
  have formQ : Q = ∑ k, c k • A G ^ k.val := by
    simp [Q, poly, aeval_C, Algebra.algebraMap_eq_smul_one]
  have commute : Commute Q (A G) :=
    (Algebra.commute_of_mem_adjoin_self (Polynomial.aeval_mem_adjoin_singleton _ _)).symm
  have hit : Q *ᵥ unitVec u = unitVec v := by
    rw [formQ]; refine Eq.trans ?_ hc
    change _ = G.vertexWalkMatrix u *ᵥ c
    ext i; simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      unitVec, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
      vertexWalkMatrix, of_apply]; apply sum_congr rfl; intro k _; ring
  have unique (S : Matrix V V ℚ) (comm : Commute S (A G))
      (hitS : S *ᵥ unitVec u = unitVec v) : S = Q := by
    have eq := (intertwine G u v comm hitS).trans (intertwine G u v commute hit).symm
    apply Matrix.ext_iff_mulVec.mpr; intro x; obtain ⟨t, rfl⟩ := full x
    change S *ᵥ (G.vertexWalkMatrix u *ᵥ t) = Q *ᵥ (G.vertexWalkMatrix u *ᵥ t)
    rw [mulVec_mulVec, eq, ← mulVec_mulVec]
  have eq := unique R cr hr; rw [eq] at sq symm
  exact ⟨c, hc, symm, sq, commute, hit, unique⟩

end SimpleGraph
