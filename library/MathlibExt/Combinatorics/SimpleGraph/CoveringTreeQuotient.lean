/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-!
# The spanning-tree quotient of a finite graph cover

The distinguished sheet of each fiber is `none`; the remaining sheets are indexed by `F`.
The graph upstairs need not be a regular cover in the sense of deck transformations.
-/

namespace SimpleGraph.CoverTrees

open Matrix Finset Polynomial
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
variable {V F : Type*}

/-- **Finite graph cover in sheet coordinates.** Over every neighbor of a base vertex,
each lift of that vertex has exactly one neighbor; over a nonneighbor it has none. The
cover has the same number of sheets over every vertex. `none` names one chosen sheet.

Sources:
- Feng, Kwak and Lee, [*Characteristic polynomials of graph coverings*, p. 133](https://doi.org/10.1017/s0004972700034328),
  describe the local bijection and the lift by permutations of the sheets. They credit Gross
  and Tucker for realizing every finite-sheeted covering by permutation voltages.
- Chepuri et al., [§2.3, Definitions 2.4–2.6, p. 4](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=4),
  describe local incidence and the group-labeled derived-cover construction. -/
@[expose] public def IsCover (G : SimpleGraph V) (H : SimpleGraph (V × Option F)) : Prop :=
  (∀ i a j b, H.Adj (i, a) (j, b) → G.Adj i j) ∧
    ∀ i a j, G.Adj i j → ∃! b, H.Adj (i, a) (j, b)

/-- **Difference matrix on the remaining sheets.** For any matrix indexed by the sheets,
keep the nonreference columns and subtract the reference row of each fiber from its other rows.
If the operator preserves functions constant on each fiber, this is its induced matrix on the
quotient by those functions, in difference coordinates. A cover Laplacian has this invariance;
an arbitrary Laplacian on the same vertex set need not.

Sources:
- Kada, [§3, p. 7](https://arxiv.org/pdf/1901.10573v2#page=7), defines the deletion matrix by the same
  subtraction of representative rows. [Lemmas 4.1, 4.3 and Theorem 4.4, pp. 8–9](https://arxiv.org/pdf/1901.10573v2#page=9),
  give the invariant subspace, change of basis, factorization and independence of representatives
  for equitable partitions over the complex numbers.
- Chepuri et al., [Lemma 3.4 and Definition 3.5, pp. 9–10](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=9),
  give the covering-Laplacian block in the row-vector convention (Definition 3.4 and Lemma 3.5
  in the [published edition](https://doi.org/10.5802/alco.212)). -/
@[expose] public def relative {R : Type*} [Sub R]
    (M : Matrix (V × Option F) (V × Option F) R) : Matrix (V × F) (V × F) R :=
  .of fun (i, a) (j, b) => M (i, some a) (j, some b) - M (i, none) (j, some b)

private def index : V ⊕ (V × F) ≃ V × Option F where
  toFun := Sum.elim (fun i => (i, none)) (fun p => (p.1, some p.2))
  invFun := fun (i, b) => b.elim (.inl i) (fun a => .inr (i, a))
  left_inv := by rintro (i | ⟨i, a⟩) <;> rfl
  right_inv := by rintro ⟨i, _ | a⟩ <;> rfl

private lemma block_factor {R U W : Type*} [CommRing R] [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (A K : Matrix U U R) (B : Matrix U W R)
    (C J : Matrix W U R) (D : Matrix W W R) (h : A + B * J = K) (h' : C + D * J = J * K) :
    (fromBlocks A B C D).charpoly = K.charpoly * (D - J * B).charpoly := by
  let P := fromBlocks (1 : Matrix U U R) (0 : Matrix U W R) J (1 : Matrix W W R)
  let T := fromBlocks (1 : Matrix U U R) (0 : Matrix U W R) (-J) (1 : Matrix W W R)
  have inv : P * T = 1 := by simp [P, T, fromBlocks_multiply, fromBlocks_one]
  have conj : T * (fromBlocks A B C D * P) = fromBlocks K B 0 (D - J * B) := by
    simp [P, T, fromBlocks_multiply, h, h', sub_eq_neg_add, add_comm]
  rw [← charpoly_fromBlocks_zero₂₁ (M₁₂ := B), ← conj, charpoly_mul_comm T,
    Matrix.mul_assoc, inv, mul_one]

private def repeatMatrix {R V F : Type*} [Zero R] [One R] [DecidableEq V] : Matrix (V × F) V R :=
  .of fun p j => if p.1 = j then 1 else 0

private lemma right {R V F U : Type*} [Semiring R] [Fintype V] [Fintype F] [DecidableEq V]
    (N : Matrix U (V × F) R) (u j) :
    (N * (repeatMatrix : Matrix (V × F) V R)) u j = ∑ b, N u (j, b) := by
  simp only [Matrix.mul_apply, repeatMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero]
  rw [sum_comm]; simp

private lemma left {R V F U : Type*} [Semiring R] [Fintype V] [DecidableEq V]
    (N : Matrix V U R) (p : V × F) (j) :
    ((repeatMatrix : Matrix (V × F) V R) * N) p j = N p.1 j := by
  simp [Matrix.mul_apply, repeatMatrix, ite_mul]

/-- **Characteristic polynomial of a fiber-sum operator.** Over any commutative ring,
suppose the sum of each row over the columns above $j$ equals $K_{ij}$ independently
of its sheet above $i$. Then the characteristic polynomial factors into those of $K$
and the difference matrix. No division by the sheet count or diagonalization is needed.

Sources:
- Kada, [§3, p. 7](https://arxiv.org/pdf/1901.10573v2#page=7), defines the deletion matrix by the same
  subtraction of representative rows. [Lemmas 4.1, 4.3 and Theorem 4.4, pp. 8–9](https://arxiv.org/pdf/1901.10573v2#page=9),
  give the invariant subspace, change of basis, factorization and independence of representatives
  for equitable partitions over the complex numbers. The formula here works over any commutative
  ring, with equal-sized fibers.
- Chepuri et al., [Lemma 3.4 and Definition 3.5, pp. 9–10](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=9),
  give the covering-Laplacian block in the row-vector convention (Definition 3.4 and Lemma 3.5
  in the [published edition](https://doi.org/10.5802/alco.212)). -/
public theorem charpoly_factor {R : Type*} [CommRing R] [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (M : Matrix (V × Option F) (V × Option F) R)
    (K : Matrix V V R) (rows : ∀ i a j, ∑ b, M (i, a) (j, b) = K i j) :
    M.charpoly = K.charpoly * (relative M).charpoly := by
  let A := Matrix.of fun i j => M (i, none) (j, none)
  let B := Matrix.of fun i (j, b) => M (i, none) (j, some b)
  let C := Matrix.of fun (i, a) j => M (i, some a) (j, none)
  let D := Matrix.of fun (i, a) (j, b) => M (i, some a) (j, some b)
  let J : Matrix (V × F) V R := repeatMatrix
  have h₀ : A + B * J = K := by
    ext i j; simpa [A, B, J, right, Fintype.sum_option] using rows i none j
  have h₁ : C + D * J = J * K := by
    ext ⟨i, a⟩ j; simpa [C, D, J, right, left, Fintype.sum_option] using rows i (some a) j
  have mat : M.reindex index.symm index.symm = fromBlocks A B C D := by
    ext (i | ⟨i, a⟩) (j | ⟨j, b⟩) <;> rfl
  have rel : D - J * B = relative M := by ext ⟨i, a⟩ ⟨j, b⟩; simp [relative, D, B, J, left]
  rw [← charpoly_reindex index.symm M, mat, block_factor A K B C J D h₀ h₁, rel]

section Fiber
variable (G : SimpleGraph V) (H : SimpleGraph (V × Option F)) [Fintype V] [Fintype F]
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [Fintype V] in
private lemma adj_rows {R : Type*} [Semiring R] (cover : IsCover G H) (i a j) :
    ∑ b, H.adjMatrix R (i, a) (j, b) = G.adjMatrix R i j := by
  by_cases e : G.Adj i j
  · obtain ⟨b, ok, unique⟩ := cover.2 i a j e
    rw [sum_eq_single b]
    · simp [adjMatrix_apply, e, ok]
    · intro c _ ne; simp [adjMatrix_apply, show ¬ H.Adj (i, a) (j, c) from fun h => ne (unique c h)]
    · simp
  · have no (b : Option F) : ¬H.Adj (i, a) (j, b) := fun h => e (cover.1 i a j b h)
    simp only [adjMatrix_apply, ite_eq_right (no _), ite_eq_right e, sum_const_zero]

/-- **Degrees are preserved by a graph cover.** Every vertex in a fiber has the same
degree as its base vertex, regardless of the permutations relating neighboring fibers.

Source: Chepuri et al., [§2.3, Definition 2.4, p. 4](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=4),
for the local bijection. -/
public theorem degree_eq (cover : IsCover G H) (i a) : H.degree (i, a) = G.degree i := by
  suffices h : (H.degree (i, a) : ℤ) = G.degree i by exact_mod_cast h
  rw [H.degree_eq_sum_if_adj, G.degree_eq_sum_if_adj, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => adj_rows G H cover i a j

variable [DecidableEq V] [DecidableEq F]

private lemma lap_rows {R : Type*} [CommRing R] (cover : IsCover G H) (i a j) :
    ∑ b, H.lapMatrix R (i, a) (j, b) = G.lapMatrix R i j := by
  simp only [lapMatrix, Matrix.sub_apply, sum_sub_distrib, adj_rows G H cover]
  congr 1; by_cases e : i = j
  · subst j; simp [degMatrix, diagonal_apply, Prod.ext_iff, degree_eq G H cover]
  · simp [degMatrix, Prod.ext_iff, e]

/-- **Laplacian characteristic polynomial of an arbitrary finite sheet cover.** The base
factor is the ordinary Laplacian characteristic polynomial; the complementary factor
is the characteristic polynomial of the integral difference matrix. This does not
assume a cyclic, abelian, or transitive deck group.

Sources:
- Chepuri et al., [Lemma 3.4 and Definition 3.5, pp. 9–10](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=9),
  give the covering-Laplacian block in the row-vector convention (Definition 3.4 and Lemma 3.5
  in the [published edition](https://doi.org/10.5802/alco.212)).
- Kada, [§3, p. 7](https://arxiv.org/pdf/1901.10573v2#page=7), defines the deletion matrix by the same
  subtraction of representative rows. [Lemmas 4.1, 4.3 and Theorem 4.4, pp. 8–9](https://arxiv.org/pdf/1901.10573v2#page=9),
  give the invariant subspace, change of basis, factorization and independence of representatives
  for equitable partitions over the complex numbers. The Laplacian of a cover has the required
  constant fiber sums. -/
public theorem laplacian_charpoly (cover : IsCover G H) (R : Type*) [CommRing R] :
    (H.lapMatrix R).charpoly = (G.lapMatrix R).charpoly * (relative (H.lapMatrix R)).charpoly :=
  charpoly_factor _ _ (lap_rows G H cover)

private lemma neg_coeff_zero {U : Type*} [Fintype U] [DecidableEq U] (M : Matrix U U ℤ) :
    (-M).charpoly.coeff 0 = M.det := by
  simp [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]

/-- **The linear coefficient of the Laplacian forest polynomial.** For a finite nonempty
simple graph the coefficient of $X$ in $\det(XI+L)$ is the vertex count times the number
of spanning trees. The sign convention is the characteristic polynomial of $-L$.

Source: Kirchhoff's cofactor theorem, as in Chepuri et al.,
[Theorem 2.3, p. 4](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=4),
summed over all choices of deleted vertex. -/
public theorem coeff_one_laplacian [Nonempty V] :
    (-(G.lapMatrix ℤ)).charpoly.coeff 1 = Fintype.card V * (numSpanningTrees G : ℤ) := by
  classical
  let n := Fintype.card V; let k := n - 1
  have pos : 0 < n := Fintype.card_pos
  have hk : k ≤ Fintype.card V := Nat.sub_le ..
  have h := charpoly_coeff_eq_sum_minors (-(G.lapMatrix ℤ)) k hk
  have diff : Fintype.card V - k = 1 := by change n - (n - 1) = 1; omega
  rw [diff, mul_sum] at h; rw [h]
  have minor (s : Finset V) (mem : s ∈ univ.powersetCard k) :
      (-1 : ℤ) ^ k * ((-(G.lapMatrix ℤ)).submatrix ((↑) : s → V) ((↑) : s → V)).det =
        numSpanningTrees G := by
    have size := (mem_powersetCard.mp mem).2
    obtain ⟨r, hr⟩ := card_eq_one.mp (show sᶜ.card = 1 by rw [card_compl, size, diff])
    let e : s ≃ {v : V // v ≠ r} := Equiv.subtypeEquivRight (fun v => by
      have eq : v ∈ sᶜ ↔ v = r := by rw [hr, mem_singleton]
      simp only [mem_compl] at eq; tauto)
    have tree := kirchhoff_matrix_tree_lapMatrix G r
    rw [← det_submatrix_equiv_self e] at tree
    change ((G.lapMatrix ℤ).submatrix ((↑) : s → V) ((↑) : s → V)).det = _ at tree
    change (-1 : ℤ) ^ k * (-((G.lapMatrix ℤ).submatrix ((↑) : s → V) ((↑) : s → V))).det = _
    rw [det_neg, Fintype.card_coe, size, ← mul_assoc, ← mul_pow]; simpa using tree
  rw [sum_congr rfl minor, sum_const, Finset.card_powersetCard, card_univ]
  simp [k, n, Nat.choose_symm (show 1 ≤ Fintype.card V from pos)]

/-- **Spanning-tree formula for a finite graph cover.** For a nonempty base and $k$ sheets,
$k\,\tau(H)=\tau(G)\det Q$, where $Q$ is the integer difference Laplacian on the $k-1$
remaining sheets of every fiber. No division by a potentially zero tree count is used;
the formula includes disconnected graphs and the one-sheet cover.

Sources:
- Chepuri et al., [Theorem 1.3, p. 2, and Definition 3.5, pp. 9–10](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=2),
  give the directed arborescence quotient. Orienting a spanning tree toward a fixed root gives
  the undirected unit-weight specialization. The division-free product here also covers a base
  with zero tree count.
- For cyclic covers, Kwon, Mednykh and Mednykh, [§6, (19), p. 9](https://arxiv.org/pdf/1811.03801v1#page=9),
  give a product of voltage-polynomial values at nontrivial roots of unity. -/
public theorem spanning_tree_product [Nonempty V] (cover : IsCover G H) :
    (Fintype.card (Option F) : ℤ) * numSpanningTrees H =
      (numSpanningTrees G : ℤ) * (relative (H.lapMatrix ℤ)).det := by
  have h := charpoly_factor (-(H.lapMatrix ℤ)) (-(G.lapMatrix ℤ)) (fun i a j => by
    simpa only [Matrix.neg_apply, sum_neg_distrib] using
      congrArg Neg.neg (lap_rows G H cover (R := ℤ) i a j))
  have eq : relative (-(H.lapMatrix ℤ)) = -(relative (H.lapMatrix ℤ)) := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [relative]; ring
  have coeff := congrArg (fun p : ℤ[X] => p.coeff 1) h
  rw [eq, Polynomial.mul_coeff_one, coeff_one_laplacian G, coeff_one_laplacian H,
    neg_coeff_zero, neg_coeff_zero, G.det_lapMatrix_eq_zero ℤ] at coeff
  simp only [zero_mul, zero_add, Fintype.card_prod, Nat.cast_mul] at coeff
  have nz : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ nz; linear_combination coeff

private lemma column_zero (j : V × Option F) : ∑ p, H.lapMatrix ℤ p j = 0 := by
  have row := congrFun (H.lapMatrix_mulVec_one_eq_zero ℤ) j
  simpa [Matrix.mulVec, dotProduct, fun i => (H.isSymm_lapMatrix ℤ).apply j i] using row

/-- **Sheet count divides the relative determinant.** For a nonempty base, the determinant
of the integer difference Laplacian is a multiple of the number of sheets. The graph on
the product vertex set need not project locally bijectively for this divisibility. In particular
the denominator in the tree formula can be canceled integrally, even if the base has no
spanning tree.

Source: Chepuri et al., [Theorem 1.3 and Corollary 1.6, pp. 2–3](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=2),
for integrality of the tree quotient for covers. The determinant divisibility here, which needs
no covering hypothesis, follows from zero column sums of the integer Laplacian. -/
public theorem sheets_dvd_relative [Nonempty V] :
    (Fintype.card (Option F) : ℤ) ∣ (relative (H.lapMatrix ℤ)).det := by
  classical
  cases isEmpty_or_nonempty F with
  | inl empty => simp
  | inr nonempty =>
    let Q := relative (H.lapMatrix ℤ); let r : V × F := Classical.choice inferInstance
    let k : ℤ := Fintype.card (Option F)
    let t (y : V × F) := - ∑ i, H.lapMatrix ℤ (i, none) (y.1, some y.2)
    have sumrow : ∑ x, Q x = k • t := by
      funext y; rcases y with ⟨j, b⟩
      have h := column_zero H (j, some b)
      simp only [Fintype.sum_prod_type, Fintype.sum_option, sum_add_distrib] at h
      change (∑ x : V × F, (fun y : V × F => Q x y)) (j, b) = _
      rw [Finset.sum_apply]
      change (∑ p : V × F, (H.lapMatrix ℤ (p.1, some p.2) (j, some b) -
        H.lapMatrix ℤ (p.1, none) (j, some b))) = _
      simp [Fintype.sum_prod_type, sum_sub_distrib, k, t, ← mul_sum]; linear_combination h
    have op := det_updateRow_sum Q r (fun _ => (1:ℤ))
    simp only [one_smul] at op
    change k ∣ Q.det; rw [← op, sumrow, det_updateRow_smul]; exact dvd_mul_right ..

omit [DecidableEq V] [DecidableEq F] in
/-- **Spanning-tree divisibility under covers.** For a nonempty base graph, the base tree count
divides the lifted tree count as natural numbers. This includes a disconnected cover and the
zero-count case; no ratio of tree counts is needed.

Sources:
- Baker and Norine, [Corollary 4.15, p. 15](https://arxiv.org/pdf/0707.1309#page=15), give tree-count divisibility
  for nonconstant harmonic morphisms of connected graphs. Reiner and Tseng,
  [Proposition 3.4 and Remark 3.5, pp. 6–7](https://arxiv.org/pdf/1301.2977#page=6), give the surjection on critical
  groups for covers, citing Berman, Theorem 5.7, and Treumann, Proposition 19.
- Chepuri et al., [Theorem 1.3 and Corollary 1.6, pp. 2–3](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=2),
  give the arborescence quotient for finite covers. The division-free formulation includes
  disconnected graphs without taking a ratio with zero denominator. -/
public theorem spanning_tree_dvd [Nonempty V] (cover : IsCover G H) :
    numSpanningTrees G ∣ numSpanningTrees H := by
  classical
  obtain ⟨z, eq⟩ := sheets_dvd_relative H
  have h := spanning_tree_product G H cover; rw [eq] at h
  have nz : (Fintype.card (Option F) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← Int.natCast_dvd_natCast]; refine ⟨z, mul_left_cancel₀ nz ?_⟩; linear_combination h

end Fiber

section Construction
variable {S : Type*} (G : SimpleGraph V) (p : V → V → Equiv.Perm S)
variable (reverse : ∀ i j, G.Adj i j → (p i j).symm = p j i)

/-- **Lift from edge permutations.** Join $(i, a)$ to $(j, p_{ij}(a))$ over each edge
$ij$ of the base graph. Reverse orientations must carry inverse permutations. Values
on nonedges are immaterial; different edges can use noncommuting permutations.

Sources:
- Feng, Kwak and Lee, [*Characteristic polynomials of graph coverings*, p. 133](https://doi.org/10.1017/s0004972700034328),
  describe the local bijection and the lift by permutations of the sheets. They credit Gross
  and Tucker for realizing every finite-sheeted covering by permutation voltages.
- Chepuri et al., [§2.3, Definitions 2.4–2.6, p. 4](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=4),
  describe local incidence and the group-labeled derived-cover construction. -/
@[expose] public def permutationLift : SimpleGraph (V × S) where
  Adj x y := G.Adj x.1 y.1 ∧ p x.1 y.1 x.2 = y.2
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [← reverse x.1 y.1 h.1, ← h.2, Equiv.symm_apply_apply]⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **Deciding adjacency in a permutation lift.** A test for base adjacency and equality
of sheet labels suffice to decide whether the lifted vertices share an edge.

Source: Chepuri et al., [§2.3, pp. 4–5](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=4),
for the edge description of a derived cover. -/
public instance permutationLiftDecidable [DecidableRel G.Adj] [DecidableEq S] :
    DecidableRel (permutationLift G p reverse).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u.1 v.1 ∧ p u.1 v.1 u.2 = v.2))

/-- **Edge permutations give the local covering property.** Each neighbor of the base
vertex has a unique lift adjacent to the chosen lift of that vertex. No assumption is
made that the covering graph is connected.

Sources:
- Feng, Kwak and Lee, [*Characteristic polynomials of graph coverings*, p. 133](https://doi.org/10.1017/s0004972700034328),
  describe the local bijection and the lift by permutations of the sheets. They credit Gross
  and Tucker for realizing every finite-sheeted covering by permutation voltages.
- Chepuri et al., [§2.3, Definitions 2.4–2.6, p. 4](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=4),
  describe local incidence and the group-labeled derived-cover construction. -/
public theorem isCover_permutationLift (p : V → V → Equiv.Perm (Option F))
    (rev : ∀ i j, G.Adj i j → (p i j).symm = p j i) : IsCover G (permutationLift G p rev) :=
  ⟨fun _ _ _ _ h => h.1, fun i a j h => ⟨p i j a, ⟨h, rfl⟩, fun _ hb => hb.2.symm⟩⟩

end Construction

section Projection
variable {U W : Type*} [Fintype U] [Fintype W]
variable {G : SimpleGraph U} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma lap_iso [DecidableEq U] [DecidableEq W] (e : G ≃g H) :
    (H.lapMatrix ℤ).submatrix e e = G.lapMatrix ℤ := by
  ext i j
  simp [lapMatrix, degMatrix, diagonal_apply, adjMatrix_apply, e.map_rel_iff]

private lemma count_iso (e : G ≃g H) : numSpanningTrees G = numSpanningTrees H := by
  rw [numSpanningTrees_eq_card_trees, numSpanningTrees_eq_card_trees]
  refine Nat.card_congr (e.toEquiv.simpleGraph.subtypeEquiv fun K => ?_)
  change (K ≤ G ∧ K.IsTree) ↔ (K.comap e.symm ≤ H ∧ (K.comap e.symm).IsTree)
  apply and_congr _ (Iso.comap e.toEquiv.symm K).isTree_iff.symm
  constructor
  · intro le i j adj; exact e.symm.map_adj_iff.mp (le adj)
  · intro le i j adj; apply e.map_adj_iff.mp
    apply le; simpa using adj

private def coord (π : H →g G) (lab : ∀ i, Option F ≃ {w // π w = i}) : U × Option F ≃ W :=
  ((Equiv.sigmaEquivProd U (Option F)).symm.trans (Equiv.sigmaCongrRight lab)).trans
    (Equiv.sigmaFiberEquiv π)

private def coordIso (π : H →g G) (lab : ∀ i, Option F ≃ {w // π w = i}) :
    H.comap (coord π lab) ≃g H := Iso.comap (coord π lab) H

omit [Fintype U] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] in
private lemma coord_cover (π : H →g G) (loc : ∀ w, Function.Bijective (π.mapNeighborSet w))
    (lab : ∀ i, Option F ≃ {w // π w = i}) : IsCover G (H.comap (coord π lab)) := by
  have proj (i : U) (a : Option F) : π (coord π lab (i, a)) = i := (lab i a).prop
  constructor
  · intro i a j b h; exact proj i a ▸ proj j b ▸ π.map_rel' h
  · intro i a j e; let w := coord π lab (i, a)
    have ej : G.Adj (π w) j := by simpa [w, proj] using e
    obtain ⟨v, hv⟩ := (loc w).2 ⟨j, ej⟩
    have pv : π v.val = j := congrArg Subtype.val hv
    let b := (lab j).symm ⟨v.val, pv⟩
    have eb : coord π lab (j, b) = v.val := congrArg Subtype.val ((lab j).apply_symm_apply _)
    refine ⟨b, ?_, ?_⟩
    · change H.Adj w (coord π lab (j, b)); rw [eb]; exact v.prop
    · intro c hc
      let u : H.neighborSet w := ⟨coord π lab (j, c), hc⟩
      have same : u = v := (loc w).1 (Subtype.ext ((proj j c).trans pv.symm))
      apply (lab j).injective; apply Subtype.ext; exact (congrArg Subtype.val same).trans eb.symm

/-- **Spanning-tree divisibility for an unlabeled covering projection.** Let a graph homomorphism to
a nonempty base graph be bijective on every neighbor set, and let each vertex fiber have size $k+1$.
Then the base spanning-tree count divides that of the graph upstairs. The two graphs may have
unrelated vertex types and no input ordering of any fiber is required.

Sources:
- Baker and Norine, [Corollary 4.15, p. 15](https://arxiv.org/pdf/0707.1309#page=15), give tree-count divisibility
  for nonconstant harmonic morphisms of connected graphs. Reiner and Tseng,
  [Proposition 3.4 and Remark 3.5, pp. 6–7](https://arxiv.org/pdf/1301.2977#page=6), give the surjection on critical
  groups for covers, citing Berman, Theorem 5.7, and Treumann, Proposition 19.
- Chepuri et al., [Theorem 1.3 and Corollary 1.6, pp. 2–3](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=2),
  give the arborescence quotient for finite covers. The division-free formulation includes
  disconnected graphs without taking a ratio with zero denominator. -/
public theorem projection_dvd [Nonempty U] (π : H →g G)
    (loc : ∀ w, Function.Bijective (π.mapNeighborSet w)) (k : ℕ)
    (size : ∀ i, Nat.card {w // π w = i} = k + 1) : numSpanningTrees G ∣ numSpanningTrees H := by
  classical
  let lab (i : U) : Option (Fin k) ≃ {w // π w = i} := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card (α := {w // π w = i}), size]; simp)
  rw [← count_iso (coordIso π lab)]
  exact spanning_tree_dvd _ _ (coord_cover π loc lab)

omit [DecidableRel G.Adj] in
/-- **The relative characteristic polynomial is independent of sheet coordinates.** For a fixed
finite covering projection, bijective on neighbor sets, two independent enumerations of each fiber,
possibly choosing different reference sheets, give the same integral relative characteristic
polynomial. The relative matrices themselves need not be entrywise equal.

Sources:
- Kada, [§3, p. 7](https://arxiv.org/pdf/1901.10573v2#page=7), defines the deletion matrix by the same
  subtraction of representative rows. [Lemmas 4.1, 4.3 and Theorem 4.4, pp. 8–9](https://arxiv.org/pdf/1901.10573v2#page=9),
  give the invariant subspace, change of basis, factorization and independence of representatives
  for equitable partitions over the complex numbers.
- Chepuri et al., [Lemma 3.4 and Definition 3.5, pp. 9–10](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=9),
  give the covering-Laplacian block in the row-vector convention (Definition 3.4 and Lemma 3.5
  in the [published edition](https://doi.org/10.5802/alco.212)). -/
public theorem relative_charpoly_invariant [Fintype F] [DecidableEq W] [DecidableEq U]
    [DecidableEq F] (π : H →g G) (loc : ∀ w, Function.Bijective (π.mapNeighborSet w))
    (a b : ∀ i, Option F ≃ {w // π w = i}) :
    (relative ((H.lapMatrix ℤ).submatrix (fun x : U × Option F => (a x.1 x.2).val)
      (fun x : U × Option F => (a x.1 x.2).val))).charpoly =
    (relative ((H.lapMatrix ℤ).submatrix (fun x : U × Option F => (b x.1 x.2).val)
      (fun x : U × Option F => (b x.1 x.2).val))).charpoly := by
  classical
  have poly (lab : ∀ i, Option F ≃ {w // π w = i}) :=
    laplacian_charpoly G _ (coord_cover π loc lab) ℤ
  have common (lab : ∀ i, Option F ≃ {w // π w = i}) :=
    charpoly_reindex (coord π lab).symm (H.lapMatrix ℤ)
  have ident (lab : ∀ i, Option F ≃ {w // π w = i}) := lap_iso (coordIso π lab)
  have both (lab : ∀ i, Option F ≃ {w // π w = i}) : (H.lapMatrix ℤ).charpoly =
      (G.lapMatrix ℤ).charpoly *
        (relative ((H.lapMatrix ℤ).submatrix (coord π lab) (coord π lab))).charpoly := by
    have iden : (H.lapMatrix ℤ).submatrix (coord π lab) (coord π lab) = _ := ident lab
    rw [iden, ← poly lab, ← iden]; exact (common lab).symm
  exact mul_left_cancel₀ (G.lapMatrix ℤ).charpoly_monic.ne_zero ((both a).symm.trans (both b))

end Projection

section Bipartite
variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
private def sides : V × Option Unit ≃ V ⊕ V where
  toFun := fun (i, s) => s.elim (.inl i) (fun _ => .inr i)
  invFun := Sum.elim (fun i => (i, none)) (fun i => (i, some ()))
  left_inv := by rintro ⟨i, _ | ⟨⟩⟩ <;> rfl
  right_inv := by rintro (i | i) <;> rfl
private abbrev doubled := G.bipartiteDoubleCover.comap (sides (V := V))
private def doubleIso : doubled G ≃g G.bipartiteDoubleCover :=
  Iso.comap sides G.bipartiteDoubleCover
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma double_cover : IsCover G (doubled G) := by
  constructor
  · rintro i (_ | ⟨⟩) j (_ | ⟨⟩) h
    · exact False.elim h
    · exact h
    · exact h
    · exact False.elim h
  · rintro i (_ | ⟨⟩) j h
    · exact ⟨some (), h, fun b hb => by cases b with | none => exact False.elim hb | some t => rfl⟩
    · exact ⟨none, h, fun b hb => by cases b with | none => rfl | some t => exact False.elim hb⟩

/-- **Spanning trees of the canonical bipartite double cover.** For a nonempty graph with
adjacency matrix $A$ and degree matrix $D$, the double cover has tree count $\tau(G)\det(D+A)/2$.
The integral identity applies also when the cover is disconnected. The graph in the
statement is Mathlib's bipartite double cover, not a new model of it.

Sources:
- Chepuri et al., [Corollary 1.5, p. 2](https://www-users.cse.umn.edu/~swzhang/files/ACG.pdf#page=2), for the determinant in a two-sheeted cover.
- Reiner and Tseng, [Theorem 1.2, Proposition 7.1 and Definition 7.2, p. 13](https://arxiv.org/pdf/1301.2977#page=13),
  relate the critical groups of signed graphs and double covers, and identify the canonical
  bipartite double cover with the all-negative signing. Its signed Laplacian is $D+A$. -/
public theorem bipartite_double_count [Nonempty V] :
    2 * (numSpanningTrees G.bipartiteDoubleCover : ℤ) =
    (numSpanningTrees G : ℤ) * (G.degMatrix ℤ + G.adjMatrix ℤ).det := by
  have h := spanning_tree_product G (doubled G) (double_cover G)
  rw [count_iso (doubleIso G)] at h
  let e : V ≃ V × Unit := (Equiv.prodUnique V Unit).symm
  have eq : (relative ((doubled G).lapMatrix ℤ)).submatrix e e = G.degMatrix ℤ + G.adjMatrix ℤ := by
    ext i j
    have aa : ¬(doubled G).Adj (i, some ()) (j, some ()) := id
    have ab : (doubled G).Adj (i, none) (j, some ()) ↔ G.Adj i j := Iff.rfl
    change (doubled G).lapMatrix ℤ (i, some ()) (j, some ()) -
      (doubled G).lapMatrix ℤ (i, none) (j, some ()) = _
    simp [lapMatrix, degMatrix, adjMatrix_apply, diagonal_apply, Prod.ext_iff,
      degree_eq G _ (double_cover G)]
    split_ifs <;> simp_all
  rw [← det_submatrix_equiv_self e, eq] at h; simpa using h

end Bipartite

end SimpleGraph.CoverTrees
