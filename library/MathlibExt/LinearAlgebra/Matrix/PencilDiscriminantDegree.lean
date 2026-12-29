/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Vandermonde
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace

/-!
# The discriminant of a matrix pencil

The discriminant of the characteristic polynomial of $A+tS$ is a polynomial in $t$.
Its highest possible coefficient depends only on $S$. A separable characteristic polynomial
of $S$ therefore bounds the number of exceptional parameters, without assuming that $A$ or $S$
is diagonal or that the field has characteristic zero.
-/

namespace Matrix.PencilDisc

open Finset Polynomial

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

-- A monic polynomial's discriminant commutes even with noninjective specialization.
private theorem discr_map {R T : Type*} [CommRing R] [CommRing T] [Nontrivial T]
    (φ : R →+* T) (f : R[X]) (hf : f.Monic) : (f.map φ).discr = φ f.discr := by
  have hd := hf.natDegree_map φ
  by_cases h : f.natDegree = 0
  · obtain rfl := hf.natDegree_eq_zero.mp h
    rw [Polynomial.map_one]; change (C (1 : T)).discr = φ (C (1 : R)).discr
    rw [discr_C, discr_C, map_one]
  have hr := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))
  have ht := resultant_deriv (f := f.map φ) (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [hd, derivative_map, resultant_map_map, hr] at ht
  simp only [hf.leadingCoeff, (hf.map φ).leadingCoeff, mul_one, map_mul, map_pow, map_neg,
    map_one] at ht
  exact (IsUnit.neg isUnit_one |>.pow _).mul_left_cancel ht.symm

private noncomputable abbrev factors {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) : K[X] :=
  ∏ i, (X - C (x i))

-- In the derivative product, each unordered pair contributes the square of one difference
-- and a minus sign, whether the two roots coincide or not.
private theorem split_discr {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    (factors x).discr = (vandermonde x).det ^ 2 := by
  classical
  cases n with
  | zero =>
    have h : factors x = C 1 := by simp [factors]
    rw [h, discr_C]; simp
  | succ k =>
    let f := factors x
    have hm : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hd : f.natDegree = k + 1 := by simp [f, factors]
    have hb : f.derivative.natDegree ≤ k := by simpa [hd] using natDegree_derivative_le f
    have hv (i) : f.derivative.eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) := by
      have h : f = (X - C (x i)) * ∏ j ∈ univ.erase i, (X - C (x j)) :=
        (mul_prod_erase _ _ (mem_univ i)).symm
      rw [h, derivative_mul]; simp [eval_prod]
    have he (i : Fin (k + 1)) : univ.erase i = Iio i ∪ Ioi i := by ext j; simp
    have hs : (∏ i, ∏ j ∈ Iio i, (x i - x j)) = (vandermonde x).det := by
      rw [det_vandermonde]; apply prod_comm'; simp
    have ht (i : Fin (k + 1)) : (∏ j ∈ Iio i, (x j - x i)) =
        (-1 : K) ^ i.val * ∏ j ∈ Iio i, (x i - x j) := by
      rw [← Fin.card_Iio i, ← prod_const, ← prod_mul_distrib]; apply prod_congr rfl; intros; ring
    have hswap : (∏ i, ∏ j ∈ Ioi i, (x i - x j)) = ∏ i, ∏ j ∈ Iio i, (x j - x i) := by
      apply prod_comm'; simp
    have hsum : (∑ i : Fin (k + 1), i.val) = (k + 1) * k / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]; rfl
    have hr := resultant_prod_left univ (fun i => X - C (x i)) f.derivative k (by simp) hb
    change f.resultant f.derivative f.natDegree k = _ at hr
    have hdr := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp (by omega))
    rw [hd] at hdr hr; simp only [Nat.add_sub_cancel, hm.leadingCoeff, mul_one] at hdr
    have hdis (i : Fin (k + 1)) : Disjoint (Iio i) (Ioi i) :=
      disjoint_left.mpr fun _ hj hj' => (mem_Iio.mp hj).asymm (mem_Ioi.mp hj')
    simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hb, hv, he,
      prod_union (hdis _), prod_mul_distrib] at hr
    rw [hdr, hs, hswap] at hr
    simp_rw [ht, prod_mul_distrib, prod_pow_eq_pow_sum, hsum, hs] at hr
    apply mul_left_cancel₀ (a := (-1 : K) ^ ((k + 1) * k / 2)) (by simp)
    calc
      _ = _ := hr
      _ = _ := by ring

private noncomputable abbrev hankel {R : Type*} [CommRing R] {n : ℕ} (M : Mat n R) : Mat n R :=
  of fun i j => (M ^ (i.val + j.val)).trace

private theorem hankel_map {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    {n : ℕ} (A : Mat n R) : (hankel A).map φ = hankel (A.map φ) := by
  ext i j
  change φ (A ^ _).trace = ((A.map φ) ^ _).trace
  rw [AddMonoidHom.map_trace, ← Matrix.map_pow]

private theorem field_hankel {K : Type*} [Field K] {n : ℕ} (M : Mat n K) :
    M.charpoly.discr = (hankel M).det ∧ (M.charpoly.Separable ↔ M.charpoly.discr ≠ 0) := by
  classical
  let E := AlgebraicClosure K
  let φ := algebraMap K E
  let f := M.charpoly.map φ
  have hs := IsAlgClosed.splits f
  have hm : f.Monic := M.charpoly_monic.map φ
  have hc : Fintype.card f.roots = n := by
    rw [Multiset.card_coe, ← hs.natDegree_eq_card_roots, M.charpoly_monic.natDegree_map,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e : Fin n ≃ f.roots := (Fintype.equivFinOfCardEq hc).symm
  let x (i : Fin n) : E := ((e i : f.roots) : E)
  have hx : f = factors x := by
    calc
      _ = _ := hs.eq_prod_roots_of_monic hm
      _ = ∏ z : f.roots, (X - C (z : E)) :=
        congrArg Multiset.prod (Multiset.map_univ_comp_coe f.roots (fun z : E => X - C z)).symm
      _ = _ := (e.prod_comp (fun z : f.roots => X - C (z : E))).symm
  have hpow (a : ℕ) : φ (M ^ a).trace = ∑ i, x i ^ a := by
    have h := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow E M.toLin' a
    rw [charpoly_toLin', ← toLin'_pow, trace_toLin'_eq] at h
    exact h.symm.trans <| (congrArg Multiset.sum
      (Multiset.map_univ_comp_coe f.roots (fun z : E => z ^ a)).symm).trans
      (e.sum_comp (fun z : f.roots => (z : E) ^ a)).symm
  have hmat : (hankel M).map φ = (vandermonde x)ᵀ * vandermonde x := by
    ext i j; change φ (M ^ (i.val + j.val)).trace = _
    rw [hpow]; simp [Matrix.mul_apply, vandermonde_apply, pow_add]
  have hmap : φ M.charpoly.discr = (vandermonde x).det ^ 2 := by
    rw [← discr_map φ _ M.charpoly_monic]; change f.discr = _; rw [hx, split_discr]
  constructor
  · apply φ.injective; rw [hmap, RingHom.map_det, RingHom.mapMatrix_apply, hmat, det_mul,
      det_transpose, pow_two]
  · rw [← separable_map φ, ← map_ne_zero_iff φ φ.injective, hmap, pow_ne_zero_iff (by decide),
      det_vandermonde_ne_zero_iff]; change f.Separable ↔ _; rw [hx, separable_prod_X_sub_C_iff]

private theorem domain_hankel {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (M : Mat n R) :
    M.charpoly.discr = (hankel M).det := by
  let φ := algebraMap R (FractionRing R)
  apply IsFractionRing.injective R (FractionRing R)
  change φ _ = φ _
  rw [← discr_map φ _ M.charpoly_monic, ← charpoly_map, RingHom.map_det, RingHom.mapMatrix_apply,
    hankel_map, (field_hankel (M.map φ)).1]

private abbrev TopAt {K : Type*} [Field K] (p : K[X]) (d : ℕ) (a : K) :=
  p.natDegree ≤ d ∧ p.coeff d = a

private theorem top_sum {K ι : Type*} [Field K] (s : Finset ι) {p : ι → K[X]} {d : ℕ}
    {a : ι → K} (h : ∀ i ∈ s, TopAt (p i) d (a i)) : TopAt (∑ i ∈ s, p i) d (∑ i ∈ s, a i) :=
  ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).1), by
    rw [finsetSum_coeff]; exact sum_congr rfl fun i hi => (h i hi).2⟩

private theorem top_mul {K : Type*} [Field K] {p q : K[X]} {d e : ℕ} {a b : K}
    (h : TopAt p d a) (g : TopAt q e b) : TopAt (p * q) (d + e) (a * b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 g.1), by rw [coeff_mul_add_eq_of_natDegree_le
    h.1 g.1, h.2, g.2]⟩

private theorem top_prod {K ι : Type*} [Field K] (s : Finset ι) {p : ι → K[X]} {d : ι → ℕ}
    {a : ι → K} (h : ∀ i ∈ s, TopAt (p i) (d i) (a i)) :
    TopAt (∏ i ∈ s, p i) (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [TopAt]
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]; exact top_mul (h i (mem_insert_self ..))
      (ih fun j hj => h j (mem_insert_of_mem hj))

private noncomputable abbrev pencil {K : Type*} [Field K] {n : ℕ} (A S : Mat n K) : Mat n K[X] :=
  of fun i j => C (A i j) + C (S i j) * X

private theorem top_entry {K : Type*} [Field K] {n : ℕ} (A S : Mat n K) (i j : Fin n) :
    TopAt (pencil A S i j) 1 (S i j) := by
  refine ⟨(natDegree_add_le ..).trans (max_le (by simp) ?_), ?_⟩
  · simpa using (natDegree_C_mul_X_pow_le (S i j) 1)
  · simp [pencil]

private theorem top_power {K : Type*} [Field K] {n : ℕ} (A S : Mat n K) (k : ℕ) (i j : Fin n) :
    TopAt ((pencil A S ^ k) i j) k ((S ^ k) i j) := by
  induction k generalizing i j with
  | zero => by_cases h : i = j <;> simp [TopAt, h]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact top_sum _ fun l _ => top_mul (ih i l) (top_entry A S l j)

private theorem top_det {K : Type*} [Field K] {n : ℕ} (A S : Mat n K) :
    TopAt (hankel (pencil A S)).det (n * (n - 1)) (hankel S).det := by
  classical
  rw [det_apply, det_apply]; apply top_sum; intro σ _
  have hw : (∑ i, ((σ i).val + i.val)) = n * (n - 1) := by
    rw [sum_add_distrib, Equiv.sum_comp σ (fun i : Fin n => i.val), ← two_mul,
      Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
    have h := Nat.two_dvd_mul_add_one (n - 1)
    cases n with
    | zero => decide
    | succ k => simpa [Nat.mul_comm] using Nat.div_mul_cancel h
  have h := top_prod univ (p := fun i => hankel (pencil A S) (σ i) i)
    (d := fun i => (σ i).val + i.val) (a := fun i => hankel S (σ i) i)
    (fun i _ => top_sum univ (fun j _ => top_power A S ((σ i).val + i.val) j j))
  rw [hw] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · simpa only [e, one_smul] using h
  · simpa only [e, Units.neg_smul, one_smul, TopAt, natDegree_neg, coeff_neg, neg_inj] using h

end Matrix.PencilDisc

namespace Matrix

open Polynomial PencilDisc

/-- **Trace determinant for a characteristic discriminant.** Over any field, the discriminant
of the characteristic polynomial of $M$ is the determinant of the matrix with $(i,j)$ entry
$\operatorname{tr}(M^{i+j})$ for $0\le i,j<n$. Its nonvanishing is equivalent to separability,
including for a matrix which is not diagonalizable. The identity counts roots with multiplicity.

Source: T. C. Anderson and E. M. O'Dorney, *Galois groups of random integer matrices*,
[arXiv:2506.06463v2](https://arxiv.org/pdf/2506.06463v2#page=11) (2025), proof of Theorem 1.6 after
(11), p. 11, use a characteristic discriminant to detect repeated roots. The power-trace
determinant identity is proved here. -/
public theorem charpoly_discr_eq_det_trace_powers {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    M.charpoly.discr = (of fun i j : Fin n => (M ^ (i.val + j.val)).trace).det ∧
      (M.charpoly.Separable ↔ M.charpoly.discr ≠ 0) := field_hankel M

/-- **Discriminant of a matrix pencil.** For two $n$ by $n$ matrices $A,S$ over a field, this
is the polynomial in $t$ obtained by taking the discriminant in $x$ of $\det(xI-A-tS)$.

Source: T. C. Anderson and E. M. O'Dorney, *Galois groups of random integer matrices*,
[arXiv:2506.06463v2](https://arxiv.org/pdf/2506.06463v2#page=11) (2025), proof of Theorem 1.6 after
(11), p. 11, use this polynomial for $S=\operatorname{diag}(1,\ldots,n)$ modulo $p\ge n$.
The general pencil is defined here. -/
@[expose] public noncomputable def pencilDiscriminant {K : Type*} [Field K] {n : ℕ}
    (A S : Matrix (Fin n) (Fin n) K) : K[X] :=
  (of fun i j => C (A i j) + C (S i j) * X).charpoly.discr

/-- **Highest possible coefficient of a pencil discriminant.** In any characteristic,
$D(t)=\operatorname{disc}_x\det(xI-A-tS)$ has degree at most $n(n-1)$, and the coefficient of
that power is the discriminant of the characteristic polynomial of $S$, even when it is zero.
At every scalar $t$ the value of $D$ is the discriminant of the specialized characteristic
polynomial.

Source: T. C. Anderson and E. M. O'Dorney, *Galois groups of random integer matrices*,
[arXiv:2506.06463v2](https://arxiv.org/pdf/2506.06463v2#page=11) (2025), proof of Theorem 1.6 after
(11), p. 11, identify the leading term for $S=\operatorname{diag}(1,\ldots,n)$ modulo $p\ge n$.
The coefficient and specialization statements for arbitrary matrix directions are proved here. -/
public theorem pencilDiscriminant_coeff_bound {K : Type*} [Field K] {n : ℕ}
    (A S : Matrix (Fin n) (Fin n) K) :
    (pencilDiscriminant A S).natDegree ≤ n * (n - 1) ∧
    (pencilDiscriminant A S).coeff (n * (n - 1)) = S.charpoly.discr ∧
    ∀ t : K, (pencilDiscriminant A S).eval t = (A + t • S).charpoly.discr := by
  have ht := top_det A S
  change TopAt _ _ _ at ht
  rw [← domain_hankel, ← domain_hankel] at ht
  refine ⟨ht.1, ht.2, fun t => ?_⟩
  let φ := Polynomial.evalRingHom t
  change φ (pencil A S).charpoly.discr = _
  rw [← discr_map φ _ (charpoly_monic _), ← charpoly_map]
  have hspec : (pencil A S).map φ = A + t • S := by
    ext i j; change (C (A i j) + C (S i j) * X).eval t = A i j + t * S i j
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X, mul_comm]
  rw [hspec]

/-- **Exceptional parameters of a separable-direction pencil.** If $S$ has separable
characteristic polynomial over the base field, then the pencil discriminant has exact degree
$n(n-1)$ and leading coefficient $\operatorname{disc}(\chi_S)$. The set of scalars $t$ for which
$A+tS$ has a repeated eigenvalue over an algebraic closure is finite and has at most $n(n-1)$
elements. Neither matrix need be diagonal over the base field.

Source: T. C. Anderson and E. M. O'Dorney, *Galois groups of random integer matrices*,
[arXiv:2506.06463v2](https://arxiv.org/pdf/2506.06463v2#page=11) (2025), proof of Theorem 1.6 after
(11), p. 11, bound the roots for $S=\operatorname{diag}(1,\ldots,n)$ in characteristic $p\ge n$.
The version for every field and every direction with separable characteristic polynomial is
derived here. -/
public theorem pencilDiscriminant_degree_of_separable {K : Type*} [Field K] {n : ℕ}
    (A S : Matrix (Fin n) (Fin n) K) (hs : S.charpoly.Separable) :
    let D := pencilDiscriminant A S
    let B := {t : K | ¬ (A + t • S).charpoly.Separable}
    D.natDegree = n * (n - 1) ∧ D.leadingCoeff = S.charpoly.discr ∧
      B.Finite ∧ B.ncard ≤ n * (n - 1) := by
  classical
  obtain ⟨hb, hc, he⟩ := pencilDiscriminant_coeff_bound A S
  let D := pencilDiscriminant A S
  have htop : D.coeff (n * (n - 1)) ≠ 0 := hc.trans_ne ((field_hankel S).2.mp hs)
  have hd : D.natDegree = n * (n - 1) := le_antisymm hb (le_natDegree_of_ne_zero htop)
  have hn : D ≠ 0 := fun h => htop (by simp [h])
  have hset : {t : K | ¬ (A + t • S).charpoly.Separable} = (D.roots.toFinset : Set K) := by
    ext t; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hn,
      (field_hankel _).2, not_not, IsRoot, he, D]
  refine ⟨hd, ?_, hset ▸ D.roots.toFinset.finite_toSet, ?_⟩
  · change D.coeff D.natDegree = _; rwa [hd]
  · rw [hset, Set.ncard_coe_finset, ← hd]
    exact D.roots.toFinset_card_le.trans D.card_roots'

end Matrix
