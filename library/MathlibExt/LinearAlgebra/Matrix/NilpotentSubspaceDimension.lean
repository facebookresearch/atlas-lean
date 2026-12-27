/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma

/-!
# The sharp dimension bound for linear spaces of nilpotent matrices

Pointwise nilpotence, not closure under multiplication or a common triangular basis, suffices
for the upper bound. The strictly upper-triangular space attains it. The proof works over every
commutative field, including fields of characteristic two.

## Main results

* `Matrix.finrank_le_choose_two_of_forall_isNilpotent`: the upper bound.
* `Matrix.strictUpperSubspace_attains_bound`: the strictly upper-triangular space attains the bound.
-/

public section

namespace Matrix

open Polynomial Module

variable {K : Type*} [Field K] {n : ℕ}

private abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

private theorem nil_det (M : Mat K n) (h : IsNilpotent M) :
    (1 - (X : K[X]) • M.map C).det = 1 := by
  obtain ⟨u, -, hu⟩ := Polynomial.isUnit_iff.mp (isUnit_charpolyRev_of_isNilpotent h)
  have h1 : u = 1 := by simpa using congrArg (eval 0) hu
  change M.charpolyRev = 1; rw [← hu, h1, map_one]

-- A perturbation supported in one row. The coefficient of X in adj(I-XM) is M when M is
-- nilpotent. The determinant lemma then gives the vanishing pairing without division by two.
private theorem row_pairing (M : Mat K n) (i : Fin n) (r : Fin n → K) (hm : IsNilpotent M)
    (hn : IsNilpotent (M + vecMulVec (Pi.single i 1) r)) : ∑ j, r j * M j i = 0 := by
  classical
  let P := 1 - (X : K[X]) • M.map C
  let J := P.adjugate
  let N := M.map (C : K →+* K[X]) * J
  have hd : P.det = 1 := nil_det M hm
  have h : P * J = 1 := by rw [show P * J = _ from mul_adjugate P, hd, one_smul]
  have hentry (j k) : J j k = (1 : Mat K[X] n) j k + X * N j k := by
    change (1 - (X : K[X]) • M.map C) * J = 1 at h
    rw [sub_mul, one_mul, smul_mul_assoc] at h
    have hh := congrFun (congrFun h j) k
    change J j k - X * N j k = (1 : Mat K[X] n) j k at hh
    linear_combination hh
  have c0 (j k) : (J j k).coeff 0 = (1 : Mat K n) j k := by
    rw [hentry, coeff_add, coeff_X_mul_zero, add_zero]
    change ((1 : Matrix (Fin n) (Fin n) K[X]) j k).coeff 0 = (1 : Matrix (Fin n) (Fin n) K) j k
    rw [Matrix.one_apply, Matrix.one_apply]; split <;> simp
  have c1 (j k) : (J j k).coeff 1 = M j k := by
    rw [hentry, coeff_add, coeff_X_mul]; have h0 : ((1 : Mat K[X] n) j k).coeff 1 = 0 := by
      change ((1 : Matrix (Fin n) (Fin n) K[X]) j k).coeff 1 = 0
      rw [Matrix.one_apply]; split <;> simp [Polynomial.coeff_one]
    rw [h0, zero_add]
    change (∑ v, C (M j v) * J v k).coeff 0 = _
    simp only [finsetSum_coeff, mul_coeff_zero, coeff_C_zero, c0]
    exact congrFun (congrFun (Matrix.mul_one M) j) k
  let u : Fin n → K[X] := Pi.single i 1
  let v (j : Fin n) : K[X] := -X * C (r j)
  have he : 1 - (X : K[X]) • (M + vecMulVec (Pi.single i 1) r).map C = P + vecMulVec u v := by
    apply Matrix.ext; intro j k
    change (1 : Mat K[X] n) j k - X * C (M j k + (Pi.single i 1 : Fin n → K) j * r k) =
      ((1 : Mat K[X] n) j k - X * C (M j k)) + u j * (-X * C (r k))
    by_cases hj : j = i
    · simp [u, hj, map_add]; ring
    · simp [u, hj]
  have hdet := nil_det _ hn
  rw [he, det_add_vecMulVec, hd, add_eq_left] at hdet
  have hzero : (-X : K[X]) * (∑ j, C (r j) * J j i) = 0 := by
    rw [Finset.mul_sum]
    simpa only [J, u, v, dotProduct, mulVec_single_one, col_apply, mul_assoc] using hdet
  have heq := (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr X_ne_zero)
  have hh := congrArg (fun p : K[X] ↦ p.coeff 1) heq
  simpa only [finsetSum_coeff, coeff_C_mul, c1, coeff_zero] using hh

private def colTail (M : Mat K (n + 1)) : Fin n → K := fun i ↦ M i.succ 0

-- Removing the first row and first column respects powers when the tail of column zero vanishes.
private theorem block_power (M : Mat K (n + 1)) (h : colTail M = 0) (k : ℕ) :
    (∀ i : Fin n, (M^k) i.succ 0 = 0) ∧
    (M^k) 0 0 = (M 0 0)^k ∧ (M^k).submatrix Fin.succ Fin.succ =
      (M.submatrix Fin.succ Fin.succ)^k := by
  have hz (i : Fin n) : M i.succ 0 = 0 := congrFun h i
  induction k with
  | zero => simp [submatrix_one _ (Fin.succ_injective n)]
  | succ k ih =>
    obtain ⟨hc, ha, hb⟩ := ih
    rw [pow_succ, pow_succ, pow_succ]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, hz, hc]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, hz, ha]
    · apply Matrix.ext; intro i j
      change (M^k * M) i.succ j.succ = _
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hc, zero_mul, zero_add, ← hb, Matrix.mul_apply]
      rfl

-- Keep the maps abstract while applying rank-nullity, to avoid unfolding the concrete block maps.
set_option backward.isDefEq.respectTransparency.types false in
private theorem block_dims (V : Submodule K (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (c : V →ₗ[K] (Fin n → K)) (b : c.ker →ₗ[K] Matrix (Fin n) (Fin n) K) :
    finrank K b.range + finrank K b.ker = finrank K c.ker ∧
      finrank K c.range + finrank K c.ker = finrank K V := by
  constructor
  · have h := @LinearMap.finrank_range_add_finrank_ker K (↥c.ker) _ _ _ _ _
      (Matrix (Fin n) (Fin n) K) _ _ _ b
    exact h
  · have h := @LinearMap.finrank_range_add_finrank_ker K (↥V) _ _ _ _ _ (Fin n → K) _ _ _ c
    exact h

-- The additive structures inferred on the nested kernels come through equivalent hierarchy paths.
set_option backward.isDefEq.respectTransparency.types false in
private theorem bound_aux (n : ℕ) (V : Submodule K (Mat K n)) (hn : ∀ A ∈ V, IsNilpotent A) :
    finrank K V ≤ n.choose 2 := by
  classical
  induction n with
  | zero => simp [finrank_zero_of_subsingleton]
  | succ n ih =>
    have instV : Module.Finite K V := inferInstance
    let c : V →ₗ[K] (Fin n → K) :=
      { toFun := fun A ↦ colTail A.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let b : c.ker →ₗ[K] Mat K n :=
      { toFun := fun A ↦ A.val.val.submatrix Fin.succ Fin.succ
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hb (A : c.ker) : A.val.val 0 0 = 0 ∧ IsNilpotent (b A) := by
      obtain ⟨k,hk⟩ := hn _ A.val.property
      obtain ⟨_, ha, hs⟩ := block_power A.val.val (show colTail A.val.val = 0 from A.property) k
      rw [hk] at ha hs
      exact ⟨(isNilpotent_iff_eq_zero.mp ⟨k, ha.symm⟩), ⟨k, hs.symm⟩⟩
    have hind : finrank K b.range ≤ n.choose 2 := ih _ (by rintro _ ⟨A,rfl⟩; exact (hb A).2)
    let row : b.ker →ₗ[K] (Fin n → K) :=
      { toFun := fun T j ↦ T.val.val.val 0 j.succ
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have onlyRow (T : b.ker) : T.val.val.val = vecMulVec (Pi.single 0 1) (Fin.cons 0 (row T)) := by
      apply Matrix.ext; intro i j; refine Fin.cases ?_ (fun i ↦ ?_) i
      · refine Fin.cases ?_ (fun j ↦ ?_) j
        · simpa [vecMulVec_apply] using (hb T.val).1
        · simp [vecMulVec_apply, row]
      · refine Fin.cases ?_ (fun j ↦ ?_) j
        · have hh : T.val.val.val i.succ 0 = 0 :=
            congrFun (show c T.val.val = 0 from T.val.property) i
          simpa only [vecMulVec_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero _), zero_mul] using hh
        · have hh : T.val.val.val i.succ j.succ = 0 :=
            congrFun (congrFun (show b T.val = 0 from T.property) i) j
          simpa only [vecMulVec_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero _), zero_mul] using hh
    have hrow : Function.Injective row := by
      intro S T h; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      rw [onlyRow S, onlyRow T, h]
    let f := (dotProductEquiv K (Fin n)).toLinearMap.comp row
    have hf : f.range ≤ c.range.dualAnnihilator := by
      rintro _ ⟨T,rfl⟩
      rw [Submodule.mem_dualAnnihilator]; rintro _ ⟨A,rfl⟩
      have hp := row_pairing A.val 0 (Fin.cons 0 (row T)) (hn _ A.property)
        ((onlyRow T) ▸ hn _ (V.add_mem A.property T.val.val.property))
      change ∑ j, row T j * A.val j.succ 0 = 0
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ] using hp
    have hnker : finrank K b.ker ≤ finrank K c.range.dualAnnihilator := by
      have hin : Function.Injective f := (dotProductEquiv K (Fin n)).injective.comp hrow
      rw [← LinearMap.finrank_range_of_inj hin]; exact Submodule.finrank_mono hf
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq c.range
    rw [Module.finrank_pi, Fintype.card_fin] at hsum
    obtain ⟨h₂, h₃⟩ := block_dims V c b
    calc
      finrank K V = finrank K c.range + finrank K c.ker := h₃.symm
      _ = finrank K c.range + (finrank K b.range + finrank K b.ker) := congrArg _ h₂.symm
      _ ≤ finrank K c.range + (n.choose 2 + finrank K c.range.dualAnnihilator) :=
        Nat.add_le_add_left (Nat.add_le_add hind hnker) _
      _ = n.choose 2 + (finrank K c.range + finrank K c.range.dualAnnihilator) := by omega
      _ = (n + 1).choose 2 := by rw [hsum, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- **Dimension bound for a nilpotent matrix space.** Over any commutative field, a linear
subspace of the square matrices of order $n$ consisting entirely of nilpotent matrices has
dimension at most $\binom{n}{2}$. No condition on the size or characteristic of the field is
needed, and the subspace need not be closed under multiplication.

Source: C. de Seguins Pazzis, *On Gerstenhaber's theorem for spaces of nilpotent matrices over
a skew field*, Linear Algebra Appl. 438 (2013), 4426–4438,
[DOI](https://doi.org/10.1016/j.laa.2013.01.035); read in
[arXiv:1210.4951v2](https://arxiv.org/pdf/1210.4951v2), Theorem 1, p. 2, for the inequality
over a commutative field. The source distinguishes Gerstenhaber's original field-size assumption
from the result over arbitrary fields. -/
theorem finrank_le_choose_two_of_forall_isNilpotent (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (h : ∀ A ∈ V, IsNilpotent A) : finrank K V ≤ n.choose 2 := bound_aux n V h

/-- **Strictly upper-triangular matrix space.** This consists of the square matrices whose
entries on and below the main diagonal vanish.

Source: C. de Seguins Pazzis, *On Gerstenhaber's theorem for spaces of nilpotent matrices over
a skew field*, Linear Algebra Appl. 438 (2013), 4426–4438,
[DOI](https://doi.org/10.1016/j.laa.2013.01.035); read in
[arXiv:1210.4951v2](https://arxiv.org/pdf/1210.4951v2), §1, p. 1, notation $NT_n(K)$. -/
@[expose] def strictUpperSubspace (K : Type*) [Field K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ i j, j ≤ i → M i j = 0}
  zero_mem' := by simp
  add_mem' := fun hA hB i j h ↦ by simp [Matrix.add_apply, hA i j h, hB i j h]
  smul_mem' := fun c A hA i j h ↦ by simp [Matrix.smul_apply, hA i j h]

/-- **Sharpness of the nilpotent dimension bound.** Over any commutative field, the strictly
upper-triangular matrices of order $n$ form a space of dimension $\binom{n}{2}$, and every
matrix in the space is nilpotent.

Source: C. de Seguins Pazzis, *On Gerstenhaber's theorem for spaces of nilpotent matrices over
a skew field*, Linear Algebra Appl. 438 (2013), 4426–4438,
[DOI](https://doi.org/10.1016/j.laa.2013.01.035); read in
[arXiv:1210.4951v2](https://arxiv.org/pdf/1210.4951v2), §1, pp. 1–2, Theorem 1. This is the
attaining example, not the classification of all equality cases. -/
theorem strictUpperSubspace_attains_bound (K : Type*) [Field K] (n : ℕ) :
    finrank K (strictUpperSubspace K n) = n.choose 2 ∧
      ∀ A ∈ strictUpperSubspace K n, IsNilpotent A := by
  classical
  constructor
  · let I := {p : Fin n × Fin n // p.1 < p.2}
    let e : strictUpperSubspace K n ≃ₗ[K] (I → K) :=
      { toFun := fun A p ↦ A.val p.val.1 p.val.2
        invFun := fun x ↦ ⟨.of fun i j ↦ if h : i < j then x ⟨(i,j),h⟩ else 0,
          fun i j h ↦ dite_eq_right (not_lt.mpr h)⟩
        left_inv := by
          intro A; apply Subtype.ext; apply Matrix.ext; intro i j
          by_cases h : i < j
          · simp [h]
          · simp [h, A.property i j (le_of_not_gt h)]
        right_inv := by intro x; funext p; simp [p.property]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, finrank_pi]
    simpa [I, Fintype.card_subtype] using
      (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))
  · intro A hA
    have hu : A.IsUpperTriangular := fun i j hij ↦ hA i j hij.le
    have hc : A.charpoly = X ^ n := by
      rw [charpoly_of_isUpperTriangular A hu]; simp [hA _ _ le_rfl]
    refine ⟨n, ?_⟩
    simpa only [hc, map_pow, aeval_X] using A.aeval_self_charpoly

end Matrix
