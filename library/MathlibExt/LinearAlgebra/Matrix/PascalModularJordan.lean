/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Integral similarity and Jordan blocks of the upper Pascal matrix

The coefficient columns of the descending factorials give a unimodular change of basis from
the finite-difference operator to the weighted shift. In characteristic $p$ the shift splits
into chains at the multiples of $p$.
-/

namespace Matrix

open Polynomial Finset
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

/-- **Truncated upper Pascal matrix.** In row $i$, column $j$ put the binomial coefficient
$\binom{j}{i}$, taking it to be zero for $i>j$. Columns are the coefficients of $(X+1)^j$.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=16), Lemma 9, (50)–(53), pp. 16–17.
They identify the complex Pascal matrix with a truncated exponential. The matrix over
arbitrary coefficient semirings is defined here. -/
@[expose] public def upperPascal (R : Type*) [Semiring R] (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  of fun i j => (j.val.choose i.val : R)

/-- **Falling-factorial change of coordinates.** Column $j$ is the coefficient vector of
$X(X-1)\cdots(X-j+1)$, with column zero representing the constant one. -/
@[expose] public noncomputable def fallingFactorialMatrix (R : Type*) [CommRing R] (N : ℕ) :
    Matrix (Fin N) (Fin N) R := of fun i j => (descPochhammer R j.val).coeff i.val

namespace PascalChains

private abbrev Mat (R : Type*) (N : ℕ) := Matrix (Fin N) (Fin N) R
private abbrev shift (R : Type*) [Semiring R] (N : ℕ) : Mat R N :=
  of fun i j => if i.val + 1 = j.val then (j.val : R) else 0

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem det_falling (N : ℕ) : (fallingFactorialMatrix R N).det = 1 := by
  rw [det_of_isUpperTriangular]
  · apply prod_eq_one; intro i _
    change (descPochhammer R i.val).coeff i.val = 1
    have h := (monic_descPochhammer R i.val).coeff_natDegree
    simpa only [descPochhammer_natDegree] using h
  · intro i j h; exact coeff_eq_zero_of_natDegree_lt ((descPochhammer_natDegree R j.val).trans_lt h)

private theorem translate_col (N : ℕ) (i j : Fin N) :
    (upperPascal R N * fallingFactorialMatrix R N) i j =
      (taylor 1 (descPochhammer R j.val)).coeff i.val := by
  let f := descPochhammer R j.val
  have hf : f.natDegree < N := (descPochhammer_natDegree R _).trans_lt j.isLt
  have hs := congrArg (fun p : R[X] => (taylor 1 p).coeff i.val) (f.as_sum_range_C_mul_X_pow' hf)
  simp only [map_sum, taylor_mul, taylor_C, taylor_X_pow, C_1, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_one_pow] at hs
  rw [Matrix.mul_apply]; change (∑ k : Fin N, (k.val.choose i.val : R) * f.coeff k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => (k.choose i.val : R) * f.coeff k)]
  simpa only [mul_comm] using hs.symm

omit [IsDomain R] in
private theorem diff_falling (d : ℕ) :
    taylor 1 (descPochhammer R (d + 1)) - descPochhammer R (d + 1) =
      C ((d + 1 : ℕ) : R) * descPochhammer R d := by
  have h : taylor 1 (descPochhammer R (d + 1)) = (X + 1) * descPochhammer R d := by
    rw [taylor_apply, descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp,
      one_comp, C_1, add_sub_cancel_right, comp_X]
  rw [h, descPochhammer_succ_right, Nat.cast_succ, map_add, C_1, C_eq_natCast]; ring

private theorem intertwine (N : ℕ) :
    (upperPascal R N - 1) * fallingFactorialMatrix R N =
      fallingFactorialMatrix R N * shift R N := by
  ext i j
  rw [sub_mul, one_mul, Matrix.sub_apply, translate_col]
  obtain ⟨j, hj⟩ := j; cases j with
  | zero => simp [fallingFactorialMatrix, shift, Matrix.mul_apply, taylor_one]
  | succ d =>
    let k : Fin N := ⟨d, by omega⟩
    have he := congrArg (fun p : R[X] => p.coeff i.val) (diff_falling (R := R) d)
    simp only [coeff_sub, coeff_C_mul] at he
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simpa [shift, fallingFactorialMatrix, k, mul_comm] using he
    · intro l _ hne; have h : l.val ≠ d := fun e => hne (Fin.ext e)
      simp [shift, h]
    · simp

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

private abbrev breaks (N : ℕ) : Mat K N := of fun i j =>
  if i.val / p = j.val / p ∧ i.val % p + 1 = j.val % p then 1 else 0
private noncomputable abbrev scaleD (N : ℕ) : Mat K N :=
  diagonal fun i => ((i.val % p).factorial : K)⁻¹

private theorem fact_unit (j : ℕ) : IsUnit ((j % p).factorial : K) :=
  (IsUnit.natCast_factorial_iff_of_charP p).mpr (Nat.mod_lt _ (Fact.out : p.Prime).pos)

private theorem scale_unit (N : ℕ) : IsUnit (scaleD K p N) := by
  rw [isUnit_iff_isUnit_det, scaleD, det_diagonal]
  apply isUnit_iff_ne_zero.mpr
  exact prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (fact_unit K p i.val).ne_zero

private theorem adjacent (i j : ℕ) :
    (i / p = j / p ∧ i % p + 1 = j % p) ↔ i + 1 = j ∧ j % p ≠ 0 := by
  have hp := (Fact.out : p.Prime).pos
  constructor
  · rintro ⟨h₁, h₂⟩; refine ⟨?_, by omega⟩
    have hi := Nat.mod_add_div i p; have hj := Nat.mod_add_div j p; rw [h₁] at hi; omega
  · rintro ⟨rfl, h⟩
    have hi := Nat.mod_lt i hp
    have hlt : i % p + 1 < p := by
      by_contra! hge; have e : i % p + 1 = p := by omega
      exact h (by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p from (Fact.out : p.Prime).one_lt),
        e, Nat.mod_self])
    have hdec : i + 1 = (i % p + 1) + p * (i / p) := by have := Nat.mod_add_div i p; omega
    rw [hdec, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, rfl⟩

private theorem normalize (N : ℕ) : shift K N * scaleD K p N = scaleD K p N * breaks K p N := by
  ext i j; rw [scaleD, mul_diagonal, diagonal_mul]; simp only [shift, breaks, of_apply, adjacent p]
  by_cases e : i.val + 1 = j.val
  · by_cases h : j.val % p = 0
    · have hj : (j.val : K) = 0 := by rw [CharP.natCast_eq_natCast_mod K p, h, Nat.cast_zero]
      simp [e, h, hj]
    · have hmod := ((adjacent p i.val j.val).mpr ⟨e, h⟩).2
      have hf := (fact_unit K p i.val).ne_zero
      have hj : ((i.val % p + 1 : ℕ) : K) ≠ 0 := by
        rw [hmod]; exact (CharP.cast_eq_zero_iff K p _).not.mpr
          (fun hdiv => h (Nat.eq_zero_of_dvd_of_lt hdiv (Nat.mod_lt _ (Fact.out : p.Prime).pos)))
      rw [ite_eq_left e, ite_eq_left (And.intro e h), mul_one]
      rw [CharP.natCast_eq_natCast_mod K p j.val, ← hmod, Nat.factorial_succ, Nat.cast_mul]
      field_simp
  · simp [e]

private abbrev BlockIdx (p a r : ℕ) := (Fin p × Fin a) ⊕ Fin r
private def blockIndex (p a r : ℕ) : BlockIdx p a r ≃ Fin (a * p + r) :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

omit [CharP K p] in
private theorem block_diag (a r : ℕ) (hr : r < p) :
    ((1 : Mat K (a * p + r)) + breaks K p _).submatrix (blockIndex p a r) (blockIndex p a r) =
      fromBlocks (blockDiagonal fun _ : Fin a => jordanBlock p (1 : K)) 0 0 (jordanBlock r 1) := by
  classical
  let e := blockIndex p a r
  let block : BlockIdx p a r → ℕ := Sum.elim (fun u => u.2.val) (fun _ => a)
  let pos : BlockIdx p a r → ℕ := Sum.elim (fun u => u.1.val) Fin.val
  have he (u) : (e u).val = pos u + p * block u := by
    rcases u with ⟨i, k⟩ | j
    · rfl
    · change a * p + j.val = j.val + p * a; ring
  have hp (u) : pos u < p := by
    rcases u with ⟨i, k⟩ | j
    · exact i.isLt
    · exact j.isLt.trans hr
  have dq (u) : (e u).val / p = block u := by
    rw [he, Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.div_eq_of_lt (hp _),
      Nat.zero_add]
  have md (u) : (e u).val % p = pos u := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp _)]
  ext u v
  change ((1 : Mat K _) (e u) (e v) + breaks K p _ (e u) (e v)) = _
  simp only [Matrix.one_apply, e.injective.eq_iff, breaks, of_apply, dq, md]
  rcases u with ⟨i, k⟩ | i <;> rcases v with ⟨j, l⟩ | j
  · simp only [block, pos, Sum.elim_inl, fromBlocks_apply₁₁, blockDiagonal_apply',
      jordanBlock_apply, Sum.inl.injEq, Prod.mk.injEq, Fin.val_inj]; split_ifs <;> simp_all
  · have hk : k.val ≠ a := k.isLt.ne
    simp [block, pos, hk]
  · have hl : a ≠ l.val := l.isLt.ne.symm
    simp [block, pos, hl]
  · simp only [block, pos, Sum.elim_inr, fromBlocks_apply₂₂, jordanBlock_apply, Sum.inr.injEq,
      true_and]; split_ifs <;> simp_all

end PascalChains

open PascalChains

/-- **Integral Pascal similarity.** Let $P$ be the upper Pascal matrix of size $N$ and $F$ the
falling-factorial coefficient matrix. Then $\det F=1$ and $F^{-1}(P-I)F$ is the weighted
shift $D$ with $D_{j-1,j}=j$ for $1\le j<N$ and zero elsewhere. In particular this is a
similarity over the integers, not just over the rationals.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=16), Lemma 9, (50)–(53), pp. 16–17,
identify $P$ with the truncated exponential of $D$ over the complex numbers. The integral
similarity of $P-I$ with $D$ is proved here. -/
public theorem upperPascal_sub_one_integral_similarity (N : ℕ) :
    let F := fallingFactorialMatrix ℤ N
    let D : Matrix (Fin N) (Fin N) ℤ := of fun i j => if i.val + 1 = j.val then (j.val : ℤ) else 0
    F.det = 1 ∧ F⁻¹ * (upperPascal ℤ N - 1) * F = D := by
  dsimp only; refine ⟨det_falling _, ?_⟩
  rw [Matrix.mul_assoc, intertwine, ← Matrix.mul_assoc, nonsing_inv_mul, one_mul]
  · rw [det_falling]; exact isUnit_one

/-- **Jordan blocks of the Pascal matrix in positive characteristic.** Over a field of prime
characteristic $p$, write the size as $ap+r$ with $0\le r<p$. The upper Pascal matrix is
similar to the direct sum of $a$ unipotent Jordan blocks of size $p$ and one block of size
$r$. If $r=0$, the last summand has empty index set, so it adds no block. In particular the
statement includes sizes smaller than $p$ and size zero.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=16), Lemma 9, (50)–(53), pp. 16–17,
give the characteristic-zero exponential formula for the Pascal matrix. The complete modular
block description is derived here. -/
public theorem upperPascal_modular_jordan (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a r : ℕ) (hr : r < p) :
    let N := a * p + r
    ∃ (U : (Matrix (Fin N) (Fin N) K)ˣ) (e : ((Fin p × Fin a) ⊕ Fin r) ≃ Fin N),
      ((U⁻¹).val * upperPascal K N * U.val).submatrix e e =
        fromBlocks (blockDiagonal (fun _ : Fin a => jordanBlock p (1 : K))) 0 0
          (jordanBlock r 1) := by
  intro N
  let F := fallingFactorialMatrix K N
  let T := scaleD K p N
  have hF : IsUnit F := by
    apply (isUnit_iff_isUnit_det _).mpr; change IsUnit (fallingFactorialMatrix K N).det
    rw [det_falling]; exact isUnit_one
  let hT := scale_unit K p N
  let U := (hF.mul hT).unit
  have hU : U.val = F * T := (hF.mul hT).unit_spec
  have he : (upperPascal K N - 1) * (F * T) = F * T * breaks K p N := by
    rw [← Matrix.mul_assoc, show (upperPascal K N - 1) * F = F * shift K N from intertwine N,
      Matrix.mul_assoc, normalize K p N, ← Matrix.mul_assoc]
  have h : upperPascal K N * U.val = U.val * (1 + breaks K p N) := by
    rw [hU, mul_add, mul_one]; rw [sub_mul, one_mul, sub_eq_iff_eq_add] at he; rwa [add_comm]
  refine ⟨U, blockIndex p a r, ?_⟩
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Units.inv_mul, one_mul]; exact block_diag K p a r hr

end Matrix
