/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Kac–Murdock–Szegő matrices

Subtracting the second row times the parameter from the first gives the determinant
recursion. The inverse is certified by applying its three-point stencil to each column.
For the real matrix, that same stencil makes the first coordinate determine an eigenvector;
the spectral theorem then gives simplicity with algebraic multiplicity.
-/

public section

namespace Matrix

open Finset Polynomial

/-- **Kac–Murdock–Szegő matrix.** Its $(i,j)$ entry is $r^{|i-j|}$.

Source: G. Fikioris, *Spectral properties of Kac–Murdock–Szegö matrices with a complex
parameter*, Linear Algebra Appl. 553 (2018), 182–210,
[DOI](https://doi.org/10.1016/j.laa.2018.05.004),
[arXiv:1804.08140v1](https://arxiv.org/pdf/1804.08140v1), (1.1), p. 1, for complex matrices of
order at least two. The entry formula also works over a monoid and in sizes zero and one. -/
@[expose] def kacMurdockSzego {R : Type*} [Monoid R] (n : ℕ) (r : R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ r ^ Nat.dist i.val j.val

/-- **Symmetric Toeplitz form of the Kac–Murdock–Szegő matrix.** The diagonal coefficients
are $c(k)=r^{|k|}$, so $c(-k)=c(k)$.

Source: G. Fikioris, *Spectral properties of Kac–Murdock–Szegö matrices with a complex
parameter*, Linear Algebra Appl. 553 (2018), 182–210,
[DOI](https://doi.org/10.1016/j.laa.2018.05.004),
[arXiv:1804.08140v1](https://arxiv.org/pdf/1804.08140v1), (1.1), p. 1. The singleton case
is derived here. -/
theorem isSymmetricToeplitzMatrix_kacMurdockSzego (n : ℕ) (r : ℝ) :
    MetaMathlibExt.IsSymmetricToeplitzMatrix (kacMurdockSzego (n + 1) r) := by
  refine ⟨fun k ↦ r ^ k.natAbs, by simp, ?_⟩; intro i j
  rcases le_total i.val j.val with h | h <;>
    simp [kacMurdockSzego, Nat.dist_eq_sub_of_le h, Nat.dist_eq_sub_of_le_right h,
      Int.natAbs_natCast_sub_natCast_of_ge, Int.natAbs_natCast_sub_natCast_of_le, h]

/-- **Kac–Murdock–Szegő determinant.** Over a commutative ring, in size $n+1$,
the determinant is $(1-r^2)^n$, including at $r=\pm1$.

Source: G. Fikioris, *Spectral properties of Kac–Murdock–Szegö matrices with a complex
parameter*, Linear Algebra Appl. 553 (2018), 182–210,
[DOI](https://doi.org/10.1016/j.laa.2018.05.004),
[arXiv:1804.08140v1](https://arxiv.org/pdf/1804.08140v1), Theorem 2.1(iv), p. 6, for complex
parameters in size at least two. Fikioris refers to Horn–Johnson [24, 7.2.P12, p. 443].
The commutative-ring version and singleton case are derived here. -/
theorem det_kacMurdockSzego {R : Type*} [CommRing R] (n : ℕ) (r : R) :
    (kacMurdockSzego (n + 1) r).det = (1 - r ^ 2) ^ n := by
  induction n with
  | zero => change (kacMurdockSzego 1 r).det = _; rw [det_unique]; simp [kacMurdockSzego]
  | succ n ih =>
    let K := kacMurdockSzego (n + 2) r
    let A := K.updateRow 0 (K 0 + (-r) • K 1)
    have detA : A.det = K.det :=
      K.det_updateRow_add_smul_self (zero_ne_one : (0 : Fin (n + 2)) ≠ 1) _
    have head : A 0 0 = 1 - r ^ 2 := by
      simp [A, K, kacMurdockSzego, Nat.dist, pow_two, sub_eq_add_neg]
    have rest (j : Fin (n + 1)) : A 0 j.succ = 0 := by
      simp [A, K, kacMurdockSzego, Fin.val_succ, Nat.dist, pow_succ, mul_comm]
    have tail : A.submatrix Fin.succ Fin.succ = kacMurdockSzego (n + 1) r := by
      ext i j; simp [A, K, kacMurdockSzego, Nat.dist_succ_succ]
    change K.det = _; rw [← detA, det_succ_row_zero, Fin.sum_univ_succ]
    simp only [rest, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
      head, Fin.succAbove_zero, tail, ih, pow_succ']

namespace KMS

private abbrev M (R : Type*) (n : ℕ) := Matrix (Fin (n + 2)) (Fin (n + 2)) R

private def diag {n : ℕ} {R : Type*} [CommRing R] (r : R) (i : Fin (n + 2)) : R :=
  if i.val = 0 ∨ i.val = n + 1 then 1 else 1 + r ^ 2

private def tri {R : Type*} [CommRing R] (n : ℕ) (r : R) : M R n :=
  of fun i j ↦ (if i = j then diag r i else 0) -
    (if j.val + 1 = i.val then r else 0) - (if i.val + 1 = j.val then r else 0)

private lemma tri_entry {R : Type*} [CommRing R] {n} (r : R) (i j : Fin (n + 2)) :
    tri n r i j = if i = j then diag r i else if Nat.dist i.val j.val = 1 then -r else 0 := by
  simp only [tri, of_apply, Nat.dist, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

private lemma row {R : Type*} [CommRing R] {n} (r : R) (v : Fin (n + 2) → R) (i : Fin (n + 2)) :
    (tri n r *ᵥ v) i = diag r i * v i - r * (Fin.cons (α := fun _ ↦ R) 0 (fun k ↦ v k.castSucc) i) -
      r * (Fin.snoc (α := fun _ ↦ R) (fun k ↦ v k.succ) 0 i) := by
  have prev : (∑ j : Fin (n + 2), if j.val + 1 = i.val then r * v j else 0) =
      r * Fin.cons (α := fun _ ↦ R) 0 (fun k ↦ v k.castSucc) i := by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_right_cancel_iff,
        ← Fin.ext_iff, sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.cons_succ]
      simp [Fin.val_last, Ne.symm k.isLt.ne]
  have next' : (∑ j : Fin (n + 2), if i.val + 1 = j.val then r * v j else 0) =
      r * Fin.snoc (α := fun _ ↦ R) (fun k ↦ v k.succ) 0 i := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [Fin.val_last, show ∀ j : Fin (n + 2), ¬ n + 1 + 1 = j.val by intro j; omega]
    · rw [Fin.sum_univ_succ]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
        Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_right_cancel_iff, ← Fin.ext_iff,
        sum_ite_eq, Finset.mem_univ, Fin.snoc_castSucc]
  simp only [mulVec, dotProduct, tri, of_apply, sub_mul, ite_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq, mem_univ, ↓reduceIte, prev, next']

private lemma product {R : Type*} [CommRing R] (n : ℕ) (r : R) :
    tri n r * kacMurdockSzego (n + 2) r = (1 - r ^ 2) • 1 := by
  let g (i j : ℕ) := r ^ Nat.dist i j
  have mid (i j : ℕ) : (1 + r ^ 2) * g (i + 1) j - r * g i j - r * g (i + 2) j =
      if i + 1 = j then 1 - r ^ 2 else 0 := by
    dsimp only [g]; rcases lt_trichotomy (i + 1) j with h | e | h
    · rw [Nat.dist_eq_sub_of_le h.le, Nat.dist_eq_sub_of_le (show i ≤ j by omega),
        Nat.dist_eq_sub_of_le (show i + 2 ≤ j by omega), ite_eq_right h.ne,
        show j - (i + 1) = (j - (i + 2)) + 1 by omega,
        show j - i = (j - (i + 2)) + 1 + 1 by omega]; ring
    · subst j; simp [Nat.dist]; ring
    · rw [Nat.dist_eq_sub_of_le_right h.le, Nat.dist_eq_sub_of_le_right (show j ≤ i by omega),
        Nat.dist_eq_sub_of_le_right (show j ≤ i + 2 by omega), ite_eq_right h.ne',
        show (i + 1) - j = (i - j) + 1 by omega, show (i + 2) - j = (i - j) + 1 + 1 by omega]; ring
  have end0 (j : ℕ) : g 0 j - r * g 1 j = if 0 = j then 1 - r ^ 2 else 0 := by
    cases j <;> simp [g, Nat.dist, pow_succ, mul_comm]
  have endN (j : Fin (n + 2)) : g (n + 1) j - r * g n j =
      if n + 1 = j.val then 1 - r ^ 2 else 0 := by
    rcases le_or_gt (j : ℕ) n with h | h
    · rw [ite_eq_right (by omega)]; dsimp only [g]
      rw [Nat.dist_eq_sub_of_le_right (by omega : j.val ≤ n + 1), Nat.dist_eq_sub_of_le_right h,
        show n + 1 - j.val = n - j.val + 1 by omega, pow_succ]; ring
    · have e : j.val = n + 1 := by omega
      simp [e, g, Nat.dist]; ring
  ext i j
  change (tri n r *ᵥ (fun k ↦ kacMurdockSzego (n + 2) r k j)) i = _
  rw [row]; refine Fin.cases ?_ (fun k ↦ ?_) i
  · simpa [diag, kacMurdockSzego, g, Fin.snoc_castSucc, Matrix.one_apply, Fin.ext_iff] using end0 j
  · refine Fin.lastCases ?_ (fun l ↦ ?_) k
    · simpa [diag, kacMurdockSzego, g, Matrix.one_apply, Fin.ext_iff] using endN j
    · rw [Fin.cons_succ, Fin.succ_castSucc, Fin.snoc_castSucc]
      change diag r l.castSucc.succ * g (l.val + 1) j - r * g l.val j - r * g (l.val + 2) j = _
      simp [diag, l.isLt.ne, Matrix.one_apply, Fin.ext_iff, mid]

private lemma denom_ne_zero {R : Type*} [Field R] {r : R} (hp : r ≠ 1) (hm : r ≠ -1) :
    1 - r ^ 2 ≠ 0 := by
  rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hp.symm) (fun e ↦ hm (by linear_combination e))

end KMS

open KMS in
/-- **Inverse of the Kac–Murdock–Szegő matrix.** Over a field, in size $n\ge2$ and for
$r\ne\pm1$, the inverse is $(1-r^2)^{-1}$ times a tridiagonal matrix with diagonal entries $1$
at the endpoints and $1+r^2$ in the interior, and adjacent entries $-r$.

Source: G. Fikioris, *Spectral properties of Kac–Murdock–Szegö matrices with a complex
parameter*, Linear Algebra Appl. 553 (2018), 182–210,
[DOI](https://doi.org/10.1016/j.laa.2018.05.004),
[arXiv:1804.08140v1](https://arxiv.org/pdf/1804.08140v1), Theorem 2.1(i), (2.1), p. 5.
For the complex formula Fikioris refers to Horn–Johnson [24, 7.2.P13, p. 443] and Trench [3].
The extension to arbitrary fields is derived here. -/
theorem inv_kacMurdockSzego {R : Type*} [Field R] (n : ℕ) (r : R) (hp : r ≠ 1) (hm : r ≠ -1) :
    (kacMurdockSzego (n + 2) r)⁻¹ = (1 - r ^ 2)⁻¹ • of fun i j : Fin (n + 2) ↦
      if i = j then (if i.val = 0 ∨ i.val = n + 1 then 1 else 1 + r ^ 2)
      else if Nat.dist i.val j.val = 1 then -r else 0 := by
  calc
    _ = (1 - r ^ 2)⁻¹ • tri n r := inv_eq_left_inv (by
      rw [Matrix.smul_mul, product, smul_smul, inv_mul_cancel₀ (denom_ne_zero hp hm), one_smul])
    _ = _ := congrArg ((1 - r ^ 2)⁻¹ • ·) (ext fun i j ↦ tri_entry r i j)

namespace KMS

-- An unreduced upper band determines the next component from its predecessors. Applying
-- the scaled inverse identity avoids a separate spectral mapping theorem for reciprocals.
private lemma first_injective {n : ℕ} (r μ : ℝ) (hr : r ≠ 0) (d : 1 - r ^ 2 ≠ 0)
    (x : Fin (n + 2) → ℝ) (eigen : kacMurdockSzego (n + 2) r *ᵥ x = μ • x)
    (first : x 0 = 0) : x = 0 := by
  have eq : μ • (tri n r *ᵥ x) = (1 - r ^ 2) • x := by
    have h := congrArg (fun v ↦ tri n r *ᵥ v) eigen
    simpa only [mulVec_mulVec, product, smul_mulVec, one_mulVec, mulVec_smul] using h.symm
  by_cases mu : μ = 0
  · funext i; have h := congrFun eq i
    simpa [mu, Pi.smul_apply, d] using h.symm
  have all (a : ℕ) : ∀ i : Fin (n + 2), i.val = a → x i = 0 := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro i ei
      cases a with
      | zero => simpa [show i = 0 by apply Fin.ext; exact ei] using first
      | succ a =>
        let k : Fin (n + 2) := ⟨a, by omega⟩
        have xk := ih a (Nat.lt_succ_self a) k rfl
        have neigh : tri n r k i = -r := by
          rw [tri_entry]; simp [Fin.ext_iff, k, ei, Nat.dist]
        have rowEq : (tri n r *ᵥ x) k = (-r) * x i := by
          rw [mulVec_apply_eq_sum, sum_eq_single i, neigh]
          · intro j _ ji; by_cases hj : j.val < a + 1
            · rw [ih _ hj _ rfl, mul_zero]
            · have neq : j.val ≠ i.val := fun h ↦ ji (Fin.ext h)
              have far : Nat.dist k.val j.val ≠ 1 := by dsimp [Nat.dist, k]; omega
              have kj : k ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
              rw [tri_entry, ite_eq_right kj, ite_eq_right far, zero_mul]
          · simp
        have h := congrFun eq k
        change μ * ((tri n r *ᵥ x) k) = (1 - r ^ 2) * x k at h
        rw [rowEq, xk, mul_zero] at h
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left mu)).resolve_left
          (neg_ne_zero.mpr hr)
  funext i; exact all _ i rfl

end KMS

open KMS in
/-- **Simple spectrum of the real Kac–Murdock–Szegő matrix.** For $n\ge2$ and real
$r\notin\{-1,0,1\}$, the characteristic polynomial has $n$ distinct real roots, counted
without repetition. This includes $|r|>1$, without a positive definiteness assumption.

Source: G. Fikioris, *Spectral properties of Kac–Murdock–Szegö matrices with a complex
parameter*, Linear Algebra Appl. 553 (2018), 182–210,
[DOI](https://doi.org/10.1016/j.laa.2018.05.004),
[arXiv:1804.08140v1](https://arxiv.org/pdf/1804.08140v1), Proposition 6.1 and proof, p. 23. -/
theorem simple_spectrum_kacMurdockSzego (n : ℕ) (r : ℝ) (hm : r ≠ -1) (hz : r ≠ 0) (hp : r ≠ 1) :
    let p := (kacMurdockSzego (n + 2) r).charpoly
    p.roots.Nodup ∧ p.roots.card = n + 2 := by
  intro p
  let A := kacMurdockSzego (n + 2) r
  have hh : A.IsHermitian := by ext i j; simp [A, kacMurdockSzego, Nat.dist_comm]
  let T := A.toEuclideanLin
  let h := isSymmetric_toEuclideanLin_iff.mpr hh
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (n + 2))
  have dim (μ : ℝ) : Module.finrank ℝ (Module.End.eigenspace T μ) ≤ 1 := by
    let U := Module.End.eigenspace T μ
    let f : U →ₗ[ℝ] ℝ := (PiLp.projₗ (p := 2) (𝕜 := ℝ) (fun _ : Fin (n + 2) ↦ ℝ) 0).comp U.subtype
    have inj : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro v hv
      apply Subtype.ext; apply WithLp.ofLp_injective 2
      apply first_injective r μ hz (denom_ne_zero hp hm)
      · exact congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp v.property)
      · exact hv
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  have unique : Function.Injective hh.eigenvalues₀ := by
    intro i j eq
    have card := (h.card_filter_eigenvalues_eq hn (hh.eigenvalues₀ j)).trans_le (dim _)
    apply Finset.card_le_one_iff.mp card
    · exact mem_filter.mpr ⟨mem_univ _, eq⟩
    · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  change A.charpoly.roots.Nodup ∧ A.charpoly.roots.card = _
  rw [hh.roots_charpoly_eq_eigenvalues₀]; constructor
  · apply univ.nodup.map
    exact unique
  · simp

end Matrix
