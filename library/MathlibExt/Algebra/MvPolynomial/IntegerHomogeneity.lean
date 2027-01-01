/-
Copyright 2026 Anthropic, PBC
Released under the Apache License, Version 2.0.

Adapted from Fermat's Last Theorem in Lean 4, revision
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_MvPolynomial_isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul.lean
Theorems/Thm_MvPolynomial_isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul.lean
The frozen files name no individual authors; copyright is from their NOTICE.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Homogeneity from integer-grid scaling

A polynomial is homogeneous of degree `d` if scaling every integer grid point
by every integer scales its value by the `d`th power. The coefficient ring only needs to be
free of additive torsion (`HasUniqueDiv`); a characteristic-zero integral domain, the setting of
the cited source, is the special case. No finiteness assumption on the variables is needed. Zero
remains homogeneous of every degree.
-/

public section

namespace MvPolynomial

/-- A one-variable polynomial over a ring without `ℤ`-torsion that vanishes at every natural
number is zero: the Vandermonde determinant at `0, …, N - 1` is a nonzero integer. -/
private lemma poly_eq_zero_of_eval_natCast {S : Type*} [CommRing S]
    (htf : ∀ k : ℤ, k ≠ 0 → ∀ a : S, (k : S) * a = 0 → a = 0)
    (f : Polynomial S) (h : ∀ n : ℕ, f.eval (n : S) = 0) : f = 0 := by
  classical
  set N := f.natDegree + 1 with hN
  let v : Fin N → S := fun j => f.coeff j
  let V : Matrix (Fin N) (Fin N) S := Matrix.vandermonde (fun i : Fin N => ((i : ℕ) : S))
  have hV : Matrix.mulVec V v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, V, v]
    rw [← h i, Polynomial.eval_eq_sum_range' (n := N) (Nat.lt_succ_self _),
      ← Fin.sum_univ_eq_sum_range (fun j => f.coeff j * ((i : ℕ) : S) ^ j)]
    simp only [mul_comm]
  have hdet : V.det =
      ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) : ℤ) : S) := by
    simp only [V, Matrix.det_vandermonde]
    push_cast
    rfl
  have hD : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    have : (i : ℕ) < j := hj
    omega
  have hsm : V.det • v = 0 := by
    have : Matrix.mulVec (V.adjugate * V) v = 0 := by
      rw [← Matrix.mulVec_mulVec, hV, Matrix.mulVec_zero]
    rwa [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at this
  have hv : ∀ j, v j = 0 := fun j => by
    have := congrFun hsm j
    rw [Pi.smul_apply, smul_eq_mul, hdet, Pi.zero_apply] at this
    exact htf _ hD _ this
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k < N
  · exact hv ⟨k, hk⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma htf_of_hasUniqueDiv {R : Type*} [CommRing R] [HasUniqueDiv R] :
    ∀ k : ℤ, k ≠ 0 → ∀ a : R, (k : R) * a = 0 → a = 0 := by
  intro k hk a ha
  rw [← zsmul_eq_mul] at ha
  exact zsmul_right_injective hk (ha.trans (zsmul_zero k).symm)

private lemma htf_mvPolynomial {R : Type*} [CommRing R] {ι : Type*}
    (htf : ∀ k : ℤ, k ≠ 0 → ∀ a : R, (k : R) * a = 0 → a = 0) :
    ∀ k : ℤ, k ≠ 0 → ∀ a : MvPolynomial ι R, (k : MvPolynomial ι R) * a = 0 → a = 0 := by
  intro k hk a ha
  ext m
  have := congrArg (fun p : MvPolynomial ι R => p.coeff m) ha
  simp only [← map_intCast (C : R →+* MvPolynomial ι R), coeff_C_mul] at this
  have h2 := htf k hk _ (by simpa using this)
  simpa using h2

/-- In finitely many variables, vanishing on the integer grid forces a polynomial over a ring
without `ℤ`-torsion to be zero; the induction through `finSuccEquiv` follows Mathlib's
`funext_fin`. -/
private lemma eq_zero_fin {R : Type*} [CommRing R]
    (htf : ∀ k : ℤ, k ≠ 0 → ∀ a : R, (k : R) * a = 0 → a = 0) :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) R},
      (∀ c : Fin n → ℤ, eval (fun i => (c i : R)) p = 0) → p = 0 := by
  intro n
  induction n with
  | zero =>
    intro p h
    apply (MvPolynomial.isEmptyRingEquiv R (Fin 0)).injective
    simpa [constantCoeff] using h 0
  | succ n ih =>
    intro p h
    apply (finSuccEquiv R n).injective
    rw [map_zero]
    apply poly_eq_zero_of_eval_natCast (htf_mvPolynomial htf)
    intro k
    refine ih fun c => ?_
    rw [eval_polynomial_eval_finSuccEquiv]
    convert h (Fin.cases (k : ℤ) c) using 2
    congr 1
    funext i
    cases i using Fin.cases <;> simp

private lemma eq_of_eval_intCast {R : Type*} [CommRing R] [HasUniqueDiv R]
    {ι : Type*} {p q : MvPolynomial ι R}
    (h : ∀ c : ι → ℤ, eval (fun i => (c i : R)) p =
      eval (fun i => (c i : R)) q) : p = q := by
  rw [← sub_eq_zero]
  obtain ⟨n, f, hf, r, hr⟩ := exists_fin_rename (p - q)
  rw [hr]
  suffices r = 0 by rw [this, map_zero]
  refine eq_zero_fin htf_of_hasUniqueDiv fun c => ?_
  have := h (Function.extend f c 0)
  rw [← sub_eq_zero, ← map_sub, hr] at this
  simpa only [eval, eval₂Hom_rename, Function.comp_def, hf.extend_apply] using this

private lemma eval_scale_of_homogeneous {R : Type*} [CommSemiring R]
    {ι : Type*} {p : MvPolynomial ι R} {d : ℕ}
    (hp : p.IsHomogeneous d) (t : R) (x : ι → R) :
    eval (fun i => t * x i) p = t ^ d * eval x p := by
  simp only [eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hm]
  ac_rfl

private lemma component_polynomial_eq {R : Type*} [CommRing R]
    [HasUniqueDiv R] {ι : Type*} (p : MvPolynomial ι R) (d : ℕ)
    (h : ∀ (n : ℤ) (c : ι → ℤ), eval (fun i => ((n * c i : ℤ) : R)) p =
      (n : R) ^ d * eval (fun i => (c i : R)) p) (c : ι → ℤ) :
    (∑ j ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (eval (fun i => (c i : R)) (homogeneousComponent j p)) *
        Polynomial.X ^ j) =
      Polynomial.C (eval (fun i => (c i : R)) p) * Polynomial.X ^ d := by
  classical
  rw [← sub_eq_zero]
  apply poly_eq_zero_of_eval_natCast htf_of_hasUniqueDiv
  intro k
  rw [Polynomial.eval_sub, sub_eq_zero]
  have he : eval (fun i => ((((k : ℤ)) * c i : ℤ) : R)) p =
      ∑ j ∈ Finset.range (p.totalDegree + 1),
        ((k : ℤ) : R) ^ j * eval (fun i => (c i : R)) (homogeneousComponent j p) := by
    conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Int.cast_mul] using
      eval_scale_of_homogeneous (homogeneousComponent_isHomogeneous j p)
        ((k : ℤ) : R) (fun i => (c i : R))
  have := he.symm.trans (h k c)
  simp only [Int.cast_natCast] at this
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm] using this

/-- Integer-grid scaling detects formal homogeneity over a commutative ring without additive
torsion (`HasUniqueDiv R`: `n • a = n • b` with `n ≠ 0` forces `a = b`). The cited source's setting,
a characteristic-zero integral domain, is the special case: Mathlib's instance
`IsAddTorsionFree.of_isDomain_charZero` supplies `HasUniqueDiv R` there. The variable type need not
be finite or nonempty. -/
theorem isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul
    {R : Type*} [CommRing R] [HasUniqueDiv R] {ι : Type*}
    (P : MvPolynomial ι R) (d : ℕ)
    (h : ∀ (n : ℤ) (c : ι → ℤ), eval (fun i => ((n * c i : ℤ) : R)) P =
      (n : R) ^ d * eval (fun i => (c i : R)) P) :
    P.IsHomogeneous d := by
  classical
  have hcomp (k : ℕ) (hkd : k ≠ d) : homogeneousComponent k P = 0 := by
    by_cases hk : P.totalDegree < k
    · exact homogeneousComponent_eq_zero k P hk
    apply eq_of_eval_intCast
    intro c
    have hc := congrArg (fun q : Polynomial R => q.coeff k)
      (component_polynomial_eq P d h c)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_of_not_gt hk))),
      ite_eq_right hkd] at hc
    simpa only [map_zero] using hc
  have hP : P = homogeneousComponent d P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [Finset.sum_eq_single d (fun k _ hk => hcomp k hk)]
    intro hd
    rw [Finset.mem_range, not_lt] at hd
    exact homogeneousComponent_eq_zero d P (Nat.lt_of_succ_le hd)
  rw [hP]
  exact homogeneousComponent_isHomogeneous d P

end MvPolynomial
