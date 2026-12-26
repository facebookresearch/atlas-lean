/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Chebotarev's theorem on prime-order Fourier minors

Over a characteristic-zero field containing a primitive `p`-th root of unity, every square
submatrix of the Fourier matrix of prime order `p` has nonzero determinant.

The proof normalizes a putative kernel vector in a valuation subring with residue
characteristic `p`. The primitive root reduces to one, and a Vandermonde argument
rules out a nonzero sparse polynomial with the resulting root multiplicity.

The Lean proof of the kernel statement is adapted from the formalization of the Tinhofer
result in Laurence Kluge, *Combinatorial refinement on circulant graphs*, arXiv:2204.01054.
-/

open Finset Polynomial

namespace IsPrimitiveRoot

private lemma binomial_matrix_nonsingular {F : Type*} [Field F] {n : ℕ}
    (v : Fin n → ℕ) (hv : Function.Injective (fun i => (v i : F))) :
    (Matrix.of fun i j : Fin n => (Nat.choose (v i) j : F)).det ≠ 0 := by
  have hd := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i => (v i : F)) (fun i : Fin n => descPochhammer F i)
    (fun i => descPochhammer_natDegree F i) (fun i => monic_descPochhammer F i)
  have hs : (Matrix.of fun i j : Fin n => (descPochhammer F (j : ℕ)).eval (v i : F)).det =
      (∏ j : Fin n, (Nat.factorial j : F)) *
      (Matrix.of fun i j : Fin n => (Nat.choose (v i) j : F)).det := by
    have he : (Matrix.of fun i j : Fin n =>
        (descPochhammer F (j : ℕ)).eval (v i : F)) =
        Matrix.of (fun i j : Fin n => (Nat.factorial j : F) * (Nat.choose (v i) j : F)) := by
      ext i j
      simp only [Matrix.of_apply, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [he]
    exact Matrix.det_mul_row (fun j : Fin n => (Nat.factorial j : F))
      (Matrix.of fun i j : Fin n => (Nat.choose (v i) j : F))
  intro h
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hv) (hd.trans (by rw [hs, h, mul_zero]))

private lemma sparse_not_divisible {F : Type*} [Field F] {n : ℕ}
    (v : Fin n → ℕ) (hv : Function.Injective (fun i => (v i : F))) (a : Fin n → F)
    (h : (X - C (1 : F)) ^ n ∣ ∑ i : Fin n, C (a i) * X ^ v i) : a = 0 := by
  have ht := map_dvd (taylorAlgHom (1 : F)).toRingHom h
  have ht' : (X : F[X]) ^ n ∣
      ∑ i : Fin n, C (a i) * (X + 1) ^ v i := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_taylorAlgHom,
      show ∀ f : F[X], (taylorAlgHom (1 : F)) f = taylor 1 f from fun _ => rfl,
      taylor_pow, map_sub, taylor_X, taylor_C, taylor_one, add_sub_cancel_right,
      map_sum, taylor_mul, taylor_X_pow, C_1] using ht
  apply Matrix.eq_zero_of_vecMul_eq_zero (binomial_matrix_nonsingular v hv)
  ext j
  have hj := Polynomial.X_pow_dvd_iff.mp ht' j j.isLt
  simpa only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow] using hj

private lemma exists_residue_characteristic {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (hp : p.Prime) :
    ∃ V : ValuationSubring K, (p : IsLocalRing.ResidueField V) = 0 := by
  let A := integralClosure ℤ K
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime := by
    apply (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hinj : Function.Injective (algebraMap ℤ A) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := A) P (by
      intro z hz
      have hz0 : z = 0 := hinj (by simpa using hz)
      simp [hz0])
  have hQne : Q ≠ ⊤ := hQ.ne_top
  obtain ⟨V, -, hQV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := A.toSubring) Q hQne
  have hpQ : (p : A) ∈ Q := by
    have ht : (p : ℤ) ∈ P := Ideal.subset_span (Set.mem_singleton _)
    rw [← he] at ht
    simpa only [Ideal.mem_comap, map_natCast] using ht
  have hpV : (p : K) ∈ V.nonunits := hQV ⟨p, hpQ, by simp⟩
  refine ⟨V, ?_⟩
  have hm : (p : V) ∈ IsLocalRing.maximalIdeal V :=
    V.coe_mem_nonunits_iff.mp (by simpa using hpV)
  rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff]
  exact hm

private lemma distinct_roots_divide {R K : Type*} [CommRing R] [Field K]
    (ρ : R →+* K) (hρ : Function.Injective ρ) {n : ℕ} (r : Fin n → R)
    (hr : Function.Injective (fun i => ρ (r i))) (f : R[X])
    (hf : ∀ i, (f.map ρ).eval (ρ (r i)) = 0) :
    (∏ i : Fin n, (X - C (r i))) ∣ f := by
  classical
  have hm : (∏ i : Fin n, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  apply (Polynomial.map_dvd_map ρ hρ hm).mp
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact Finset.prod_dvd_of_coprime (fun i _ k _ hik =>
    Polynomial.pairwise_coprime_X_sub_C hr hik) (fun i _ => dvd_iff_isRoot.mpr (hf i))

private lemma root_in_valuation {K : Type*} [Field K] (V : ValuationSubring K)
    {p : ℕ} (hp : p ≠ 0) {ζ : K} (hζ : ζ ^ p = 1) : ζ ∈ V := by
  apply V.mem_of_valuation_le_one
  have he : V.valuation ζ ^ p = 1 := by rw [← map_pow, hζ, map_one]
  exact le_of_eq ((pow_eq_one_iff_of_nonneg zero_le hp).mp he)

private lemma prime_root_residue {K : Type*} [Field K] (V : ValuationSubring K)
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField V) p]
    (z : V) (hz : z ^ p = 1) : IsLocalRing.residue V z = 1 := by
  have he : (IsLocalRing.residue V z - 1) ^ p = 0 := by
    rw [sub_pow_char, one_pow, ← map_pow, hz, map_one, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp he)

/-- The homogeneous system defined by a square submatrix of the prime-order Fourier matrix
has only the zero solution. The row indices `x` and column indices `y` are each distinct. -/
public theorem eq_zero_of_fourier_submatrix_sum_eq_zero {K : Type*} [Field K] [CharZero K]
    {p : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hp : p.Prime)
    {n : ℕ} (x y : Fin n → Fin p) (hx : Function.Injective x)
    (hy : Function.Injective y) (a : Fin n → K)
    (ha : ∀ i, ∑ j : Fin n, a j * ζ ^ ((x i : ℕ) * (y j : ℕ)) = 0) : a = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, a j ≠ 0 := by
    by_contra hn
    apply hne
    ext j
    exact not_ne_iff.mp (fun h => hn ⟨j, h⟩)
  obtain ⟨V, hpV⟩ := exists_residue_characteristic (K := K) p hp
  have : CharP (IsLocalRing.ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).mpr hpV
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (univ : Finset (Fin n))
    (fun j => V.valuation (a j)) ⟨j₀, mem_univ _⟩
  have haj : a j ≠ 0 := by
    intro haj
    have h := hj j₀ (mem_univ _)
    rw [haj, map_zero] at h
    exact hj₀ ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hab : ∀ i, a i / a j ∈ V := by
    intro i
    apply V.mem_of_valuation_le_one
    rw [Valuation.map_div, div_le_one₀ ((Valuation.pos_iff _).mpr haj)]
    exact hj i (mem_univ _)
  let b : Fin n → V := fun i => ⟨a i / a j, hab i⟩
  have hζV : ζ ∈ V := root_in_valuation V hp.ne_zero hζ.pow_eq_one
  let z : V := ⟨ζ, hζV⟩
  have hz : IsLocalRing.residue V z = 1 :=
    prime_root_residue V z (Subtype.ext hζ.pow_eq_one)
  let f : V[X] := ∑ i : Fin n, C (b i) * X ^ (y i : ℕ)
  let g : V[X] := ∏ i : Fin n, (X - C (z ^ (x i : ℕ)))
  have hgf : g ∣ f := by
    apply distinct_roots_divide V.subtype V.subtype_injective (fun i => z ^ (x i : ℕ))
    · intro i k h
      apply hx
      apply Fin.ext
      apply hζ.pow_inj (x i).isLt (x k).isLt
      exact h
    · intro i
      change (f.map V.subtype).eval (ζ ^ (x i : ℕ)) = 0
      simp only [f, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, eval_finsetSum, eval_mul, eval_C,
        eval_pow, eval_X, ValuationSubring.subtype_apply, b, ← pow_mul]
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div, ha i, zero_div]
  have hmod := Polynomial.map_dvd (IsLocalRing.residue V) hgf
  have hm : (X - C (1 : IsLocalRing.ResidueField V)) ^ n ∣
      ∑ i : Fin n, C (IsLocalRing.residue V (b i)) * X ^ (y i : ℕ) := by
    simpa only [g, f, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_pow, hz, C_1, one_pow, prod_const, card_univ, Fintype.card_fin,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow] using hmod
  have hv : Function.Injective (fun i : Fin n => ((y i : ℕ) : IsLocalRing.ResidueField V)) := by
    intro i k hik
    apply hy
    apply Fin.ext
    have hem := (CharP.cast_eq_iff_mod_eq (IsLocalRing.ResidueField V) p).mp hik
    simpa only [Nat.mod_eq_of_lt (y i).isLt, Nat.mod_eq_of_lt (y k).isLt] using hem
  have hb := congrFun (sparse_not_divisible (fun i => (y i : ℕ)) hv _ hm) j
  have hbj : b j = 1 := Subtype.ext (div_self haj)
  simp [hbj] at hb

/-- **Chebotarev's theorem.** Every square submatrix of the Fourier matrix of prime order
`p` over a characteristic-zero field has nonzero determinant, where the entries are
powers of the primitive `p`-th root `ζ`. -/
public theorem det_fourier_submatrix_ne_zero {K : Type*} [Field K] [CharZero K]
    {p : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hp : p.Prime)
    {n : ℕ} (x y : Fin n → Fin p) (hx : Function.Injective x) (hy : Function.Injective y) :
    (Matrix.of fun i j => ζ ^ ((x i : ℕ) * (y j : ℕ))).det ≠ 0 := by
  intro hdet
  obtain ⟨a, hne, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hne
  apply hζ.eq_zero_of_fourier_submatrix_sum_eq_zero hp x y hx hy a
  intro i
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_comm]
    using congrFun ha i

end IsPrimitiveRoot
