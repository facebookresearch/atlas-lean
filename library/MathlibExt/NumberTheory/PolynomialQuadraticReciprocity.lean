/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import MathlibExt.RingTheory.Polynomial.MulModLinearResultant

/-!
# Quadratic reciprocity for polynomials over a finite field

## References

* Keith Conrad, [*Quadratic reciprocity in odd characteristic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRcharp.pdf),
  27 June 2025 version, §2, Theorems 2.1, 2.3 and 2.5, Definition 2.2 and (2.3), pp. 1–3.
-/

namespace Polynomial

open AdjoinRoot

variable {F : Type*} [Field F] [Fintype F] {π : F[X]} [Fact (Irreducible π)]

private noncomputable local instance residueDecidableEq : DecidableEq (AdjoinRoot π) :=
  Classical.decEq _

private noncomputable local instance residueFintype : Fintype (AdjoinRoot π) :=
  Fintype.ofEquiv _ (powerBasis (Fact.out : Irreducible π).ne_zero).basis.equivFun.toEquiv.symm

private theorem residue_half_card (hF : ringChar F ≠ 2) :
    Fintype.card (AdjoinRoot π) / 2 = (Fintype.card F ^ π.natDegree - 1) / 2 := by
  have hchar : ringChar (AdjoinRoot π) ≠ 2 := (Algebra.ringChar_eq F (AdjoinRoot π)) ▸ hF
  have hodd := FiniteField.odd_card_of_char_ne_two hchar
  have hcard : Fintype.card (AdjoinRoot π) = Fintype.card F ^ π.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F)]
    exact congrArg (Fintype.card F ^ ·) (finrank_quotient_span_eq_natDegree (f := π))
  omega

/-- **Polynomial Legendre symbol.** For a finite field $F$ and an irreducible polynomial $\pi$,
the symbol $(f/\pi)$ is $0$ if $\pi$ divides $f$, $1$ if the nonzero residue of $f$ is a
square in $F[T]/(\pi)$, and $-1$ otherwise. See Keith Conrad, *Quadratic reciprocity in odd
characteristic*, §2, Definition 2.2, p. 2 (stated there in odd characteristic). -/
public noncomputable def legendreSymbol (π : F[X]) [Fact (Irreducible π)] (f : F[X]) : ℤ :=
  quadraticChar (AdjoinRoot π) (mk π f)

/-- **Euler's criterion for polynomial residues.** Let $F$ be a finite field of odd characteristic
with $q$ elements and $\pi$ irreducible of degree $d$. A nonzero residue of $f$ modulo $\pi$
is a square if and only if its $(q^d-1)/2$ power equals $1$ modulo $\pi$. See Keith Conrad,
*Quadratic reciprocity in odd characteristic*, §2, Theorem 2.1, p. 1. -/
public theorem isSquare_mk_iff_pow_eq_one (hF : ringChar F ≠ 2) {f : F[X]} (hf : ¬π ∣ f) :
    IsSquare (mk π f) ↔ mk π f ^ ((Fintype.card F ^ π.natDegree - 1) / 2) = 1 := by
  rw [← residue_half_card hF]
  exact FiniteField.isSquare_iff ((Algebra.ringChar_eq F (AdjoinRoot π)) ▸ hF)
    (mk_eq_zero.not.mpr hf)

/-- **Invariance of the polynomial Legendre symbol under congruence.** If $\pi$ is irreducible
and divides $f-g$ over a finite field, then $(f/\pi)=(g/\pi)$. See Keith Conrad, *Quadratic
reciprocity in odd characteristic*, §2, Theorem 2.3(1), p. 2 (stated in odd characteristic). -/
public theorem legendreSymbol_eq_of_dvd_sub {f g : F[X]} (h : π ∣ f - g) :
    legendreSymbol π f = legendreSymbol π g :=
  congrArg (quadraticChar (AdjoinRoot π)) (mk_eq_mk.mpr h)

/-- **Euler's congruence for the polynomial Legendre symbol.** For a finite field $F$ of odd
characteristic with $q$ elements, an irreducible $\pi$ of degree $d$, and any $f\in F[T]$,
$f^{(q^d-1)/2}$ equals $(f/\pi)$ modulo $\pi$. See Keith Conrad, *Quadratic reciprocity in
odd characteristic*, §2, Theorem 2.3(2), p. 2. -/
public theorem pow_mk_eq_legendreSymbol (hF : ringChar F ≠ 2) (f : F[X]) :
    mk π f ^ ((Fintype.card F ^ π.natDegree - 1) / 2) = (legendreSymbol π f : AdjoinRoot π) := by
  rw [← residue_half_card hF]
  exact (quadraticChar_eq_pow_of_char_ne_two' ((Algebra.ringChar_eq F (AdjoinRoot π)) ▸ hF) _).symm

/-- **Multiplicativity of the polynomial Legendre symbol.** For an irreducible $\pi$ over a
finite field, $(fg/\pi)=(f/\pi)(g/\pi)$ for all polynomials $f,g$. See Keith Conrad,
*Quadratic reciprocity in odd characteristic*, §2, Theorem 2.3(3), p. 2 (stated in odd
characteristic). -/
public theorem legendreSymbol_mul (f g : F[X]) :
    legendreSymbol π (f * g) = legendreSymbol π f * legendreSymbol π g := by
  simp only [legendreSymbol, map_mul]

/-- **Polynomial Legendre symbol of a nonzero square.** For an irreducible $\pi$ over a finite
field, $(f^2/\pi)=1$ whenever $\pi$ does not divide $f$. See Keith Conrad, *Quadratic reciprocity
in odd characteristic*, §2, Theorem 2.3(4), p. 2 (stated in odd characteristic). -/
public theorem legendreSymbol_sq {f : F[X]} (hf : ¬π ∣ f) : legendreSymbol π (f ^ 2) = 1 := by
  rw [legendreSymbol, map_pow]
  exact quadraticChar_sq_one' (mk_eq_zero.not.mpr hf)

/-- **Supplementary law for constants.** For an irreducible polynomial $\pi$ of degree $d$ over a
finite field $F$ of odd characteristic with $q$ elements and $c\in F^\times$, the symbol
$(c/\pi)$ viewed in $F$ equals $c^{(q^d-1)/2}$. See Keith Conrad, *Quadratic reciprocity in odd
characteristic*, §2, Theorem 2.5, equation (2.2), p. 2. -/
public theorem legendreSymbol_C (hF : ringChar F ≠ 2) (c : Fˣ) :
    (legendreSymbol π (C (c : F)) : F) = (c : F) ^ ((Fintype.card F ^ π.natDegree - 1) / 2) := by
  apply (algebraMap F (AdjoinRoot π)).injective
  rw [map_intCast, map_pow, ← pow_mk_eq_legendreSymbol hF, mk_C]
  rfl

private theorem norm_mk_eq_resultant {R : Type*} [CommRing R] (p f : R[X]) (hp : p.Monic) :
    Algebra.norm R (mk p f) = resultant p f := by
  nontriviality R
  rw [← det_mulModLinear_eq_resultant p hp f, Algebra.norm_eq_matrix_det (powerBasis' hp).basis,
    ← LinearMap.det_toMatrix (degreeLT.basis R p.natDegree)]
  congr 1

private theorem quadraticChar_norm (K : Type*) {L : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L] (hK : ringChar K ≠ 2) (a : L) :
    quadraticChar K (Algebra.norm K a) = quadraticChar L a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Algebra.norm_zero, quadraticChar_zero, quadraticChar_zero]
  have hL : ringChar L ≠ 2 := (Algebra.ringChar_eq K L) ▸ hK
  have hd : Fintype.card K - 1 ∣ Fintype.card L - 1 := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_units] using
      Subgroup.card_dvd_of_injective (Units.map (algebraMap K L).toMonoidHom)
        (Units.map_injective (algebraMap K L).injective)
  let d := (Fintype.card L - 1) / (Fintype.card K - 1)
  have hexp : d * (Fintype.card K / 2) = Fintype.card L / 2 := by
    have h : d * (2 * (Fintype.card K / 2)) = 2 * (Fintype.card L / 2) := by
      rw [Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hK),
        Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hL)]
      exact Nat.div_mul_cancel hd
    rw [Nat.mul_left_comm] at h
    omega
  have heuler : Algebra.norm K a ^ (Fintype.card K / 2) = 1 ↔ a ^ (Fintype.card L / 2) = 1 := by
    rw [← (algebraMap K L).injective.eq_iff, map_pow, map_one,
      FiniteField.algebraMap_norm_eq_pow, ← pow_mul]
    simp only [Nat.card_eq_fintype_card]
    change a ^ (d * (Fintype.card K / 2)) = 1 ↔ _
    rw [hexp]
  rw [quadraticChar_eq_pow_of_char_ne_two hK (Algebra.norm_ne_zero_iff.mpr ha),
    quadraticChar_eq_pow_of_char_ne_two hL ha]
  simp only [heuler]

private theorem legendreSymbol_eq_char_resultant [DecidableEq F] (hF : ringChar F ≠ 2)
    (hπ : π.Monic) (f : F[X]) : legendreSymbol π f = quadraticChar F (resultant π f) := by
  rw [legendreSymbol, ← quadraticChar_norm F hF, norm_mk_eq_resultant _ _ hπ]

/-- **Quadratic reciprocity for polynomials.** Let $F$ be a finite field of odd characteristic
with $q$ elements. For any monic irreducibles $\pi,\rho\in F[T]$ of degrees $m,n$,
$(\rho/\pi)=(-1)^{((q-1)/2)mn}(\pi/\rho)$. Keith Conrad, *Quadratic reciprocity in odd
characteristic*, §2, Theorem 2.5, pp. 2–3, in the form (2.3), states this for distinct
$\pi \ne \rho$; the statement without distinctness (where both sides vanish when $\pi = \rho$)
is proved here. -/
public theorem legendreSymbol_quadratic_reciprocity {ρ : F[X]} [Fact (Irreducible ρ)]
    (hF : ringChar F ≠ 2) (hπ : π.Monic) (hρ : ρ.Monic) :
    legendreSymbol π ρ =
      (-1 : ℤ) ^ (((Fintype.card F - 1) / 2) * (π.natDegree * ρ.natDegree)) *
        legendreSymbol ρ π := by
  classical
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hd : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by omega
  rw [legendreSymbol_eq_char_resultant hF hπ, legendreSymbol_eq_char_resultant hF hρ,
    resultant_comm π ρ, map_mul, map_pow, quadraticChar_neg_one hF,
    ZMod.χ₄_eq_neg_one_pow hodd, hd, ← pow_mul]

end Polynomial
