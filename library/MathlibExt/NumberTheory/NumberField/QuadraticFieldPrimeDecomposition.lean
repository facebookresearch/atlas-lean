/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import MathlibExt.NumberTheory.NumberField.QuadraticPrimeDecomposition

/-!
# Decomposition of rational primes in a quadratic field

Let `K` be a quadratic field of discriminant `D = NumberField.discr K` and `p` a prime. By the
Kronecker symbol `(D/p)` (`MetaMathlibExt.kroneckerSym`), `p` ramifies if `(D/p) = 0`, splits into
two conjugate primes of norm `p` if `(D/p) = 1`, and is inert if `(D/p) = -1`. In particular the
splitting sign `NumberField.quadraticSplittingSign K p` is `(D/p)`.

`NumberField.primeDecomposition_kroneckerSym_discr` states the three cases together, for the ring
of integers `𝓞 K`; the theorems for the single cases are stated for `integralClosure ℤ K`.

The ring of integers is `ℤ[ω]` (`NumberField.mem_integralClosure_iff_of_sq_eq`), and the
decomposition of `p` in a monogenic quadratic field is
`NumberField.quadraticPrimeDecomposition_ramified` and its companions.
-/

@[expose] public section

set_option autoImplicit false

namespace NumberField

open Module

variable {K : Type*} [Field K] [NumberField K]

/-- A quadratic field is monogenic: `𝒪_K = ℤ[ω]` for some `ω` with `ω² + bω + c = 0`. -/
private theorem exists_adjoin_eq_top (hK : finrank ℚ K = 2) :
    ∃ (ω : integralClosure ℤ K) (b c : ℤ), Algebra.adjoin ℤ {ω} = ⊤ ∧
      ω ^ 2 + b • ω + c • 1 = 0 := by
  obtain ⟨θ, m, hθ, hm, hm1⟩ := exists_sq_eq_squarefree hK
  set w : K := if m % 4 = 1 then (1 + θ) / 2 else θ with hw
  have hmem := mem_integralClosure_iff_of_sq_eq hK hθ hm hm1
  have hwint : w ∈ integralClosure ℤ K := (hmem w).mpr ⟨0, 1, by rw [hw]; simp⟩
  have hgen : Algebra.adjoin ℤ {(⟨w, hwint⟩ : integralClosure ℤ K)} = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨a, b, hab⟩ := (hmem y).mp y.2
    have hy : y = (a : integralClosure ℤ K) + (b : integralClosure ℤ K) * ⟨w, hwint⟩ :=
      Subtype.ext (by simpa [← hw] using hab)
    rw [hy]
    exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ a)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ b) (Algebra.self_mem_adjoin_singleton ℤ _))
  by_cases h1 : m % 4 = 1
  · obtain ⟨k, hk⟩ : (4 : ℤ) ∣ m - 1 := by omega
    refine ⟨⟨w, hwint⟩, -1, -k, hgen, Subtype.ext ?_⟩
    have hw1 : w = (1 + θ) / 2 := by rw [hw, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have hmk : (m : K) = 4 * k + 1 := by
      have : m = 4 * k + 1 := by omega
      rw [this]; push_cast; ring
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_zero, zsmul_eq_mul, hw1]
    push_cast
    linear_combination (1 / 4 : K) * hθ + (1 / 4 : K) * hmk
  · refine ⟨⟨w, hwint⟩, 0, -m, hgen, Subtype.ext ?_⟩
    have hw1 : w = θ := by rw [hw, ite_eq_right_of_eq_false _ _ (eq_false h1)]
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_zero, zsmul_eq_mul, hw1]
    push_cast
    linear_combination hθ

/-- **The splitting sign of a quadratic field is the Kronecker symbol of its discriminant.** For
a quadratic field `K` and a prime `p`, `NumberField.quadraticSplittingSign K p`, which is `1`,
`-1` or `0` as `p` splits, is inert or ramifies in `K`, equals the Kronecker symbol
`(disc K / p)`.

Source: F. Keune, *Number Fields*, Radboud University Press, 2023, Theorem 1.9 (p. 7) for
`𝒪_K = ℤ[ω]`, and Theorems 3.6 (p. 51) and 3.7 (pp. 52–53) for the factorization of `p`. -/
theorem quadraticSplittingSign_eq_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) :
    quadraticSplittingSign K p = MetaMathlibExt.kroneckerSym (discr K) p := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot]
  exact quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top hK hω hroot hp

/-- **A prime with `(D/p) = 0` ramifies** in a quadratic field `K` of discriminant `D`:
`p𝒪_K = 𝔭²` for a prime ideal `𝔭` of norm `p`.

Source: Keune, *Number Fields*, Theorems 1.9, 3.6 and 3.7, as for
`NumberField.quadraticSplittingSign_eq_kroneckerSym_discr`. -/
theorem primeDecomposition_ramified_of_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) (h : MetaMathlibExt.kroneckerSym (discr K) p = 0) :
    ∃ P : Ideal (integralClosure ℤ K), P.IsPrime ∧
      Ideal.span {(p : integralClosure ℤ K)} = P ^ 2 ∧ Ideal.absNorm P = p := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot] at h
  exact quadraticPrimeDecomposition_ramified hK hω hroot hp h

/-- **A prime with `(D/p) = 1` splits** in a quadratic field `K` of discriminant `D`:
`p𝒪_K = 𝔭𝔮` for distinct prime ideals `𝔭`, `𝔮` of norm `p`, and `𝔮` is the image of `𝔭` under
the nontrivial automorphism of `K`.

Source: Keune, *Number Fields*, Theorems 1.9, 3.6 and 3.7, as for
`NumberField.quadraticSplittingSign_eq_kroneckerSym_discr`. -/
theorem primeDecomposition_split_of_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) (h : MetaMathlibExt.kroneckerSym (discr K) p = 1) :
    ∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧
      Ideal.span {(p : integralClosure ℤ K)} = P * Q ∧
      Ideal.absNorm P = p ∧ Ideal.absNorm Q = p ∧
      ∀ σ : K ≃ₐ[ℚ] K, σ ≠ 1 → Q = P.map (galRestrict ℤ ℚ K (integralClosure ℤ K) σ :
      integralClosure ℤ K →+* integralClosure ℤ K) := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot] at h
  exact quadraticPrimeDecomposition_split hK hω hroot hp h

/-- **A prime with `(D/p) = -1` is inert** in a quadratic field `K` of discriminant `D`:
`p𝒪_K` is a prime ideal, of norm `p²`.

Source: Keune, *Number Fields*, Theorems 1.9, 3.6 and 3.7, as for
`NumberField.quadraticSplittingSign_eq_kroneckerSym_discr`. -/
theorem primeDecomposition_inert_of_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) (h : MetaMathlibExt.kroneckerSym (discr K) p = -1) :
    (Ideal.span {(p : integralClosure ℤ K)}).IsPrime ∧
      Ideal.absNorm (Ideal.span {(p : integralClosure ℤ K)}) = p ^ 2 := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot] at h
  exact quadraticPrimeDecomposition_inert hK hω hroot hp h

private theorem absNorm_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
    [IsDedekindDomain S] [Infinite R] [Infinite S] (e : R ≃+* S) (I : Ideal R) :
    Ideal.absNorm (I.map (e : R →+* S)) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map (e : R →+* S)) e rfl).toEquiv.symm

/-- The ring isomorphism from `integralClosure ℤ K` to `𝓞 K` over `K`. -/
private noncomputable abbrev toRingOfIntegers : integralClosure ℤ K ≃+* 𝓞 K :=
  (IsIntegralClosure.equiv ℤ (integralClosure ℤ K) K (𝓞 K)).toRingEquiv

omit [NumberField K] in
private theorem map_toRingOfIntegers_span (p : ℕ) :
    (Ideal.span {(p : integralClosure ℤ K)}).map (toRingOfIntegers (K := K) : integralClosure ℤ K →+* 𝓞 K) =
      Ideal.span {(p : 𝓞 K)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem map_toRingOfIntegers_galRestrict (σ : K ≃ₐ[ℚ] K) (P : Ideal (integralClosure ℤ K)) :
    (P.map (galRestrict ℤ ℚ K (integralClosure ℤ K) σ :
      integralClosure ℤ K →+* integralClosure ℤ K)).map (toRingOfIntegers (K := K) : integralClosure ℤ K →+* 𝓞 K) =
      (P.map (toRingOfIntegers (K := K) : integralClosure ℤ K →+* 𝓞 K)).map (galRestrict ℤ ℚ K (𝓞 K) σ : 𝓞 K →+* 𝓞 K) := by
  change Ideal.map (toRingOfIntegers (K := K) : integralClosure ℤ K →+* 𝓞 K)
      (Ideal.map ((galRestrict ℤ ℚ K (integralClosure ℤ K) σ : integralClosure ℤ K ≃ₐ[ℤ] _) :
        integralClosure ℤ K →+* integralClosure ℤ K) P) =
    Ideal.map ((galRestrict ℤ ℚ K (𝓞 K) σ : 𝓞 K ≃ₐ[ℤ] 𝓞 K) : 𝓞 K →+* 𝓞 K)
      (Ideal.map (toRingOfIntegers (K := K) : integralClosure ℤ K →+* 𝓞 K) P)
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext x
  change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [algebraMap_galRestrict_apply]
  simp only [toRingOfIntegers, AlgEquiv.coe_toRingEquiv,
    IsIntegralClosure.algebraMap_equiv]
  rw [algebraMap_galRestrict_apply]

/-- **Decomposition of rational primes in a quadratic field.** Let `K` be a quadratic field of
discriminant `D = NumberField.discr K`, with ring of integers `𝓞 K`, let `p` be a prime number and
let `(D/p)` be the Kronecker symbol `MetaMathlibExt.kroneckerSym`. Then:

- if `(D/p) = 0`, then `p` ramifies: `p𝒪_K = 𝔭²` for a prime ideal `𝔭` of absolute norm `p`;
- if `(D/p) = 1`, then `p` splits: `p𝒪_K = 𝔭𝔮` for prime ideals `𝔭 ≠ 𝔮` of absolute norm `p`,
  and `𝔮` is the image of `𝔭` under the nontrivial automorphism of `K`;
- if `(D/p) = -1`, then `p` is inert: `p𝒪_K` is a prime ideal, of absolute norm `p²`.

The three cases are `NumberField.primeDecomposition_ramified_of_kroneckerSym_discr`,
`NumberField.primeDecomposition_split_of_kroneckerSym_discr` and
`NumberField.primeDecomposition_inert_of_kroneckerSym_discr`, stated for `integralClosure ℤ K`,
carried to `𝓞 K` along the ring isomorphism between them over `K`.

Source: F. Keune, *Number Fields*, Radboud University Press, 2023, Theorem 1.9 (p. 7) for
`𝒪_K = ℤ[ω]`, and Theorems 3.6 (p. 51) and 3.7 (pp. 52–53) for the factorization of `p`. -/
theorem primeDecomposition_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    (MetaMathlibExt.kroneckerSym (discr K) p = 0 →
      ∃ P : Ideal (𝓞 K), P.IsPrime ∧ Ideal.span {(p : 𝓞 K)} = P ^ 2 ∧ Ideal.absNorm P = p) ∧
    (MetaMathlibExt.kroneckerSym (discr K) p = 1 →
      ∃ P Q : Ideal (𝓞 K), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧
        Ideal.span {(p : 𝓞 K)} = P * Q ∧ Ideal.absNorm P = p ∧ Ideal.absNorm Q = p ∧
        ∀ σ : K ≃ₐ[ℚ] K, σ ≠ 1 → Q = P.map (galRestrict ℤ ℚ K (𝓞 K) σ : 𝓞 K →+* 𝓞 K)) ∧
    (MetaMathlibExt.kroneckerSym (discr K) p = -1 →
      (Ideal.span {(p : 𝓞 K)}).IsPrime ∧ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2) := by
  set e := toRingOfIntegers (K := K)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, hP, hspan, hnorm⟩ := primeDecomposition_ramified_of_kroneckerSym_discr hK hp h
    refine ⟨P.map (e : integralClosure ℤ K →+* 𝓞 K), Ideal.map_isPrime_of_equiv e, ?_, ?_⟩
    · rw [← map_toRingOfIntegers_span, hspan, Ideal.map_pow]
    · rw [absNorm_map_ringEquiv, hnorm]
  · obtain ⟨P, Q, hPQ, hP, hQ, hspan, hnP, hnQ, hσ⟩ :=
      primeDecomposition_split_of_kroneckerSym_discr hK hp h
    refine ⟨P.map (e : integralClosure ℤ K →+* 𝓞 K),
      Q.map (e : integralClosure ℤ K →+* 𝓞 K), ?_,
      Ideal.map_isPrime_of_equiv e, Ideal.map_isPrime_of_equiv e, ?_, ?_, ?_, fun σ hσ1 => ?_⟩
    · intro hEq
      apply hPQ
      rw [← Ideal.comap_map_of_bijective (e : integralClosure ℤ K →+* 𝓞 K) e.bijective (I := P), hEq,
        Ideal.comap_map_of_bijective (e : integralClosure ℤ K →+* 𝓞 K) e.bijective]
    · rw [← map_toRingOfIntegers_span, hspan, Ideal.map_mul]
    · rw [absNorm_map_ringEquiv, hnP]
    · rw [absNorm_map_ringEquiv, hnQ]
    · rw [hσ σ hσ1]
      exact map_toRingOfIntegers_galRestrict σ P
  · obtain ⟨hprime, hnorm⟩ := primeDecomposition_inert_of_kroneckerSym_discr hK hp h
    rw [← map_toRingOfIntegers_span]
    exact ⟨Ideal.map_isPrime_of_equiv e, by rw [absNorm_map_ringEquiv, hnorm]⟩

end NumberField
