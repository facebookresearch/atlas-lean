/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Jacobson.Polynomial
import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.RingTheory.Jacobson.CharZeroFiniteType
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Bounded residue degrees of finitely generated integer algebras

A uniform bound on the sizes of the characteristic-`p` residue fields gives a polynomial
identity modulo every prime above `p`. For a transcendental element, Chevalley's theorem
would give a prime at which its reduction remains transcendental.
-/

open Polynomial PrimeSpectrum

namespace MathlibExt.GroupTheory.Minimax

variable (R : Type) [CommRing R]

/-- Every maximal quotient is finite, of degree at most `r` over its prime field. -/
@[expose] public def BoundedResidues (r : ℕ) : Prop :=
  ∀ (I : Ideal R), I.IsMaximal → Finite (R ⧸ I) ∧
    ∀ p : ℕ, p.Prime → (p : R ⧸ I) = 0 → Nat.card (R ⧸ I) ≤ p ^ r

variable [Algebra.FiniteType ℤ R]

/-- Maximal quotients of a finitely generated integer algebra are finite. -/
public theorem finiteResidue (I : Ideal R) (hI : I.IsMaximal) : Finite (R ⧸ I) := by
  let K := R ⧸ I
  let : Field K := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  have := Algebra.IsIntegral.of_finite ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := CharP.charP_to_charZero K
    exact Int.not_isField ((Algebra.IsIntegral.isField_iff_isField
      (RingHom.injective_int (algebraMap ℤ K))).mpr (Field.toIsField K))
  have := Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ K)
  apply AddCommGroup.finite_of_fg_isAddTorsion K
  intro x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p, Nat.pos_of_ne_zero hp0, by rw [nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]⟩

variable {R} {r : ℕ}

private theorem uniformPower {K : Type} [Field K] [Finite K] {m : ℕ}
    (h : Nat.card K ≤ m) (x : K) : x ^ (m.factorial + 1) = x := by
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at h
  by_cases hx : x = 0
  · simp [hx]
  have hd := Nat.dvd_factorial (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K)))
    ((Nat.sub_le _ 1).trans h)
  obtain ⟨k, hk⟩ := hd
  rw [pow_succ, hk, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul]

private theorem power_mem (h : BoundedResidues R r) (P : Ideal R) (hP : P.IsPrime)
    {p : ℕ} (hp : p.Prime) (hc : (p : R) ∈ P) (x : R) :
    x ^ ((p ^ r).factorial + 1) - x ∈ P := by
  have hJ : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ) (B := R)
  rw [← isJacobsonRing_iff_prime_eq.mp hJ P hP]
  apply Ideal.mem_sInf.mpr
  intro I hi
  obtain ⟨hle, hI⟩ := hi
  let := Ideal.Quotient.field I
  obtain ⟨hf, hb⟩ := h I hI
  have hpI : (p : R ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact hle hc
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
  exact uniformPower (hb p hp hpI) _

/-- A positive-characteristic domain of finite type over the integers with bounded residue
degrees is finite. -/
public theorem finiteOrCharZero [IsDomain R] (h : BoundedResidues R r) :
    Finite R ∨ CharZero R := by
  obtain ⟨p, hp⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R p with hpr | rfl
  · left
    have hn : 1 < (p ^ r).factorial + 1 := Nat.succ_lt_succ (Nat.factorial_pos _)
    apply Set.finite_univ_iff.mp
    refine (finite_setOfPred_isRoot (X_pow_sub_X_ne_zero (R := R) hn)).subset fun x _ ↦ ?_
    have hx := power_mem h ⊥ inferInstance hpr (Ideal.mem_bot.mpr (CharP.cast_eq_zero R p)) x
    simpa [IsRoot] using hx
  · exact Or.inr (CharP.charP_to_charZero R)

private theorem openImage [IsDomain R] (f : ℤ[X] →+* R) (hf : Function.Injective f) :
    ∃ a : ℤ[X], a ≠ 0 ∧ ∀ P : PrimeSpectrum ℤ[X], a ∉ P.asIdeal → P ∈ Set.range (comap f) := by
  have hft : f.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ ℤ[X])
    rw [RingHom.ext_int (f.comp (algebraMap ℤ ℤ[X])) (algebraMap ℤ R),
      RingHom.finiteType_algebraMap]
    infer_instance
  obtain ⟨s, hs⟩ := exists_constructibleSetData_iff.mpr
    (isConstructible_range_comap (RingHom.FinitePresentation.of_finiteType.mp hft))
  let z : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have hz : comap f z ∈ s.toSet := hs.symm ▸ Set.mem_range_self z
  obtain ⟨C, hC, hzero, hne⟩ := Set.mem_iUnion₂.mp hz
  have hz' : (comap f z).asIdeal = ⊥ := by
    ext x
    change f x ∈ (⊥ : Ideal R) ↔ x ∈ (⊥ : Ideal ℤ[X])
    rw [Ideal.mem_bot, Ideal.mem_bot, ← map_zero f, hf.eq_iff]
  rw [mem_zeroLocus, hz'] at hzero hne
  refine ⟨C.f, fun h ↦ hne (Set.singleton_subset_iff.mpr (Ideal.mem_bot.mpr h)), ?_⟩
  intro P hp
  rw [← hs]
  refine Set.mem_iUnion₂.mpr ⟨C, hC, ?_, ?_⟩
  · rw [mem_zeroLocus]
    exact fun y hy ↦ (show (⊥ : Ideal ℤ[X]) ≤ P.asIdeal from bot_le) (hzero hy)
  · rw [mem_zeroLocus, Set.singleton_subset_iff]
    exact hp

private theorem goodPrime (a : ℤ[X]) (ha : a ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ a.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  obtain ⟨p, hlt, hp⟩ := Nat.exists_infinite_primes (a.leadingCoeff.natAbs + 1)
  refine ⟨p, hp, fun he ↦ ?_⟩
  have hc := congrArg (fun f : (ZMod p)[X] ↦ f.coeff a.natDegree) he
  simp only [coeff_map, coeff_zero, Int.coe_castRingHom] at hc
  have hd : p ∣ a.leadingCoeff.natAbs := Int.natCast_dvd.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr ha)) hd)

/-- In a domain of finite type over the integers with uniformly bounded residue degrees,
every element satisfies a nonzero integer polynomial. -/
public theorem algebraicOfBounded [IsDomain R] (h : BoundedResidues R r) :
    Algebra.IsAlgebraic ℤ R := by
  constructor
  intro x
  by_contra hx
  let f : ℤ[X] →+* R := (aeval x).toRingHom
  obtain ⟨a, ha, hspec⟩ := openImage f (transcendental_iff_injective.mp hx)
  obtain ⟨p, hp, hgood⟩ := goodPrime a ha
  have : Fact p.Prime := ⟨hp⟩
  let φ := mapRingHom (Int.castRingHom (ZMod p))
  let P : PrimeSpectrum ℤ[X] := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  obtain ⟨Q, hQ⟩ := hspec P hgood
  have hmem (b : ℤ[X]) : f b ∈ Q.asIdeal ↔ φ b = 0 := by
    change b ∈ (comap f Q).asIdeal ↔ b ∈ P.asIdeal
    rw [hQ]
  have hc : (p : R) ∈ Q.asIdeal := by
    rw [← map_natCast f, hmem, map_natCast]
    exact CharP.cast_eq_zero _ p
  let n := (p ^ r).factorial + 1
  have hx' : f (X ^ n - X) ∈ Q.asIdeal := by
    rw [map_sub, map_pow]
    exact power_mem h Q.asIdeal Q.isPrime hp hc _
  have he := (hmem _).mp hx'
  rw [map_sub, map_pow, show φ X = X from map_X _] at he
  exact X_pow_sub_X_ne_zero (Nat.succ_lt_succ (Nat.factorial_pos _)) he

end MathlibExt.GroupTheory.Minimax
