/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.FieldTheory.Hilbertian.Branches
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import MathlibExt.FieldTheory.Hilbertian.Resolvent

/-!
# Hilbert irreducibility over the rational numbers

The theorem `hilbertian_rat` follows by taking a singleton family in
`infinite_irreducible_specializations_rat`. The simultaneous result uses natural numbers
as parameters and preserves the degree in the polynomial variable as well.

## Proof overview

1. Clear denominators and normalize to a monic polynomial. Outside a finite set, a proper
   factor after specialization gives an integer root of one of finitely many resolvents
   (`Resolvent`, `exists_integer_resolvents`). Each is monic over `ℤ[t]`, irreducible over
   `ℚ[t]` and has degree at least two in the outer variable.
2. `Branches` uses the monic radical from `SeparableModel` to remove repeated roots.
   `ContinuousBranches` orders the real roots for large parameters.
   `BranchRelation` shows that derivatives of the resulting smooth
   branches are algebraic. Using polynomial growth, `Branches` shows that each branch is
   eventually polynomial or has a derivative tending to zero without vanishing.
3. In the second case, interpolation and Rolle's theorem bound the number of integer values
   in each sufficiently late window of fixed length. In the first case infinitely many integer
   values would yield a polynomial root over `ℚ`, contradicting irreducibility. Thus the bad
   parameters form a set of density zero (`thinNat_integer_roots`).
4. Exclude also the zeros of the leading coefficients. Finite unions preserve density zero,
   leaving infinitely many parameters good for every polynomial in the family.

## References

* [D. Hilbert, *Ueber die Irreducibilität ganzer rationaler Functionen mit ganzzahligen
  Coefficienten* (1892, pp. 104–129)][hilbert1892irreducibility] (not read; unverified).
-/

open Polynomial Filter

namespace MathlibExt.Hilbertian.Internal

/- A set of natural numbers of density zero. -/
def ThinNat (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ N in atTop, m * (S ∩ Set.Iio N).ncard ≤ N

namespace ThinNat

/- A subset of a set of density zero has density zero. -/
theorem mono {S T : Set ℕ} (hT : ThinNat T) (h : S ⊆ T) : ThinNat S := fun m hm ↦ by
  filter_upwards [hT m hm] with N hN
  exact (Nat.mul_le_mul_left m (Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Iio N).inter_of_right _))).trans hN

/- The union of two sets of density zero has density zero. -/
theorem union {S T : Set ℕ} (hS : ThinNat S) (hT : ThinNat T) : ThinNat (S ∪ T) := fun m hm ↦ by
  filter_upwards [hS (2 * m) (by omega), hT (2 * m) (by omega)] with N h₁ h₂
  have h : ((S ∪ T) ∩ Set.Iio N).ncard ≤ (S ∩ Set.Iio N).ncard + (T ∩ Set.Iio N).ncard := by
    rw [Set.union_inter_distrib_right]
    exact Set.ncard_union_le _ _
  have := Nat.mul_le_mul_left (2 * m) h
  nlinarith

/- A finite set of natural numbers has density zero. -/
theorem of_finite {S : Set ℕ} (hS : S.Finite) : ThinNat S := fun m _ ↦ by
  filter_upwards [eventually_ge_atTop (m * S.ncard)] with N hN
  exact (Nat.mul_le_mul_left m (Set.ncard_le_ncard Set.inter_subset_left hS)).trans hN

/- A finite union of sets of density zero has density zero. -/
theorem iUnion {s : ℕ} {S : Fin s → Set ℕ} (h : ∀ j, ThinNat (S j)) : ThinNat (⋃ j, S j) := by
  induction s with
  | zero => exact (of_finite Set.finite_empty).mono (by simp)
  | succ s ih =>
    have e : (⋃ j, S j) = S 0 ∪ ⋃ j : Fin s, S j.succ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨j, hj⟩
        cases j using Fin.cases with
        | zero => exact .inl hj
        | succ j => exact .inr ⟨j, hj⟩
      · rintro (hx | ⟨j, hj⟩)
        · exact ⟨0, hx⟩
        · exact ⟨j.succ, hj⟩
    rw [e]
    exact (h 0).union (ih fun j ↦ h j.succ)

/- A set of density zero misses infinitely many natural numbers. -/
theorem infinite_compl {S : Set ℕ} (hS : ThinNat S) : Sᶜ.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hS 2 two_pos)
  obtain ⟨N, hN⟩ : ∃ N, N = N₀ + 2 * M + 3 := ⟨_, rfl⟩
  have h1 := hN₀ N (by omega)
  have hsub : Set.Ico (M + 1) N ⊆ S ∩ Set.Iio N := fun x hx ↦ by
    refine ⟨?_, hx.2⟩
    by_contra hxS
    have := hM hxS
    simp only [Set.mem_Ico] at hx
    omega
  have h2 := Set.ncard_le_ncard hsub ((Set.finite_Iio N).inter_of_right _)
  rw [Set.ncard_eq_toFinset_card' (Set.Ico (M + 1) N), Set.toFinset_Ico, Nat.card_Ico] at h2
  omega

/- A set with at most `k` elements in every window of length `L` far enough out, for every `L`,
has density zero. -/
theorem of_window {S : Set ℕ} (k : ℕ)
    (h : ∀ L : ℕ, 0 < L → ∃ N₀ : ℕ, ∀ a : ℕ, N₀ ≤ a → (S ∩ Set.Ico a (a + L)).ncard ≤ k) :
    ThinNat S := by
  intro m hm
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * m * (k + 1) := ⟨_, rfl⟩
  have hLpos : 0 < L := hL ▸ Nat.mul_pos (Nat.mul_pos two_pos hm) k.succ_pos
  obtain ⟨N₀, hN₀⟩ := h L hLpos
  have hJ (J : ℕ) : (S ∩ Set.Iio (N₀ + J * L)).ncard ≤ N₀ + J * k := by
    induction J with
    | zero =>
      simp only [zero_mul, add_zero]
      calc (S ∩ Set.Iio N₀).ncard ≤ (Set.Iio N₀).ncard :=
            Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio N₀)
        _ = N₀ := Set.ncard_Iio_nat N₀
    | succ J ih =>
      have hsub : S ∩ Set.Iio (N₀ + (J + 1) * L) ⊆
          (S ∩ Set.Iio (N₀ + J * L)) ∪ (S ∩ Set.Ico (N₀ + J * L) (N₀ + J * L + L)) := by
        rintro x ⟨hxS, hx⟩
        by_cases hlt : x < N₀ + J * L
        · exact .inl ⟨hxS, hlt⟩
        · refine .inr ⟨hxS, not_lt.mp hlt, ?_⟩
          simp only [Set.mem_Iio] at hx
          linarith
      calc (S ∩ Set.Iio (N₀ + (J + 1) * L)).ncard
          ≤ ((S ∩ Set.Iio (N₀ + J * L)) ∪ (S ∩ Set.Ico (N₀ + J * L) (N₀ + J * L + L))).ncard :=
            Set.ncard_le_ncard hsub (((Set.finite_Iio _).inter_of_right _).union
              ((Set.finite_Ico _ _).inter_of_right _))
        _ ≤ (S ∩ Set.Iio (N₀ + J * L)).ncard +
            (S ∩ Set.Ico (N₀ + J * L) (N₀ + J * L + L)).ncard := Set.ncard_union_le _ _
        _ ≤ (N₀ + J * k) + k := Nat.add_le_add ih (hN₀ _ (Nat.le_add_right _ _))
        _ = N₀ + (J + 1) * k := by ring
  filter_upwards [eventually_ge_atTop (2 * m * (N₀ + k))] with N hN
  have hlt : N < N₀ + (N / L + 1) * L := by
    have h1 := Nat.div_add_mod N L
    have h2 := Nat.mod_lt N hLpos
    nlinarith
  have hsub : S ∩ Set.Iio N ⊆ S ∩ Set.Iio (N₀ + (N / L + 1) * L) :=
    Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hlt.le)
  have h1 := Set.ncard_le_ncard hsub ((Set.finite_Iio _).inter_of_right _)
  have h2 := hJ (N / L + 1)
  have h3 : 2 * m * (k + 1) * (N / L) ≤ N := by
    rw [← hL]
    exact Nat.mul_div_le N L
  calc m * (S ∩ Set.Iio N).ncard ≤ m * (N₀ + (N / L + 1) * k) :=
        Nat.mul_le_mul_left m (h1.trans h2)
    _ ≤ N := by nlinarith [Nat.zero_le (m * (N / L))]

end ThinNat

private lemma clear_rat_coefficients (a : Polynomial ℚ) : ∃ (d : ℤ) (a₁ : Polynomial ℤ), d ≠ 0 ∧
    a₁.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * a := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, p₁, hd₁, e₁⟩ := hp
    obtain ⟨d₂, q₁, hd₂, e₂⟩ := hq
    refine ⟨d₁ * d₂, Polynomial.C d₂ * p₁ + Polynomial.C d₁ * q₁, mul_ne_zero hd₁ hd₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, e₁, e₂]
    simp only [eq_intCast, Int.cast_mul, Polynomial.C_mul]
    ring
  | monomial n q =>
    refine ⟨q.den, Polynomial.monomial n q.num, by exact_mod_cast q.den_nz, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_comm]
    exact (Rat.mul_den_eq_num q).symm

/- **Clearing denominators.** Some nonzero integer multiple of a polynomial over `ℚ[t]` has
coefficients in `ℤ[t]`. -/
theorem exists_int_multiple (P : Polynomial (Polynomial ℚ)) :
    ∃ (d : ℤ) (P₁ : Polynomial (Polynomial ℤ)), d ≠ 0 ∧
      P₁.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
        Polynomial.C (Polynomial.C (d : ℚ)) * P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, p₁, hd₁, e₁⟩ := hp
    obtain ⟨d₂, q₁, hd₂, e₂⟩ := hq
    refine ⟨d₁ * d₂, Polynomial.C (Polynomial.C d₂) * p₁ + Polynomial.C (Polynomial.C d₁) * q₁,
      mul_ne_zero hd₁ hd₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, e₁, e₂]
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul,
      Polynomial.C_mul]
    ring
  | monomial n a =>
    obtain ⟨d, a₁, hd, e⟩ := clear_rat_coefficients a
    refine ⟨d, Polynomial.monomial n a₁, hd, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    exact congrArg (Polynomial.monomial n) e

/- **Irreducibility of the integral model** (Gauss's lemma over `ℚ[t] ⊆ ℚ(t)`). If `P₁` over
`ℤ[t]` of positive degree is irreducible over `ℚ[t]`, so is its integral normalization: up to the
leading coefficient `a`, it is `P₁` with roots scaled by `a`, and a factorization of it would give
one of `P₁` over `ℚ(t)`, hence over `ℚ[t]`. -/
theorem irreducible_map_integralNormalization (P₁ : Polynomial (Polynomial ℤ))
    (hdeg : 0 < P₁.natDegree)
    (hirr : Irreducible (P₁.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))) :
    Irreducible (P₁.integralNormalization.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
  classical
  have hinj : Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
  have hP₁0 : P₁ ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hlc : Polynomial.mapRingHom (Int.castRingHom ℚ) P₁.leadingCoeff ≠ 0 := by
    rw [map_ne_zero_iff _ hinj]; exact Polynomial.leadingCoeff_ne_zero.mpr hP₁0
  rw [← Polynomial.integralNormalization_map _ _ hlc]
  obtain ⟨p, hp⟩ : ∃ p, p = P₁.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := ⟨_, rfl⟩
  rw [← hp]
  rw [← hp] at hirr
  have hpdeg : p.natDegree = P₁.natDegree := by
    rw [hp]; exact Polynomial.natDegree_map_eq_of_injective hinj _
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hpdeg; omega
  have hmon : p.integralNormalization.Monic := Polynomial.monic_integralNormalization hp0
  rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := FractionRing (Polynomial ℚ))]
  have hprim : p.IsPrimitive := hirr.isPrimitive (by omega)
  have hirrK := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (Polynomial ℚ))).mp hirr
  have hlcK : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p.leadingCoeff ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  rw [← Polynomial.integralNormalization_map _ _ hlcK]
  obtain ⟨f, hf⟩ : ∃ f, f = p.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) :=
    ⟨_, rfl⟩
  rw [← hf]
  rw [← hf] at hirrK
  have hf0 : f ≠ 0 := hirrK.ne_zero
  have ha : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have key : f.integralNormalization = f.scaleRoots f.leadingCoeff * C f.leadingCoeff⁻¹ := by
    rw [← Polynomial.integralNormalization_mul_C_leadingCoeff, mul_assoc, ← C_mul,
      mul_inv_cancel₀ ha, C_1, mul_one]
  rw [key, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha)))]
  refine ⟨fun hu ↦ hirrK.not_isUnit ?_, fun G H hGH ↦ ?_⟩
  · rw [Polynomial.isUnit_iff_degree_eq_zero] at hu ⊢
    rwa [Polynomial.degree_scaleRoots] at hu
  · have hback : f = (f.scaleRoots f.leadingCoeff).scaleRoots f.leadingCoeff⁻¹ := by
      rw [← Polynomial.scaleRoots_mul, mul_inv_cancel₀ ha, Polynomial.scaleRoots_one]
    rw [hGH, Polynomial.mul_scaleRoots_of_noZeroDivisors] at hback
    rcases hirrK.isUnit_or_isUnit hback with h | h
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero] at h ⊢
      rwa [Polynomial.degree_scaleRoots] at h
    · right
      rw [Polynomial.isUnit_iff_degree_eq_zero] at h ⊢
      rwa [Polynomial.degree_scaleRoots] at h

/- **Factors of specializations of the integral model.** If `P₁` over `ℤ[t]` is a nonzero integer
multiple of `P` and its leading coefficient does not vanish at `c`, a nontrivial factorization of
`P` specialized at `c` over `ℚ` gives a monic integer factor of the integral normalization of `P₁`
specialized at `c`, of degree strictly between `0` and its degree: specialization commutes with
integral normalization, which scales the roots of both factors by the leading coefficient, and a
monic rational factor of a monic integer polynomial is integral (Gauss's lemma over `ℤ`). -/
theorem exists_monic_factor_of_not_irreducible {P : Polynomial (Polynomial ℚ)}
    (hdeg : 0 < P.natDegree) {d : ℤ} (hd : d ≠ 0) {P₁ : Polynomial (Polynomial ℤ)}
    (hP₁ : P₁.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      Polynomial.C (Polynomial.C (d : ℚ)) * P) {c : ℕ}
    (hc : P₁.leadingCoeff.eval (c : ℤ) ≠ 0)
    (hred : ¬ Irreducible (P.map (Polynomial.evalRingHom (c : ℚ)))) :
    ∃ F : Polynomial ℤ, F.Monic ∧ 0 < F.natDegree ∧
      F.natDegree < P₁.integralNormalization.natDegree ∧
      F ∣ P₁.integralNormalization.map (Polynomial.evalRingHom (c : ℤ)) := by
  classical
  have hinj : Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
  have hd' : Polynomial.C (d : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hd)
  have hdeg₁ : P₁.natDegree = P.natDegree := by
    have h := congrArg Polynomial.natDegree hP₁
    rwa [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_C_mul hd'] at h
  obtain ⟨q, hq⟩ : ∃ q, q = P₁.map (Polynomial.evalRingHom (c : ℤ)) := ⟨_, rfl⟩
  have hqdeg : q.natDegree = P₁.natDegree := by
    rw [hq]; exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hc
  have hQ : P₁.integralNormalization.map (Polynomial.evalRingHom (c : ℤ)) =
      q.integralNormalization := by
    rw [hq]; exact (Polynomial.integralNormalization_map _ P₁ hc).symm
  rw [hQ, Polynomial.natDegree_integralNormalization]
  have e : (Polynomial.evalRingHom (c : ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      (Int.castRingHom ℚ).comp (Polynomial.evalRingHom (c : ℤ)) :=
    RingHom.ext fun r ↦ Polynomial.eval_natCast_map (Int.castRingHom ℚ) r c
  obtain ⟨p, hp⟩ : ∃ p, p = P.map (Polynomial.evalRingHom (c : ℚ)) := ⟨_, rfl⟩
  rw [← hp] at hred
  have hqQ : q.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * p := by
    have h := congrArg (Polynomial.map (Polynomial.evalRingHom (c : ℚ))) hP₁
    rw [Polynomial.map_map, e, ← Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C] at h
    rw [hq, h, hp]
    simp
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hqdeg; omega
  have hpdeg : p.natDegree = P.natDegree := by
    have h := congrArg Polynomial.natDegree hqQ
    rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
      Polynomial.natDegree_C_mul (by exact_mod_cast hd), hqdeg, hdeg₁] at h
    exact h.symm
  have hnu : ¬ IsUnit p := Polynomial.not_isUnit_of_natDegree_pos p (by omega)
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hpdeg; omega
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨A, B, hAB, hA, hB⟩ := hred hnu
  have hA0 : A ≠ 0 := fun h ↦ hp0 (by rw [hAB, h, zero_mul])
  have hB0 : B ≠ 0 := fun h ↦ hp0 (by rw [hAB, h, mul_zero])
  have hAd : 0 < A.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hA0 hA)
  have hBd : 0 < B.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hB0 hB)
  have hsum : p.natDegree = A.natDegree + B.natDegree := by
    rw [hAB, Polynomial.natDegree_mul hA0 hB0]
  obtain ⟨s, hs⟩ : ∃ s, s = (q.map (Int.castRingHom ℚ)).leadingCoeff := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by
    rw [hs, Polynomial.leadingCoeff_ne_zero]
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr hq0
  have hscale : (q.map (Int.castRingHom ℚ)).integralNormalization * Polynomial.C s =
      (Polynomial.C (d : ℚ) * A).scaleRoots s * B.scaleRoots s := by
    rw [hs, Polynomial.integralNormalization_mul_C_leadingCoeff, hqQ, hAB, ← mul_assoc,
      Polynomial.mul_scaleRoots_of_noZeroDivisors]
  have hBdvd : B.scaleRoots s ∣ (q.map (Int.castRingHom ℚ)).integralNormalization := by
    have h : B.scaleRoots s ∣
        (q.map (Int.castRingHom ℚ)).integralNormalization * Polynomial.C s :=
      ⟨(Polynomial.C (d : ℚ) * A).scaleRoots s, by rw [hscale, mul_comm]⟩
    exact (IsUnit.dvd_mul_right (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs0))).mp h
  have hlcB : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
  obtain ⟨B', hB'⟩ : ∃ B', B' = B.scaleRoots s * Polynomial.C B.leadingCoeff⁻¹ := ⟨_, rfl⟩
  have hmapN : (q.integralNormalization).map (Int.castRingHom ℚ) =
      (q.map (Int.castRingHom ℚ)).integralNormalization :=
    (Polynomial.integralNormalization_map _ q (by
      simpa using Polynomial.leadingCoeff_ne_zero.mpr hq0)).symm
  have hB'B : B' ∣ B.scaleRoots s := ⟨Polynomial.C B.leadingCoeff, by
    rw [hB', mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlcB, Polynomial.C_1, mul_one]⟩
  have hB'dvd : B' ∣ (q.integralNormalization).map (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq, hmapN]
    exact hB'B.trans hBdvd
  have hB'lc : B'.leadingCoeff = 1 := by
    rw [hB', Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_scaleRoots, mul_inv_cancel₀ hlcB]
  have hB'deg : B'.natDegree = B.natDegree := by
    rw [hB', Polynomial.natDegree_mul_C (inv_ne_zero hlcB), Polynomial.natDegree_scaleRoots]
  obtain ⟨F, hF⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ
    (Polynomial.monic_integralNormalization hq0) hB'dvd
  rw [hB'lc, Polynomial.C_1, mul_one, algebraMap_int_eq] at hF
  have hFdeg : F.natDegree = B.natDegree := by
    rw [← hB'deg, ← hF, Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
  have hFm : F.Monic := by
    have h1 : (F.map (Int.castRingHom ℚ)).leadingCoeff = 1 := by rw [hF, hB'lc]
    rw [Polynomial.leadingCoeff_map_of_injective (Int.castRingHom ℚ).injective_int] at h1
    simp only [eq_intCast] at h1
    have h2 : F.leadingCoeff = 1 := by exact_mod_cast h1
    exact h2
  refine ⟨F, hFm, by omega, by omega, ?_⟩
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int hFm, hF,
    ← algebraMap_int_eq]
  exact hB'dvd

/- **Normalization to a monic integral equation.** For an irreducible `P` of positive degree in
`X` over `ℚ[t]` there are a monic `P*` over `ℤ[t]` of the same positive degree, irreducible over
`ℚ[t]`, and a finite set `E` of natural numbers such that for `c ∉ E`, if the specialization of `P`
at `c` is not irreducible over `ℚ`, then that of `P*` has a monic integer factor of degree strictly
between `0` and its degree. Clear denominators by an integer, then substitute `X ↦ X / aₙ` and
multiply by `aₙ ^ (n - 1)` for the leading coefficient `aₙ`, and exclude the zeros of `aₙ`; a
monic rational factor of a monic integer polynomial has integer coefficients (Gauss). -/
theorem exists_monic_integral_model (P : Polynomial (Polynomial ℚ)) (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) :
    ∃ (Q : Polynomial (Polynomial ℤ)) (E : Set ℕ), E.Finite ∧ Q.Monic ∧ 0 < Q.natDegree ∧
      Irreducible (Q.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) ∧
      ∀ c : ℕ, c ∉ E → ¬ Irreducible (P.map (Polynomial.evalRingHom (c : ℚ))) →
        ∃ F : Polynomial ℤ, F.Monic ∧ 0 < F.natDegree ∧ F.natDegree < Q.natDegree ∧
          F ∣ Q.map (Polynomial.evalRingHom (c : ℤ)) := by
  obtain ⟨d, P₁, hd, hP₁⟩ := exists_int_multiple P
  have hinj : Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
  have hd' : Polynomial.C (d : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hd)
  have hdeg₁ : P₁.natDegree = P.natDegree := by
    have h := congrArg Polynomial.natDegree hP₁
    rwa [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_C_mul hd'] at h
  have hP₁0 : P₁ ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hdeg₁
    omega
  have hirr₁ : Irreducible (P₁.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
    rw [hP₁]
    exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (by exact_mod_cast hd))))).mpr hP
  refine ⟨P₁.integralNormalization, {c : ℕ | P₁.leadingCoeff.eval (c : ℤ) = 0}, ?_,
    Polynomial.monic_integralNormalization hP₁0, ?_,
    irreducible_map_integralNormalization P₁ (by omega) hirr₁,
    fun c hc hred ↦ exists_monic_factor_of_not_irreducible hdeg hd hP₁ hc hred⟩
  · exact (Polynomial.finite_setOfPred_isRoot (Polynomial.leadingCoeff_ne_zero.mpr hP₁0)).preimage
      Nat.cast_injective.injOn
  · rw [Polynomial.natDegree_integralNormalization]
    omega

/- **The universal resolvent of a monic integral equation** (symmetric functions). For a monic
`Q` over `ℤ[t]`, irreducible over `ℚ[t]`, there is a monic `R` over `ℤ[t]` without roots in `ℚ[t]`
such that, whenever the specialization of `Q` at `c` has a monic integer factor of degree strictly
between `0` and its degree, the specialization of `R` at `c` has an integer root: `R` is the product
over `0 < d < n` of `∏_{|S| = d} (Y - ∑ₖ λᵏ eₖ(z_S))` for the roots `z` of `Q` and a suitable
integer `λ` (see `exists_monic_resolvent`). -/
theorem exists_resolvent_of_monic (Q : Polynomial (Polynomial ℤ)) (hQ : Q.Monic)
    (hirr : Irreducible (Q.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))) :
    ∃ R : Polynomial (Polynomial ℤ), R.Monic ∧
      (∀ e : Polynomial ℚ, ¬ (R.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsRoot e) ∧
      ∀ c : ℕ, (∃ F : Polynomial ℤ, F.Monic ∧ 0 < F.natDegree ∧ F.natDegree < Q.natDegree ∧
          F ∣ Q.map (Polynomial.evalRingHom (c : ℤ))) →
        ∃ y : ℤ, (R.map (Polynomial.evalRingHom (c : ℤ))).IsRoot y := by
  classical
  obtain ⟨lam, hlam⟩ := exists_lambda_no_root Q hQ hirr
  refine ⟨∏ d ∈ Finset.Ioo 0 Q.natDegree, resolventOf Q.natDegree d lam Q,
    Polynomial.monic_prod_of_monic _ _ fun d _ ↦ resolventOf_monic _ _ _ _, ?_, ?_⟩
  · intro e he
    rw [Polynomial.map_prod, Polynomial.IsRoot, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at he
    obtain ⟨d, hd, h0⟩ := he
    rw [Finset.mem_Ioo] at hd
    exact hlam d hd.1 hd.2 e h0
  · rintro c ⟨F, hFm, hF0, hFn, hdvd⟩
    refine ⟨∑ k ∈ Finset.range F.natDegree, lam ^ k * F.coeff k, ?_⟩
    rw [Polynomial.map_prod, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    refine ⟨F.natDegree, Finset.mem_Ioo.mpr ⟨hF0, hFn⟩, ?_⟩
    rw [resolventOf_map]
    have hfm : (Q.map (Polynomial.evalRingHom (c : ℤ))).Monic := hQ.map _
    have hfn : (Q.map (Polynomial.evalRingHom (c : ℤ))).natDegree = Q.natDegree :=
      hQ.natDegree_map _
    have hroot := resolventOf_isRoot_of_dvd (K := ℚ) (n := Q.natDegree) (d := F.natDegree) lam
      (f := (Q.map (Polynomial.evalRingHom (c : ℤ))).map (Int.castRingHom ℚ))
      (F := F.map (Int.castRingHom ℚ)) (hfm.map _) (by rw [hfm.natDegree_map, hfn])
      (hFm.map _) (hFm.natDegree_map _) (Polynomial.map_dvd _ hdvd)
    rw [← resolventOf_map, Polynomial.IsRoot, Polynomial.eval_map] at hroot
    have hsum : (∑ k ∈ Finset.range F.natDegree,
        (lam : ℚ) ^ k * (F.map (Int.castRingHom ℚ)).coeff k) =
        Int.castRingHom ℚ (∑ k ∈ Finset.range F.natDegree, lam ^ k * F.coeff k) := by
      simp [Polynomial.coeff_map]
    rw [hsum, Polynomial.eval₂_at_apply] at hroot
    simp only [eq_intCast, Int.cast_eq_zero] at hroot
    exact hroot

/- **A universal resolvent** (symmetric functions). For an irreducible `P` of positive degree in
`X` there are a monic polynomial `R` over `ℤ[t]` without roots in `ℚ[t]` and a finite set `E` of
natural numbers such that, for `c ∉ E`, if the specialization of `P` at `c` is not irreducible then
`R` specialized at `c` has an integer root.

Normalize `P` to a monic `P*` over `ℤ[t]` (clear denominators, then `X ↦ X / aₙ`), with roots
`z₁, …, zₙ`, and exclude the zeros of the leading coefficient `aₙ`. For `0 < d < n` and an integer
`λ`, the polynomial `∏_{|S| = d} (Y - ∑ₖ λᵏ eₖ(z_S))` is symmetric in the roots, so it is a
universal polynomial in the coefficients of `P*`, with coefficients in `ℤ[t]`; its specialization
at `c` is the same construction for `P*(c, X)`. A monic factor of degree `d` of `P*(c, X)` over
`ℚ` has integer coefficients (Gauss), and `∑ₖ λᵏ` of them is an integer root. Since `P*` is
irreducible over `ℚ(t)`, for each `S` some `eₖ(z_S)` is not in `ℚ(t)`, so for all but finitely
many `λ` no root `∑ₖ λᵏ eₖ(z_S)` is in `ℚ(t)`; `R` is the product over `d` for such a `λ`. -/
theorem exists_monic_resolvent (P : Polynomial (Polynomial ℚ)) (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) :
    ∃ (R : Polynomial (Polynomial ℤ)) (E : Set ℕ), E.Finite ∧ R.Monic ∧
      (∀ e : Polynomial ℚ, ¬ (R.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsRoot e) ∧
      ∀ c : ℕ, c ∉ E → ¬ Irreducible (P.map (Polynomial.evalRingHom (c : ℚ))) →
        ∃ y : ℤ, (R.map (Polynomial.evalRingHom (c : ℤ))).IsRoot y := by
  obtain ⟨Q, E, hE, hQm, -, hQirr, hQ⟩ := exists_monic_integral_model P hP hdeg
  obtain ⟨R, hRm, hroot, hR⟩ := exists_resolvent_of_monic Q hQm hQirr
  exact ⟨R, E, hE, hRm, hroot, fun c hc hirr ↦ hR c (hQ c hc hirr)⟩

/- **Gauss's lemma for `ℤ[t] ⊆ ℚ[t]`.** A monic polynomial over `ℤ[t]` irreducible over `ℤ[t]`
stays irreducible over `ℚ[t]`: it is irreducible over the common fraction field `ℚ(t)`, `ℤ[t]`
being integrally closed, and a monic polynomial over `ℚ[t]` irreducible over `ℚ(t)` is irreducible
over `ℚ[t]`. -/
theorem irreducible_map_of_monic_of_irreducible (G : Polynomial (Polynomial ℤ)) (hG : G.Monic)
    (hirr : Irreducible G) :
    Irreducible (G.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
  classical
  let K := FractionRing (Polynomial ℚ)
  let ψ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hψ : Function.Injective ψ :=
    Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
  let φ : Polynomial ℤ →+* K := (algebraMap (Polynomial ℚ) K).comp ψ
  let : Algebra (Polynomial ℤ) K := φ.toAlgebra
  have hφ : Function.Injective φ := (IsFractionRing.injective (Polynomial ℚ) K).comp hψ
  have : FaithfulSMul (Polynomial ℤ) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  have hclear (a : Polynomial ℚ) : ∃ (N : ℤ) (b : Polynomial ℤ), N ≠ 0 ∧
      ψ b = Polynomial.C (N : ℚ) * a := clear_rat_coefficients a
  have : IsFractionRing (Polynomial ℤ) K := IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) z
    obtain ⟨N, a', hN, ha'⟩ := hclear a
    obtain ⟨M, b', hM, hb'⟩ := hclear b
    refine ⟨Polynomial.C M * a', Polynomial.C N * b', ?_⟩
    have hb0 : algebraMap (Polynomial ℚ) K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hN0 : algebraMap (Polynomial ℚ) K (Polynomial.C (N : ℚ)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) K), Polynomial.C_eq_zero]
      exact_mod_cast hN
    have hM0 : algebraMap (Polynomial ℚ) K (Polynomial.C (M : ℚ)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) K), Polynomial.C_eq_zero]
      exact_mod_cast hM
    have e1 : algebraMap (Polynomial ℤ) K (Polynomial.C M * a') =
        algebraMap (Polynomial ℚ) K (Polynomial.C (M : ℚ)) *
          (algebraMap (Polynomial ℚ) K (Polynomial.C (N : ℚ)) * algebraMap (Polynomial ℚ) K a) := by
      change φ _ = _
      simp only [φ, RingHom.comp_apply, map_mul, ha']
      congr 2
      simp [ψ]
    have e2 : algebraMap (Polynomial ℤ) K (Polynomial.C N * b') =
        algebraMap (Polynomial ℚ) K (Polynomial.C (N : ℚ)) *
          (algebraMap (Polynomial ℚ) K (Polynomial.C (M : ℚ)) * algebraMap (Polynomial ℚ) K b) := by
      change φ _ = _
      simp only [φ, RingHom.comp_apply, map_mul, hb']
      congr 2
      simp [ψ]
    rw [e1, e2]
    field_simp
  have h1 : Irreducible (G.map (algebraMap (Polynomial ℤ) K)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := K) hG).mp hirr
  have h2 : G.map (algebraMap (Polynomial ℤ) K) =
      (G.map ψ).map (algebraMap (Polynomial ℚ) K) := by
    rw [Polynomial.map_map]
    rfl
  rw [h2] at h1
  exact Polynomial.Monic.irreducible_of_irreducible_map (algebraMap (Polynomial ℚ) K) (G.map ψ)
    (hG.map ψ) h1

/- Factor a monic polynomial over `ℤ[t]` by strong induction on its degree. The monic
irreducible factors remain irreducible over `ℚ[t]` by Gauss’s lemma. A linear factor would
give a polynomial root, which the choice of the resolvent excludes. -/
theorem exists_irreducible_factors (R : Polynomial (Polynomial ℤ)) (hR : R.Monic)
    (hroot : ∀ e : Polynomial ℚ, ¬ (R.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsRoot e) :
    ∃ (s : ℕ) (G : Fin s → Polynomial (Polynomial ℤ)), (∀ j, (G j).Monic ∧ 2 ≤ (G j).natDegree ∧
      Irreducible ((G j).map (Polynomial.mapRingHom (Int.castRingHom ℚ)))) ∧ R = ∏ j, G j := by
  induction h : R.natDegree using Nat.strong_induction_on generalizing R with
  | _ d ih =>
  by_cases hu : IsUnit R
  · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact (Polynomial.Monic.isUnit_iff hR).mp hu
  by_cases hirr : Irreducible R
  · refine ⟨1, fun _ ↦ R, fun _ ↦ ⟨hR, ?_, irreducible_map_of_monic_of_irreducible R hR hirr⟩,
      by simp⟩
    by_contra hlt
    push Not at hlt
    interval_cases hd : R.natDegree
    · exact hu ((Polynomial.Monic.isUnit_iff hR).mpr
        (hR.natDegree_eq_zero.mp hd))
    · have h1 : R = Polynomial.X + Polynomial.C (R.coeff 0) := hR.eq_X_add_C hd
      apply hroot (-(Polynomial.map (Int.castRingHom ℚ) (R.coeff 0)))
      rw [h1]
      simp
  · obtain ⟨A, B, hAB, hA, hB⟩ : ∃ A B, R = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
      by_contra! hno
      exact hirr ⟨hu, fun a b hab ↦ by
        by_contra! hab'
        exact hab'.2 (hno a b hab hab'.1)⟩
    have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hAB, hR.leadingCoeff]
    have huA : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
    let A₁ := A * Polynomial.C (↑huA.unit⁻¹ : Polynomial ℤ)
    let B₁ := B * Polynomial.C A.leadingCoeff
    have hAB₁ : R = A₁ * B₁ := by
      rw [hAB]
      simp only [A₁, B₁]
      calc A * B = A * B * Polynomial.C ((↑huA.unit⁻¹ : Polynomial ℤ) * A.leadingCoeff) := by
            rw [show (↑huA.unit⁻¹ : Polynomial ℤ) * A.leadingCoeff = 1 from huA.val_inv_mul,
              Polynomial.C_1, mul_one]
        _ = _ := by rw [Polynomial.C_mul]; ring
    have hA₁m : A₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact huA.mul_val_inv
    have hB₁m : B₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, mul_comm]
      exact hlc
    have hdegA : A₁.natDegree = A.natDegree :=
      Polynomial.natDegree_mul_C (Units.ne_zero _)
    have hdegB : B₁.natDegree = B.natDegree :=
      Polynomial.natDegree_mul_C huA.ne_zero
    have hA0 : A.natDegree ≠ 0 := by
      intro h0
      apply hA
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have : A.coeff 0 = A.leadingCoeff := by
        rw [Polynomial.leadingCoeff, h0]
      rw [this]
      exact Polynomial.isUnit_C.mpr huA
    have huB : IsUnit B.leadingCoeff := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hlc)
    have hB0 : B.natDegree ≠ 0 := by
      intro h0
      apply hB
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have : B.coeff 0 = B.leadingCoeff := by
        rw [Polynomial.leadingCoeff, h0]
      rw [this]
      exact Polynomial.isUnit_C.mpr huB
    have hsum : R.natDegree = A₁.natDegree + B₁.natDegree := by
      rw [hAB₁, Polynomial.natDegree_mul hA₁m.ne_zero hB₁m.ne_zero]
    have hrootA : ∀ e : Polynomial ℚ,
        ¬ (A₁.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsRoot e := by
      intro e he
      apply hroot e
      rw [hAB₁, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at he
      rw [he, zero_mul]
    have hrootB : ∀ e : Polynomial ℚ,
        ¬ (B₁.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsRoot e := by
      intro e he
      apply hroot e
      rw [hAB₁, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at he
      rw [he, mul_zero]
    obtain ⟨s₁, G₁, hG₁, hp₁⟩ := ih A₁.natDegree (by omega) A₁ hA₁m hrootA rfl
    obtain ⟨s₂, G₂, hG₂, hp₂⟩ := ih B₁.natDegree (by omega) B₁ hB₁m hrootB rfl
    refine ⟨s₁ + s₂, Fin.append G₁ G₂, fun j ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · rw [Fin.append_left]
        exact hG₁ i
      · rw [Fin.append_right]
        exact hG₂ i
    · rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [← hp₁, ← hp₂, hAB₁]

/- Discard the zeros of the leading coefficient in the integral model. A proper factor
after specialization gives an integer root of the specialized monic resolvent, hence a
root of one of its finitely many irreducible factors. -/
theorem exists_integer_resolvents (P : Polynomial (Polynomial ℚ)) (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) :
    ∃ (s : ℕ) (G : Fin s → Polynomial (Polynomial ℤ)) (E : Set ℕ), E.Finite ∧
      (∀ j, (G j).Monic ∧ 2 ≤ (G j).natDegree ∧
        Irreducible ((G j).map (Polynomial.mapRingHom (Int.castRingHom ℚ)))) ∧
      ∀ c : ℕ, c ∉ E → ¬ Irreducible (P.map (Polynomial.evalRingHom (c : ℚ))) →
        ∃ j, ∃ y : ℤ, ((G j).map (Polynomial.evalRingHom (c : ℤ))).IsRoot y := by
  obtain ⟨R, E, hE, hRm, hroot, hR⟩ := exists_monic_resolvent P hP hdeg
  obtain ⟨s, G, hG, hprod⟩ := exists_irreducible_factors R hRm hroot
  refine ⟨s, G, E, hE, hG, fun c hc hirr ↦ ?_⟩
  obtain ⟨y, hy⟩ := hR c hc hirr
  rw [hprod, Polynomial.IsRoot,
    show (∏ j, G j).map (Polynomial.evalRingHom (c : ℤ)) =
      ∏ j, (G j).map (Polynomial.evalRingHom (c : ℤ)) from
      map_prod (Polynomial.mapRingHom (Polynomial.evalRingHom (c : ℤ))) _ _,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hy
  obtain ⟨j, -, hj⟩ := hy
  exact ⟨j, y, hj⟩

/- On `(T, ∞)`, the function `f` has `k` successive derivatives `g 1, …, g k` (with `g 0 = f`),
the last of which tends to zero at infinity and does not vanish. -/
def DecayingDerivative (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ (k : ℕ) (g : ℕ → ℝ → ℝ), g 0 = f ∧
    (∀ i < k, ∀ t : ℝ, T < t → HasDerivAt (g i) (g (i + 1) t) t) ∧
    Tendsto (g k) atTop (nhds 0) ∧ ∀ t : ℝ, T < t → g k t ≠ 0

/- **Rolle's theorem, iterated.** If `h 0` vanishes at `k + 1` increasing points of `(T, ∞)` and
`h (i + 1)` is the derivative of `h i` there for `i < k`, then `h k` vanishes between the first
and the last point. -/
theorem exists_zero_of_iterated_deriv {T : ℝ} (k : ℕ) : ∀ (h : ℕ → ℝ → ℝ) (x : Fin (k + 1) → ℝ),
    StrictMono x → T < x 0 →
    (∀ i < k, ∀ t : ℝ, T < t → HasDerivAt (h i) (h (i + 1) t) t) →
    (∀ j, h 0 (x j) = 0) → ∃ ξ, x 0 ≤ ξ ∧ ξ ≤ x (Fin.last k) ∧ h k ξ = 0 := by
  induction k with
  | zero =>
    intro h x _ _ _ hz
    exact ⟨x 0, le_rfl, le_rfl, hz 0⟩
  | succ k ih =>
    intro h x hx hT hder hz
    have hstep (j : Fin (k + 1)) : ∃ c ∈ Set.Ioo (x j.castSucc) (x j.succ), h 1 c = 0 := by
      have hlt : x j.castSucc < x j.succ := hx Fin.castSucc_lt_succ
      have hTj : T < x j.castSucc := lt_of_lt_of_le hT (hx.monotone (Fin.zero_le _))
      refine exists_hasDerivAt_eq_zero hlt ?_ ((hz _).trans (hz _).symm) ?_
      · intro t ht
        exact (hder 0 (Nat.succ_pos k) t
          (lt_of_lt_of_le hTj ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact hder 0 (Nat.succ_pos k) t (hTj.trans ht.1)
    choose ξ hξ hξ0 using hstep
    have hmono : StrictMono ξ := by
      refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
      calc ξ j.castSucc < x j.castSucc.succ := (hξ j.castSucc).2
        _ = x j.succ.castSucc := by rw [Fin.succ_castSucc]
        _ < ξ j.succ := (hξ j.succ).1
    have h0 : x 0 < ξ 0 := by
      have := (hξ 0).1
      simpa using this
    obtain ⟨ζ, h1, h2, h3⟩ := ih (fun i ↦ h (i + 1)) ξ hmono (hT.trans h0)
      (fun i hi t ht ↦ hder (i + 1) (by omega) t ht) hξ0
    refine ⟨ζ, h0.le.trans h1, h2.trans ((hξ (Fin.last k)).2.le.trans (le_of_eq ?_)), h3⟩
    rw [Fin.succ_last]

/- **The divided difference as a derivative.** If `g 0` agrees at `k + 1` increasing points of
`(T, ∞)` with a polynomial `P` of degree at most `k`, and `g (i + 1)` is the derivative of `g i`
there for `i < k`, then `g k ξ = k! * P.coeff k` at some point `ξ` beyond the first one: Rolle's
theorem along the chain `g i - P⁽ⁱ⁾`. -/
theorem exists_eq_factorial_mul_coeff {T : ℝ} {k : ℕ} {g : ℕ → ℝ → ℝ}
    (hder : ∀ i < k, ∀ t : ℝ, T < t → HasDerivAt (g i) (g (i + 1) t) t)
    {x : Fin (k + 1) → ℝ} (hx : StrictMono x) (hT : T < x 0) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ k) (hPx : ∀ j, P.eval (x j) = g 0 (x j)) :
    ∃ ξ, x 0 ≤ ξ ∧ g k ξ = (k.factorial : ℝ) * P.coeff k := by
  obtain ⟨ξ, h1, -, h3⟩ := exists_zero_of_iterated_deriv k
    (fun i t ↦ g i t - (derivative^[i] P).eval t) x hx hT
    (fun i hi t ht ↦ by
      have := (hder i hi t ht).sub (Polynomial.hasDerivAt (derivative^[i] P) t)
      rwa [← Function.iterate_succ_apply' derivative] at this)
    (fun j ↦ by simp [hPx j])
  refine ⟨ξ, h1, ?_⟩
  have hdeg : (derivative^[k] P).natDegree = 0 := by
    have := Polynomial.natDegree_iterate_derivative P k
    omega
  simp only [sub_eq_zero] at h3
  rw [h3, Polynomial.eq_C_of_natDegree_eq_zero hdeg, eval_C, Polynomial.coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

open Matrix in
/- **Denominators of divided differences** (Cramer's rule). If a real polynomial `P` of degree
at most `k` takes integer values at `k + 1` increasing natural numbers in a window of length `L`,
then `W * P.coeff k` is an integer for a positive integer `W ≤ L ^ (k * (k + 1))`: the
coefficients of `P` solve the Vandermonde system of the nodes, an integer matrix with determinant
`W = ∏_{i < j} (x j - x i)`, a product of `k (k + 1) / 2` factors smaller than `L`. -/
theorem exists_int_mul_coeff_of_integer_values {k L : ℕ} {x : Fin (k + 1) → ℕ}
    (hx : StrictMono x) (hL : x (Fin.last k) < x 0 + L) {P : Polynomial ℝ} (hP : P.natDegree ≤ k)
    {y : Fin (k + 1) → ℤ} (hy : ∀ j, P.eval (x j : ℝ) = y j) :
    ∃ W : ℕ, 0 < W ∧ W ≤ L ^ (k * (k + 1)) ∧ ∃ z : ℤ, (W : ℝ) * P.coeff k = z := by
  classical
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.vandermonde (fun j ↦ (x j : ℤ)) with hM
  set c : Fin (k + 1) → ℝ := fun m ↦ P.coeff m with hc
  have hMc : ((Int.castRingHom ℝ).mapMatrix M) *ᵥ c = fun j ↦ (y j : ℝ) := by
    funext j
    rw [← hy j, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.mulVec, dotProduct, hM, hc, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.vandermonde_apply, eq_intCast, Int.cast_pow, Int.cast_natCast]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hadj : (Matrix.adjugate ((Int.castRingHom ℝ).mapMatrix M)) *ᵥ (fun j ↦ (y j : ℝ)) =
      ((Int.castRingHom ℝ).mapMatrix M).det • c := by
    rw [← hMc, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hk := congrFun hadj (Fin.last k)
  rw [← RingHom.map_adjugate, ← RingHom.map_det] at hk
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) := ⟨_, rfl⟩
  have hdet : M.det = (W : ℤ) := by
    rw [hM, Matrix.det_vandermonde, hW, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (hx.monotone (Finset.mem_Ioi.mp hj).le)]
  have hL1 : 1 ≤ L := by
    have := hx.monotone (Fin.zero_le (Fin.last k))
    omega
  refine ⟨W, ?_, ?_, ∑ j, M.adjugate (Fin.last k) j * y j, ?_⟩
  · rw [hW]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      Nat.sub_pos_of_lt (hx (Finset.mem_Ioi.mp hj))
  · rw [hW]
    calc ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) ≤ ∏ _i : Fin (k + 1), L ^ k := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          calc ∏ j ∈ Finset.Ioi i, (x j - x i) ≤ L ^ (Finset.Ioi i).card := by
                refine Finset.prod_le_pow_card _ _ _ fun j _ ↦ ?_
                have h1 := hx.monotone (Fin.le_last j)
                have h2 := hx.monotone (Fin.zero_le i)
                omega
            _ ≤ L ^ k := by
                refine Nat.pow_le_pow_right hL1 ?_
                rw [Fin.card_Ioi]
                omega
      _ = L ^ (k * (k + 1)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  · simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul, hc, hdet, eq_intCast, Int.cast_natCast, Fin.val_last] at hk
    push_cast
    linarith [hk]

/- **No `k + 1` integer values in a window far out** (divided differences). If `f = g 0` has, on
`(T, ∞)`, successive derivatives `g 1, …, g k`, the last tending to zero at infinity and without
zeros, then for every length `L`, far enough out, `f` does not take integer values at `k + 1`
increasing natural numbers in a window of length `L`.

Take `N₀ > T` with `|g k t| < k! / L ^ (k * (k + 1))` for `t ≥ N₀`. For integer values `y j` at the
`x j`, let `P` be the interpolation polynomial of degree at most `k`; Rolle's theorem along the
chain `g i - P⁽ⁱ⁾` (`exists_eq_factorial_mul_coeff`) gives `ξ ≥ x 0` with
`g k ξ = k! * P.coeff k`; by Cramer's rule (`exists_int_mul_coeff_of_integer_values`) a positive
integer `W ≤ L ^ (k * (k + 1))` times `P.coeff k` is an integer, of absolute value less than one,
hence zero, so `g k ξ = 0`, which is excluded. -/
theorem eventually_not_integer_values {f : ℝ → ℝ} {T : ℝ} {k : ℕ} {g : ℕ → ℝ → ℝ}
    (hg0 : g 0 = f) (hder : ∀ i < k, ∀ t : ℝ, T < t → HasDerivAt (g i) (g (i + 1) t) t)
    (hlim : Tendsto (g k) atTop (nhds 0)) (hne : ∀ t : ℝ, T < t → g k t ≠ 0) (L : ℕ) :
    ∃ N₀ : ℕ, ∀ x : Fin (k + 1) → ℕ, StrictMono x → N₀ ≤ x 0 → x (Fin.last k) < x 0 + L →
      ¬ ∀ j, ∃ y : ℤ, f (x j) = y := by
  classical
  have hε : (0 : ℝ) < (k.factorial : ℝ) / ((L ^ (k * (k + 1)) : ℕ) + 1) := by positivity
  obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp (hlim (Metric.ball_mem_nhds (0 : ℝ) hε))
  refine ⟨⌈max a T⌉₊ + 1, fun x hx hN hL hint ↦ ?_⟩
  choose y hy using hint
  have hTx : T < (x 0 : ℝ) := by
    have h1 : max a T ≤ (⌈max a T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max a T⌉₊ + 1 : ℕ) : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hN
    push_cast at h2
    linarith [le_max_right a T]
  have hax : a ≤ (x 0 : ℝ) := by
    have h1 : max a T ≤ (⌈max a T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max a T⌉₊ + 1 : ℕ) : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hN
    push_cast at h2
    linarith [le_max_left a T]
  have hinj : Set.InjOn (fun j ↦ (x j : ℝ)) (Finset.univ : Finset (Fin (k + 1))) :=
    fun i _ j _ h ↦ hx.injective (Nat.cast_injective h)
  let P := Lagrange.interpolate Finset.univ (fun j ↦ (x j : ℝ)) (fun j ↦ f (x j))
  have hPdeg : P.natDegree ≤ k := by
    have h := Lagrange.degree_interpolate_lt (fun j ↦ f (x j)) hinj
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact Polynomial.natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast h))
  have hPx (j : Fin (k + 1)) : P.eval (x j : ℝ) = f (x j) :=
    Lagrange.eval_interpolate_at_node (fun j ↦ f (x j)) hinj (Finset.mem_univ j)
  obtain ⟨ξ, hξ, hgξ⟩ := exists_eq_factorial_mul_coeff hder
    (x := fun j ↦ (x j : ℝ)) (Nat.strictMono_cast.comp hx) hTx hPdeg
    (fun j ↦ by rw [hPx j, hg0])
  obtain ⟨W, hW, hWL, z, hz⟩ := exists_int_mul_coeff_of_integer_values hx hL hPdeg
    (fun j ↦ (hPx j).trans (hy j))
  have hsmall : |g k ξ| < (k.factorial : ℝ) / ((L ^ (k * (k + 1)) : ℕ) + 1) := by
    have := ha ξ (hax.trans hξ)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hcoeff : |P.coeff k| < 1 / ((L ^ (k * (k + 1)) : ℕ) + 1) := by
    rw [hgξ, abs_mul, abs_of_pos hfac] at hsmall
    rw [lt_div_iff₀ (by positivity)] at hsmall ⊢
    nlinarith
  have hz0 : z = 0 := by
    have h1 : |(z : ℝ)| < 1 := by
      rw [← hz, abs_mul, abs_of_pos (by exact_mod_cast hW : (0 : ℝ) < W)]
      have hW' : (W : ℝ) ≤ (L ^ (k * (k + 1)) : ℕ) := by exact_mod_cast hWL
      have hpos : (0 : ℝ) < ((L ^ (k * (k + 1)) : ℕ) : ℝ) + 1 := by positivity
      rw [lt_div_iff₀ hpos] at hcoeff
      nlinarith [abs_nonneg (P.coeff k)]
    have h2 : |z| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp h2
  have hc0 : P.coeff k = 0 := by
    rw [hz0, Int.cast_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hW.ne')
  exact hne ξ (hTx.trans_le hξ) (by rw [hgξ, hc0, mul_zero])

/- **Integer values in windows.** Under the hypotheses of `eventually_not_integer_values`, for
every length `L`, far enough out, every window of length `L` contains at most `k` natural numbers
at which `f` takes an integer value. -/
theorem window_integer_values {f : ℝ → ℝ} {T : ℝ} {k : ℕ} {g : ℕ → ℝ → ℝ} (hg0 : g 0 = f)
    (hder : ∀ i < k, ∀ t : ℝ, T < t → HasDerivAt (g i) (g (i + 1) t) t)
    (hlim : Tendsto (g k) atTop (nhds 0)) (hne : ∀ t : ℝ, T < t → g k t ≠ 0)
    (L : ℕ) : ∃ N₀ : ℕ, ∀ a : ℕ, N₀ ≤ a →
      ({c : ℕ | ∃ y : ℤ, f c = y} ∩ Set.Ico a (a + L)).ncard ≤ k := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_not_integer_values hg0 hder hlim hne L
  refine ⟨N₀, fun a ha ↦ ?_⟩
  by_contra hcard
  have hfin : ({c : ℕ | ∃ y : ℤ, f c = y} ∩ Set.Ico a (a + L)).Finite :=
    (Set.finite_Ico a (a + L)).inter_of_right _
  have hk : k + 1 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hk
  have hmem (j : Fin (k + 1)) :
      t.orderEmbOfFin htc j ∈ {c : ℕ | ∃ y : ℤ, f c = y} ∩ Set.Ico a (a + L) :=
    hfin.mem_toFinset.mp (hts (t.orderEmbOfFin_mem htc j))
  refine hN₀ (t.orderEmbOfFin htc) (t.orderEmbOfFin htc).strictMono
    (ha.trans (hmem 0).2.1) ?_ fun j ↦ (hmem j).1
  exact lt_of_lt_of_le (hmem (Fin.last k)).2.2 (Nat.add_le_add_right (hmem 0).2.1 L)

/- **Integer values of a function with a decaying derivative are rare** (divided differences).
If `f` has, on `(T, ∞)`, a derivative of some order `k` tending to zero and without zeros, the
natural numbers at which `f` takes an integer value have density zero.

Far out every window of length `L` contains at most `k` of these numbers
(`window_integer_values`), and `L` is arbitrary. -/
theorem thinNat_integer_values {f : ℝ → ℝ} {T : ℝ} (hf : DecayingDerivative f T) :
    ThinNat {c : ℕ | ∃ y : ℤ, f c = y} := by
  obtain ⟨k, g, hg0, hder, hlim, hne⟩ := hf
  exact ThinNat.of_window k fun L _ ↦ window_integer_values hg0 hder hlim hne L

/- A real polynomial taking integer values at infinitely many natural numbers has rational
coefficients: it is the Lagrange interpolation of its values at `deg + 1` of them. -/
theorem exists_rat_of_infinite_integer_values {p : Polynomial ℝ}
    (hp : {c : ℕ | ∃ y : ℤ, p.eval (c : ℝ) = y}.Infinite) :
    ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℝ) = p := by
  classical
  obtain ⟨s, hs, hcard⟩ := hp.exists_subset_card_eq (p.natDegree + 1)
  choose! y hy using fun c (hc : c ∈ {c : ℕ | ∃ y : ℤ, p.eval (c : ℝ) = y}) ↦ hc
  have hinj : Set.InjOn (fun c : ℕ ↦ (c : ℚ)) s := fun a _ b _ h ↦ Nat.cast_injective h
  refine ⟨Lagrange.interpolate s (fun c : ℕ ↦ (c : ℚ)) (fun c ↦ (y c : ℚ)), ?_⟩
  have hq := Lagrange.degree_interpolate_lt (fun c ↦ (y c : ℚ)) hinj
  have ht : (s.image (fun c : ℕ ↦ (c : ℝ))).card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, hcard]
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (s.image (fun c : ℕ ↦ (c : ℝ)))
  · rw [ht]
    refine Polynomial.degree_map_le.trans_lt ?_
    rw [hcard] at hq
    exact hq
  · rw [ht]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    have h3 := Lagrange.eval_interpolate_at_node (fun c ↦ (y c : ℚ)) hinj hc
    rw [Polynomial.eval_natCast_map, h3, hy c (hs hc), map_intCast]

/- **Integer values of algebraic functions on a set of positive density.** If a monic
polynomial `G` over `ℤ[t]` has an integer root at the natural numbers of a set of positive upper
density, then it has a root in `ℚ[t]`: the integer roots are values of finitely many branches
(`exists_real_branches`); a branch with a decaying derivative takes integer values on a set of
density zero only (`thinNat_integer_values`), and a polynomial branch taking integer values at
infinitely many natural numbers has rational coefficients. -/
theorem exists_polynomial_root_of_not_thinNat (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic)
    (hnot : ¬ ThinNat {c : ℕ | ∃ y : ℤ, (G.map (Polynomial.evalRingHom (c : ℤ))).IsRoot y}) :
    ∃ h : Polynomial ℚ, (G.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsRoot h := by
  classical
  by_contra hno
  apply hnot
  obtain ⟨T, s, f, hroot, hbr⟩ := exists_real_branches G hmon
  have hGR : G.map (Polynomial.mapRingHom (Int.castRingHom ℝ)) =
      (G.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map
        (Polynomial.mapRingHom (algebraMap ℚ ℝ)) := by
    rw [Polynomial.map_map, Polynomial.mapRingHom_comp,
      RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
  have hfin : {c : ℕ | (c : ℝ) ≤ T}.Finite :=
    (Set.finite_Iic ⌊T⌋₊).subset fun c hc ↦ Nat.le_floor hc
  have hthin (i : Fin s) : ThinNat {c : ℕ | ∃ y : ℤ, f i c = y} := by
    rcases hbr i with ⟨p, hp, hpG⟩ | hd
    · by_contra hi
      have hinf : {c : ℕ | ∃ y : ℤ, f i c = y}.Infinite := fun h ↦ hi (ThinNat.of_finite h)
      have hinf' : {c : ℕ | ∃ y : ℤ, p.eval (c : ℝ) = y}.Infinite := by
        refine (hinf.sdiff hfin).mono ?_
        rintro c ⟨⟨y, hy⟩, hc⟩
        exact ⟨y, by rw [← hp c (not_le.mp hc)]; exact hy⟩
      obtain ⟨q, rfl⟩ := exists_rat_of_infinite_integer_values hinf'
      have hinj : Function.Injective (Polynomial.mapRingHom (algebraMap ℚ ℝ)) :=
        Polynomial.map_injective _ (algebraMap ℚ ℝ).injective
      have h2 : ((G.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map
          (Polynomial.mapRingHom (algebraMap ℚ ℝ))).IsRoot
          (Polynomial.mapRingHom (algebraMap ℚ ℝ) q) := by
        rw [← hGR]
        exact hpG
      exact hno ⟨q, (Polynomial.isRoot_map_iff hinj).mp h2⟩
    · exact thinNat_integer_values hd
  refine ((ThinNat.of_finite hfin).union (ThinNat.iUnion hthin)).mono ?_
  rintro c ⟨y, hy⟩
  by_cases hc : (c : ℝ) ≤ T
  · exact .inl hc
  · right
    have e : (Polynomial.evalRingHom (c : ℝ)).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)) =
        (Int.castRingHom ℝ).comp (Polynomial.evalRingHom (c : ℤ)) :=
      RingHom.ext fun q ↦ Polynomial.eval_natCast_map (Int.castRingHom ℝ) q c
    have h1 := hy.map (Int.castRingHom ℝ)
    rw [Polynomial.map_map, ← e, ← Polynomial.map_map] at h1
    obtain ⟨i, hi⟩ := hroot c (not_le.mp hc) y h1
    exact Set.mem_iUnion.mpr ⟨i, y, hi⟩

/- **Integer roots of a non-rational algebraic function are rare.** For a monic polynomial `G`
over `ℤ[t]`, irreducible over `ℚ(t)` of degree at least two in the variable, the natural numbers
`c` at which `G` specialized at `c` has an integer root have density zero: otherwise `G` would
have a root in `ℚ[t]`, hence a factor of degree one. -/
theorem thinNat_integer_roots (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic)
    (hdeg : 2 ≤ G.natDegree)
    (hirr : Irreducible (G.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))) :
    ThinNat {c : ℕ | ∃ y : ℤ, (G.map (Polynomial.evalRingHom (c : ℤ))).IsRoot y} := by
  by_contra hnot
  obtain ⟨h, hh⟩ := exists_polynomial_root_of_not_thinNat G hmon hnot
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hh
  have h2 : (G.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).natDegree = G.natDegree :=
    hmon.natDegree_map _
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, h2] at h1
  have h3 : G.natDegree = 1 := by exact_mod_cast h1
  omega

private theorem thinNat_bad (P : Polynomial (Polynomial ℚ)) (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) :
    ThinNat {c : ℕ | ¬ (Irreducible (P.map (evalRingHom (c : ℚ))) ∧
      (P.map (evalRingHom (c : ℚ))).natDegree = P.natDegree)} := by
  obtain ⟨s, G, E, hE, hG, hroot⟩ := exists_integer_resolvents P hP hdeg
  let B : Set ℕ := ⋃ j, {c : ℕ | ∃ y : ℤ, ((G j).map (Polynomial.evalRingHom (c : ℤ))).IsRoot y}
  have hB : ThinNat (B ∪ E) :=
    (ThinNat.iUnion fun j ↦ thinNat_integer_roots (G j) (hG j).1 (hG j).2.1 (hG j).2.2).union
      (ThinNat.of_finite hE)
  have hfin : {c : ℕ | P.leadingCoeff.eval (c : ℚ) = 0}.Finite :=
    (finite_setOfPred_isRoot (leadingCoeff_ne_zero.mpr hP.ne_zero)).preimage
      Nat.cast_injective.injOn
  refine (hB.union (ThinNat.of_finite hfin)).mono fun c hc ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  apply hc
  refine ⟨?_, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h.2⟩
  by_contra hirr
  obtain ⟨j, y, hy⟩ := hroot c h.1.2 hirr
  exact h.1.1 (Set.mem_iUnion.mpr ⟨j, y, hy⟩)

private theorem thinNat_bad_family (S : Finset (Polynomial (Polynomial ℚ)))
    (hS : ∀ P ∈ S, Irreducible P ∧ 0 < P.natDegree) :
    ThinNat {c : ℕ | ¬ ∀ P ∈ S, Irreducible (P.map (evalRingHom (c : ℚ))) ∧
      (P.map (evalRingHom (c : ℚ))).natDegree = P.natDegree} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ThinNat.of_finite Set.finite_empty
  | @insert P S _ ih =>
    rw [Finset.forall_mem_insert] at hS
    refine ((thinNat_bad P hS.1.1 hS.1.2).union (ih hS.2)).mono fun c hc ↦ ?_
    rw [Set.mem_ofPred_eq, Finset.forall_mem_insert] at hc
    exact not_and_or.mp hc

end MathlibExt.Hilbertian.Internal

namespace MathlibExt

/-- **Simultaneous Hilbert irreducibility.** For a finite family of irreducible polynomials in
`ℚ[t][X]` of positive `X`-degree, infinitely many natural numbers `t` preserve both
irreducibility over `ℚ` and the `X`-degree of every member.

Source: [D. Hilbert, *Ueber die Irreducibilität ganzer rationaler Functionen mit ganzzahligen
Coefficienten* (1892, pp. 104–129)][hilbert1892irreducibility] (not read; unverified). -/
public theorem infinite_irreducible_specializations_rat (S : Finset (Polynomial (Polynomial ℚ)))
    (hS : ∀ P ∈ S, Irreducible P ∧ 0 < P.natDegree) :
    {c : ℕ | ∀ P ∈ S, Irreducible (P.map (evalRingHom (c : ℚ))) ∧
      (P.map (evalRingHom (c : ℚ))).natDegree = P.natDegree}.Infinite := by
  simpa only [Set.compl_ofPred, not_not] using
    (Hilbertian.Internal.thinNat_bad_family S hS).infinite_compl

/-- **Hilbert's irreducibility theorem over the rationals.** Each irreducible polynomial in
`ℚ[t][X]` of positive `X`-degree remains irreducible in `ℚ[X]` at infinitely many rational `t`.

Source: [D. Hilbert, *Ueber die Irreducibilität ganzer rationaler Functionen mit ganzzahligen
Coefficienten* (1892, pp. 104–129)][hilbert1892irreducibility] (not read; unverified). -/
public theorem hilbertian_rat : Hilbertian ℚ := by
  intro P hP hd
  have h := infinite_irreducible_specializations_rat {P} (by simpa using And.intro hP hd)
  refine (h.image (Nat.cast_injective (R := ℚ)).injOn).mono ?_
  rintro _ ⟨c, hc, rfl⟩
  exact (hc P (Finset.mem_singleton_self _)).1

end MathlibExt
