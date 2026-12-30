/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Henselian.IdempotentLifting
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Idempotent neighbourhoods in integral algebras over henselian local rings

Over a henselian local ring, an element of an integral algebra outside a maximal ideal is
invertible on an idempotent neighbourhood of that ideal.
-/

@[expose] public section

open IsLocalRing

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {A B : Type*} [CommRing A] [HenselianLocalRing A] [CommRing B] [Algebra A B]
  [Algebra.IsIntegral A B]

-- **Fitting's idempotent.** In an artinian ring, some power of an element is fixed by an idempotent
-- that is a multiple of the element.
theorem exists_isIdempotentElem_mul_eq {R : Type*} [CommRing R] [IsArtinianRing R] (r : R) :
    ∃ (n : ℕ) (e b : R), IsIdempotentElem e ∧ e = r * b ∧ e * r ^ n = r ^ n := by
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd r (1 : R)
  simp only [smul_eq_mul, mul_one] at hy
  have h1 : r ^ n * (r * y) = r ^ n := by rw [← mul_assoc, ← pow_succ]; exact hy
  have h2 : ∀ k, r ^ n * (r * y) ^ k = r ^ n := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, h1]
  have h3 : ∀ k, (r * y) ^ (n + k) = (r * y) ^ n := fun k ↦ by
    calc (r * y) ^ (n + k) = y ^ n * (r ^ n * (r * y) ^ k) := by ring
      _ = y ^ n * r ^ n := by rw [h2]
      _ = (r * y) ^ n := by ring
  refine ⟨n, (r * y) ^ n, y * (r * y) ^ n, ?_, ?_, ?_⟩
  · unfold IsIdempotentElem
    rw [← pow_add, h3]
  · rw [← mul_assoc, ← pow_succ', h3 1]
  · rw [mul_comm, h2]

theorem map_maximalIdeal_le_of_isMaximal (𝔪 : Ideal B) [𝔪.IsMaximal] :
    (maximalIdeal A).map (algebraMap A B) ≤ 𝔪 := by
  have h : (𝔪.under A).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    (Algebra.IsIntegral.isIntegral (R := A)) 𝔪
  exact Ideal.map_le_of_le_comap (IsLocalRing.eq_maximalIdeal h).ge

theorem map_maximalIdeal_le_jacobson' : (maximalIdeal A).map (algebraMap A B) ≤ Ideal.jacobson ⊥ :=
  le_sInf fun 𝔫 h𝔫 ↦ by
    have := h𝔫.2
    exact map_maximalIdeal_le_of_isMaximal 𝔫

variable (A) in
include A in
-- **Idempotent neighbourhoods.** An element outside a maximal ideal is invertible on an idempotent
-- neighbourhood of that ideal.
theorem exists_mul_eq_isIdempotentElem (𝔪 : Ideal B) [𝔪.IsMaximal] (s : B) (hs : s ∉ 𝔪) :
    ∃ e b : B, IsIdempotentElem e ∧ e ∉ 𝔪 ∧ s * b = e := by
  let C := Algebra.adjoin A {s}
  have hfin : Module.Finite A C :=
    Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral s)
  let sC : C := ⟨s, Algebra.subset_adjoin rfl⟩
  let I := (maximalIdeal A).map (algebraMap A C)
  let R := C ⧸ I
  have hart : IsArtinianRing R := by
    let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
    have : Module.Finite A R :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ A I).toLinearMap Ideal.Quotient.mk_surjective
    have : Module.Finite (A ⧸ maximalIdeal A) R := Module.Finite.of_restrictScalars_finite A _ _
    exact IsArtinianRing.of_finite (A ⧸ maximalIdeal A) R
  obtain ⟨N, eb, bb, hidem, hebb, hsN⟩ := exists_isIdempotentElem_mul_eq (Ideal.Quotient.mk I sC)
  obtain ⟨e, ⟨he, hemk⟩, -⟩ :=
    HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite _ hidem
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective bb
  have h2 : sC ^ N - e * sC ^ N ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hemk, map_pow]
    exact hsN.symm
  have hIJ : I ≤ Ideal.jacobson ⊥ := map_maximalIdeal_le_jacobson'
  have hy : e - sC * y ∈ I := by
    rw [← Ideal.Quotient.eq, hemk, map_mul]
    exact hebb
  have hj : e * (e - sC * y) ∈ Ring.jacobson C :=
    Ideal.jacobson_bot (R := C) ▸ hIJ (I.mul_mem_left e hy)
  have hu : IsUnit (e * (e - sC * y) * (-1) + 1) := Ring.mem_jacobson_iff.mp hj (-1)
  obtain ⟨u, hu'⟩ := hu
  have heu : e * (u : C) = e * sC * y := by
    rw [hu']
    have := he.eq
    linear_combination (sC * y - e - 1) * this
  have hI : ∀ c ∈ I, (c : B) ∈ 𝔪 := by
    have h3 : I ≤ 𝔪.comap C.val.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact map_maximalIdeal_le_of_isMaximal (A := A) 𝔪 (Ideal.mem_map_of_mem _ ha)
    exact fun c hc ↦ h3 hc
  refine ⟨(e : B), ((e * y * ↑u⁻¹ : C) : B), he.map C.val, fun hm ↦ hs ?_, ?_⟩
  · -- if `e ∈ 𝔪` then `s ∈ 𝔪`
    have h4 : ((sC ^ N - e * sC ^ N : C) : B) ∈ 𝔪 := hI _ h2
    have h5 : ((e * sC ^ N : C) : B) ∈ 𝔪 := by
      change (e : B) * (s ^ N) ∈ 𝔪
      exact 𝔪.mul_mem_right _ hm
    have h6 : (s : B) ^ N ∈ 𝔪 := by
      have := 𝔪.add_mem h4 h5
      simpa using this
    exact (inferInstance : 𝔪.IsPrime).mem_of_pow_mem N h6
  · have h7 : (e : C) = sC * (e * y * ↑u⁻¹) := by
      calc (e : C) = e * (u : C) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = sC * (e * y * ↑u⁻¹) := by rw [heu]; ring
    have h8 := congrArg C.val h7
    simpa using h8.symm

-- An idempotent outside a prime ideal becomes `1` in the localization.
theorem algebraMap_eq_one_of_isIdempotentElem (𝔭 : Ideal B) [𝔭.IsPrime] {e : B}
    (he : IsIdempotentElem e) (he𝔭 : e ∉ 𝔭) : algebraMap B (Localization.AtPrime 𝔭) e = 1 := by
  have hu : IsUnit (algebraMap B (Localization.AtPrime 𝔭) e) :=
    IsLocalization.map_units _ (⟨e, he𝔭⟩ : 𝔭.primeCompl)
  have h1 : algebraMap B (Localization.AtPrime 𝔭) e * (algebraMap B _ e - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, he.eq, sub_self]
  have h2 := (hu.mul_right_eq_zero).1 h1
  exact sub_eq_zero.1 h2

variable (A) in
include A in
-- The localization at a maximal ideal is a quotient.
theorem surjective_algebraMap_localization (𝔪 : Ideal B) [𝔪.IsMaximal] :
    Function.Surjective (algebraMap B (Localization.AtPrime 𝔪)) := by
  intro z
  obtain ⟨⟨b, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl z
  obtain ⟨e, c, he, he𝔪, hsc⟩ := exists_mul_eq_isIdempotentElem A 𝔪 s hs
  refine ⟨b * c, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, map_mul, mul_assoc, ← map_mul, mul_comm c, hsc,
    algebraMap_eq_one_of_isIdempotentElem 𝔪 he he𝔪, mul_one]

variable (A) in
include A in
theorem isIntegral_localization (𝔪 : Ideal B) [𝔪.IsMaximal] :
    Algebra.IsIntegral A (Localization.AtPrime 𝔪) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨b, rfl⟩ := surjective_algebraMap_localization A 𝔪 z
  exact (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B _)

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
