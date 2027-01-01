/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Serre's condition S₂ and the height-one localizations of a domain

A Noetherian domain whose local rings at the primes of height at least two have depth at least two
is the intersection, in its fraction field, of its localizations at the primes of height one
(`IsLocalRing.exists_algebraMap_eq_of_forall_two_le_depth`). Normality is not needed.

If `b / c` lies in all these localizations but `b ∉ (c)`, take a prime `q` associated to `R ⧸ (c)`
that contains `((c) : b)`, say `q = ((c) : b')`. A regular pair `x₁, x₂` of the local ring at `q`
would give `x₁ b' = c b₁` and `x₂ b' = c b₂`, hence `x₂ b₁ = x₁ b₂`, and then `s b' ∈ (c)` for some
`s ∉ q`. So `q` has height one, and `b / c` in the localization at `q` puts an element outside `q`
into `((c) : b)`.
-/

@[expose] public section

open Pointwise

namespace IsLocalRing

universe u

/-- If every prime of height at least two of a Noetherian domain contains a pair that is regular
after localizing at it, an element of the fraction field lying in the localizations at all primes
of height one lies in the domain. -/
private theorem exists_algebraMap_eq_of_regular_pairs {R F : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (h : ∀ q : Ideal R, q.IsPrime → 2 ≤ q.height → ∃ x₁ ∈ q, ∃ x₂ ∈ q, x₁ ≠ 0 ∧
      ∀ b : R, x₂ * b ∈ Ideal.span {x₁} → ∃ s ∉ q, s * b ∈ Ideal.span {x₁})
    (x : F) (hx : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ s ∉ P, ∃ b : R, algebraMap R F s * x = algebraMap R F b) :
    ∃ r : R, algebraMap R F r = x := by
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective R x
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcF : algebraMap R F c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  by_cases hbc : b ∈ Ideal.span {c}
  · obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hbc
    exact ⟨e, by rw [map_mul, mul_div_assoc, div_self hcF, mul_one]⟩
  exfalso
  have hcol (r b₀ : R) : r ∈ (⊥ : Submodule R (R ⧸ Ideal.span {c})).colon
      {Ideal.Quotient.mk (Ideal.span {c}) b₀} ↔ r * b₀ ∈ Ideal.span {c} := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hb : Ideal.Quotient.mk (Ideal.span {c}) b ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hb
  obtain ⟨hqprime, b'', hqb⟩ := isAssociatedPrime_iff.mp hq
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b''
  have hmem (r : R) : r ∈ q ↔ r * b' ∈ Ideal.span {c} := by rw [hqb, hcol]
  have hcq : c ∈ q := (hmem _).mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hq2 : ¬ 2 ≤ q.height := by
    intro h2
    obtain ⟨x₁, hx₁, x₂, hx₂, hx₁0, hreg⟩ := h q hqprime h2
    obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton'.mp ((hmem x₁).mp hx₁)
    obtain ⟨b₂, hb₂⟩ := Ideal.mem_span_singleton'.mp ((hmem x₂).mp hx₂)
    have hx12 : x₂ * b₁ = x₁ * b₂ := mul_left_cancel₀ hc0 (by
      linear_combination x₂ * hb₁ - x₁ * hb₂)
    obtain ⟨s, hs, hsb⟩ := hreg b₁
      (hx12 ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hsb
    refine hs ((hmem s).mpr (Ideal.mem_span_singleton'.mpr ⟨e, mul_left_cancel₀ hx₁0 ?_⟩))
    linear_combination c * he + s * hb₁
  have hq0 : q.height ≠ 0 := fun h0 ↦
    hc0 (by simpa [Ideal.height_eq_zero_iff_eq_bot.mp h0] using hcq)
  have hq1 : q.height = 1 :=
    le_antisymm ((ENat.lt_add_one_iff ENat.one_ne_top).mp (by
      rw [one_add_one_eq_two]; exact not_le.mp hq2)) (Order.one_le_iff_ne_zero.mpr hq0)
  obtain ⟨s, hs, a, hsa⟩ := hx q hqprime hq1
  refine hs (hle ((hcol _ _).mpr (Ideal.mem_span_singleton'.mpr
    ⟨a, IsFractionRing.injective R F ?_⟩)))
  rw [map_mul, map_mul, ← hsa]
  field_simp

/-- **Depth two gives a regular pair.** If the localization of a Noetherian domain at a prime `q`
has depth at least two, there are `x₁ ≠ 0` and `x₂` in `q` such that `x₂` is regular modulo `x₁`
after localizing at `q`: the first two terms of a regular sequence of length two in the maximal
ideal of the localization, with denominators cleared. -/
private theorem exists_regular_pair_of_two_le_depth {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (q : Ideal B) [q.IsPrime]
    (h : 2 ≤ depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q))) :
    ∃ x₁ ∈ q, ∃ x₂ ∈ q, x₁ ≠ 0 ∧
      ∀ b : B, x₂ * b ∈ Ideal.span {x₁} → ∃ s ∉ q, s * b ∈ Ideal.span {x₁} := by
  classical
  set A := Localization.AtPrime q
  rw [depth_eq_sSup_length_isRegular] at h
  obtain ⟨rs, hrs, hmem, hlen⟩ : ∃ rs : List A, RingTheory.Sequence.IsRegular A rs ∧
      (∀ r ∈ rs, r ∈ maximalIdeal A) ∧ 2 ≤ rs.length := by
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    apply absurd h
    rw [not_le]
    refine lt_of_le_of_lt (sSup_le ?_) (by norm_num : (1 : ℕ∞) < 2)
    rintro _ ⟨rs, hrs, hm, rfl⟩
    exact_mod_cast Nat.le_of_lt_succ (hno rs hrs hm)
  obtain ⟨y₁, y₂, rest, rfl⟩ : ∃ y₁ y₂ rest, rs = y₁ :: y₂ :: rest := by
    match rs, hlen with
    | y₁ :: y₂ :: rest, _ => exact ⟨y₁, y₂, rest, rfl⟩
  have hw := hrs.toIsWeaklyRegular
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hw
  obtain ⟨hy₁, hw'⟩ := hw
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hw'
  obtain ⟨hy₂, -⟩ := hw'
  have hm₁ := hmem y₁ (List.mem_cons_self ..)
  have hm₂ := hmem y₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨x₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl y₁
  obtain ⟨x₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl y₂
  have hx₁q : x₁ ∈ q :=
    (IsLocalization.AtPrime.mk'_mem_maximal_iff A q _ _).mp hm₁
  have hx₂q : x₂ ∈ q :=
    (IsLocalization.AtPrime.mk'_mem_maximal_iff A q _ _).mp hm₂
  have hinj : Function.Injective (algebraMap B A) :=
    IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
  refine ⟨x₁, hx₁q, x₂, hx₂q, ?_, fun b hb ↦ ?_⟩
  · rintro rfl
    have h0 : IsLocalization.mk' A (0 : B) s₁ = 0 := IsLocalization.mk'_zero _
    rw [h0] at hy₁
    exact one_ne_zero (hy₁ (show (0 : A) • (1 : A) = (0 : A) • (0 : A) by simp))
  · obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hb
    have h1 := IsLocalization.mk'_spec A x₁ s₁
    have h2 := IsLocalization.mk'_spec A e s₂
    have h3 := IsLocalization.mk'_spec A x₂ s₂
    have hE : algebraMap B A e * algebraMap B A x₁ = algebraMap B A x₂ * algebraMap B A b := by
      rw [← map_mul, ← map_mul, he]
    have hzero : IsLocalization.mk' A x₂ s₂ •
        (Submodule.Quotient.mk (algebraMap B A b) :
          QuotSMulTop (IsLocalization.mk' A x₁ s₁) A) =
        IsLocalization.mk' A x₂ s₂ • (0 : QuotSMulTop (IsLocalization.mk' A x₁ s₁) A) := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨IsLocalization.mk' A e s₂ * algebraMap B A s₁, trivial, ?_⟩
      rw [smul_eq_mul, smul_eq_mul]
      apply (IsLocalization.map_units A s₂).mul_left_cancel
      linear_combination (IsLocalization.mk' A e s₂ * algebraMap B A s₂) * h1 +
        algebraMap B A x₁ * h2 - algebraMap B A b * h3 + hE
    have hu := hy₂ hzero
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hu
    obtain ⟨w, -, hw⟩ := hu
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl w
    rw [smul_eq_mul] at hw
    have h4 := IsLocalization.mk'_spec A a t
    refine ⟨s₁ * t, (s₁ * t).2, ?_⟩
    rw [Ideal.mem_span_singleton']
    refine ⟨a, hinj ?_⟩
    rw [map_mul, map_mul, map_mul]
    linear_combination (-(algebraMap B A x₁)) * h4 -
      (IsLocalization.mk' A a t * algebraMap B A t) * h1 +
      (algebraMap B A s₁ * algebraMap B A t) * hw

/-- **Serre's condition S₂ and height-one localizations.** Let `R` be a Noetherian domain with
fraction field `F` whose local rings at the primes of height at least two have depth at least two,
and let `x ∈ F`. If for every prime `P` of height one there are `s ∉ P` and `b ∈ R` with `s x = b`,
that is, `x` lies in the localization `R_P`, then `x` lies in `R`. -/
theorem exists_algebraMap_eq_of_forall_two_le_depth {R : Type u} {F : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (h : ∀ (q : Ideal R) [q.IsPrime], 2 ≤ q.height →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)))
    (x : F) (hx : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ s ∉ P, ∃ b : R, algebraMap R F s * x = algebraMap R F b) :
    ∃ r : R, algebraMap R F r = x :=
  exists_algebraMap_eq_of_regular_pairs
    (fun q _ hq ↦ exists_regular_pair_of_two_le_depth q (h q hq)) x hx

end IsLocalRing
