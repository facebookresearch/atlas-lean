/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Detecting irreducibility by principal subproducts of prime ideals -/

namespace MetaMathlibExt
open Ideal UniqueFactorizationMonoid

private theorem criterion {R : Type*} [CommRing R] [IsDedekindDomain R] {x : R}
    (hx : x ≠ 0) (hu : ¬ IsUnit x) : Irreducible x ↔
    ∀ s < normalizedFactors (Ideal.span {x}), s ≠ 0 → ¬ s.prod.IsPrincipal := by
  have hn : Ideal.span {x} ≠ (0 : Ideal R) := fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)
  constructor
  · intro ir s hs hs0 hp
    obtain ⟨a,ha⟩ := hp.principal
    change s.prod = span {a} at ha
    have H := normalizedFactors_prod_eq_self_of_subset (Multiset.subset_of_le hs.le)
    have D := Multiset.prod_dvd_prod_of_le hs.le
    rw [prod_normalizedFactors_eq_self hn, ha] at D
    obtain ⟨b,hb⟩ := span_singleton_dvd_span_singleton_iff_dvd.mp D
    rcases ir.isUnit_or_isUnit hb with u | u
    · apply hs0; rw [← H,ha,span_singleton_eq_top.mpr u]
      rw [← Ideal.one_eq_top, normalizedFactors_one]
    · apply hs.ne; rw [← H,ha,hb,← span_singleton_mul_span_singleton,span_singleton_eq_top.mpr u]
      simp
  · intro C; apply irreducible_iff.mpr; refine ⟨hu,?_⟩; intro a b hab
    by_contra! bad
    have na : a ≠ 0 := fun e ↦ hx (by simp [hab,e])
    have nb : b ≠ 0 := fun e ↦ hx (by simp [hab,e])
    have A : span {a} ≠ (0 : Ideal R) := fun e ↦ na (span_singleton_eq_bot.mp e)
    have B : span {b} ≠ (0 : Ideal R) := fun e ↦ nb (span_singleton_eq_bot.mp e)
    have non {z : R} (hz : span {z} ≠ (0 : Ideal R)) (nu : ¬ IsUnit z) :
        normalizedFactors (span {z}) ≠ 0 := fun e ↦
      nu (span_singleton_eq_top.mp (Ideal.isUnit_iff.mp ((normalizedFactors_eq_zero_iff hz).mp e)))
    have sb := non B bad.2
    have lt : normalizedFactors (span {a}) < normalizedFactors (span {x}) := by
      rw [hab,← span_singleton_mul_span_singleton,normalizedFactors_mul A B]
      exact lt_add_of_pos_right _ (bot_lt_iff_ne_bot.mpr sb)
    apply C _ lt (non A bad.1); rw [prod_normalizedFactors_eq_self A]; infer_instance

/-- **An element is irreducible exactly when no proper nonempty prime subproduct is principal.**
In a Dedekind domain, factor the principal ideal of a nonzero nonunit into prime ideals,
with multiplicity. The element is irreducible precisely when no nonempty proper submultiset
has principal product. In particular a generator of a prime power is irreducible if no smaller
positive power is principal.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 23, Proposition 23.12(a),(b), p. 370 (Carlitz–Valenza). The proof is assigned as
Exercise 23.7 and derived here. -/
public theorem dedekind_irreducible_principal_subproducts (R : Type*) [CommRing R]
    [IsDedekindDomain R] (x : R) (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    (Irreducible x ↔ ∀ s < normalizedFactors (span {x}), s ≠ 0 → ¬ s.prod.IsPrincipal) ∧
    ∀ (P : Ideal R) (r : ℕ), P ≠ ⊥ → P.IsPrime → span {x} = P^r →
      (∀ k, 0 < k → k < r → ¬ (P^k).IsPrincipal) → Irreducible x := by
  refine ⟨criterion hx hu,?_⟩
  intro P r hP hp e small; apply (criterion hx hu).mpr
  rw [e,normalizedFactors_of_irreducible_pow ((prime_iff_isPrime hP).mpr hp).irreducible,
    normalize_eq]; intro s hs hs0
  obtain ⟨k,_,rfl⟩ := Multiset.le_replicate_iff.mp hs.le
  have lt := Multiset.card_lt_card hs
  simp only [Multiset.card_replicate] at lt
  rw [Multiset.prod_replicate]; apply small k _ lt
  by_contra! h; exact hs0 (by simp [Nat.eq_zero_of_le_zero h])

end MetaMathlibExt
