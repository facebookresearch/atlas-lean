/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Embeddings
public import MathlibExt.GroupTheory.LinearGroupFreePair.Compact
public import Mathlib.NumberTheory.Padics.Complex
import MathlibExt.NumberTheory.PadicTranscendenceDegreeUncountable
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic

/-!
# Expanding a nonintegral algebraic number

An algebraic number that is not integral over the integers has a
minimal polynomial over the rationals with a nonintegral coefficient.
A prime dividing its denominator gives a norm greater than one.
Over the algebraic closure of the corresponding p-adic field at
least one root must then have norm greater than one.
-/

open Polynomial IntermediateField

namespace MathlibExt.GroupTheory.LinearGroupFreePair

/-- In an ultrametric field a product of monic linear factors with
roots of norm at most one has every coefficient of norm at most one. -/
public theorem coeff_norm_le {F : Type} [NormedField F] [IsUltrametricDist F]
    (s : Multiset F) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (n : ℕ) :
    ‖((s.map (fun z ↦ X - C z)).prod).coeff n‖ ≤ 1 := by
  induction s using Multiset.induction_on generalizing n with
  | empty => simp [coeff_one]; split <;> simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hh := ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, mul_sub, coeff_sub, coeff_mul_C,
      sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · cases n with
      | zero => simp
      | succ n => rw [coeff_mul_X]; exact hh n
    · rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans (hh n)

private theorem denominator (q : ℚ) (h : q.den ≠ 1) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, 1 < ‖algebraMap ℚ (PadicAlgCl p) q‖ := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have : Fact p.Prime := ⟨hp⟩
  have hn : ‖(q.num : ℚ_[p])‖ = 1 := Padic.norm_intCast_eq_one_iff.mpr
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced.of_dvd_right hd))
  have hz : (q.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  refine ⟨p, ‹Fact p.Prime›, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p] (PadicAlgCl p), PadicAlgCl.norm_extends,
    eq_ratCast, Rat.cast_def, norm_div, hn, one_lt_div (norm_pos_iff.mpr hz)]
  exact Padic.norm_natCast_lt_one_iff.mpr hd

private theorem uncountable_padic (p : ℕ) [Fact p.Prime] : Uncountable (PadicAlgCl p) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℚ_[p]
  have h := MetaMathlibExt.padic_transcendence_degree_uncountable p
  rw [← hs.cardinalMk_eq_trdeg] at h
  exact Cardinal.aleph0_lt_mk_iff.mp (h.trans_le (Cardinal.mk_le_of_injective
    ((algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective)))

/-- For prime `p`, each finite subset of the algebraic closure of the
p-adic field lies in a subfield whose closed unit ball is compact
in the algebraic closure. -/
public theorem compact_padic (p : ℕ) [Fact p.Prime] : CompactSubfields (PadicAlgCl p) := by
  intro s hs
  let L := adjoin ℚ_[p] s
  have := hs.to_subtype
  have : FiniteDimensional ℚ_[p] L :=
    finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  refine ⟨L.toSubfield, subset_adjoin _ _, ?_⟩
  have he : {x : PadicAlgCl p | x ∈ L.toSubfield ∧ ‖x‖ ≤ 1} =
      Subtype.val '' Metric.closedBall (0 : L) 1 := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact hn, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact ⟨y.property, hy⟩
  rw [he]
  exact (isCompact_closedBall _ _).image continuous_subtype_val

/-- A countable field of characteristic zero admits an embedding into
a p-adic algebraic closure expanding any given algebraic element
that is not integral over the integers, for some prime `p`. -/
public theorem padic_embedding {K : Type} [Field K] [CharZero K] [Countable K] {x : K}
    (hx : IsAlgebraic ℚ x) (hi : ¬ IsIntegral ℤ x) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ σ : K →+* PadicAlgCl p, 1 < ‖σ x‖ := by
  let P := minpoly ℚ x
  have hm : P.Monic := minpoly.monic hx.isIntegral
  obtain ⟨n, hn⟩ : ∃ n, (P.coeff n).den ≠ 1 := by
    by_contra! he
    have hl : P ∈ lifts (algebraMap ℤ ℚ) := (lifts_iff_coeff_lifts P).mpr
      fun i ↦ ⟨_, (Rat.den_eq_one_iff _).mp (he i)⟩
    obtain ⟨Q, hQ⟩ := (mem_lifts P).mp hl
    apply hi
    have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    refine ⟨Q, monic_of_injective hinj (by rwa [hQ]), ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap ℚ x Q, hQ]
    exact minpoly.aeval ℚ x
  obtain ⟨p, hp, h⟩ := denominator _ hn
  refine ⟨p, hp, ?_⟩
  let F := PadicAlgCl p
  let Q := P.map (algebraMap ℚ F)
  obtain ⟨y, hy, hn⟩ : ∃ y ∈ P.aroots F, 1 < ‖y‖ := by
    by_contra! hb
    have hq : ‖Q.coeff n‖ ≤ 1 := by
      rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic (hm.map _)]
      exact coeff_norm_le _ hb _
    simp only [Q, coeff_map] at hq
    exact h.not_ge hq
  have : Countable ℚ⟮x⟯ := countable_adjoin ℚ (Set.countable_singleton x)
  let σ := (algHomAdjoinIntegralEquiv ℚ hx.isIntegral).symm ⟨y, hy⟩
  obtain ⟨τ, hτ⟩ := extend_embedding K (uncountable_padic p) σ.toRingHom
  have he : τ x = y := (hτ (AdjoinSimple.gen ℚ x)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx.isIntegral ⟨y, hy⟩)
  exact ⟨τ, by rwa [he]⟩

end MathlibExt.GroupTheory.LinearGroupFreePair
