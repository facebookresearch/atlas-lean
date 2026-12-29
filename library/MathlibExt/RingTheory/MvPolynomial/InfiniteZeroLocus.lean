/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nakayama

/-!
# Fewer polynomial equations than unknowns have infinitely many solutions

Over an algebraically closed field, a system of fewer polynomial equations than unknowns that has a
solution has infinitely many. This also holds locally: let `x` be a common zero of an ideal `I`, and
suppose that fewer elements of `I` than there are variables generate `I` modulo the product of `I`
with the maximal ideal of `x`, that is, generate `I` near `x`. Then every principal open set
containing `x` contains infinitely many common zeros of `I`.

## Main results

* `MvPolynomial.infinite_zeroLocus_inter_of_ncard_lt`: the local statement.
* `MvPolynomial.infinite_setOf_forall_eval_eq_zero`: the statement for systems of equations.
-/

public section

namespace MvPolynomial

open scoped Pointwise

variable {k ι : Type*} [Field k] (x : ι → k)

-- Some maximal ideal has height `Nat.card ι`, and translations move every point to every other.
private theorem natCard_le_height_vanishingIdeal [Finite ι] [IsAlgClosed k] :
    (Nat.card ι : ℕ∞) ≤ (vanishingIdeal k {x}).height := by
  have hd : ringKrullDim (MvPolynomial ι k) = (Nat.card ι : ℕ∞) := by
    rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add]
    rfl
  have : FiniteRingKrullDim (MvPolynomial ι k) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top, hd]
    exact ⟨WithBot.coe_ne_bot, (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)).ne⟩
  obtain ⟨m, hm, hh⟩ := Ideal.exists_isMaximal_height (R := MvPolynomial ι k)
  obtain ⟨y, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
  let e : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k :=
    AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (y i - x i)) (aeval fun i ↦ X i - C (y i - x i))
      (by ext; simp) (by ext; simp)
  have he : (vanishingIdeal k {x}).comap e.toRingEquiv = vanishingIdeal k {y} := by
    ext p
    have h : (aeval x).comp e.toAlgHom = (aeval y : MvPolynomial ι k →ₐ[k] k) := by
      ext
      simp [e]
    rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff, ← h]
    rfl
  rw [← he, RingEquiv.height_comap, hd] at hh
  exact (WithBot.coe_injective hh).ge

private theorem exists_eval_ne_zero_of_finite {T : Set (ι → k)} (hT : T.Finite) :
    ∃ g : MvPolynomial ι k, eval x g ≠ 0 ∧ ∀ y ∈ T, y ≠ x → eval y g = 0 := by
  classical
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert y T _ _ ih =>
    obtain ⟨g, hg, ht⟩ := ih
    by_cases hy : y = x
    · exact ⟨g, hg, fun z hz hne ↦ ht z ((Set.mem_insert_iff.mp hz).resolve_left
        (fun h ↦ hne (h.trans hy))) hne⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine ⟨g * (X i - C (y i)), by simpa using And.intro hg (sub_ne_zero.mpr hi.symm), ?_⟩
    rintro z (rfl | hz) hne
    · simp
    · rw [map_mul, ht z hz hne, zero_mul]

variable [Finite ι] [IsAlgClosed k]

-- If `x` is isolated in a principal open set, a polynomial vanishing at the other common zeros
-- there shows that every prime between `I` and the maximal ideal of `x` is that maximal ideal.
private theorem vanishingIdeal_mem_minimalPrimes_of_finite {I : Ideal (MvPolynomial ι k)}
    (hx : x ∈ zeroLocus k I) {f : MvPolynomial ι k} (hf : eval x f ≠ 0)
    (ht : {y ∈ zeroLocus k I | eval y f ≠ 0}.Finite) :
    vanishingIdeal k {x} ∈ I.minimalPrimes := by
  obtain ⟨g, hg, hsep⟩ := exists_eval_ne_zero_of_finite x ht
  refine ⟨⟨inferInstance, fun p hp ↦ (mem_vanishingIdeal_singleton_iff _ _).mpr (hx p hp)⟩,
    fun J hJ hle p hp ↦ ?_⟩
  have hm : f * g * p ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro y hy
    rw [aeval_eq_eval, map_mul, map_mul]
    by_cases h : eval y f = 0
    · rw [h, zero_mul, zero_mul]
    by_cases he : y = x
    · subst y
      rw [← aeval_eq_eval, (mem_vanishingIdeal_singleton_iff _ _).mp hp, mul_zero]
    rw [hsep y ⟨hy, h⟩ he, mul_zero, zero_mul]
  have hmem : f * g * p ∈ J := by
    obtain ⟨m, hm⟩ := hm
    exact hJ.1.mem_of_pow_mem m (hJ.2 hm)
  exact (hJ.1.mem_or_mem hmem).resolve_left fun h ↦ mul_ne_zero hf hg (by
    simpa only [aeval_eq_eval, map_mul] using (mem_vanishingIdeal_singleton_iff _ _).mp (hle h))

/-- **Ideals with few local generators have no isolated zeros.** Over an algebraically closed
field, let `x` be a common zero of an ideal `I` of polynomials in finitely many variables, and let
`s` be a finite set of elements of `I`, fewer than there are variables, that generates `I` modulo
the product of `I` with the maximal ideal of `x`. If the polynomial `f` does not vanish at `x`,
then `I` has infinitely many common zeros at which `f` does not vanish. -/
theorem infinite_zeroLocus_inter_of_ncard_lt {I : Ideal (MvPolynomial ι k)}
    (hx : x ∈ zeroLocus k I) {s : Set (MvPolynomial ι k)} (hs : s.Finite)
    (hcard : s.ncard < Nat.card ι) (hsI : s ⊆ I)
    (hgen : I ≤ Ideal.span s ⊔ vanishingIdeal k {x} • I)
    {f : MvPolynomial ι k} (hf : eval x f ≠ 0) :
    {y ∈ zeroLocus k I | eval y f ≠ 0}.Infinite := by
  intro hfin
  have hmin := vanishingIdeal_mem_minimalPrimes_of_finite x hx hf hfin
  obtain ⟨g, hmem, hmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian I) le_rfl hgen
  have hnot : g ∉ vanishingIdeal k {x} := by
    intro h
    rw [mem_vanishingIdeal_singleton_iff, map_sub, map_one,
      (mem_vanishingIdeal_singleton_iff _ _).mp h] at hmem
    exact zero_ne_one (sub_eq_zero.mp hmem)
  have hmin' : vanishingIdeal k {x} ∈ (Ideal.span s).minimalPrimes := by
    refine ⟨⟨inferInstance, (Ideal.span_le.mpr hsI).trans hmin.1.2⟩, fun J hJ hle ↦ ?_⟩
    refine hmin.2 ⟨hJ.1, fun p hp ↦ ?_⟩ hle
    have h : g * p ∈ J := hJ.2 (hmul (Submodule.smul_mem_pointwise_smul _ _ _ hp))
    exact (hJ.1.mem_or_mem h).resolve_left (fun h ↦ hnot (hle h))
  have hle := (natCard_le_height_vanishingIdeal x).trans
    (Ideal.height_le_ncard_of_mem_minimalPrimes_span hs hmin')
  exact hcard.not_ge (by exact_mod_cast hle)

/-- **Fewer equations than unknowns.** Over an algebraically closed field, a finite system of
polynomial equations in finitely many unknowns, with fewer equations than unknowns, has infinitely
many solutions if it has one. -/
theorem infinite_setOf_forall_eval_eq_zero {s : Set (MvPolynomial ι k)} (hs : s.Finite)
    (hcard : s.ncard < Nat.card ι) (h : ∃ x : ι → k, ∀ p ∈ s, eval x p = 0) :
    {x : ι → k | ∀ p ∈ s, eval x p = 0}.Infinite := by
  obtain ⟨x, hx⟩ := h
  have he : {x : ι → k | ∀ p ∈ s, eval x p = 0} = zeroLocus k (Ideal.span s) := by
    rw [zeroLocus_span]
    rfl
  rw [he]
  have hx' : x ∈ zeroLocus k (Ideal.span s) := he ▸ hx
  exact (infinite_zeroLocus_inter_of_ncard_lt x hx' hs hcard Ideal.subset_span le_sup_left
    (f := 1) (by simp)).mono (Set.sep_subset _ _)

end MvPolynomial
