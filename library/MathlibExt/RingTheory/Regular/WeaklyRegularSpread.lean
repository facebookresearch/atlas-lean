/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Localization.Ideal

/-!
# Weakly regular sequences near a prime

Over a Noetherian ring, a finite sequence that is weakly regular on `A_p ⧸ I A_p` is weakly regular
on `A_q ⧸ I A_q` for every prime `q` in a principal open neighbourhood `D(s)` of `p`
(`RingTheory.Sequence.exists_notMem_isWeaklyRegular`).
-/

@[expose] public section

open Pointwise

universe u

namespace Ideal

/-- Dividing `R ⧸ J` by the multiples of `y` gives `R ⧸ (J ⊔ (y))`. -/
noncomputable def quotSMulTopQuotientEquiv {R : Type u} [CommRing R] (J : Ideal R) (y : R) :
    QuotSMulTop y (R ⧸ J) ≃ₗ[R] R ⧸ (J ⊔ Ideal.span {y}) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [← Submodule.ideal_span_singleton_smul, ← Submodule.range_mkQ J, ← Submodule.map_top,
      ← Submodule.map_smul'', Ideal.smul_eq_mul, Ideal.mul_top])).trans
    (Submodule.quotientQuotientEquivQuotientSup J (Ideal.span {y}))

end Ideal

namespace RingTheory.Sequence

/-- **Clearing denominators for a regular element.** If `x` is a nonzerodivisor on `A_p ⧸ I A_p`,
then one element `s ∉ p` satisfies `s a ∈ I` whenever `x a ∈ I`: the ideal of all such `a` is
finitely generated, and each generator lies in `I A_p`. -/
private theorem exists_notMem_forall_mul_mem {A : Type u} [CommRing A] [IsNoetherianRing A]
    (p I : Ideal A) [p.IsPrime] (x : A)
    (h : IsSMulRegular (Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p)))
      (algebraMap A (Localization.AtPrime p) x)) :
    ∃ s ∉ p, ∀ a, x * a ∈ I → s * a ∈ I := by
  classical
  set J : Ideal A := Submodule.comap (LinearMap.mulLeft A x) I with hJ
  have hJmem : ∀ a, a ∈ J ↔ x * a ∈ I := fun a ↦ Iff.rfl
  have hloc : ∀ a ∈ J, ∃ s ∉ p, s * a ∈ I := by
    intro a ha
    have h0 : algebraMap A (Localization.AtPrime p) a ∈
        I.map (algebraMap A (Localization.AtPrime p)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      refine h.right_eq_zero_of_smul ?_
      rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, ← map_mul,
        Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_map_of_mem _ ((hJmem a).mp ha)
    obtain ⟨m, hm, hma⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl _ I a).mp h0
    exact ⟨m, hm, hma⟩
  obtain ⟨t, ht⟩ : J.FG := IsNoetherian.noetherian J
  choose! c hcp hcI using hloc
  refine ⟨∏ a ∈ t, c a, ?_, ?_⟩
  · intro hmem
    obtain ⟨a, ha, hca⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp hmem
    exact hcp a (ht ▸ Ideal.subset_span ha) hca
  · intro a ha
    have hle : J ≤ Submodule.comap (LinearMap.mulLeft A (∏ a ∈ t, c a)) I := by
      rw [← ht, Ideal.span_le]
      intro b hb
      change (∏ a ∈ t, c a) * b ∈ I
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem c hb
      rw [hd, mul_comm (c b) d, mul_assoc]
      exact I.mul_mem_left _ (hcI b (ht ▸ Ideal.subset_span hb))
    exact hle ((hJmem a).mpr ha)

/-- If `s ∉ q` satisfies `s a ∈ I` whenever `x a ∈ I`, then `x` is a nonzerodivisor on
`A_q ⧸ I A_q`. -/
private theorem isSMulRegular_quotient_of_forall_mul_mem {A : Type u} [CommRing A] (q I : Ideal A)
    [q.IsPrime] (x s : A) (hs : s ∉ q) (h : ∀ a, x * a ∈ I → s * a ∈ I) :
    IsSMulRegular (Localization.AtPrime q ⧸ I.map (algebraMap A (Localization.AtPrime q)))
      (algebraMap A (Localization.AtPrime q) x) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro m hm
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
  obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    Submodule.Quotient.mk_eq_zero, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff] at hm
  obtain ⟨c, hc, hcx⟩ := hm
  rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalization.mk'_mem_map_algebraMap_iff]
  refine ⟨s * c, q.primeCompl.mul_mem hs hc, ?_⟩
  rw [mul_assoc]
  refine h _ ?_
  rwa [mul_left_comm]

/-- **Weakly regular sequences spread out.** If a finite sequence in a Noetherian ring `A` is
weakly regular on `A_p ⧸ I A_p`, there is `s ∉ p` such that it is weakly regular on `A_q ⧸ I A_q`
for every prime `q` not containing `s`. By induction on the sequence, adding its elements to `I`
one at a time and clearing denominators for each.

This is a standard spreading-out argument; no source is cited for it. -/
theorem exists_notMem_isWeaklyRegular {A : Type u} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] : ∀ (xs : List A) (I : Ideal A),
      RingTheory.Sequence.IsWeaklyRegular
        (Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p)))
        (xs.map (algebraMap A (Localization.AtPrime p))) →
      ∃ s ∉ p, ∀ (q : Ideal A) [q.IsPrime], s ∉ q →
        RingTheory.Sequence.IsWeaklyRegular
          (Localization.AtPrime q ⧸ I.map (algebraMap A (Localization.AtPrime q)))
          (xs.map (algebraMap A (Localization.AtPrime q)))
  | [], I, _ => ⟨1, fun h ↦ (inferInstance : p.IsPrime).ne_top ((Ideal.eq_top_iff_one p).mpr h),
      fun q _ _ ↦ RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  | x :: xs, I, h => by
    rw [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff] at h
    obtain ⟨hx, hxs⟩ := h
    obtain ⟨s₁, hs₁, h₁⟩ := exists_notMem_forall_mul_mem p I x hx
    have hsup : ∀ (q : Ideal A) [q.IsPrime],
        I.map (algebraMap A (Localization.AtPrime q)) ⊔
          Ideal.span {algebraMap A (Localization.AtPrime q) x} =
        (I ⊔ Ideal.span {x}).map (algebraMap A (Localization.AtPrime q)) := by
      intro q _
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    have e : ∀ (q : Ideal A) [q.IsPrime],
        QuotSMulTop (algebraMap A (Localization.AtPrime q) x)
          (Localization.AtPrime q ⧸ I.map (algebraMap A (Localization.AtPrime q)))
          ≃ₗ[Localization.AtPrime q] Localization.AtPrime q ⧸
            (I ⊔ Ideal.span {x}).map (algebraMap A (Localization.AtPrime q)) := fun q _ ↦
      (Ideal.quotSMulTopQuotientEquiv _ _).trans (Submodule.quotEquivOfEq _ _ (hsup q))
    obtain ⟨s₂, hs₂, h₂⟩ := exists_notMem_isWeaklyRegular p xs (I ⊔ Ideal.span {x})
      (((e p).isWeaklyRegular_congr _).mp hxs)
    refine ⟨s₁ * s₂, fun hmem ↦ (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim hs₁ hs₂,
      fun q _ hq ↦ ?_⟩
    rw [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨isSMulRegular_quotient_of_forall_mul_mem q I x s₁
        (fun h' ↦ hq (Ideal.mul_mem_right _ _ h')) h₁,
      ((e q).isWeaklyRegular_congr _).mpr (h₂ q fun h' ↦ hq (Ideal.mul_mem_left _ _ h'))⟩

end RingTheory.Sequence
