/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ErdosProblem92.ResidueFactors
import Mathlib.Tactic.Choose

/-!
# Counting distinct representatives of oriented ideals

For an element `x` let `X` and `Y` be the sets of pairs in which it vanishes at
the first and the second prime, respectively. The norm pays for the union once
and the intersection once more. Only the bits in the intersection can vary.
-/

open NumberField Module Finset

namespace NumberField.RadicalTower

variable {K : Type} [Field K] [NumberField K] (c : 𝓞 K ≃+* 𝓞 K)
variable {S : Finset (Ideal (𝓞 K))}

open Classical in
private noncomputable def selected (X Y : Finset (Ideal (𝓞 K))) : Ideal (𝓞 K) :=
  ∏ P ∈ X ∪ Y.image (Ideal.comap c), P

omit [NumberField K] in
open Classical in
private theorem selected_eq (hs : ∀ P ∈ S, Ideal.comap c P ∉ S)
    {X Y : Finset (Ideal (𝓞 K))} (hx : X ⊆ S) (hy : Y ⊆ S) :
    selected c X Y = (∏ P ∈ X, P) * ∏ P ∈ Y, Ideal.comap c P := by
  have hdis : Disjoint X (Y.image (Ideal.comap c)) := by
    refine disjoint_left.mpr ?_
    intro P hp hp'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hp'
    exact hs Q (hy hQ) (hx hp)
  rw [selected, prod_union hdis, prod_image
    (Ideal.comap_injective_of_surjective c c.surjective).injOn]

omit [NumberField K] in
open Classical in
private theorem mem_selected (hm : ∀ P ∈ S, P.IsMaximal)
    {X Y : Finset (Ideal (𝓞 K))} (hx : X ⊆ S) (hy : Y ⊆ S) (x : 𝓞 K) :
    x ∈ selected c X Y ↔ (∀ P ∈ X, x ∈ P) ∧ (∀ P ∈ Y, c x ∈ P) := by
  have hmax : ∀ P ∈ X ∪ Y.image (Ideal.comap c), P.IsMaximal := by
    intro P hP
    rcases mem_union.mp hP with hP | hP
    · exact hm _ (hx hP)
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP
    exact (Ideal.isMaximal_comap_iff_of_bijective c c.bijective).mpr (hm Q (hy hQ))
  rw [selected, mem_product hmax]
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Ideal.mem_comap]

open Classical in
private theorem norm_selected (hs : ∀ P ∈ S, Ideal.comap c P ∉ S)
    {X Y : Finset (Ideal (𝓞 K))} (hx : X ⊆ S) (hy : Y ⊆ S) :
    (selected c X Y).absNorm =
      (∏ P ∈ X ∪ Y, P.absNorm) * ∏ P ∈ X ∩ Y, P.absNorm := by
  rw [selected_eq c hs hx hy, map_mul, map_prod, map_prod, prod_union_inter]
  simp only [norm_comap]

open Classical in
private theorem norm_pairs {M : ℕ} (he : (∏ P ∈ S, P * Ideal.comap c P) =
    Ideal.span {(M : 𝓞 K)}) : (∏ P ∈ S, P.absNorm) ^ 2 = M ^ finrank ℚ K := by
  have h := congrArg Ideal.absNorm he
  simpa only [map_prod, map_mul, norm_comap, prod_mul_distrib, sq, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] using h

open Classical in
private theorem norm_orientation (hs : ∀ P ∈ S, Ideal.comap c P ∉ S)
    {T : Finset (Ideal (𝓞 K))} (ht : T ⊆ S) :
    (selected c T (S \ T)).absNorm = ∏ P ∈ S, P.absNorm := by
  rw [selected_eq c hs ht sdiff_subset, map_mul, map_prod, map_prod, mul_comm]
  simp only [norm_comap, prod_sdiff ht]

omit [NumberField K] in
open Classical in
private theorem conjugate_product (hc : Function.Involutive c) (hm : ∀ P ∈ S, P.IsMaximal)
    (hs : ∀ P ∈ S, Ideal.comap c P ∉ S) {M : ℕ}
    (he : (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {(M : 𝓞 K)})
    {T : Finset (Ideal (𝓞 K))} (ht : T ⊆ S) {x : 𝓞 K} (hx : x ∈ selected c T (S \ T)) :
    (M : 𝓞 K) ∣ x * c x := by
  have hall : selected c S S = Ideal.span {(M : 𝓞 K)} := by
    rw [selected_eq c hs (Subset.refl _) (Subset.refl _), ← prod_mul_distrib, he]
  obtain ⟨h₁, h₂⟩ := (mem_selected c hm ht sdiff_subset x).mp hx
  rw [← Ideal.mem_span_singleton, ← hall, mem_selected c hm (Subset.refl _) (Subset.refl _)]
  have hp : ∀ P ∈ S, x * c x ∈ P := by
    intro P hP
    by_cases he : P ∈ T
    · exact P.mul_mem_right _ (h₁ _ he)
    · exact P.mul_mem_left _ (h₂ _ (mem_sdiff.mpr ⟨hP, he⟩))
  exact ⟨hp, by rw [map_mul, hc, mul_comm]; exact hp⟩

open Classical in
private theorem count_fiber (hm : ∀ P ∈ S, P.IsMaximal) (hn : ∀ P ∈ S, 2 ≤ P.absNorm)
    (hs : ∀ P ∈ S, Ideal.comap c P ∉ S) (F : Finset (Finset (Ideal (𝓞 K))))
    (hf : F.Nonempty) {x : 𝓞 K} (hx : x ≠ 0)
    (h : ∀ T ∈ F, T ⊆ S ∧ x ∈ selected c T (S \ T)) :
    (∏ P ∈ S, P.absNorm) * F.card ≤ (Algebra.norm ℤ x).natAbs := by
  let X := S.filter fun P ↦ x ∈ P
  let Y := S.filter fun P ↦ c x ∈ P
  have hX : X ⊆ S := filter_subset _ _
  have hY : Y ⊆ S := filter_subset _ _
  have bounds : ∀ T ∈ F, T ⊆ X ∧ S \ T ⊆ Y := by
    intro T hT
    obtain ⟨ht, hmem⟩ := h T hT
    obtain ⟨ha, hb⟩ := (mem_selected c hm ht sdiff_subset x).mp hmem
    exact ⟨fun P hp ↦ mem_filter.mpr ⟨ht hp, ha P hp⟩,
      fun P hp ↦ mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hb P hp⟩⟩
  have hun : X ∪ Y = S := by
    obtain ⟨T, hT⟩ := hf
    apply Subset.antisymm (union_subset hX hY)
    intro P hp
    by_cases ht : P ∈ T
    · exact mem_union_left _ ((bounds T hT).1 ht)
    · exact mem_union_right _ ((bounds T hT).2 (mem_sdiff.mpr ⟨hp, ht⟩))
  have hcard : F.card ≤ (X ∩ Y).powerset.card := by
    apply card_le_card_of_injOn (fun T ↦ T ∩ Y)
    · exact fun T hT ↦ mem_powerset.mpr (inter_subset_inter (bounds T hT).1 (Subset.refl _))
    · intro A hA B hB he
      change A ∩ Y = B ∩ Y at he
      ext P
      by_cases hy : P ∈ Y
      · simpa [hy] using (show P ∈ A ∩ Y ↔ P ∈ B ∩ Y by rw [he])
      · have hb (T) (hT : T ∈ F) : P ∈ T ↔ P ∈ S :=
          ⟨fun hp ↦ (h T hT).1 hp, fun hp ↦ by
            by_contra he'
            exact hy ((bounds T hT).2 (mem_sdiff.mpr ⟨hp, he'⟩))⟩
        exact (hb A hA).trans (hb B hB).symm
  have hmem : x ∈ selected c X Y := (mem_selected c hm hX hY x).mpr
    ⟨fun _ hp ↦ (mem_filter.mp hp).2, fun _ hp ↦ (mem_filter.mp hp).2⟩
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_singleton, norm_selected c hs hX hY, hun] at hd
  have hnz : (Algebra.norm ℤ x).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (mt Algebra.norm_eq_zero_iff.mp hx)
  apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd)
  apply Nat.mul_le_mul_left
  apply hcard.trans
  rw [card_powerset, ← prod_const]
  exact prod_le_prod fun P hp ↦ hn P (hX (mem_inter.mp hp).1)

/-- Suppose an involutive ring automorphism of the integers of a number field `K` pairs
all the distinct maximal ideals in a factorization of `(M)`, with `S` containing one ideal
per pair and each norm at least two. Suppose every ideal of norm `I` with `I² = M ^ [K:ℚ]`
contains a nonzero element satisfying `U` of absolute norm at most `C * I`. Then a finite set
of nonzero integers satisfying `U` has cardinality times `C` at least `2 ^ #S`, and each of
its elements times its image under the automorphism is divisible by `M`. -/
public theorem oriented_elements (hc : Function.Involutive c)
    (hs : ∀ P ∈ S, P.IsMaximal ∧ 2 ≤ P.absNorm ∧ Ideal.comap c P ∉ S) {M C : ℕ}
    (he : (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {(M : 𝓞 K)}) (U : 𝓞 K → Prop)
    (h : ∀ A : Ideal (𝓞 K), A.absNorm ^ 2 = M ^ finrank ℚ K →
      ∃ x ∈ A, x ≠ 0 ∧ U x ∧ (Algebra.norm ℤ x).natAbs ≤ C * A.absNorm) :
    ∃ W : Finset (𝓞 K), 2 ^ S.card ≤ W.card * C ∧
      ∀ x ∈ W, x ≠ 0 ∧ U x ∧ (M : 𝓞 K) ∣ x * c x := by
  classical
  have hm := fun P hP ↦ (hs P hP).1
  have hn := fun P hP ↦ (hs P hP).2.1
  have hd := fun P hP ↦ (hs P hP).2.2
  have hex (T : Finset (Ideal (𝓞 K))) (ht : T ∈ S.powerset) :
      ∃ x ∈ selected c T (S \ T), x ≠ 0 ∧ U x ∧
        (Algebra.norm ℤ x).natAbs ≤ C * ∏ P ∈ S, P.absNorm := by
    have ha := norm_orientation c hd (mem_powerset.mp ht)
    rw [← ha]
    exact h _ (by rw [ha, norm_pairs c he])
  choose! f hf hne hu hb using hex
  refine ⟨S.powerset.image f, ?_, ?_⟩
  · rw [← card_powerset, card_eq_sum_card_image f S.powerset]
    calc
      _ ≤ ∑ _x ∈ S.powerset.image f, C := by
        apply sum_le_sum
        intro x hx
        obtain ⟨T, ht, rfl⟩ := mem_image.mp hx
        have hp : 0 < ∏ P ∈ S, P.absNorm := prod_pos fun P hP ↦ by have := hn P hP; omega
        apply Nat.le_of_mul_le_mul_left _ hp
        rw [mul_comm _ C]
        refine le_trans (count_fiber c hm hn hd (S.powerset.filter fun A ↦ f A = f T)
          ⟨T, mem_filter.mpr ⟨ht, rfl⟩⟩ (hne T ht) ?_) (hb T ht)
        intro A hA
        obtain ⟨hA', hAT⟩ := mem_filter.mp hA
        exact ⟨mem_powerset.mp hA', hAT ▸ hf A hA'⟩
      _ = _ := by rw [sum_const, smul_eq_mul]
  · intro x hx
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hx
    exact ⟨hne T ht, hu T ht, conjugate_product c hc hm hd he (mem_powerset.mp ht) (hf T ht)⟩

end NumberField.RadicalTower
