/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Descent

/-!
# Displacements of odd order

Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at most `m` fixed points, whose
displacements `x⁻¹ σ²(x)` generate a nilpotent subgroup of odd order. Then the displacements of a
`σ`-stable subgroup of index bounded in terms of `m` generate a subgroup of class at most `208`
(`exists_class_le_of_odd`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.OddCase

open Subgroup AssociatedLieRing LieBridge Automorphisms Descent StableSubgroups StabilityFour
open GradedLieRing

private theorem Stable.anti {L : Type*} [LieRing L] {V₁ V₃ : AddSubgroup L} {g g' : ℕ}
    (h : Stable V₁ V₃ g')
    (hg : g ≤ g') : Stable V₁ V₃ g := fun X₁ X₃ h1 h3 => h X₁ X₃ (h1.trans hg) (h3.trans hg)

private theorem StableFour.anti {L : Type*} [LieRing L] {V₁ V₃ N : AddSubgroup L} {g g' : ℕ}
    (h : StableFour V₁ V₃ N g') (hg : g ≤ g') : StableFour V₁ V₃ N g :=
  fun X₁ X₃ h1 h3 => h X₁ X₃ (h1.trans hg) (h3.trans hg)

/-- A bound for the number of elements of weight zero in the Gaussian extension, for a finite group
of class at most `4 r + 13` and an automorphism with at most `m` fixed points. -/
private def wtBound (m r : ℕ) : ℕ := m ^ (2 * (4 * r + 13 + 2))

/-- The index at which the condition `Stable` is tested. -/
private def testTwo (m r : ℕ) : ℕ := genIndex (wtBound m r) (4 * r + 13 + 1) (98 + 6 * wtBound m r)

/-- The index at which the condition `StableFour` is tested. -/
private def testFour (m r : ℕ) : ℕ := genIndex (wtBound m r) (4 * r + 13 + 1) (2 * (4 * r + 9))

/-- The index bound for one step of the descent. -/
private noncomputable def stepBound (m r : ℕ) : ℕ :=
  dropTwo m (4 * r + 13) (testTwo m r) + dropFour m (4 * r + 13) (testFour m r) + 1

/-- For `r = 49`, the index bound in `exists_class_le_of_odd`, for an automorphism with at most `m`
fixed points. -/
@[no_expose] noncomputable def oddBound (m r : ℕ) : ℕ := (fun b => b * stepBound m r)^[2 * m] 1

variable {G : Type*} [Group G]

/-- If `disp σ ⊤` has odd order, then `disp σ H` has odd order. -/
private theorem odd_card_disp (σ : MulAut G) (hodd : Odd (Nat.card (disp σ (⊤ : Subgroup G))))
    (H : Subgroup G) : Odd (Nat.card (disp σ H)) :=
  Odd.of_dvd_nat hodd (card_dvd_of_le (disp_mono σ le_top))

variable [Finite G]

private theorem one_le_wtBound (σ : MulAut G) {m : ℕ} (hm : Nat.card {x : G // σ x = x} ≤ m)
    (r : ℕ) :
    1 ≤ wtBound m r :=
  Nat.one_le_pow _ _ (le_trans (Nat.card_pos_iff.mpr ⟨⟨⟨1, map_one σ⟩⟩, inferInstance⟩) hm)

/-- Let `H` be a `σ`-stable subgroup of a finite group. The subgroups `V₁` and `V₃` for the quotient
of `disp σ H` by the term `4 r + 13` of its lower central series satisfy `Stable` at the index
`testTwo m r` and, modulo the elements killed by `r` letters of degree one, `StableFour` at the
index `testFour m r`. -/
private def Good (σ : MulAut G) (m r : ℕ) (H : {H : Subgroup G // ∀ x ∈ H, σ x ∈ H}) : Prop :=
  Stable (V₁ (barAut (dispAut σ H.1 H.2) (4 * r + 13)))
      (V₃ (barAut (dispAut σ H.1 H.2) (4 * r + 13))) (testTwo m r) ∧
    StableFour (V₁ (barAut (dispAut σ H.1 H.2) (4 * r + 13)))
      (V₃ (barAut (dispAut σ H.1 H.2) (4 * r + 13))) (deepSub _ r) (testFour m r)

/-- **Stability is reached.** Let `σ` be an automorphism of a finite group with `σ⁴ = 1` and at most
`m` fixed points, such that `disp σ ⊤` has odd order, and let `r ≥ 49`. Then some `σ`-stable
subgroup of index at most `oddBound m r` satisfies `Good`. -/
private theorem exists_good (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m r : ℕ} (hr : 49 ≤ r)
    (hm : Nat.card {x : G // σ x = x} ≤ m) (hodd : Odd (Nat.card (disp σ (⊤ : Subgroup G)))) :
    ∃ H : {H : Subgroup G // ∀ x ∈ H, σ x ∈ H}, H.1.index ≤ oddBound m r ∧ Good σ m r H := by
  have hfix : ∀ i (H : Subgroup G), fixLcs σ i H ≤ m := fun i H =>
    (Nat.card_le_card_of_injective
      (fun x : {x : G // x ∈ (disp σ H).lowerCentralSeries i ∧ σ x = x} =>
        (⟨x.1, x.2.2⟩ : {x : G // σ x = x})) fun a b h =>
      Subtype.ext (congrArg (fun u : {x : G // σ x = x} => (u : G)) h)).trans hm
  have hW := one_le_wtBound σ hm r
  refine exists_good_of_descent (fun H b => H.1.index ≤ b) (Good σ m r)
    (fun H => fixLcs σ 1 H.1 + fixLcs σ 3 H.1) (fun b => b * stepBound m r)
    (fun b => Nat.le_mul_of_pos_right b (Nat.succ_pos _)) (fun _ _ _ h h' => h.trans h')
    (fun H b hb hns => ?_) (2 * m) ⟨⊤, fun _ _ => mem_top _⟩ 1 ?_ (by rw [index_top])
  · have hoddH := odd_card_disp σ hodd H.1
    have hodd' : Odd (Nat.card (disp σ H.1 ⧸
        (⊤ : Subgroup (disp σ H.1)).lowerCentralSeries (4 * r + 13))) :=
      Odd.of_dvd_nat hoddH (card_quotient_dvd_card _)
    by_cases h2 : Stable (V₁ (barAut (dispAut σ H.1 H.2) (4 * r + 13)))
        (V₃ (barAut (dispAut σ H.1 H.2) (4 * r + 13))) (testTwo m r)
    · have h4 : ¬ StableFour (V₁ (barAut (dispAut σ H.1 H.2) (4 * r + 13)))
          (V₃ (barAut (dispAut σ H.1 H.2) (4 * r + 13))) (deepSub _ r) (testFour m r) := fun h =>
        hns ⟨h2, h⟩
      have hcard := card_fixed_barAut_le σ hm H.2 (4 * r + 13)
      have h13 := lie_mem_deepSub_of_stable hodd' (barAut (dispAut σ H.1 H.2) (4 * r + 13))
        (barAut_sq_mul_mem σ hσ4 H.2 (4 * r + 13)) (lcs_quotient_eq_bot (4 * r + 13))
        (Stable.anti h2 (genIndex_mono hW (Nat.pow_le_pow_left hcard _)
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _)) _)))
      obtain ⟨H', hH'H, hH'σ, hi, hlt⟩ := exists_drop_four σ hσ4 hm H.2 hoddH (by omega)
        (fun a ha b hb => Killed.of_le (h13 a ha b hb) hr) h4
      refine ⟨⟨H', hH'σ⟩, ?_, ?_⟩
      · change H'.index ≤ b * stepBound m r
        rw [← relIndex_mul_index hH'H, mul_comm]
        exact Nat.mul_le_mul hb (hi.trans (by unfold stepBound; omega))
      · exact Nat.add_lt_add_of_le_of_lt (fixLcs_mono σ 1 hH'H) hlt
    · obtain ⟨H', hH'H, hH'σ, hi, hlt⟩ := exists_drop_two σ hσ4 hm H.2 hoddH (by omega) h2
      refine ⟨⟨H', hH'σ⟩, ?_, ?_⟩
      · change H'.index ≤ b * stepBound m r
        rw [← relIndex_mul_index hH'H, mul_comm]
        exact Nat.mul_le_mul hb (hi.trans (by unfold stepBound; omega))
      · exact Nat.add_lt_add_of_lt_of_le hlt (fixLcs_mono σ 3 hH'H)
  · have h1 := hfix 1 ⊤
    have h3 := hfix 3 ⊤
    change fixLcs σ 1 ⊤ + fixLcs σ 3 ⊤ ≤ 2 * m
    omega

/-- **Displacements of odd order.** Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1`
and at most `m` fixed points, such that `disp σ ⊤` is nilpotent of odd order. Then for some
`σ`-stable subgroup `H` of index at most `oddBound m 49`, the subgroup `disp σ H` has class at most
`208`. -/
theorem exists_class_le_of_odd (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) [hnil : Group.IsNilpotent (disp σ (⊤ : Subgroup G))]
    (hodd : Odd (Nat.card (disp σ (⊤ : Subgroup G)))) :
    ∃ H : Subgroup G, H.index ≤ oddBound m 49 ∧ (∀ x ∈ H, σ x ∈ H) ∧
      (disp σ H).lowerCentralSeries (4 * 49 + 12) = ⊥ := by
  suffices h : ∀ r, 49 ≤ r → ∃ H : Subgroup G, H.index ≤ oddBound m r ∧ (∀ x ∈ H, σ x ∈ H) ∧
      (disp σ H).lowerCentralSeries (4 * r + 12) = ⊥ from h 49 le_rfl
  intro r hr
  obtain ⟨⟨H, hH⟩, hi, h2, h4⟩ := exists_good σ hσ4 hr hm hodd
  refine ⟨H, hi, hH, ?_⟩
  have hW := one_le_wtBound σ hm r
  have hoddH := odd_card_disp σ hodd H
  have : Group.IsNilpotent (disp σ H) :=
    Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe (disp_mono σ (le_top (a := H))))
  have hcard := card_fixed_barAut_le σ hm hH (4 * r + 13)
  have h3 := lowerCentralSeries_eq_bot_of_stable' (G := disp σ H) hoddH (dispAut σ H hH)
    (dispAut_sq_mul_mem_wt σ hσ4 hH) (r := r) hr (Jc := deepSub _ r)
    (fun u hu => Killed.mono (fun z hz => by
      rcases hz with hz | hz
      exacts [hz.2, hz.2]) hu)
    (Stable.anti h2 (genIndex_mono hW (Nat.pow_le_pow_left hcard _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _)) _)))
    (StableFour.anti h4 (genIndex_mono hW (Nat.pow_le_pow_left hcard _) le_rfl))
  have h5 : ((⊤ : Subgroup (disp σ H)).lowerCentralSeries (4 * r + 12)).map (disp σ H).subtype =
      (disp σ H).lowerCentralSeries (4 * r + 12) := by
    rw [map_lowerCentralSeries, ← MonoidHom.range_eq_map, range_subtype]
  rw [← h5, h3, Subgroup.map_bot]

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.OddCase
