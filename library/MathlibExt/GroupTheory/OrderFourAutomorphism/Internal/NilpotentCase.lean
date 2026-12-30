/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.OddCase
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.TwoPart
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.ReductionBound
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# The nilpotent case

Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at most `m` fixed points, whose
displacements `x⁻¹ σ²(x)` generate a nilpotent subgroup. Then the displacements of a `σ`-stable
subgroup of index bounded in terms of `m` generate a subgroup of class at most `208`
(`exists_class_le`). Dividing by the odd part or by the 2-part of the displacement subgroup gives
displacement subgroups in the quotients that are respectively a 2-group and a group of odd order.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.NilpotentCase

open Subgroup Automorphisms OddCase ReductionBound TwoPart

section Parts

variable {D : Type*} [Group D] [Finite D]

omit [Finite D] in
/-- Let `N` be a normal subgroup with `Nat.card N` coprime to `N.index`. Then `x` lies in `N`
exactly when `x ^ Nat.card N = 1`. -/
private theorem mem_iff_pow_card (N : Subgroup D) [hN : N.Normal] (h : (Nat.card N).Coprime N.index)
    {x : D} : x ∈ N ↔ x ^ Nat.card N = 1 := by
  constructor
  · intro hx
    have h1 : (⟨x, hx⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
    exact congrArg Subtype.val h1
  · intro hx
    refine (QuotientGroup.eq_one_iff x).mp ?_
    have h1 : (x : D ⧸ N) ^ Nat.card N = 1 := by rw [← QuotientGroup.mk_pow, hx]; rfl
    have h2 : (x : D ⧸ N) ^ N.index = 1 := by rw [index_eq_card]; exact pow_card_eq_one'
    have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
    rwa [Nat.Coprime.gcd_eq_one h, pow_one] at h3

/-- **The 2-part and the odd part.** A finite nilpotent group has normal subgroups `P` and `O` with
trivial intersection, each of order coprime to its index, such that `P` has odd index and the index
of `O` is a power of two. -/
private theorem exists_two_odd [hD : Group.IsNilpotent D] : ∃ P O :
    Subgroup D, P.Normal ∧ O.Normal ∧
    (Nat.card P).Coprime P.index ∧ (Nat.card O).Coprime O.index ∧ Disjoint P O ∧ Odd P.index ∧
      ∃ n, O.index = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 D := default
  have hSyl : ∀ (p : ℕ) (_ : Fact p.Prime) (Q : Sylow p D), (Q : Subgroup D).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := D)).out 1 4).mp hD
  have hPn : (P : Subgroup D).Normal := hSyl 2 inferInstance P
  have hcop := P.card_coprime_index
  obtain ⟨O, hO⟩ := exists_right_complement'_of_coprime hcop
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hOi : O.index = Nat.card P := hO.index_eq_card
  have hOc : Nat.card O = (P : Subgroup D).index := (hO.symm.index_eq_card).symm
  have hodd : Odd (P : Subgroup D).index := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact P.not_dvd_index
  have hcomm : ∀ x ∈ (P : Subgroup D), ∀ y ∈ O, x * y = y * x := by
    intro x hx y hy
    refine Group.IsNilpotent.commute_of_orderOf_coprime (Nat.Coprime.of_dvd ?_ ?_ hcop)
    · exact Subgroup.orderOf_dvd_natCard _ hx
    · rw [← hOc]
      exact Subgroup.orderOf_dvd_natCard _ hy
  have hOn : O.Normal := ⟨fun y hy g => by
    obtain ⟨⟨⟨x, hx⟩, ⟨z, hz⟩⟩, hg⟩ := hO.2 g
    have hg' : x * z = g := hg
    subst hg'
    have h1 := mul_mem (mul_mem hz hy) (inv_mem hz)
    have h2 : x * z * y * (x * z)⁻¹ = z * y * z⁻¹ := by
      have h3 := hcomm x hx _ h1
      calc x * z * y * (x * z)⁻¹ = x * (z * y * z⁻¹) * x⁻¹ := by group
        _ = z * y * z⁻¹ := by rw [h3, mul_inv_cancel_right]
    rw [h2]
    exact h1⟩
  refine ⟨P, O, hPn, hOn, hcop, ?_, hO.disjoint, hodd, n, by rw [hOi, hn]⟩
  rw [hOi, hOc]
  exact hcop.symm

end Parts

section Lift

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- Let `N` be a normal subgroup of a normal subgroup `D`, with `Nat.card N` coprime to the index of
`N` in `D`. Then `N` is normal in the whole group. -/
private theorem map_normal {D : Subgroup G} [hDn : D.Normal] (N : Subgroup D) [N.Normal]
    (h : (Nat.card N).Coprime N.index) : (N.map D.subtype).Normal := ⟨by
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨⟨g * x * g⁻¹, hDn.conj_mem _ x.2 g⟩, (mem_iff_pow_card N h).mpr (Subtype.ext ?_), rfl⟩
  have h1 := congrArg Subtype.val ((mem_iff_pow_card N h).mp hx)
  change (g * (x : G) * g⁻¹) ^ Nat.card N = 1
  rw [conj_pow]
  change g * ((x ^ Nat.card N : D) : G) * g⁻¹ = 1
  rw [h1, OneMemClass.coe_one, mul_one, mul_inv_cancel]⟩

omit [Finite G] in
/-- Let `N` be a normal subgroup of a `σ`-stable subgroup `D`, with `Nat.card N` coprime to the
index of `N` in `D`. Then `N` is `σ`-stable. -/
private theorem map_stable (σ : MulAut G) {D : Subgroup G} (hD : ∀ x ∈ D, σ x ∈ D) (N : Subgroup D)
    [N.Normal] (h : (Nat.card N).Coprime N.index) :
    ∀ x ∈ N.map D.subtype, σ x ∈ N.map D.subtype := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨σ x, hD _ x.2⟩, (mem_iff_pow_card N h).mpr (Subtype.ext ?_), rfl⟩
  have h1 := congrArg Subtype.val ((mem_iff_pow_card N h).mp hx)
  change (σ (x : G)) ^ Nat.card N = 1
  rw [← map_pow]
  change σ ((x ^ Nat.card N : D) : G) = 1
  rw [h1]
  exact map_one σ

/-- Let `N` be a `σ`-stable normal subgroup of a finite group. The displacement subgroup of the
quotient by `N`, for the automorphism induced by `σ`, is the image of `disp σ ⊤`. -/
private theorem disp_quotient (σ : MulAut G) (N : Subgroup G) [N.Normal] (hN : ∀ x ∈ N, σ x ∈ N) :
    disp (quotientAut σ N hN) ⊤ = (disp σ ⊤).map (QuotientGroup.mk' N) := by
  refine le_antisymm ((closure_le _).mpr ?_) ?_
  · rintro _ ⟨c, -, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    exact ⟨_, mem_disp (mem_top x), rfl⟩
  · have h := map_disp_comap_le σ N hN ⊤
    rwa [comap_top] at h

/-- Let `N` be a subgroup of `disp σ ⊤` that is normal and `σ`-stable in the finite group `G`. The
displacement subgroup of `G / N`, for the automorphism induced by `σ`, has order equal to the index
of `N` in `disp σ ⊤`. -/
private theorem card_disp_quotient (σ : MulAut G) (N : Subgroup (disp σ (⊤ : Subgroup G)))
    [hn : (N.map (disp σ (⊤ : Subgroup G)).subtype).Normal]
    (hN : ∀ x ∈ N.map (disp σ (⊤ : Subgroup G)).subtype,
      σ x ∈ N.map (disp σ (⊤ : Subgroup G)).subtype) :
    Nat.card (disp (quotientAut σ (N.map (disp σ (⊤ : Subgroup G)).subtype) hN) ⊤) = N.index := by
  rw [disp_quotient, ← relIndex_ker, QuotientGroup.ker_mk']
  change ((N.map (disp σ (⊤ : Subgroup G)).subtype).comap (disp σ (⊤ : Subgroup G)).subtype).index
    = N.index
  rw [comap_map_eq_self_of_injective (subtype_injective _)]

/-- Let `N` be a `σ`-stable normal subgroup of a finite group `G`. If `G / N` has a stable subgroup
of index at most `b` whose displacement subgroup has class at most `h`, then `G` has a `σ`-stable
subgroup `H` of index at most `b` such that `γ_{h+1}(disp σ H) ≤ N`. -/
private theorem exists_comap (σ : MulAut G) (N : Subgroup G) [N.Normal] (hN : ∀ x ∈ N, σ x ∈ N)
    {b h : ℕ} (hH : ∃ H : Subgroup (G ⧸ N), H.index ≤ b ∧ (∀ x ∈ H, quotientAut σ N hN x ∈ H) ∧
      (disp (quotientAut σ N hN) H).lowerCentralSeries h = ⊥) :
    ∃ H : Subgroup G, H.index ≤ b ∧ (∀ x ∈ H, σ x ∈ H) ∧ (disp σ H).lowerCentralSeries h ≤ N := by
  obtain ⟨H, hi, hσ, hh⟩ := hH
  refine ⟨H.comap (QuotientGroup.mk' N), ?_, fun x hx => hσ _ hx,
    lowerCentralSeries_le_of_map_le (map_disp_comap_le σ N hN H) hh⟩
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
  exact hi

omit [Finite G] in
/-- If `a ≤ b`, `γ_{a+1}(disp σ H₁) ≤ O` and `γ_{b+1}(disp σ H₂) ≤ P`, then
`γ_{b+1}(disp σ (H₁ ⊓ H₂)) ≤ O ⊓ P`. -/
private theorem lcs_disp_inf_le (σ : MulAut G) {H₁ H₂ O P : Subgroup G} {a b : ℕ} (hab : a ≤ b)
    (h₁ : (disp σ H₁).lowerCentralSeries a ≤ O) (h₂ : (disp σ H₂).lowerCentralSeries b ≤ P) :
    (disp σ (H₁ ⊓ H₂)).lowerCentralSeries b ≤ O ⊓ P := fun _ hx =>
  ⟨h₁ (lowerCentralSeries_antitone _ hab (lowerCentralSeries_mono b (disp_mono σ inf_le_left) hx)),
    h₂ (lowerCentralSeries_mono b (disp_mono σ inf_le_right) hx)⟩

end Lift

/-- **The nilpotent case.** Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at
most `m` fixed points, such that `disp σ ⊤` is nilpotent. Then for some `σ`-stable subgroup `H` of
index at most `twoBound m * oddBound m 49`, the subgroup `disp σ H` has class at most `208`. -/
theorem exists_class_le {G : Type*} [Group G] [Finite G] (σ : MulAut G)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ} (hm : Nat.card {x : G // σ x = x} ≤ m)
    [hnil : Group.IsNilpotent (disp σ (⊤ : Subgroup G))] :
    ∃ H : Subgroup G, H.index ≤ twoBound m * oddBound m 49 ∧ (∀ x ∈ H, σ x ∈ H) ∧
      (disp σ H).lowerCentralSeries (4 * 49 + 12) = ⊥ := by
  have hDσ : ∀ x ∈ disp σ (⊤ : Subgroup G), σ x ∈ disp σ (⊤ : Subgroup G) := fun x hx =>
    map_mem_disp (fun _ _ => mem_top _) hx
  obtain ⟨P, O, hPn, hOn, hPc, hOc, hPO, hodd, n, hn⟩ :=
    exists_two_odd (D := disp σ (⊤ : Subgroup G))
  have hq4 : ∀ (N : Subgroup G) [N.Normal] (hN : ∀ x ∈ N, σ x ∈ N) (x : G ⧸ N),
      quotientAut σ N hN (quotientAut σ N hN (quotientAut σ N hN (quotientAut σ N hN x))) = x := by
    intro N _ hN x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [quotientAut_mk, hσ4]
  -- the quotient by the odd part
  let O₁ := O.map (disp σ (⊤ : Subgroup G)).subtype
  have hO₁n : O₁.Normal := map_normal O hOc
  have hO₁σ : ∀ x ∈ O₁, σ x ∈ O₁ := map_stable σ hDσ O hOc
  have hO₁c : Nat.card (disp (quotientAut σ O₁ hO₁σ) ⊤) = 2 ^ n := by
    rw [card_disp_quotient σ O hO₁σ, hn]
  obtain ⟨H₁, hH₁i, hH₁σ, hH₁⟩ := exists_comap σ O₁ hO₁σ
    (exists_class_le_of_two (quotientAut σ O₁ hO₁σ) (hq4 O₁ hO₁σ)
      ((card_fixed_quotient_le σ O₁ hO₁σ).trans hm) (IsPGroup.of_card hO₁c))
  -- the quotient by the 2-part
  let P₁ := P.map (disp σ (⊤ : Subgroup G)).subtype
  have hP₁n : P₁.Normal := map_normal P hPc
  have hP₁σ : ∀ x ∈ P₁, σ x ∈ P₁ := map_stable σ hDσ P hPc
  have hP₁nil : Group.IsNilpotent (disp (quotientAut σ P₁ hP₁σ) ⊤) := by
    rw [disp_quotient]
    exact Group.nilpotent_of_surjective ((QuotientGroup.mk' P₁).subgroupMap (disp σ ⊤))
      ((QuotientGroup.mk' P₁).subgroupMap_surjective _)
  obtain ⟨H₂, hH₂i, hH₂σ, hH₂⟩ := exists_comap σ P₁ hP₁σ
    (exists_class_le_of_odd (quotientAut σ P₁ hP₁σ) (hq4 P₁ hP₁σ)
      ((card_fixed_quotient_le σ P₁ hP₁σ).trans hm) (by
        rw [card_disp_quotient σ P hP₁σ]
        exact hodd))
  refine ⟨H₁ ⊓ H₂, index_inf_le.trans (Nat.mul_le_mul hH₁i hH₂i),
    fun x hx => ⟨hH₁σ x hx.1, hH₂σ x hx.2⟩, ?_⟩
  refine le_bot_iff.mp ((lcs_disp_inf_le σ (Nat.le_of_ble_eq_true rfl) hH₁ hH₂).trans ?_)
  rintro _ ⟨⟨y, hy, rfl⟩, ⟨z, hz, hzy⟩⟩
  have h3 : z = y := Subtype.ext hzy
  rw [h3] at hz
  have h4 : y = 1 := (mem_bot).mp (disjoint_iff_inf_le.mp hPO ⟨hz, hy⟩)
  rw [h4]
  exact one_mem _

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.NilpotentCase
