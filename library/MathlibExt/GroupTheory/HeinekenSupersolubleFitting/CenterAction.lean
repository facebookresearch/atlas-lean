/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LinePacking

/-!
# The action of a Sylow slice on the product of the two centers
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Orbit
open Subgroup hiding commutator
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- The power subgroup of a normal subgroup is normal in the ambient group. -/
theorem powers_normal (S : Subgroup G) [S.Normal] : (powers S).Normal := by
  apply Normal.of_conjugate_fixed; intro g
  change (powers S).map (MulAut.conj g).toMonoidHom = powers S
  rw [powers_map, show S.map (MulAut.conj g).toMonoidHom = S from Normal.conj_smul_eq_self g S]

/-- The derived power subgroup of a normal key factor has trivial intersection with the
centralizer of its own Sylow slice. -/
theorem side_fixed (A : Subgroup G) [A.Normal] (ha : Member A) (T : Sylow 5 G) (d :
    Family (der A) T.toSubgroup) :
    Disjoint (powers (der A)) (centralizer ((T.toSubgroup ⊓ A : Subgroup G) : Set G)) := by
  let K := T.toSubgroup ⊓ A
  obtain ⟨_, _, _, _, hind⟩ := side_packing A ha d
  rw [disjoint_iff_inf_le]; rintro x ⟨hx, hq⟩
  have hz := side_power_le A ha d hx
  have hc {L : Subgroup G} (h : x ∈ centralizer (L : Set G)) : L ≤ centralizer ({x} : Set G) :=
    fun y hy => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp h _ hy)
  have hf : A ≤ centralizer ({x} : Set G) :=
    (slice_moved A ha T).2.ge.trans (sup_le (hc hz.2) (hc (L := K) hq))
  exact hind.le_bot ⟨hx, ⟨⟨x, map_subtype_le _ hz.1⟩, mem_center_iff.mpr (fun y => Subtype.ext
    (mem_centralizer_singleton_iff.mp (hf y.property)).eq), rfl⟩⟩

omit [Finite G] in
/-- The join of the derived groups of two key subgroups is an eleven-group if the second subgroup
is normal. -/
theorem join_eleven (A B : Subgroup G) [B.Normal] (ha : Member A) (hb : Member B) :
    IsPGroup 11 (derivedJoin A B) :=
  (ha.derived.map A.subtype).to_sup_of_normal_right (hb.derived.map B.subtype)

/-- The derived join and any Sylow five-subgroup generate the ambient product of two normal key
groups. -/
theorem join_sylow (A B : Subgroup G) [A.Normal] [B.Normal] (ha : Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (T : Sylow 5 G) : derivedJoin A B ⊔ T.toSubgroup = ⊤ := by
  apply top_unique; rw [← ht]
  exact sup_le ((slice_moved A ha T).2.ge.trans (sup_le_sup le_sup_left inf_le_left))
    ((slice_moved B hb T).2.ge.trans (sup_le_sup le_sup_right inf_le_left))

/-- In a product of two normal key groups, the join of their derived centers is elementary abelian
of exponent dividing eleven. -/
theorem central_elementary (A B : Subgroup G) [A.Normal] [B.Normal] (ha : Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (T : Sylow 5 G) : Elementary (Cjoin A B) :=
  elementary_join (side_elementary A ha) (side_elementary B hb) (fun x hx y hy =>
    (commuting_iff.mpr (cross_center A B ha hb ht T)) x hx.1 y hy)

omit [Finite G] in
private theorem eleven_in_derived (Y A : Subgroup G) (hy : IsPGroup 11 Y) (ha :
    Member A) : Y ⊓ A ≤ der A := by
  rintro x ⟨hx, hA⟩; let t : A := ⟨x, hA⟩; let q := QuotientGroup.mk' (Key.R A)
  obtain ⟨n, he⟩ := hy ⟨x, hx⟩
  have h₁ : q t ^ (11 ^ n) = 1 := by
    rw [← map_pow, show t ^ (11 ^ n) = 1 from Subtype.ext (congrArg (fun v :
      Y => v.val) he), map_one]
  have h₂ : q t ^ 5 = 1 := (map_pow q t 5).symm.trans ((QuotientGroup.eq_one_iff _).mpr
    (ha.fifth t))
  exact ⟨t, (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((by decide : Nat.Coprime 5 11).pow_right n) (orderOf_dvd_of_pow_eq_one h₂)
      (orderOf_dvd_of_pow_eq_one h₁))), rfl⟩

/-- On the elementary central subgroup the Sylow action is trivial modulo the power lines.
The second action difference lands in the intrinsic power subgroup of the acting side; the
first difference then has order dividing both five and eleven modulo the product power subgroup. -/
theorem center_action (A B : Subgroup G) [A.Normal] [B.Normal] (ha : Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (T : Sylow 5 G) : ⁅T.toSubgroup, Cjoin A B⁆ ≤ powers (derivedJoin A B) := by
  let Y := derivedJoin A B; let C := Cjoin A B; let L := powers Y
  have yn : Y.Normal := by unfold Y derivedJoin; infer_instance
  have ln : L.Normal := powers_normal Y
  have cn : C.Normal := by unfold C Cjoin innerCenter; infer_instance
  have cy : C ≤ innerCenter Y := (product_center A B ha hb ht T).ge
  have hC := central_elementary A B ha hb ht T
  let q := QuotientGroup.mk' L
  have side (U : Subgroup G) [U.Normal] (h : Member U) (hu : der U ≤ Y)
      (d : Family (der U) T.toSubgroup) : ⁅T.toSubgroup ⊓ U, C⁆ ≤ L := by
    let K := T.toSubgroup ⊓ U
    have gZ := (side_count U h d).2
    have hh : ⁅K, innerCenter (der U)⁆ ≤ L := by
      apply (commutator_mono le_rfl gZ).trans
      apply join_mod_normal _ ((commutator_mono le_rfl (powers_mono hu)).trans
        (commutator_le_right _ L))
      exact ((commutator_comm K (cen U)).trans (commutator_eq_bot_iff_le_centralizer.mpr
        ((cen_comm U).trans (Set.centralizer_subset
          (show K ≤ U from inf_le_right))))).trans_le bot_le
    apply commutator_le.mpr; rintro g ⟨hg, hgU⟩ x hx
    let v := ⁅g, x⁆
    have vc : v ∈ C := commutator_le_right (⊤ :
      Subgroup G) C (commutator_mem_commutator (mem_top g) hx)
    have vU : v ∈ U := commutator_le_left U ⊤ (commutator_mem_commutator hgU (mem_top x))
    have vz : v ∈ innerCenter (der U) :=
      ⟨eleven_in_derived Y U (join_eleven A B ha hb) h ⟨(cy vc).1, vU⟩,
      Set.centralizer_subset hu (cy vc).2⟩
    have hc : Commute (q g) (q v) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (hh (commutator_mem_commutator (show g ∈ K from ⟨hg,
        hgU⟩) vz))
    have hcomm : Commute (q g) ⁅q g, q x⁆ := (map_commutatorElement q g x) ▸ hc
    have h₅ : (q v) ^ 5 = 1 := by
      change q ⁅g, x⁆ ^ 5 = 1; rw [map_commutatorElement,
        hcomm.commutatorElement_pow_left, ← map_pow,
        show g ^ 5 = 1 from congrArg Subtype.val (fifth_inter h T ⟨g, hgU⟩ hg), map_one]; simp
    have h₁₁ : (q v) ^ 11 = 1 := by rw [← map_pow, hC.2 _ vc, map_one]
    exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (by decide : Nat.Coprime 5 11)
      (orderOf_dvd_of_pow_eq_one h₅) (orderOf_dvd_of_pow_eq_one h₁₁)))
  obtain ⟨a, _⟩ := actual_family A B ha hb ht T
  obtain ⟨b, _⟩ := actual_family B A hb ha ((sup_comm B A).trans ht) T
  have ca := side A ha le_sup_left a; have cb := side B hb le_sup_right b
  rw [← sylow_inter_join A B ha hb ht T, commutator_comm]
  exact join_mod_normal ((commutator_comm _ _).trans_le ca) ((commutator_comm _ _).trans_le cb)

end HeinekenWitness.Copies
