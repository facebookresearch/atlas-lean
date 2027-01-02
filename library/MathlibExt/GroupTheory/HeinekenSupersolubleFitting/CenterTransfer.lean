/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CoreResidual
public import Mathlib.GroupTheory.Transfer

/-!
# The center of the derived group lies in the second derived group of a key group
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

variable {T : Type*} [Group T]
private instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem central_bounds {Y C : Subgroup T} (h : Factors T Y C) :
    center T ≤ C ∧ C ≤ center T ⊔ ⁅R T, R T⁆ := by
  induction h with
  | start => exact ⟨le_rfl, le_sup_left⟩
  | append _ _ _ hDR _ _ _ _ _ _ _ ih =>
    exact ⟨ih.1.trans le_sup_right, sup_le ((inf_le_left.trans (commutator_mono hDR hDR)).trans
      le_sup_right) ih.2⟩

/-- The center of a key group is contained in its second derived subgroup. -/
theorem center_le_second (h : Member T) : center T ≤ ⁅R T, R T⁆ := by
  have fin := h.finite
  let S := R T
  let f : S →* Group.Abelianization S := Group.Abelianization.of
  have hp : IsPGroup 11 (Group.Abelianization S) := h.derived.of_surjective f
    (Group.Abelianization.surjective_of S)
  have htr := trivial_image h.perfect hp (MonoidHom.transfer f)
  have hq : IsPGroup 5 (T ⧸ S) := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective S x
    refine ⟨1, ?_⟩; rw [pow_one, ← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h.fifth y)
  obtain ⟨n, hn⟩ := hq.exists_card_eq
  have hcop : Nat.Coprime 11 S.index := by
    rw [S.index_eq_card, hn]; exact (by decide : Nat.Coprime 11 5).pow_right n
  intro x hx
  have hs : x ∈ S := (central_bounds h.factors).1.trans (show J T ≤ S from inf_le_left) hx
  let z : S := ⟨x, hs⟩
  have ht := MonoidHom.transfer_eq_pow f x (fun k g _ => by
    rw [mem_center_iff.mp ((center T).pow_mem hx k) g⁻¹, mul_assoc, inv_mul_cancel, mul_one])
  have hv : (f z) ^ S.index = 1 := by
    rw [← map_pow]; exact ht.symm.trans (DFunLike.congr_fun htr x)
  have ho : orderOf (f z) = 1 := (Nat.coprime_iff_gcd_eq_one.mp (hp.orderOf_coprime hcop _)) ▸
    (Nat.gcd_eq_left (orderOf_dvd_of_pow_eq_one hv)).symm
  rw [← map_subtype_commutator]
  exact ⟨z, (QuotientGroup.eq_one_iff z).mp (orderOf_eq_one_iff.mp ho), rfl⟩

/-- The derived center of a key group lies in its second derived subgroup. -/
theorem derived_center_le_second (h : Member T) : J T ≤ ⁅R T, R T⁆ :=
  (central_bounds h.factors).2.trans (sup_le (center_le_second h) le_rfl)

end HeinekenWitness.Key
