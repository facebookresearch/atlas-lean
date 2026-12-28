/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeySection
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.FiveCore

/-!
# The witness belongs to the key section
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

/-- The center of the derived group of `H` is the noncentral normal line `N`. -/
theorem J_H : J H = N := by
  change innerCenter (_root_.commutator H) = N
  rw [derived_H, ← center_image]
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hc⟩
    refine ⟨p, mem_center_iff.mpr (fun y => ?_), rfl⟩
    apply SemidirectProduct.inl_injective (φ := action)
    simpa only [map_mul] using mem_centralizer_iff.mp hc (embedP y) ⟨y, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (map_mul embedP y x).symm.trans ((congrArg embedP (mem_center_iff.mp hx y)).trans
      (map_mul embedP x y))

/-- The center of the semidirect product `H` is trivial. -/
theorem center_H : center H = ⊥ := by
  by_contra hn
  have hle : center H ≤ N := by
    rw [← J_H]
    intro g hg
    refine ⟨?_, mem_centralizer_iff.mpr (fun x _ => mem_center_iff.mp hg x)⟩
    change g ∈ _root_.commutator H
    rw [derived_H, SemidirectProduct.range_inl_eq_ker_rightHom]
    exact WitnessCore.centralizing_line (mem_center_iff.mp hg _).symm
  exact N_noncentral (N_minimal.2.2 _ inferInstance hn hle).ge

/-- The line `N` is contained in the second derived subgroup of `H`. -/
theorem N_le_derived_derived : N ≤ ⁅R H, R H⁆ := by
  rintro _ ⟨u, rfl⟩
  change embedP (zP u.toAdd) ∈ ⁅_root_.commutator H, _root_.commutator H⁆
  rw [derived_H, ← map_commutator_eq]
  apply mem_map_of_mem
  rw [← ab_kernel]
  change (Multiplicative.ofAdd (0, red (central u.toAdd)) : Multiplicative (F × F)) = 1
  rw [red_central]; rfl

/-- Fifth powers in `H` lie in its derived group. -/
theorem H_fifth (g : H) : g ^ 5 ∈ R H := by
  change g ^ 5 ∈ _root_.commutator H
  rw [derived_H, SemidirectProduct.range_inl_eq_ker_rightHom]
  change (SemidirectProduct.rightHom : H →* Q) (g ^ 5) = 1
  rw [map_pow]
  exact (by decide : ∀ v : ZMod 5, (Multiplicative.ofAdd v) ^ 5 = (1 : Q)) g.right.toAdd

/-- The derived group of `H` is isomorphic to the coordinate group `P`. -/
theorem H_derived_equiv : Nonempty (R H ≃* P) := by
  change Nonempty (_root_.commutator H ≃* P)
  rw [derived_H]
  exact ⟨(MonoidHom.ofInjective (f := embedP) SemidirectProduct.inl_injective).symm⟩

/-- The explicit semidirect product satisfies the key-section conditions. -/
theorem member_H : Member H := by
  refine ⟨inferInstance, perfect_of_fifth H_fifth, fun K h => @WitnessCore.noNormalFive_H K h,
    (IsPGroup.of_card card_P).of_equiv H_derived_equiv.some.symm, H_fifth, ?_⟩
  have hj : J H ≤ R H := inf_le_left
  have hl : lineOf (R H) = J H := inf_eq_right.mpr (J_H.symm ▸ N_le_derived_derived)
  have hcomm : ⁅R H, J H⁆ = ⊥ := by
    rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]; exact inf_le_right
  have h := Factors.append (D := R H) (W := R H) (U := ⊥) (Factors.start (G := H))
    inferInstance hj le_rfl H_derived_equiv bot_le (sup_bot_eq _).symm disjoint_bot_right
    (inf_eq_right.mpr hj) (hcomm.trans_le bot_le) (by simp [center_H])
  simpa only [sup_eq_left.mpr hj, hl, center_H, sup_bot_eq] using h

end HeinekenWitness.Key
