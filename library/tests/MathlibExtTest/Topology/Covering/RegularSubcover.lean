/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.RegularSubcover
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

noncomputable section

open Set Function Topology MulAction RegularSubcover
open scoped Pointwise

namespace RegularSubcoverTest

private abbrev T := AddCircle (1 : ℝ)
private abbrev reduce (x : ℝ) : T := x
private abbrev p := Prod.map reduce reduce
private def axis (A : Type*) [Zero A] : Set (A × A) := {z | z.2 = 0}
private def chart (A : Type*) [TopologicalSpace A] [Zero A] : axis A ≃ₜ A where
  toFun z := z.val.1
  invFun a := ⟨(a, 0), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

private lemma plane : IsCoveringMap p :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (AddCircle.isCoveringMap_coe 1)
private lemma ambient : IsQuotientCoveringMap p (deck p) :=
  plane.isQuotientCoveringMap_deck_of_simplyConnectedSpace
    (QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective)
private lemma mapsAxis : MapsTo p (axis ℝ) (axis T) := by
  intro z hz; change reduce z.2 = 0; rw [show z.2 = 0 from hz]; rfl
private abbrev q := mapsAxis.restrict p (axis ℝ) (axis T)
private lemma chart_q : q = (chart T).symm ∘ reduce ∘ chart ℝ := by
  funext x
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change reduce x.val.2 = 0
  rw [show x.val.2 = 0 from x.property]; rfl
private lemma subcover : IsCoveringMap q := by
  rw [chart_q]
  exact ((AddCircle.isCoveringMap_coe (1 : ℝ)).comp_homeomorph (chart ℝ)).homeomorph_comp
    (chart T).symm
private instance : PathConnectedSpace (axis ℝ) := (chart ℝ).symm.pathConnectedSpace
private lemma onto : Surjective q := by
  rw [chart_q]
  exact (chart T).symm.surjective.comp (QuotientAddGroup.mk_surjective.comp (chart ℝ).surjective)

private def shift (a b : ℤ) : deck p :=
  ⟨Homeomorph.addRight ((a • (1 : ℝ)), b • (1 : ℝ)), funext fun z ↦ by
    apply Prod.ext
    · change ((↑(z.1 + a • (1 : ℝ))) : T) = _
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]; rfl
    · change ((↑(z.2 + b • (1 : ℝ))) : T) = _
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]; rfl⟩
private abbrev origin : axis ℝ := ⟨(0, 0), rfl⟩

-- Among the integer translations of the plane, exactly the horizontal ones preserve the line.
-- A nonzero vertical translation takes it to a different component of the full preimage.
private lemma shift_mem (a b : ℤ) : shift a b ∈ stabilizer (deck p) (axis ℝ) ↔ b = 0 := by
  constructor
  · intro h
    have : shift a b • ((0, 0) : ℝ × ℝ) ∈ axis ℝ := by
      rw [← mem_stabilizer_iff.mp h]; exact Set.smul_mem_smul_set origin.property
    change 0 + b • (1 : ℝ) = 0 at this
    exact_mod_cast (by simpa using this : (b : ℝ) = 0)
  · rintro rfl
    apply (isBlock ambient mapsAxis subcover).smul_eq_of_mem origin.property
    change 0 + (0 : ℤ) • (1 : ℝ) = 0
    simp

example : IsQuotientCoveringMap q (stabilizer (deck p) (axis ℝ)) :=
  stabilizer_covering ambient mapsAxis subcover onto

private abbrev horizontal : stabilizer (deck p) (axis ℝ) := ⟨shift 1 0, (shift_mem 1 0).mpr rfl⟩
private abbrev e := deckEquiv ambient mapsAxis subcover

example (t : ℝ) : (e horizontal • (chart ℝ).symm t).val = (t + 1, 0) := by
  rw [deckEquiv_apply]
  change (t + (1 : ℤ) • (1 : ℝ), 0 + (0 : ℤ) • (1 : ℝ)) = _
  simp

example : e horizontal ≠ 1 := by
  intro h
  have hx := congrArg (fun d : deck q ↦ (d • origin).val.1) h
  rw [deckEquiv_apply] at hx
  change 0 + (1 : ℤ) • (1 : ℝ) = 0 at hx
  norm_num at hx

example (d : deck q) (x : axis ℝ) : ((e.symm d).val • x.val) = (d • x).val := by
  rw [← deckEquiv_apply ambient mapsAxis subcover (e.symm d) x]
  rw [show deckEquiv ambient mapsAxis subcover (e.symm d) = d from e.apply_symm_apply d]

example : ¬ (p ⁻¹' axis T) ⊆ axis ℝ := by
  intro h
  have hx : ((0, 1) : ℝ × ℝ) ∈ p ⁻¹' axis T := AddCircle.coe_period 1
  have hbad : (1 : ℝ) = 0 := h hx
  exact one_ne_zero hbad

example : pathComponentIn (p ⁻¹' axis T) origin.val = axis ℝ :=
  component_eq plane mapsAxis subcover origin

example : Disjoint (shift 0 1 • axis ℝ) (axis ℝ) := by
  apply (isBlock ambient mapsAxis subcover).disjoint_smul_of_ne
  exact fun h ↦ (by decide : (1 : ℤ) ≠ 0) ((shift_mem 0 1).mp h)

example : (⋃ g : deck p, g • axis ℝ) = p ⁻¹' axis T :=
  iUnion_smul_eq_preimage ambient mapsAxis onto

end RegularSubcoverTest
