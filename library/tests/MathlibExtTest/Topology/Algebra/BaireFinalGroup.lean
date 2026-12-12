/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Algebra.BaireFinalGroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-! # Final topology of groups versus final topology of spaces -/

open Set Filter Function Topology TopologicalSpace GroupTopology Multiplicative
noncomputable section
namespace HalfOpenCircleTest
private abbrev M := Multiplicative UnitAddCircle
private abbrev A := Ico (0 : ℝ) (0 + 1)
private local instance sourceLC : LocallyCompactSpace A := isLocallyClosed_Ico.locallyCompactSpace
private def param : A ≃ M := (AddCircle.equivIco (1 : ℝ) 0).symm.trans ofAdd
private lemma c_param : Continuous param := AddCircle.continuous_equivIco_symm 1 0
private local instance mt2 : T2Space M := inferInstanceAs (T2Space UnitAddCircle)
private local instance mBaire : BaireSpace M := inferInstanceAs (BaireSpace UnitAddCircle)
private abbrev groupT : GroupTopology M := { (inferInstance : TopologicalSpace M),
  (inferInstance : IsTopologicalGroup M) with }
private def p (_ : Unit) : A → M := param
private lemma gen : Subgroup.closure (⋃ i, range (p i)) = ⊤ := by
  have h : (⋃ i, range (p i)) = univ := eq_univ_iff_forall.mpr fun y ↦
    mem_iUnion.mpr ⟨(), param.surjective y⟩
  rw [h, Subgroup.closure_univ]
private lemma eq_final : groupT = finalFamily p :=
  eq_finalFamily p groupT (fun _ ↦ c_param) gen
private lemma not_quot : ¬ IsQuotientMap param := by
  intro h
  have c : Continuous param.symm := h.continuous_iff.mpr (by
    rw [Equiv.symm_comp_self]; exact continuous_id)
  have : CompactSpace A := param.symm.surjective.compactSpace c
  have bound := isCompact_Ico_iff.mp (isCompact_iff_compactSpace.mpr this)
  linarith

-- The map is a continuous bijection. Its ordinary final topology is strictly
-- finer, and is not even a group topology for the fixed circle group law.
example : Bijective param ∧ groupT = finalFamily p ∧ ¬IsQuotientMap param ∧
    ¬ @IsTopologicalGroup M (coinduced param inferInstance) _ := by
  refine ⟨param.bijective, eq_final, not_quot, fun H ↦ ?_⟩
  let s : GroupTopology M := {
    toTopologicalSpace := coinduced param inferInstance
    toIsTopologicalGroup := H }
  have le : finalFamily p ≤ s := (finalFamily_le_iff p s).mpr (fun _ ↦ continuous_coinduced_rng)
  have eq : groupT.toTopologicalSpace = coinduced param inferInstance :=
    le_antisymm (show groupT ≤ s from eq_final ▸ le) (continuous_iff_coinduced_le.mp c_param)
  exact not_quot ⟨⟨eq⟩, param.surjective⟩
end HalfOpenCircleTest

namespace DenseGeneratorsTest
private abbrev R := Multiplicative ℝ
private def Q := ℚ
private local instance qTop : TopologicalSpace Q := ⊥
private local instance qDisc : DiscreteTopology Q := ⟨rfl⟩
private def p (_ : Unit) (x : Q) : R := ofAdd ((show ℚ from x) : ℝ)
private local instance rt2 : T2Space R := inferInstanceAs (T2Space ℝ)
private local instance rBaire : BaireSpace R := inferInstanceAs (BaireSpace ℝ)
private abbrev groupT : GroupTopology R := { (inferInstance : TopologicalSpace R),
  (inferInstance : IsTopologicalGroup R) with }
private lemma final_discrete : finalFamily p = ⊥ := by
  apply bot_unique; apply (finalFamily_le_iff p ⊥).mpr
  let _ : TopologicalSpace R := (⊥ : GroupTopology R).toTopologicalSpace
  intro i; exact continuous_of_discreteTopology

-- The rational image is dense, with a countable discrete parameter space. The
-- ordinary Hausdorff Baire group topology on the reals is nevertheless not final.
example : DenseRange (p ()) ∧ BaireSpace R ∧ SigmaCompactSpace Q ∧
    (∀ i, Continuous (p i)) ∧ finalFamily p ≠ groupT ∧ Subgroup.closure (⋃ i, range (p i)) ≠ ⊤ := by
  have : Countable Q := inferInstanceAs (Countable ℚ)
  have neq : finalFamily p ≠ groupT := by
    intro eq; rw [final_discrete] at eq
    have h : IsOpen ({0} : Set ℝ) := by
      change IsOpen[groupT.toTopologicalSpace] ({1} : Set R)
      rw [← eq]; trivial
    exact not_isOpen_singleton 0 h
  have hC : ∀ i, Continuous (p i) := fun _ ↦ continuous_of_discreteTopology
  exact ⟨(Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)), inferInstanceAs (BaireSpace ℝ),
    inferInstance, hC, neq,
    fun h ↦ neq (eq_finalFamily p groupT hC h).symm⟩
end DenseGeneratorsTest

namespace WordLengthTest
private abbrev R := Multiplicative ℝ
private abbrev P := R × R
private def horizontal (x : ℝ) : P := (ofAdd x, 1)
private def vertical (x : ℝ) : P := (1, ofAdd x)
private def K : Set ℝ := Icc (-1) 1
private def S : Set P := horizontal '' K ∪ vertical '' K
private lemma compactS : IsCompact S :=
  (isCompact_Icc.image (continuous_id.prodMk continuous_const)).union
    (isCompact_Icc.image (continuous_const.prodMk continuous_id))
open scoped Pointwise
-- One compact set of letters has no identity neighborhood. Length two suffices:
-- horizontal and vertical segments fill out a whole square by multiplication.
example : IsCompact S ∧ S ∉ 𝓝 (1 : P) ∧ S ^ 2 ∈ 𝓝 (1 : P) := by
  refine ⟨compactS, fun hn ↦ ?_, ?_⟩
  · have c : Continuous (fun x : ℝ ↦ (ofAdd x, ofAdd x)) := continuous_id.prodMk continuous_id
    have h : (fun x : ℝ ↦ (ofAdd x, ofAdd x)) ⁻¹' S ∈ 𝓝 (0 : ℝ) := c.continuousAt hn
    apply not_isOpen_singleton (0 : ℝ); apply isOpen_iff_mem_nhds.mpr; rintro _ rfl
    apply mem_of_superset h; intro x hx
    rcases hx with ⟨y, _, hy⟩ | ⟨y, _, hy⟩
    · exact (congrArg Prod.snd hy : (1 : R) = ofAdd x).symm
    · exact (congrArg Prod.fst hy : (1 : R) = ofAdd x).symm
  · let J : Set R := ofAdd.symm ⁻¹' K
    have hj : J ∈ 𝓝 (1 : R) := by
      change Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ); exact Icc_mem_nhds (by norm_num) (by norm_num)
    rw [pow_two]; apply mem_of_superset (prod_mem_nhds hj hj); rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨horizontal (toAdd a), Or.inl ⟨_, ha, rfl⟩, vertical (toAdd b), Or.inr ⟨_, hb, rfl⟩, ?_⟩
    exact Prod.ext (mul_one a) (one_mul b)
end WordLengthTest
