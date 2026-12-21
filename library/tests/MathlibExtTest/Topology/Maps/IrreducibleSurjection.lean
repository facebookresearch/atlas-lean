/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Maps.SplitIntervalProjection
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic

open Set Function Topology TopologicalSpace Metric unitInterval IrreducibleSurjection

namespace SingletonFiberTest

-- The source's compact metric case follows without imposing a metric on the image.
example {X Y : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hc : Continuous f) (hs : Surjective f) :
    IrreducibleSurjection.Irreducible f ↔ Dense (f ⁻¹' singletonValues f) := by
  let := hs.compactSpace hc
  exact ((metric_coordinate hs hc hc.isClosedMap (ContinuousMap.id X)
    (fun _ _ _ h ↦ h)).2.2 inferInstance).1

-- Cortez–Hauser §1, p. 2: flatten [-1,0] inside [-1,1] and keep the positive half fixed.
private def flatten (x : Icc (-1 : ℝ) 1) : I := ⟨max 0 x.val, le_max_left ..,
  max_le zero_le_one x.prop.2⟩

private def sectionPt (y : I) : Icc (-1 : ℝ) 1 := ⟨y.val, (by linarith [y.prop.1]), y.prop.2⟩

private lemma section_spec (y : I) : flatten (sectionPt y) = y :=
  Subtype.ext (max_eq_right y.prop.1)

private lemma value_eq : singletonValues flatten = {0}ᶜ := by
  ext y; constructor
  · rintro ⟨x,hx⟩ he; change y = 0 at he; subst y
    let a : Icc (-1 : ℝ) 1 := ⟨-1,le_rfl,by norm_num⟩
    let b := sectionPt 0
    have ha : flatten a = 0 := Subtype.ext (by norm_num [flatten,a])
    have hb := section_spec 0
    have eq := subsingleton_singleton (hx.le (show a ∈ flatten ⁻¹' {0} from ha))
      (hx.le (show b ∈ flatten ⁻¹' {0} from hb))
    have h := congrArg Subtype.val eq; norm_num [a,b,sectionPt] at h
  · intro hy; have hp : 0 < y.val := lt_of_le_of_ne y.prop.1 (fun he ↦ hy (Subtype.ext he.symm))
    refine ⟨sectionPt y,Subset.antisymm ?_ (singleton_subset_iff.mpr (section_spec y))⟩
    intro x hx; apply Subtype.ext
    have he := congrArg Subtype.val (show flatten x = y from hx)
    change max 0 x.val = y.val at he; change x.val = y.val
    rcases le_total 0 x.val with hh | hh
    · rwa [max_eq_right hh] at he
    · rw [max_eq_left hh] at he; exact (hp.ne he).elim

example : Continuous flatten ∧ IsClosedMap flatten ∧ Surjective flatten ∧
    Dense (singletonValues flatten) ∧ ¬ Dense (flatten ⁻¹' singletonValues flatten) ∧
    ¬ IrreducibleSurjection.Irreducible flatten := by
  have hc : Continuous flatten := (continuous_const.max continuous_subtype_val).subtype_mk _
  have hs : Surjective flatten := fun y ↦ ⟨sectionPt y,section_spec y⟩
  have hd : Dense (singletonValues flatten) := by rw [value_eq]; exact dense_compl_singleton _
  have hn : ¬ Dense (flatten ⁻¹' singletonValues flatten) := by
    intro h; rw [value_eq] at h
    let U := (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) ⁻¹' Iio 0
    obtain ⟨x,hx,hf⟩ := h.inter_open_nonempty U (isOpen_Iio.preimage continuous_subtype_val)
      ⟨⟨-1,le_rfl,by norm_num⟩,by norm_num [U]⟩
    exact hf (Subtype.ext (max_eq_left (le_of_lt hx)))
  exact ⟨hc,hc.isClosedMap,hs,hd,hn,fun hi ↦ hn (((metric_coordinate hs hc hc.isClosedMap
    (ContinuousMap.id _) (fun _ _ _ h ↦ h)).2.2 inferInstance).1.mp hi)⟩

-- No continuous metric coordinate can distinguish all twins in the split interval.
example {M : Type*} [MetricSpace M] (g : C(Icc (toLex ((0 : ℝ), true)) (toLex (1, false)), M)) :
    ¬ (∀ x z, splitProjection x = splitProjection z → g x = g z → x = z) := by
  intro sep; obtain ⟨hK,_,hc,hi,he⟩ := split_interval
  have hd := ((metric_coordinate hi.1 hc hc.isClosedMap g sep).2.2 inferInstance).2 hi
  rw [he, ((finite_singleton (1 : I)).insert 0).isClosed.dense_iff] at hd
  obtain ⟨x,h₀,h₁⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  rcases hd.ge (mem_univ x) with h | h
  · exact h₀.ne' h
  · exact h₁.ne h

-- A closed relation over an arbitrary Baire base, with compact interval as coordinate, can
-- choose a point continuously on a dense Gδ. These are singleton fibers of the *minimal
-- restriction*, not necessarily singleton fibers of the original relation. No metric on Y.
example {Y : Type*} [TopologicalSpace Y] [BaireSpace Y] (C : Set (Y × I)) (hC : IsClosed C)
    (hfull : Prod.fst '' C = univ) :
    ∃ S : Set Y, IsGδ S ∧ Dense S ∧ ∃ s : C(S, I), ∀ y : S, (y.val, s y) ∈ C := by
  have proper := isProperMap_fst_of_compactSpace (X := Y) (Y := I)
  obtain ⟨K,hKC,hK,hi⟩ := minimal_restriction (fun y ↦ proper.isCompact_preimage isCompact_singleton)
    hC hfull
  let f := K.domRestrict Prod.fst
  have hc : Continuous f := continuous_fst.comp continuous_subtype_val
  have hcl : IsClosedMap f := proper.isClosedMap.domRestrict hK
  let g : C(K, I) := ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩
  have tests := metric_coordinate (f := f) hi.1 hc hcl g
    (fun x z he hg ↦ Subtype.ext (Prod.ext he hg))
  let S := singletonValues f
  let e := IsHomeomorph.homeomorph _ (singleton_homeomorph hc hcl)
  let s : C(S, I) := ⟨fun y ↦ g (e.symm y).val, g.continuous.comp
    (continuous_subtype_val.comp e.symm.continuous)⟩
  refine ⟨S,tests.1,(tests.2.2 inferInstance).2 hi,s,?_⟩
  intro y; have H := hKC (e.symm y).val.prop
  have he : f (e.symm y).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  change (y.val,(e.symm y).val.val.2) ∈ C; rw [← he]; exact H

-- The map misses true, but the restriction over the actual singleton values is a homeomorphism.
example : IsHomeomorph ((singletonValues (fun _ : Unit ↦ false)).restrictPreimage
    (fun _ : Unit ↦ false)) ∧ ¬ Surjective (fun _ : Unit ↦ false) := by
  exact ⟨singleton_homeomorph continuous_const continuous_const.isClosedMap,
    fun h ↦ by obtain ⟨x,hx⟩ := h true; cases hx⟩

end SingletonFiberTest
