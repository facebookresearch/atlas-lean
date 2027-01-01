/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Projective.Horseshoe
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Chosen horseshoe coordinates on a nonsplit integer sequence

The sequence `ℤ —×2→ ℤ → ZMod 2` is proved short exact and has no
section. The native endpoint resolutions supply independent lifts of one.
The horseshoe's chosen coordinate isomorphisms identify its inclusion and
projection with the two biproduct maps. Its middle augmentation reads two
on the left lift, and reduction reads one on the right lift.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution

namespace ChosenIntegerHorseshoeTests

private abbrev MC := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev T := ModuleCat.of ℤ (ZMod 2)
private def twice : Z ⟶ Z :=
  ModuleCat.ofHom (X := Z) (Y := Z) ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
private def reduction : Z ⟶ T :=
  ModuleCat.ofHom (X := Z) (Y := T) (LinearMap.toSpanSingleton ℤ (ZMod 2) 1)

private lemma twice_apply (z : ℤ) : twice.hom z = 2 * z := by
  change (2 : ℤ) • z = 2 * z
  exact zsmul_eq_mul _ _

private lemma reduction_apply (z : ℤ) : reduction.hom z = (z : ZMod 2) := by
  change z • (1 : ZMod 2) = (z : ZMod 2)
  simp only [zsmul_eq_mul, mul_one]

private lemma zeroComposite : twice ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let a : ℤ := z
  change reduction.hom (twice.hom a) = (0 : ZMod 2)
  rw [twice_apply, reduction_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 2).2 ⟨a, rfl⟩

private abbrev S := ShortComplex.mk twice reduction zeroComposite

private lemma exactS : S.Exact := by
  apply S.moduleCat_exact_iff.mpr
  intro z hz
  change reduction.hom z = 0 at hz
  rw [reduction_apply] at hz
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz
  exact ⟨a, (twice_apply a).trans ha.symm⟩

private lemma shortExact : S.ShortExact := by
  refine ShortComplex.ShortExact.mk' exactS ?_ ?_
  · apply (ModuleCat.mono_iff_injective twice).mpr
    intro a b h
    let a' : ℤ := a
    let b' : ℤ := b
    have htwice : twice.hom a' = twice.hom b' := h
    have hmul : 2 * a' = 2 * b' :=
      (twice_apply a').symm.trans (htwice.trans (twice_apply b'))
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hmul
  · apply (ModuleCat.epi_iff_surjective reduction).mpr
    intro z
    let z' : ZMod 2 := z
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective z'
    exact ⟨a, (reduction_apply a).trans ha⟩

private lemma noSection : ¬ ∃ s : T ⟶ Z, s ≫ reduction = 𝟙 T := by
  rintro ⟨s, hs⟩
  let z : ℤ := s.hom (1 : ZMod 2)
  have hzsum : z + z = 0 := by
    have h := s.hom.map_add (1 : ZMod 2) (1 : ZMod 2)
    simpa only [show (1 : ZMod 2) + 1 = 0 by decide, map_zero] using h.symm
  have hz : z = 0 := by omega
  have h := ConcreteCategory.congr_hom hs (1 : ZMod 2)
  change reduction.hom z = (1 : ZMod 2) at h
  rw [hz, map_zero] at h
  exact zero_ne_one h

private abbrev P₁ := projectiveResolution Z
private abbrev P₃ := projectiveResolution T
private abbrev H := horseshoe shortExact P₁ P₃
private abbrev e (n : ℕ) := horseshoe_middle_X_iso shortExact P₁ P₃ n

private def leftLift : P₁.complex.X 0 :=
  Classical.choose ((ModuleCat.epi_iff_surjective (P₁.π.f 0)).mp inferInstance (1 : ℤ))
private def rightLift : P₃.complex.X 0 :=
  Classical.choose ((ModuleCat.epi_iff_surjective (P₃.π.f 0)).mp inferInstance (1 : ZMod 2))

private lemma leftLift_value : (P₁.π.f 0).hom leftLift = (1 : ℤ) :=
  Classical.choose_spec ((ModuleCat.epi_iff_surjective (P₁.π.f 0)).mp inferInstance (1 : ℤ))
private lemma rightLift_value : (P₃.π.f 0).hom rightLift = (1 : ZMod 2) :=
  Classical.choose_spec
    ((ModuleCat.epi_iff_surjective (P₃.π.f 0)).mp inferInstance (1 : ZMod 2))

private def leftPoint : H.middle.complex.X 0 := (H.i.f 0).hom leftLift
private def rightPoint : H.middle.complex.X 0 :=
  (e 0).inv.hom ((biprod.inr : P₃.complex.X 0 ⟶ P₁.complex.X 0 ⊞ P₃.complex.X 0).hom rightLift)

private lemma left_coordinates : (e 0).hom.hom leftPoint =
    (biprod.inl : P₁.complex.X 0 ⟶ P₁.complex.X 0 ⊞ P₃.complex.X 0).hom leftLift :=
  ConcreteCategory.congr_hom (horseshoe_i_f shortExact P₁ P₃ 0) leftLift

private lemma right_projection : (H.p.f 0).hom rightPoint = rightLift := by
  have h := ConcreteCategory.congr_hom (horseshoe_p_f shortExact P₁ P₃ 0)
    ((biprod.inr : P₃.complex.X 0 ⟶ P₁.complex.X 0 ⊞ P₃.complex.X 0).hom rightLift)
  have hr := ConcreteCategory.congr_hom
    (biprod.inr_snd (X := P₁.complex.X 0) (Y := P₃.complex.X 0)) rightLift
  exact h.trans hr

private lemma left_augmentation : (H.middle.π.f 0).hom leftPoint = (2 : ℤ) := by
  have h := HomologicalComplex.congr_hom (horseshoe_i_augmentation shortExact P₁ P₃) 0
  simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] at h
  have hv := ConcreteCategory.congr_hom h leftLift
  change (H.middle.π.f 0).hom leftPoint = twice.hom ((P₁.π.f 0).hom leftLift) at hv
  rw [leftLift_value, twice_apply, mul_one] at hv
  exact hv

private lemma right_augmentation :
    reduction.hom ((H.middle.π.f 0).hom rightPoint) = (1 : ZMod 2) := by
  have h := HomologicalComplex.congr_hom (horseshoe_p_augmentation shortExact P₁ P₃) 0
  simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] at h
  have hv := ConcreteCategory.congr_hom h rightPoint
  change (P₃.π.f 0).hom ((H.p.f 0).hom rightPoint) =
    reduction.hom ((H.middle.π.f 0).hom rightPoint) at hv
  rw [right_projection, rightLift_value] at hv
  exact hv.symm

example : S.ShortExact := shortExact

example : ¬ ∃ s : T ⟶ Z, s ≫ reduction = 𝟙 T := noSection

example : (e 0).hom.hom leftPoint =
    (biprod.inl : P₁.complex.X 0 ⟶ P₁.complex.X 0 ⊞ P₃.complex.X 0).hom leftLift :=
  left_coordinates

example : (H.p.f 0).hom rightPoint = rightLift := right_projection

example : (H.middle.π.f 0).hom leftPoint = (2 : ℤ) := left_augmentation

example : leftPoint ≠ 0 := by
  intro h
  let aug : H.middle.complex.X 0 ⟶ Z := H.middle.π.f 0
  have hv : aug.hom leftPoint = (2 : ℤ) := left_augmentation
  have hzero : aug.hom leftPoint = (0 : ℤ) :=
    (congrArg (fun x => aug.hom x) h).trans (map_zero aug.hom)
  exact (by decide : (0 : ℤ) ≠ 2) (hzero.symm.trans hv)

example : reduction.hom ((H.middle.π.f 0).hom rightPoint) = (1 : ZMod 2) :=
  right_augmentation

example : rightPoint ≠ 0 := by
  intro h
  let aug : H.middle.complex.X 0 ⟶ Z := H.middle.π.f 0
  have hv : reduction.hom (aug.hom rightPoint) = (1 : ZMod 2) := right_augmentation
  have hzero : aug.hom rightPoint = (0 : ℤ) :=
    (congrArg (fun x => aug.hom x) h).trans (map_zero aug.hom)
  have hred : reduction.hom (aug.hom rightPoint) = (0 : ZMod 2) :=
    (congrArg (fun z : ℤ => reduction.hom z) hzero).trans (map_zero reduction.hom)
  exact zero_ne_one (hred.symm.trans hv)

example : (e 1).inv ≫ H.middle.complex.d 1 0 ≫ (e 0).hom =
    Biprod.ofComponents (P₁.complex.d 1 0) 0
      (biprod.inr ≫ ((e 1).inv ≫ H.middle.complex.d 1 0 ≫ (e 0).hom) ≫ biprod.fst)
      (P₃.complex.d 1 0) := horseshoe_middle_d shortExact P₁ P₃ 0

example : (ShortComplex.mk H.i H.p H.zero).ShortExact := horseshoe_shortExact shortExact P₁ P₃

end ChosenIntegerHorseshoeTests
