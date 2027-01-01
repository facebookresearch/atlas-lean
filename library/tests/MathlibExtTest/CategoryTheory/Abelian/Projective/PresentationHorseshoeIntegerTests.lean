/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationHorseshoeSpec
public import MathlibExt.CategoryTheory.Abelian.Projective.HorseshoeHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Integer presentation horseshoes and compatible comparison homotopies

The presentation Z --2--> Z --> Z/2 has a middle horseshoe differential
[-1,2] and augmentation [2,1]. Multiplication by three on the right
presentation resolution lifts the identity of Z/2. Its strict horseshoe
comparison has right coordinate three, so differs from the identity
comparison over Z. Native endpoint comparison homotopies extend to a middle
homotopy compatible with both the inclusion and the projection.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution
open HomologicalComplex

namespace MathlibExtTest.ProjectivePresentationHorseshoe

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev X : C := ModuleCat.of ℤ (ZMod 2)
private abbrev twice : V ⟶ V :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
private abbrev reduction : V ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 2) (1 : ZMod 2))

private lemma twice_apply (z : ℤ) : ModuleCat.Hom.hom twice z = 2 * z := by
  change (2 : ℤ) • z = 2 * z
  exact Int.zsmul_eq_mul 2 z

private lemma reduction_apply (z : ℤ) :
    ModuleCat.Hom.hom reduction z = (z : ZMod 2) := by
  change z • (1 : ZMod 2) = (z : ZMod 2)
  simp only [zsmul_eq_mul, mul_one]

private lemma zeroComposite : twice ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ModuleCat.Hom.hom reduction (ModuleCat.Hom.hom twice z) = 0
  rw [reduction_apply, twice_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (z : ℤ)) 2).mpr ⟨(z : ℤ), rfl⟩

private abbrev S : ShortComplex C := ShortComplex.mk twice reduction zeroComposite

private lemma shortExact : S.ShortExact := by
  apply ModuleCat.shortComplex_shortExact S
  · intro z
    constructor
    · intro hz
      change ModuleCat.Hom.hom reduction z = 0 at hz
      rw [reduction_apply] at hz
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz
      refine ⟨a, ?_⟩
      change ModuleCat.Hom.hom twice a = z
      exact (twice_apply a).trans ha.symm
    · rintro ⟨a, rfl⟩
      change ModuleCat.Hom.hom (twice ≫ reduction) a = ModuleCat.Hom.hom (0 : V ⟶ X) a
      exact congrArg (fun f : V ⟶ X => ModuleCat.Hom.hom f a) zeroComposite
  · intro a b h
    change ModuleCat.Hom.hom twice a = ModuleCat.Hom.hom twice b at h
    rw [twice_apply, twice_apply] at h
    change (a : ℤ) = (b : ℤ)
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  · intro z
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (n := 2) (z : ZMod 2)
    refine ⟨a, ?_⟩
    change ModuleCat.Hom.hom reduction a = (z : ZMod 2)
    exact Eq.trans (reduction_apply a) ha

example : ¬ Nonempty S.Splitting := by
  rintro ⟨hs⟩
  let z : ℤ := ModuleCat.Hom.hom hs.s (1 : ZMod 2)
  have hsum : (0 : ℤ) = z + z := by
    have h := hs.s.hom.map_add (1 : ZMod 2) (1 : ZMod 2)
    simpa only [show (1 : ZMod 2) + 1 = 0 by decide, map_zero] using h
  have hz : z = 0 := by omega
  have h := congrArg (fun f : X ⟶ X => ModuleCat.Hom.hom f (1 : ZMod 2)) hs.s_g
  change ModuleCat.Hom.hom reduction z = (1 : ZMod 2) at h
  rw [hz, reduction_apply] at h
  norm_num at h

private instance : Projective V :=
  ModuleCat.projective_of_free (Module.Basis.singleton (Fin 1) ℤ)

private abbrev L := presentationLeftResolution S
private abbrev R := ofPresentation S shortExact
private abbrev H := presentationHorseshoe S shortExact
private abbrev spec := presentationHorseshoeSpec S shortExact

private lemma middleDifferential :
    (H.middle.complex.d 1 0 : V ⟶ V ⊞ V) = biprod.lift (-𝟙 V) twice :=
  presentationComplex_d_zero (presentationMiddleRow S)

example : ModuleCat.Hom.hom (H.middle.complex.d 1 0 ≫
    (biprod.fst : V ⊞ V ⟶ V)) (1 : ℤ) = (-1 : ℤ) := by
  have h := congrArg (fun f : V ⟶ V ⊞ V => f ≫ biprod.fst) middleDifferential
  have hc : H.middle.complex.d 1 0 ≫ (biprod.fst : V ⊞ V ⟶ V) = -𝟙 V :=
    h.trans (biprod.lift_fst _ _)
  exact (congrArg (fun f : V ⟶ V => ModuleCat.Hom.hom f (1 : ℤ)) hc).trans (by rfl)

example : ModuleCat.Hom.hom (H.middle.complex.d 1 0 ≫
    (biprod.snd : V ⊞ V ⟶ V)) (1 : ℤ) = (2 : ℤ) := by
  have h := congrArg (fun f : V ⟶ V ⊞ V => f ≫ biprod.snd) middleDifferential
  have hc : H.middle.complex.d 1 0 ≫ (biprod.snd : V ⊞ V ⟶ V) = twice :=
    h.trans (biprod.lift_snd _ _)
  exact (congrArg (fun f : V ⟶ V => ModuleCat.Hom.hom f (1 : ℤ)) hc).trans
    (by simpa only [mul_one] using twice_apply 1)

example : ModuleCat.Hom.hom ((presentationMiddleRow S).g)
    (ModuleCat.Hom.hom (biprod.inl : V ⟶ V ⊞ V) (1 : ℤ)) = (2 : ℤ) := by
  change ModuleCat.Hom.hom ((biprod.inl : V ⟶ V ⊞ V) ≫
    biprod.desc twice (𝟙 V)) (1 : ℤ) = 2
  rw [biprod.inl_desc]
  simpa only [mul_one] using twice_apply 1

example : ModuleCat.Hom.hom ((presentationHorseshoeProjection S shortExact).f 1)
    (5 : ℤ) = (5 : ℤ) := by
  have h := presentationHorseshoeProjection_f_one S shortExact
  exact congrArg (fun f : V ⟶ V => ModuleCat.Hom.hom f (5 : ℤ)) h

private abbrev leftId := ProjectiveResolution.Hom.id L
private abbrev rightId := ProjectiveResolution.Hom.id R

private def rightTriple : ProjectiveResolution.Hom R R (𝟙 X) where
  hom := (3 : ℤ) • 𝟙 R.complex
  hom_f_zero_comp_π_f_zero := by
    let augmentation : V ⟶ X := R.π.f 0
    let identityAtZero : X ⟶ X := ((ChainComplex.single₀ C).map (𝟙 X)).f 0
    let triple : V ⟶ V := (3 : ℤ) • 𝟙 V
    change triple ≫ augmentation = augmentation ≫ identityAtZero
    have hid : identityAtZero = 𝟙 X := ChainComplex.single₀_map_f_zero (𝟙 X)
    have hπ : augmentation = reduction := presentationAugmentation_f_zero S
    have hcomp : augmentation ≫ identityAtZero = reduction :=
      Eq.trans (congrArg (fun f : X ⟶ X => augmentation ≫ f) hid)
        (Eq.trans (Category.comp_id augmentation) hπ)
    refine Eq.trans (congrArg (fun f : V ⟶ X => triple ≫ f) hπ) (Eq.trans ?_ hcomp.symm)
    change ((3 : ℤ) • 𝟙 V) ≫ reduction = reduction
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ModuleCat.Hom.hom reduction ((3 : ℤ) • (z : ℤ)) =
      ModuleCat.Hom.hom reduction z
    have hthree : ((3 : ℤ) : ZMod 2) = 1 := by decide
    rw [Int.zsmul_eq_mul, reduction_apply, reduction_apply, Int.cast_mul, hthree, one_mul]

private abbrev F := HorseshoeData.Hom.id H
private def G : HorseshoeData.Hom (H := H) (H' := H) (φ := 𝟙 S)
    (u := leftId) (w := rightTriple) :=
  Classical.choice (HorseshoeData.nonempty_hom
    (H := H) (H' := H)
    (φ := 𝟙 S) (u := leftId) (w := rightTriple))

private lemma rightCoordinate :
    (biprod.inr : V ⟶ V ⊞ V) ≫ G.hom.f 0 ≫ (biprod.snd : V ⊞ V ⟶ V) =
      (3 : ℤ) • 𝟙 V := by
  let inclusion : V ⟶ V ⊞ V := biprod.inr
  let projection : V ⊞ V ⟶ V := biprod.snd
  let triple : V ⟶ V := (3 : ℤ) • 𝟙 V
  let middleAtZero : V ⊞ V ⟶ V ⊞ V := G.hom.f 0
  have h := HomologicalComplex.congr_hom G.comm_p 0
  change middleAtZero ≫ projection = projection ≫ triple at h
  have hproj : inclusion ≫ projection = 𝟙 V := biprod.inr_snd
  change inclusion ≫ (middleAtZero ≫ projection) = triple
  exact Eq.trans (congrArg (fun f : V ⊞ V ⟶ V => inclusion ≫ f) h)
    (Eq.trans (Category.assoc inclusion projection triple).symm
      (Eq.trans (congrArg (fun f : V ⟶ V => f ≫ triple) hproj) (Category.id_comp triple)))

example : ModuleCat.Hom.hom ((biprod.inr : V ⟶ V ⊞ V) ≫
    G.hom.f 0 ≫ (biprod.snd : V ⊞ V ⟶ V)) (1 : ℤ) = (3 : ℤ) := by
  have h := congrArg (fun f : V ⟶ V => ModuleCat.Hom.hom f (1 : ℤ)) rightCoordinate
  exact h.trans (by rfl)

example : G.hom ≠ F.hom := by
  intro h
  have h' := rightCoordinate
  rw [h] at h'
  change (biprod.inr : V ⟶ V ⊞ V) ≫ 𝟙 (V ⊞ V) ≫ biprod.snd = (3 : ℤ) • 𝟙 V at h'
  simp only [Category.id_comp, biprod.inr_snd] at h'
  have hv := congrArg (fun f : V ⟶ V => ModuleCat.Hom.hom f (1 : ℤ)) h'
  change (1 : ℤ) = 3 at hv
  norm_num at hv

private abbrev hu := Homotopy.refl leftId.hom
private abbrev hw := ProjectiveResolution.Hom.homotopy rightId rightTriple

example : ∃ h : Homotopy F.hom G.hom,
    (∀ a b : ℕ, H.i.f a ≫ h.hom a b = hu.hom a b ≫ H.i.f b) ∧
      ∀ a b : ℕ, h.hom a b ≫ H.p.f b = H.p.f a ≫ hw.hom a b :=
  HorseshoeData.Hom.nonempty_homotopy spec spec hu hw F G

end MathlibExtTest.ProjectivePresentationHorseshoe
