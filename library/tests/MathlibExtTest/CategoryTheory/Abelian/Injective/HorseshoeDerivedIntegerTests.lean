/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeData
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonzero integer class in an injective horseshoe

The split sequence Z→Z⊞Z→Z uses the first inclusion and second projection. Actual chosen
injective endpoint resolutions and the horseshoe construction produce its middle resolution.
The coaugmentation of the integer unit is nonzero, its image in the horseshoe has a nonzero
first biproduct coordinate, and its projection to the right resolution is zero. The same
constructed data gives degreewise splittings and the exact mapped diagram for the identity
functor; no middle resolution or exactness result is supplied as an input.

A second fixture uses the nonsplit sequence Z --×3--> Z --> Z/3 and the covariant
Hom(Z/3, -) functor. Both integer Hom groups vanish. The quotient identity is formed
before the degree-zero right-derived comparison, and the actual horseshoe connecting
map sends its class to a nonzero degree-one right-derived class. Exactness of the public
long-sequence window proves the boundary is injective; no connecting value is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.InjectiveHorseshoeDerivedInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ ℤ
private abbrev S : ShortComplex C := ShortComplex.mk
  (biprod.inl : N ⟶ N ⊞ N) (biprod.snd : N ⊞ N ⟶ N) (by simp)

private theorem short_exact : S.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct N N).shortExact

private def I₁ : InjectiveResolution S.X₁ := InjectiveResolution.of S.X₁
private def I₃ : InjectiveResolution S.X₃ := InjectiveResolution.of S.X₃
private abbrev H := InjectiveResolution.horseshoe (hS := short_exact) (I₁ := I₁) (I₃ := I₃)
private def coordinate : H.middle.cocomplex.X 0 ≅ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 :=
  InjectiveResolution.horseshoeMiddleXIso (hS := short_exact) (I₁ := I₁) (I₃ := I₃) 0
private def projection : H.middle.cocomplex.X 0 ⟶ I₁.cocomplex.X 0 :=
  coordinate.hom ≫ biprod.fst

private def endpointUnit : I₁.cocomplex.X 0 := (I₁.ι.f 0).hom (1 : ℤ)
private def middleUnit : H.middle.cocomplex.X 0 := (H.i.f 0).hom endpointUnit

private theorem endpoint_nonzero : endpointUnit ≠ 0 := by
  intro hzero
  let f := I₁.ι.f 0
  have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
  have hz : f.hom (1 : ℤ) = 0 := hzero
  have h : (1 : ℤ) = 0 := hf (hz.trans f.hom.map_zero.symm)
  exact (by decide : (1 : ℤ) ≠ 0) h

private theorem i_projection : H.i.f 0 ≫ projection = 𝟙 (I₁.cocomplex.X 0) := by
  have hi : H.i.f 0 ≫ coordinate.hom =
      (biprod.inl : I₁.cocomplex.X 0 ⟶ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0) :=
    InjectiveResolution.horseshoe_i_f (hS := short_exact) (I₁ := I₁) (I₃ := I₃) 0
  calc
    _ = (H.i.f 0 ≫ coordinate.hom) ≫ biprod.fst := (Category.assoc _ _ _).symm
    _ = biprod.inl ≫ (biprod.fst : I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 ⟶
        I₁.cocomplex.X 0) := congrArg (fun f => f ≫ biprod.fst) hi
    _ = 𝟙 _ := biprod.inl_fst

private theorem projection_value : projection.hom middleUnit = endpointUnit :=
  congrArg (fun f : I₁.cocomplex.X 0 ⟶ I₁.cocomplex.X 0 => f.hom endpointUnit) i_projection

example : S.ShortExact := short_exact

example : endpointUnit ≠ 0 := endpoint_nonzero

example : projection.hom middleUnit = endpointUnit := projection_value

example : middleUnit ≠ 0 := by
  intro hzero
  have hz : projection.hom middleUnit = 0 :=
    (congrArg projection.hom hzero).trans projection.hom.map_zero
  exact endpoint_nonzero (projection_value.symm.trans hz)

example : (H.p.f 0).hom middleUnit = 0 := by
  have h : H.i.f 0 ≫ H.p.f 0 = 0 := congrArg (fun f => f.f 0) H.zero
  have hv := congrArg (fun f : I₁.cocomplex.X 0 ⟶ I₃.cocomplex.X 0 => f.hom endpointUnit) h
  change (H.p.f 0).hom middleUnit = 0 at hv
  exact hv

private def D : Functor.RightDerived.HorseshoeData S short_exact :=
  Functor.RightDerived.HorseshoeData.ofEndpoints S short_exact I₁ I₃

example : D.diagram.ShortExact := D.diagram_shortExact

example (n : ℕ) : Nonempty ((D.diagram.map
    (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting) := ⟨D.split n⟩

example : (D.mapped (𝟭 C)).ShortExact := D.mapped_shortExact (𝟭 C)

end MathlibExtTest.InjectiveHorseshoeDerivedInteger


namespace MathlibExtTest.InjectiveHorseshoeNonsplitDelta

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev Q : C := ModuleCat.of ℤ (ZMod 3)

private def timesThree : Z ⟶ Z := ModuleCat.ofHom
  { toFun := fun x => 3 * x
    map_add' := by intro x y; ring
    map_smul' := by intro a x; simp only [smul_eq_mul, RingHom.id_apply]; ring }

private def quotientThree : Z ⟶ Q :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

private def S : ShortComplex C := ShortComplex.mk timesThree quotientThree (by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((3 * x : ℤ) : ZMod 3) = 0
  rw [Int.cast_mul, Int.cast_ofNat]
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  rw [h3, zero_mul])

private theorem short_exact : S.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff S).2
    change ∀ x : ℤ, (x : ZMod 3) = 0 → ∃ y : ℤ, 3 * y = x
    intro x hx
    have hcast : (x : ZMod 3) = 0 := hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hcast
    exact ⟨y, hy.symm⟩
  · apply (ModuleCat.mono_iff_injective timesThree).2
    change Function.Injective (fun x : ℤ => 3 * x)
    intro x y hxy
    change 3 * x = 3 * y at hxy
    omega
  · apply (ModuleCat.epi_iff_surjective quotientThree).2
    change Function.Surjective (fun x : ℤ => (x : ZMod 3))
    exact ZMod.intCast_surjective

private theorem hom_to_integer_zero (f : Q ⟶ Z) : f = 0 := by
  apply ModuleCat.hom_ext
  ext x
  have hx : (3 : ℤ) • x = 0 := by
    rw [zsmul_eq_mul, Int.cast_ofNat]
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    rw [h3, zero_mul]
  have hf := f.hom.map_smul (3 : ℤ) x
  rw [hx, f.hom.map_zero] at hf
  have hm : (3 : ℤ) * (f.hom x : ℤ) = 0 := by
    simpa only [RingHom.id_apply, smul_eq_mul] using hf.symm
  exact (mul_eq_zero.mp hm).resolve_left (by decide : (3 : ℤ) ≠ 0)

private theorem quotient_identity_nonzero : (𝟙 Q : Q ⟶ Q) ≠ 0 := by
  intro h
  have hvalue := congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 3)) h
  change (1 : ZMod 3) = 0 at hvalue
  exact (by decide : (1 : ZMod 3) ≠ 0) hvalue

private theorem nonsplit : ¬ Nonempty S.Splitting := by
  rintro ⟨split⟩
  have hs : split.s = 0 := hom_to_integer_zero split.s
  have hc : (split.s : Q ⟶ Z) ≫ (quotientThree : Z ⟶ Q) = 0 :=
    (congrArg (fun g : Q ⟶ Z => g ≫ quotientThree) hs).trans zero_comp
  have hid : (𝟙 Q : Q ⟶ Q) = 0 := split.s_g.symm.trans hc
  exact quotient_identity_nonzero hid

private abbrev F : C ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (Opposite.op Q)

private def H : Functor.RightDerived.HorseshoeData S short_exact :=
  Functor.RightDerived.HorseshoeData.ofEndpoints S short_exact
    (InjectiveResolution.of S.X₁) (InjectiveResolution.of S.X₃)

private theorem hom_integer_isZero : IsZero (F.obj Z) := by
  let : Subsingleton (F.obj Z) := ⟨fun f g =>
    (hom_to_integer_zero f).trans (hom_to_integer_zero g).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

private theorem derived_zero_integer_isZero : IsZero ((F.rightDerived 0).obj Z) :=
  hom_integer_isZero.of_iso (F.rightDerivedZeroIsoSelf.app Z)

-- This class is formed from the quotient identity before applying the boundary.
private def quotientIdentity : (F.rightDerived 0).obj Q :=
  (F.toRightDerivedZero.app Q) (𝟙 Q : Q ⟶ Q)

private theorem quotient_identity_class_nonzero : quotientIdentity ≠ 0 := by
  intro hz
  have hinj : Function.Injective (F.toRightDerivedZero.app Q) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have hid : (𝟙 Q : Q ⟶ Q) = 0 :=
    hinj (hz.trans (F.toRightDerivedZero.app Q).hom.map_zero.symm)
  exact quotient_identity_nonzero hid

private def delta : (F.rightDerived 0).obj Q ⟶ (F.rightDerived 1).obj Z :=
  H.delta F 0 1 rfl

private theorem delta_mono : Mono delta := by
  let E := H.longSequence_exact F 0 1 rfl
  have hzero : (E.sc 1).f = 0 := derived_zero_integer_isZero.eq_zero_of_src _
  have hm : Mono (E.sc 1).g := ((E.sc 1).exact_iff_mono hzero).1 (E.exact 1)
  exact hm

private def boundaryIdentity : (F.rightDerived 1).obj Z := delta quotientIdentity

private theorem boundary_identity_nonzero : boundaryIdentity ≠ 0 := by
  intro hz
  let : Mono delta := delta_mono
  have hinj : Function.Injective delta := (AddCommGrpCat.mono_iff_injective delta).1
    inferInstance
  exact quotient_identity_class_nonzero
    (hinj (hz.trans delta.hom.map_zero.symm))

example : S.ShortExact := short_exact

example : ¬ Nonempty S.Splitting := nonsplit

example (f : Q ⟶ Z) : f = 0 := hom_to_integer_zero f

example : quotientIdentity ≠ 0 := quotient_identity_class_nonzero

example : Mono (H.delta F 0 1 rfl) := delta_mono

example : (H.delta F 0 1 rfl) quotientIdentity ≠ 0 := boundary_identity_nonzero

example : (H.longSequence F 0 1 rfl).Exact := H.longSequence_exact F 0 1 rfl

example : (H.longSequence F 0 1 rfl).map' 2 3 = H.delta F 0 1 rfl := rfl



-- The sequence map and every resolution lift are constructed before any window map.
private def twiceSequence : S ⟶ S where
  τ₁ := (2 : ℕ) • 𝟙 S.X₁
  τ₂ := (2 : ℕ) • 𝟙 S.X₂
  τ₃ := (2 : ℕ) • 𝟙 S.X₃
  comm₁₂ := by
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id]
  comm₂₃ := by
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id]

private theorem twiceSequence_eq : twiceSequence = (2 : ℕ) • (𝟙 S : S ⟶ S) := by
  apply ShortComplex.Hom.ext
  · simp only [twiceSequence, two_nsmul, ShortComplex.add_τ₁, ShortComplex.id_τ₁]
  · simp only [twiceSequence, two_nsmul, ShortComplex.add_τ₂, ShortComplex.id_τ₂]
  · simp only [twiceSequence, two_nsmul, ShortComplex.add_τ₃, ShortComplex.id_τ₃]

private def twiceLift : Functor.RightDerived.HorseshoeData.Hom H H twiceSequence where
  ψ₁ := (2 : ℕ) • 𝟙 H.res₁.cocomplex
  ψ₂ := (2 : ℕ) • 𝟙 H.res₂.cocomplex
  ψ₃ := (2 : ℕ) • 𝟙 H.res₃.cocomplex
  lift₁ := by
    simp only [twiceSequence, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
    let f := H.res₁.ι.f 0
    have hid : f ≫ 𝟙 _ = 𝟙 _ ≫ f := (Category.comp_id f).trans (Category.id_comp f).symm
    have hs := congrArg (fun a : S.X₁ ⟶ H.res₁.cocomplex.X 0 => (2 : ℕ) • a) hid
    exact (Preadditive.comp_nsmul f (𝟙 _) 2).trans
      (hs.trans (Preadditive.nsmul_comp (𝟙 _) f 2).symm)
  lift₂ := by
    simp only [twiceSequence, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
    let f := H.res₂.ι.f 0
    have hid : f ≫ 𝟙 _ = 𝟙 _ ≫ f := (Category.comp_id f).trans (Category.id_comp f).symm
    have hs := congrArg (fun a : S.X₂ ⟶ H.res₂.cocomplex.X 0 => (2 : ℕ) • a) hid
    exact (Preadditive.comp_nsmul f (𝟙 _) 2).trans
      (hs.trans (Preadditive.nsmul_comp (𝟙 _) f 2).symm)
  lift₃ := by
    simp only [twiceSequence, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
    let f := H.res₃.ι.f 0
    have hid : f ≫ 𝟙 _ = 𝟙 _ ≫ f := (Category.comp_id f).trans (Category.id_comp f).symm
    have hs := congrArg (fun a : S.X₃ ⟶ H.res₃.cocomplex.X 0 => (2 : ℕ) • a) hid
    exact (Preadditive.comp_nsmul f (𝟙 _) 2).trans
      (hs.trans (Preadditive.nsmul_comp (𝟙 _) f 2).symm)
  comm_φf := by
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.comp_id, Category.id_comp]
  comm_φg := by
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.comp_id, Category.id_comp]

private def twiceWindow : H.longSequence F 0 1 rfl ⟶ H.longSequence F 0 1 rfl :=
  twiceLift.longSequenceHom F 0 1 rfl

private theorem twiceWindow_quotient :
    (twiceWindow.app 2) quotientIdentity = (2 : ℕ) • quotientIdentity := by
  have hm : twiceWindow.app 2 = (2 : ℕ) • 𝟙 _ := by
    change (twiceLift.longSequenceHom F 0 1 rfl).app 2 =
      (2 : ℕ) • 𝟙 ((F.rightDerived 0).obj S.X₃)
    rw [Functor.RightDerived.HorseshoeData.Hom.longSequenceHom_app_2]
    let G := F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 0
    let e := H.res₃.isoRightDerivedObj F 0
    have hmap : G.map ((2 : ℕ) • (𝟙 H.res₃.cocomplex)) =
        (2 : ℕ) • 𝟙 (G.obj H.res₃.cocomplex) := by
      rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have hnat := InjectiveResolution.isoRightDerivedObj_hom_naturality
      ((2 : ℕ) • (𝟙 S.X₃)) H.res₃ H.res₃ twiceLift.ψ₃ twiceLift.lift₃ F 0
    change (F.rightDerived 0).map ((2 : ℕ) • (𝟙 S.X₃)) ≫ e.hom =
      e.hom ≫ G.map ((2 : ℕ) • (𝟙 H.res₃.cocomplex)) at hnat
    rw [hmap] at hnat
    apply (cancel_mono e.hom).1
    have hid : e.hom ≫ 𝟙 _ = 𝟙 _ ≫ e.hom :=
      (Category.comp_id e.hom).trans (Category.id_comp e.hom).symm
    have hs := congrArg
      (fun a : (F.rightDerived 0).obj S.X₃ ⟶ G.obj H.res₃.cocomplex => (2 : ℕ) • a) hid
    exact hnat.trans ((Preadditive.comp_nsmul e.hom (𝟙 _) 2).trans
      (hs.trans (Preadditive.nsmul_comp (𝟙 _) e.hom 2).symm))
  let W : AddCommGrpCat := (H.longSequence F 0 1 rfl).obj 2
  let x : W := quotientIdentity
  let u : W ⟶ W := 𝟙 W
  have hwindow : (twiceWindow.app 2) x = ((2 : ℕ) • u) x :=
    congrArg (fun f : W ⟶ W => f x) hm
  have hsum : ((2 : ℕ) • u) x = (u + u) x :=
    congrArg (fun f : W ⟶ W => f x) (two_nsmul u)
  have hid : u x = x := AddCommGrpCat.id_apply W x
  have hval : u x + u x = x + x := congrArg₂ (fun a b : W => a + b) hid hid
  exact hwindow.trans (hsum.trans ((AddCommGrpCat.hom_add_apply u u x).trans
    (hval.trans (two_nsmul x).symm)))

private theorem twiceWindow_boundary :
    (twiceWindow.app 3) boundaryIdentity = (2 : ℕ) • boundaryIdentity := by
  have hm : twiceWindow.app 3 = (2 : ℕ) • 𝟙 _ := by
    change (twiceLift.longSequenceHom F 0 1 rfl).app 3 =
      (2 : ℕ) • 𝟙 ((F.rightDerived 1).obj S.X₁)
    rw [Functor.RightDerived.HorseshoeData.Hom.longSequenceHom_app_3]
    let G := F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 1
    let e := H.res₁.isoRightDerivedObj F 1
    have hmap : G.map ((2 : ℕ) • (𝟙 H.res₁.cocomplex)) =
        (2 : ℕ) • 𝟙 (G.obj H.res₁.cocomplex) := by
      rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have hnat := InjectiveResolution.isoRightDerivedObj_hom_naturality
      ((2 : ℕ) • (𝟙 S.X₁)) H.res₁ H.res₁ twiceLift.ψ₁ twiceLift.lift₁ F 1
    change (F.rightDerived 1).map ((2 : ℕ) • (𝟙 S.X₁)) ≫ e.hom =
      e.hom ≫ G.map ((2 : ℕ) • (𝟙 H.res₁.cocomplex)) at hnat
    rw [hmap] at hnat
    apply (cancel_mono e.hom).1
    have hid : e.hom ≫ 𝟙 _ = 𝟙 _ ≫ e.hom :=
      (Category.comp_id e.hom).trans (Category.id_comp e.hom).symm
    have hs := congrArg
      (fun a : (F.rightDerived 1).obj S.X₁ ⟶ G.obj H.res₁.cocomplex => (2 : ℕ) • a) hid
    exact hnat.trans ((Preadditive.comp_nsmul e.hom (𝟙 _) 2).trans
      (hs.trans (Preadditive.nsmul_comp (𝟙 _) e.hom 2).symm))
  let W : AddCommGrpCat := (H.longSequence F 0 1 rfl).obj 3
  let x : W := boundaryIdentity
  let u : W ⟶ W := 𝟙 W
  have hwindow : (twiceWindow.app 3) x = ((2 : ℕ) • u) x :=
    congrArg (fun f : W ⟶ W => f x) hm
  have hsum : ((2 : ℕ) • u) x = (u + u) x :=
    congrArg (fun f : W ⟶ W => f x) (two_nsmul u)
  have hid : u x = x := AddCommGrpCat.id_apply W x
  have hval : u x + u x = x + x := congrArg₂ (fun a b : W => a + b) hid hid
  exact hwindow.trans (hsum.trans ((AddCommGrpCat.hom_add_apply u u x).trans
    (hval.trans (two_nsmul x).symm)))

private theorem twiceWindow_delta_square :
    (twiceWindow.app 3) (delta quotientIdentity) =
      delta ((twiceWindow.app 2) quotientIdentity) := by
  have hs : delta ≫ twiceWindow.app 3 = twiceWindow.app 2 ≫ delta := by
    change H.delta F 0 1 rfl ≫ (twiceLift.longSequenceHom F 0 1 rfl).app 3 =
      (twiceLift.longSequenceHom F 0 1 rfl).app 2 ≫ H.delta F 0 1 rfl
    rw [Functor.RightDerived.HorseshoeData.Hom.longSequenceHom_app_3,
      Functor.RightDerived.HorseshoeData.Hom.longSequenceHom_app_2]
    exact twiceLift.delta_naturality F 0 1 rfl
  exact congrArg (fun f : (F.rightDerived 0).obj Q ⟶ (F.rightDerived 1).obj Z =>
    f quotientIdentity) hs

private theorem quotient_identity_order_three : (3 : ℕ) • quotientIdentity = 0 := by
  have hraw : (3 : ℕ) • (𝟙 Q : F.obj Q) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (3 : ℕ) • x = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  change (3 : ℕ) • (F.toRightDerivedZero.app Q) (𝟙 Q : F.obj Q) = 0
  calc
    _ = (F.toRightDerivedZero.app Q) ((3 : ℕ) • (𝟙 Q : F.obj Q)) :=
      ((F.toRightDerivedZero.app Q).hom.map_nsmul 3 (𝟙 Q : F.obj Q)).symm
    _ = (F.toRightDerivedZero.app Q) (0 : F.obj Q) :=
      congrArg (fun x : F.obj Q => (F.toRightDerivedZero.app Q) x) hraw
    _ = 0 := (F.toRightDerivedZero.app Q).hom.map_zero

private theorem quotient_identity_twice_ne_self :
    (2 : ℕ) • quotientIdentity ≠ quotientIdentity := by
  intro h
  have hs : quotientIdentity + quotientIdentity = quotientIdentity + 0 := by
    simpa only [two_nsmul, add_zero] using h
  exact quotient_identity_class_nonzero (add_left_cancel hs)

private theorem quotient_identity_twice_ne_zero : (2 : ℕ) • quotientIdentity ≠ 0 := by
  intro h
  have hs : quotientIdentity = 0 := by
    calc
      quotientIdentity = (2 : ℕ) • quotientIdentity + quotientIdentity := by rw [h, zero_add]
      _ = (3 : ℕ) • quotientIdentity := (succ_nsmul quotientIdentity 2).symm
      _ = 0 := quotient_identity_order_three
  exact quotient_identity_class_nonzero hs

private theorem boundary_identity_twice_ne_self :
    (2 : ℕ) • boundaryIdentity ≠ boundaryIdentity := by
  intro h
  let : Mono delta := delta_mono
  have hinj := (AddCommGrpCat.mono_iff_injective delta).1 inferInstance
  have hs : delta ((2 : ℕ) • quotientIdentity) = delta quotientIdentity :=
    (delta.hom.map_nsmul 2 quotientIdentity).trans h
  exact quotient_identity_twice_ne_self (hinj hs)

private theorem boundary_identity_twice_ne_zero : (2 : ℕ) • boundaryIdentity ≠ 0 := by
  intro h
  let : Mono delta := delta_mono
  have hinj := (AddCommGrpCat.mono_iff_injective delta).1 inferInstance
  have hs : delta ((2 : ℕ) • quotientIdentity) = delta 0 :=
    ((delta.hom.map_nsmul 2 quotientIdentity).trans h).trans delta.hom.map_zero.symm
  exact quotient_identity_twice_ne_zero (hinj hs)

example : twiceSequence = (2 : ℕ) • (𝟙 S : S ⟶ S) := twiceSequence_eq

example : (twiceWindow.app 2) quotientIdentity = (2 : ℕ) • quotientIdentity :=
  twiceWindow_quotient

example : (twiceWindow.app 3) boundaryIdentity = (2 : ℕ) • boundaryIdentity :=
  twiceWindow_boundary

example : (twiceWindow.app 3) (delta quotientIdentity) =
    delta ((twiceWindow.app 2) quotientIdentity) := twiceWindow_delta_square

example : (twiceWindow.app 2) quotientIdentity ≠ quotientIdentity ∧
    (twiceWindow.app 2) quotientIdentity ≠ 0 := by
  rw [twiceWindow_quotient]
  exact ⟨quotient_identity_twice_ne_self, quotient_identity_twice_ne_zero⟩

example : (twiceWindow.app 3) boundaryIdentity ≠ boundaryIdentity ∧
    (twiceWindow.app 3) boundaryIdentity ≠ 0 := by
  rw [twiceWindow_boundary]
  exact ⟨boundary_identity_twice_ne_self, boundary_identity_twice_ne_zero⟩

end MathlibExtTest.InjectiveHorseshoeNonsplitDelta
