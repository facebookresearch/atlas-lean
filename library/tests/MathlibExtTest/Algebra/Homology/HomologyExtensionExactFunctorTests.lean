/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologyExtensionExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A lifted nonsplit integer homology extension

The coefficient sequence ℤ --×2→ ℤ → ZMod 2 is earned directly and placed in degree zero
of integer-indexed cochain complexes. Native universe lift sends module carriers from
world 0 to world 1. The exact-functor extension comparison transports the actual quotient
and kernel classes, with coordinates 2 and 1, and the nonidentity multiplication-by-3
extension map has middle coordinate 6. Both the source extension and its lifted comparison
target have no section.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologyExtensionExactFunctorTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev c := ComplexShape.up ℤ
private abbrev F : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℤ
private def twice : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2
private def quotient : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

private theorem quotient_twice : quotient.comp twice = 0 := by
  apply LinearMap.ext
  intro x
  change ((2 * x : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  change (2 : ZMod 2) * (x : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

private abbrev base : ShortComplex C := ShortComplex.moduleCatMk twice quotient quotient_twice
private theorem base_exact : base.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ (x : ℤ), (x : ZMod 2) = 0 → ∃ y : ℤ, 2 * y = x
  intro x hx
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
  exact ⟨y, hy.symm⟩

private theorem base_shortExact : base.ShortExact where
  exact := base_exact
  mono_f := (ModuleCat.mono_iff_injective _).2 (by
    change Function.Injective (fun x : ℤ => 2 * x)
    intro x y h
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (by
    change Function.Surjective (fun x : ℤ => (x : ZMod 2))
    exact ZMod.intCast_surjective)

private theorem base_nonsplit : ¬ ∃ s : base.X₃ ⟶ base.X₂, s ≫ base.g = 𝟙 base.X₃ := by
  rintro ⟨s, hs⟩
  let t : ZMod 2 →ₗ[ℤ] ℤ := s.hom
  have htwo := map_nsmul t 2 (1 : ZMod 2)
  rw [show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, map_zero, two_nsmul] at htwo
  have hsone : t (1 : ZMod 2) = 0 := by omega
  have hs' : quotient.comp t = (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) := by
    exact congrArg ModuleCat.Hom.hom hs
  have h := DFunLike.congr_fun hs' (1 : ZMod 2)
  change (t (1 : ZMod 2) : ZMod 2) = 1 at h
  rw [hsone, Int.cast_zero] at h
  exact zero_ne_one h

private abbrev single : C ⥤ CochainComplex C ℤ := HomologicalComplex.single C c 0
private abbrev S := base.map single

private theorem hS : S.ShortExact := base_shortExact.map_of_exact single
private theorem hki : c.Rel (-1) 0 := by decide
private theorem hij : c.Rel 0 1 := by decide
private abbrev E := hS.homologyExtensionSequence (-1) 0 1 hki hij
private abbrev δL := hS.δ (-1) 0 hki
private abbrev δR := hS.δ 0 1 hij
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev N := ModuleCat.of ℤ (ZMod 2)
private abbrev middleIso : E.X₂ ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) Z
private abbrev residueIso : S.X₃.homology 0 ≅ N :=
  HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) N
private abbrev decodeMiddle : E.X₂ ⟶ Z := middleIso.hom
private abbrev decodeLeft : E.X₁ ⟶ Z := E.f ≫ decodeMiddle
private abbrev decodeRight : E.X₃ ⟶ N := kernel.ι δR ≫ residueIso.hom
private def oneClass : E.X₂ := middleIso.inv.hom (1 : ℤ)
private def quotientClass : E.X₁ := (cokernel.π δL).hom oneClass
private def kernelClass : E.X₃ := E.g.hom oneClass

private theorem oneClass_value : decodeMiddle.hom oneClass = (1 : ℤ) :=
  ModuleCat.hom_inv_apply middleIso 1

private theorem left_characteristic :
    cokernel.π δL ≫ decodeLeft = decodeMiddle ≫ ModuleCat.ofHom twice := by
  have h := hS.homologyExtensionSequence_π_f (-1) 0 1 hki hij
  have hn := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    c (0 : ℤ) (ModuleCat.ofHom twice)
  change cokernel.π δL ≫ (E.f ≫ middleIso.hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ middleIso.hom) h).trans hn)

private theorem right_characteristic :
    E.g ≫ decodeRight = decodeMiddle ≫ ModuleCat.ofHom quotient := by
  have h := hS.homologyExtensionSequence_g_ι (-1) 0 1 hki hij
  have hn := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    c (0 : ℤ) (ModuleCat.ofHom quotient)
  change E.g ≫ (kernel.ι δR ≫ residueIso.hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ residueIso.hom) h).trans hn)

private theorem left_value : decodeLeft.hom quotientClass = (2 : ℤ) := by
  have h := ConcreteCategory.congr_hom left_characteristic oneClass
  change decodeLeft.hom quotientClass = twice (decodeMiddle.hom oneClass) at h
  rw [oneClass_value] at h
  exact h

private theorem right_value (x : E.X₂) :
    decodeRight.hom (E.g.hom x) = (decodeMiddle.hom x : ZMod 2) := by
  have h := ConcreteCategory.congr_hom right_characteristic x
  exact h

private theorem kernel_value : decodeRight.hom kernelClass = (1 : ZMod 2) := by
  change decodeRight.hom (E.g.hom oneClass) = _
  rw [right_value, oneClass_value]
  rfl

private theorem kernelClass_two : kernelClass + kernelClass = 0 := by
  have hm : Mono decodeRight := by
    change Mono (kernel.ι δR ≫ residueIso.hom)
    infer_instance
  have hi : Function.Injective decodeRight.hom :=
    (ModuleCat.mono_iff_injective decodeRight).1 hm
  apply hi
  rw [map_add, map_zero, kernel_value]
  rfl

private theorem extension_nonsplit : ¬ ∃ s : E.X₃ ⟶ E.X₂, s ≫ E.g = 𝟙 E.X₃ := by
  rintro ⟨s, hs⟩
  have htwo := congrArg (fun x : E.X₃ => decodeMiddle.hom (s.hom x)) kernelClass_two
  simp only [map_add, map_zero] at htwo
  have htwo' : (decodeMiddle.hom (s.hom kernelClass) : ℤ) +
      (decodeMiddle.hom (s.hom kernelClass) : ℤ) = 0 := htwo
  have hmul : (2 : ℤ) * (decodeMiddle.hom (s.hom kernelClass) : ℤ) = 0 := by
    simpa only [two_mul] using htwo'
  have hzero : (decodeMiddle.hom (s.hom kernelClass) : ℤ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (by decide : (2 : ℤ) ≠ 0)
  have h := ConcreteCategory.congr_hom hs kernelClass
  change E.g.hom (s.hom kernelClass) = kernelClass at h
  have hv := congrArg decodeRight.hom h
  rw [right_value, hzero, Int.cast_zero, kernel_value] at hv
  exact zero_ne_one hv

private abbrev T := S.map (F.mapHomologicalComplex c)
private theorem hT : T.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
private abbrev ET := hT.homologyExtensionSequence (-1) 0 1 hki hij
private abbrev comparison := hS.homologyExtensionMapFunctorIso F (-1) 0 1 hki hij
private abbrev e₁ := (HomologicalComplex.mapHomologyFunctorIso 0 F).app S.X₁
private abbrev e₂ := (HomologicalComplex.mapHomologyFunctorIso 0 F).app S.X₂
private abbrev e₃ := (HomologicalComplex.mapHomologyFunctorIso 0 F).app S.X₃
private abbrev targetMiddle : ET.X₂ ⟶ F.obj Z := e₂.hom ≫ F.map decodeMiddle
private abbrev targetLeft : ET.X₁ ⟶ F.obj Z := ET.f ≫ targetMiddle
private abbrev targetRight : ET.X₃ ⟶ F.obj N :=
  kernel.ι (hT.δ 0 1 hij) ≫ e₃.hom ≫ F.map residueIso.hom

private theorem middle_transport : comparison.hom.τ₂ ≫ targetMiddle = F.map decodeMiddle := by
  rw [ShortComplex.ShortExact.homologyExtensionMapFunctorIso_hom_τ₂]
  change e₂.inv ≫ (e₂.hom ≫ F.map decodeMiddle) = _
  exact e₂.inv_hom_id_assoc (F.map decodeMiddle)

private theorem left_transport : comparison.hom.τ₁ ≫ targetLeft = F.map decodeLeft := by
  change comparison.hom.τ₁ ≫ (ET.f ≫ targetMiddle) = _
  calc
    comparison.hom.τ₁ ≫ (ET.f ≫ targetMiddle) =
        (comparison.hom.τ₁ ≫ ET.f) ≫ targetMiddle := (Category.assoc _ _ _).symm
    _ = (F.map E.f ≫ comparison.hom.τ₂) ≫ targetMiddle := by
      exact congrArg (fun a => a ≫ targetMiddle) comparison.hom.comm₁₂
    _ = F.map E.f ≫ F.map decodeMiddle := by
      rw [Category.assoc, middle_transport]
    _ = F.map decodeLeft := (F.map_comp _ _).symm

private theorem right_transport : comparison.hom.τ₃ ≫ targetRight = F.map decodeRight := by
  rw [ShortComplex.ShortExact.homologyExtensionMapFunctorIso_hom_τ₃]
  change (hS.connectingKernelMapFunctorIso F 0 1 hij).hom ≫
    (kernel.ι (hT.δ 0 1 hij) ≫ e₃.hom ≫ F.map residueIso.hom) = _
  rw [← Category.assoc, ← Category.assoc,
    ShortComplex.ShortExact.connectingKernelMapFunctorIso_hom_ι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (F.map_comp _ _).symm

private theorem lifted_left_value :
    (targetLeft.hom (comparison.hom.τ₁.hom (ULift.up quotientClass))).down = (2 : ℤ) := by
  have h := ConcreteCategory.congr_hom left_transport (ULift.up quotientClass)
  change targetLeft.hom (comparison.hom.τ₁.hom (ULift.up quotientClass)) =
    ULift.up (decodeLeft.hom quotientClass) at h
  rw [left_value] at h
  exact congrArg ULift.down h

private theorem lifted_middle_value :
    (targetMiddle.hom (comparison.hom.τ₂.hom (ULift.up oneClass))).down = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom middle_transport (ULift.up oneClass)
  change targetMiddle.hom (comparison.hom.τ₂.hom (ULift.up oneClass)) =
    ULift.up (decodeMiddle.hom oneClass) at h
  rw [oneClass_value] at h
  exact congrArg ULift.down h

private theorem lifted_right_value :
    (targetRight.hom (comparison.hom.τ₃.hom (ULift.up kernelClass))).down = (1 : ZMod 2) := by
  have h := ConcreteCategory.congr_hom right_transport (ULift.up kernelClass)
  change targetRight.hom (comparison.hom.τ₃.hom (ULift.up kernelClass)) =
    ULift.up (decodeRight.hom kernelClass) at h
  rw [kernel_value] at h
  exact congrArg ULift.down h

private def φ : S ⟶ S := (3 : ℕ) • (𝟙 S)
private abbrev η := ShortComplex.ShortExact.homologyExtensionSequenceMap φ hS hS
  (-1) 0 1 hki hij
private theorem η_middle : η.τ₂ = (3 : ℕ) • (𝟙 E.X₂) := by
  rw [ShortComplex.ShortExact.homologyExtensionSequenceMap_τ₂]
  have hφ : φ.τ₂ = (3 : ℕ) • (𝟙 S.X₂) := by
    simp only [φ, show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul,
      ShortComplex.add_τ₂, ShortComplex.id_τ₂]
  rw [hφ]
  let H : CochainComplex C ℤ ⥤ C := HomologicalComplex.homologyFunctor C c 0
  have hn : H.map ((3 : ℕ) • (𝟙 S.X₂)) = (3 : ℕ) • (𝟙 (H.obj S.X₂)) := by
    rw [CategoryTheory.Functor.map_nsmul]
    exact congrArg (fun f => (3 : ℕ) • f) (H.map_id S.X₂)
  change H.map ((3 : ℕ) • (𝟙 S.X₂)) = (3 : ℕ) • (𝟙 (H.obj S.X₂))
  exact hn

private theorem triple_value : decodeMiddle.hom (η.τ₂.hom (E.f.hom quotientClass)) = 6 := by
  rw [η_middle]
  change decodeMiddle.hom ((3 : ℕ) • (E.f.hom quotientClass)) = 6
  rw [map_nsmul]
  change (3 : ℕ) • (decodeLeft.hom quotientClass) = 6
  rw [left_value]
  norm_num

private theorem lifted_triple_value :
    (targetMiddle.hom (comparison.hom.τ₂.hom
      ((F.map η.τ₂).hom (ULift.up (E.f.hom quotientClass))))).down = (6 : ℤ) := by
  have h := ConcreteCategory.congr_hom middle_transport
    ((F.map η.τ₂).hom (ULift.up (E.f.hom quotientClass)))
  change targetMiddle.hom (comparison.hom.τ₂.hom
    ((F.map η.τ₂).hom (ULift.up (E.f.hom quotientClass)))) =
      ULift.up (decodeMiddle.hom (η.τ₂.hom (E.f.hom quotientClass))) at h
  rw [triple_value] at h
  exact congrArg ULift.down h

private theorem target_nonsplit : ¬ ∃ s : ET.X₃ ⟶ ET.X₂, s ≫ ET.g = 𝟙 ET.X₃ := by
  rintro ⟨s, hs⟩
  let u : F.obj E.X₃ ⟶ F.obj E.X₂ := comparison.hom.τ₃ ≫ s ≫ comparison.inv.τ₂
  have hu : u ≫ F.map E.g = 𝟙 (F.obj E.X₃) := by
    have hcomm := comparison.inv.comm₂₃
    change comparison.inv.τ₂ ≫ F.map E.g = ET.g ≫ comparison.inv.τ₃ at hcomm
    have hid := congrArg (fun t : E.map F ⟶ E.map F => t.τ₃) comparison.hom_inv_id
    change comparison.hom.τ₃ ≫ comparison.inv.τ₃ = 𝟙 (F.obj E.X₃) at hid
    dsimp only [u]
    simp only [Category.assoc]
    rw [hcomm, ← Category.assoc s ET.g comparison.inv.τ₃, hs, Category.id_comp, hid]
  apply extension_nonsplit
  refine ⟨F.preimage u, ?_⟩
  apply F.map_injective
  rw [F.map_comp, F.map_preimage, F.map_id]
  exact hu

-- The input and actual homology extension are short exact and genuinely nonsplit.
example : E.ShortExact := hS.homologyExtensionSequence_shortExact (-1) 0 1 hki hij
example : ¬ ∃ s : base.X₃ ⟶ base.X₂, s ≫ base.g = 𝟙 base.X₃ := base_nonsplit
example : ¬ ∃ s : E.X₃ ⟶ E.X₂, s ≫ E.g = 𝟙 E.X₃ := extension_nonsplit

example : decodeLeft.hom quotientClass = (2 : ℤ) := left_value
example : quotientClass ≠ 0 := by
  intro h
  have hv := congrArg decodeLeft.hom h
  rw [left_value, map_zero] at hv
  exact (by decide : (2 : ℤ) ≠ 0) hv

example : decodeRight.hom kernelClass = (1 : ZMod 2) := kernel_value
example : kernelClass ≠ 0 := by
  intro h
  have hv := congrArg decodeRight.hom h
  rw [kernel_value, map_zero] at hv
  exact one_ne_zero hv

-- The opaque boundary constructors are consumed through their public projection laws.
example : comparison.hom.τ₁.hom (ULift.up quotientClass) =
    (cokernel.π (hT.δ (-1) 0 hki)).hom (e₁.inv.hom (ULift.up oneClass)) := by
  rw [ShortComplex.ShortExact.homologyExtensionMapFunctorIso_hom_τ₁]
  have h := ConcreteCategory.congr_hom
    (hS.connectingCokernelMapFunctorIso_π_hom F (-1) 0 hki) (ULift.up oneClass)
  change (hS.connectingCokernelMapFunctorIso F (-1) 0 hki).hom.hom
    (ULift.up quotientClass) =
      (cokernel.π (hT.δ (-1) 0 hki)).hom (e₁.inv.hom (ULift.up oneClass)) at h
  exact h

example : (kernel.ι (hT.δ 0 1 hij)).hom
    (comparison.hom.τ₃.hom (ULift.up kernelClass)) =
      e₃.inv.hom (ULift.up ((kernel.ι δR).hom kernelClass)) := by
  rw [ShortComplex.ShortExact.homologyExtensionMapFunctorIso_hom_τ₃]
  have h := ConcreteCategory.congr_hom
    (hS.connectingKernelMapFunctorIso_hom_ι F 0 1 hij) (ULift.up kernelClass)
  exact h

example : (targetLeft.hom (comparison.hom.τ₁.hom (ULift.up quotientClass))).down =
    (2 : ℤ) := lifted_left_value
example : (targetMiddle.hom (comparison.hom.τ₂.hom (ULift.up oneClass))).down =
    (1 : ℤ) := lifted_middle_value
example : (targetRight.hom (comparison.hom.τ₃.hom (ULift.up kernelClass))).down =
    (1 : ZMod 2) := lifted_right_value

example : (F.map (ModuleCat.ofHom twice)).hom (ULift.up (3 : ℤ)) =
    ULift.up (6 : ℤ) := rfl
example : decodeMiddle.hom (η.τ₂.hom (E.f.hom quotientClass)) = (6 : ℤ) := triple_value
example : (targetMiddle.hom (comparison.hom.τ₂.hom
    ((F.map η.τ₂).hom (ULift.up (E.f.hom quotientClass))))).down =
      (6 : ℤ) := lifted_triple_value
example : ¬ ∃ s : ET.X₃ ⟶ ET.X₂, s ≫ ET.g = 𝟙 ET.X₃ := target_nonsplit

-- Concentration supplies both adjacent zero boundaries; it is not an input hypothesis.
example : δL = 0 :=
  (HomologicalComplex.isZero_single_obj_homology c (0 : ℤ) N (-1)
    (by decide)).eq_of_src _ _
example : δR = 0 :=
  (HomologicalComplex.isZero_single_obj_homology c (0 : ℤ) Z 1
    (by decide)).eq_of_tgt _ _

end HomologyExtensionExactFunctorTests
