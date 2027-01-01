/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.TrivialDoubleTransfer
import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
import MathlibExt.Topology.Sphere.StandardCover

/-! # Ordinary versus exchange-invariant sections of a double cover -/

noncomputable section
open CategoryTheory Limits HomologicalComplex AlgebraicTopology TrivialDoubleTransfer
namespace TrivialTransferTest
private abbrev pt := TopCat.of PUnit.{1}
private abbrev V := ModuleCat.of (ZMod 2) (ZMod 2 × ZMod 2)
private abbrev C := (singularChainComplexFunctor.{0} (ModuleCat.{0} (ZMod 2))).obj V
private abbrev H := (singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod 2)) 0).obj V
private def p : TopCat.of (pt × Bool) ⟶ pt := TopCat.ofHom ContinuousMap.fst

-- The Boolean labels are the actual two poles, and exchange is antipodal on the sphere factor.
example (X : TopCat.{0}) : ∃ e : (X × TopCat.sphere 0) ≃ₜ (X × Bool),
    (∀ x, (e x).1 = x.1) ∧ ∀ x, e (x.1, sphereAntipodalMap 0 x.2) = exchange X (e x) := by
  refine ⟨(Homeomorph.refl X).prodCongr sphereZeroHomeoBool, fun _ => rfl, ?_⟩
  intro x; exact Prod.ext rfl (sphereZeroHomeoBool_antipodalMap x.2)

-- Over a point, H₀ is the coefficient space, not zero, whereas H₁ is zero. The same trivial
-- cover consequently admits an exchange-invariant section in degree one but not in degree zero.
example :
    (¬ ∃ s : H.obj pt ⟶ H.obj (TopCat.of (pt × Bool)), s ≫ H.map p = 𝟙 _ ∧
      s ≫ H.map (exchange pt) = s) ∧
    (∃ s : (C.obj pt).homology 1 ⟶ (C.obj (TopCat.of (pt × Bool))).homology 1,
      s ≫ homologyMap (C.map p) 1 = 𝟙 _ ∧ s ≫ homologyMap (C.map (exchange pt)) 1 = s) := by
  constructor
  · intro h
    have z := (invariantSection_iff pt V 0).mp h
    have zv : IsZero V := z.of_iso (singularHomologyPUnitZeroIso (ModuleCat (ZMod 2)) V).symm
    have : Subsingleton V := ModuleCat.isZero_iff_subsingleton.mp zv
    exact (by decide : (0 : ZMod 2) ≠ 1)
      (congrArg Prod.fst (Subsingleton.elim ((0, 0) : V) (1, 0)))
  · exact (invariantSection_iff pt V 1).mpr
      (isZero_singularHomology_punit (ModuleCat (ZMod 2)) V 1 one_ne_zero)

-- A section not induced by either continuous point-to-sheet map: extend the choice of the
-- first sheet by transferring the nilpotent coefficient operation (x,y) ↦ (y,0).
private def shear : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.2, 0)
    map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
    map_smul' := fun c _ => Prod.ext rfl (smul_zero c).symm }

example : ∃ s : H.obj pt ⟶ H.obj (TopCat.of (pt × Bool)),
    s ≫ H.map p = 𝟙 _ ∧ (∀ b : Bool, s ≠ H.map (sheet pt b)) ∧
    s ≫ H.map (exchange pt) = s + (H.map (sheet pt false) + H.map (sheet pt true)) := by
  let i : H.obj pt ≅ V := singularHomologyPUnitZeroIso (ModuleCat (ZMod 2)) V
  let q : H.obj pt ⟶ H.obj pt := i.hom ≫ shear ≫ i.inv
  have q0 : q ≠ 0 := by
    intro e
    have t := congrArg (fun m : H.obj pt ⟶ H.obj pt => i.inv ≫ m ≫ i.hom) e
    change i.inv ≫ (i.hom ≫ shear ≫ i.inv) ≫ i.hom = _ at t
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      zero_comp, comp_zero] at t
    have bad := ConcreteCategory.congr_hom t ((0, 1) : ZMod 2 × ZMod 2)
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun x : ZMod 2 × ZMod 2 => x.1) bad)
  have q1 : q ≠ 𝟙 _ := by
    intro e
    have t := congrArg (fun m : H.obj pt ⟶ H.obj pt => i.inv ≫ m ≫ i.hom) e
    change i.inv ≫ (i.hom ≫ shear ≫ i.inv) ≫ i.hom = i.inv ≫ 𝟙 _ ≫ i.hom at t
    simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      Category.comp_id] at t
    have bad := ConcreteCategory.congr_hom t ((0, 1) : ZMod 2 × ZMod 2)
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun x : ZMod 2 × ZMod 2 => x.1) bad)
  let u := H.map (sheet pt false)
  let v := H.map (sheet pt true)
  let τ : H.obj pt ⟶ H.obj (TopCat.of (pt × Bool)) := homologyMap (sequence pt V).f 0
  let s := u + q ≫ τ
  have huv : τ = u + v := homologyMap_add _ _ 0
  have ht : τ ≫ H.map p = 0 := by
    change homologyMap (sequence pt V).f 0 ≫ homologyMap (sequence pt V).g 0 = 0
    rw [← homologyMap_comp, (sequence pt V).zero, homologyMap_zero]
  have hs : s ≫ H.map p = 𝟙 _ := by
    rw [show s = u + q ≫ τ from rfl, Preadditive.add_comp, Category.assoc, ht, comp_zero, add_zero]
    exact sheetSection pt V false 0
  have : Mono τ := ((firstSheetSplitting pt V).shortExact.homology_exact₁ 1 0 rfl).mono_g_iff.mpr
    (connecting_eq_zero pt V 0)
  refine ⟨s, hs, ?_, (exchange_section pt V 0 s hs).trans (congrArg (s + ·) huv)⟩
  rintro (_ | _) e
  · apply q0; apply (cancel_mono τ).mp; rw [zero_comp]
    exact add_left_cancel (e.trans (add_zero u).symm)
  · apply q1; apply (cancel_mono τ).mp; rw [Category.id_comp]
    change u + q ≫ τ = v at e
    have zu : u + u = 0 := ZModModule.add_self u
    calc
      q ≫ τ = u + (u + q ≫ τ) := by rw [← add_assoc, zu, zero_add]
      _ = u + v := congrArg (u + ·) e
      _ = τ := huv.symm

end TrivialTransferTest
