/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.LeftDerived.PresentationBoundarySign
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Data.ZMod.Basic

public section

/-!
# A nonzero degree-one presentation boundary over the integers

The actual coefficient sequence ℤ --×3→ ℤ → ZMod 3 is short exact, with both
integer terms projective. Tensoring on the right with ZMod 3 kills its first
arrow. The inverse tensor-unit map is therefore a genuine degree-one cycle
in the projective presentation.

The native presentation-to-left-derived comparison sends this cycle to a
Tor-one class. Its connecting map followed by L₀ augmentation and the tensor
unitor has value −1=2 in ZMod 3. The value is nonzero and differs from the
incorrect positive sign. Exactness of the tensor functor is not an input.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.PresentationBoundarySign

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 3)
private abbrev f : Z ⟶ Z := (3 : ℕ) • 𝟙 Z
private def g : Z ⟶ N := ModuleCat.ofHom ((Int.castAddHom (ZMod 3)).toIntLinearMap)

private lemma f_apply (z : ℤ) : f.hom z = 3 * z := by
  change (3 : ℕ) • z = ((3 : ℕ) : ℤ) * z
  exact Int.nsmul_eq_mul 3 z

private lemma g_apply (z : ℤ) : g.hom z = (z : ZMod 3) := rfl

private lemma fg_zero : f ≫ g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply,
    f_apply, g_apply, Int.cast_mul]
  exact zero_mul _

private instance f_mono : Mono f := by
  apply (ModuleCat.mono_iff_injective f).mpr
  intro x y h
  have hv : (3 : ℤ) * x = 3 * y := (f_apply x).symm.trans (h.trans (f_apply y))
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hv

private instance g_epi : Epi g := by
  apply (ModuleCat.epi_iff_surjective g).mpr
  intro y
  let z : ZMod 3 := y
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := 3) z
  refine ⟨x, ?_⟩
  change g.hom x = z
  exact (g_apply x).trans hx

private abbrev S := ShortComplex.mk f g fg_zero

private theorem exact_sequence : S.ShortExact where
  exact := by
    apply (ShortComplex.moduleCat_exact_iff S).mpr
    intro z hz
    have hcast : (z : ZMod 3) = 0 := (g_apply z).symm.trans hz
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hcast
    exact ⟨a, (f_apply a).trans ha.symm⟩
  mono_f := f_mono
  epi_g := g_epi

private instance projective_left : Projective S.X₁ := by
  change Projective Z
  infer_instance

private instance projective_middle : Projective S.X₂ := by
  change Projective Z
  infer_instance

private abbrev F : C ⥤ C := (curriedTensor C).flip.obj N
private abbrev unitor : F.obj Z ≅ N := λ_ N
private abbrev cycle : N ⟶ F.obj S.X₁ := unitor.inv

private lemma triple_id_zero : (3 : ℕ) • (𝟙 N) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  let z : ZMod 3 := n
  change (3 : ℕ) • z = 0
  have hthree : ((3 : ℕ) : ZMod 3) = 0 := by decide
  exact (nsmul_eq_mul 3 z).trans
    ((congrArg (fun a : ZMod 3 => a * z) hthree).trans (zero_mul z))

private lemma mapped_f : F.map f = (3 : ℕ) • 𝟙 (F.obj Z) :=
  (Functor.map_nsmul F (n := 3) (f := 𝟙 Z)).trans
    (congrArg (fun a : F.obj Z ⟶ F.obj Z => (3 : ℕ) • a) (F.map_id Z))

private lemma cycle_closed : cycle ≫ F.map S.f = 0 := by
  have hs : cycle ≫ F.map S.f = (3 : ℕ) • cycle :=
    (congrArg (fun a : F.obj Z ⟶ F.obj Z => cycle ≫ a) mapped_f).trans (by
      simp only [Preadditive.comp_nsmul, Category.comp_id])
  apply (cancel_mono unitor.hom).mp
  have hscaled : ((3 : ℕ) • cycle) ≫ unitor.hom = (3 : ℕ) • (cycle ≫ unitor.hom) := by
    simp only [Preadditive.nsmul_comp]
  exact (congrArg (fun a : N ⟶ F.obj Z => a ≫ unitor.hom) hs).trans
    (hscaled.trans ((congrArg (fun a : N ⟶ N => (3 : ℕ) • a) unitor.inv_hom_id).trans
      (triple_id_zero.trans zero_comp.symm)))

private abbrev resolution := ProjectiveResolution.ofPresentation S exact_sequence
private abbrev R := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj resolution.complex

private lemma presentation_cycle : cycle ≫ R.d 1 0 = 0 :=
  (congrArg (fun a : S.X₁ ⟶ S.X₂ => cycle ≫ F.map a)
    (ProjectiveResolution.presentationComplex_d_zero S)).trans cycle_closed

private def cycleLift : N ⟶ R.cycles 1 :=
  R.liftCycles cycle 0 (ChainComplex.next_nat_succ 0) presentation_cycle

private def classMap : N ⟶ (F.leftDerived 1).obj S.X₃ :=
  cycleLift ≫ R.homologyπ 1 ≫ (resolution.isoLeftDerivedObj F 1).inv

private def boundary : (F.leftDerived 1).obj S.X₃ ⟶ F.obj S.X₁ :=
  LeftDerivedDelta.LDdelta F 0 S exact_sequence ≫ F.fromLeftDerivedZero.app S.X₁

private lemma boundary_sign : classMap ≫ boundary = -cycle :=
  ProjectiveResolution.presentationBoundary_cycle_sign S exact_sequence F cycle cycle_closed

private def decodedBoundary : (F.leftDerived 1).obj S.X₃ ⟶ N := boundary ≫ unitor.hom
private def torClass : (F.leftDerived 1).obj S.X₃ := classMap.hom (1 : ZMod 3)

private lemma decoded_map : classMap ≫ decodedBoundary = -𝟙 N :=
  (Category.assoc classMap boundary unitor.hom).symm.trans
    ((congrArg (fun a : N ⟶ F.obj S.X₁ => a ≫ unitor.hom) boundary_sign).trans
      ((Preadditive.neg_comp cycle unitor.hom).trans
        (congrArg (fun a : N ⟶ N => -a) unitor.inv_hom_id)))

private lemma decoded_value : decodedBoundary.hom torClass = (2 : ZMod 3) := by
  let x : N := (1 : ZMod 3)
  have hcomp : decodedBoundary.hom torClass = (classMap ≫ decodedBoundary).hom x := rfl
  have hmap : (classMap ≫ decodedBoundary).hom x = (-𝟙 N : N ⟶ N).hom x :=
    congrArg (fun f : N ⟶ N => ModuleCat.Hom.hom f x) decoded_map
  have hneg : (-𝟙 N : N ⟶ N).hom x = -(1 : ZMod 3) := rfl
  have hresidue : -(1 : ZMod 3) = 2 := by decide
  exact hcomp.trans (hmap.trans (hneg.trans hresidue))

private lemma torClass_nonzero : torClass ≠ 0 := by
  intro h
  have hz : (2 : ZMod 3) = 0 := decoded_value.symm.trans
    ((congrArg decodedBoundary.hom h).trans decodedBoundary.hom.map_zero)
  exact (by decide : (2 : ZMod 3) ≠ 0) hz

example : S.ShortExact := exact_sequence

example : Projective S.X₁ ∧ Projective S.X₂ := ⟨inferInstance, inferInstance⟩

example : cycle ≫ F.map S.f = 0 := cycle_closed

example : classMap ≫ boundary = -cycle := boundary_sign

example : decodedBoundary.hom torClass = (2 : ZMod 3) ∧ torClass ≠ 0 :=
  ⟨decoded_value, torClass_nonzero⟩

example : decodedBoundary.hom torClass ≠ (1 : ZMod 3) :=
  fun h => (by decide : (2 : ZMod 3) ≠ 1) (decoded_value.symm.trans h)

example : (classMap ≫ decodedBoundary).hom (1 : ZMod 3) = (2 : ZMod 3) :=
  (ModuleCat.comp_apply classMap decodedBoundary (1 : ZMod 3)).trans decoded_value

example : unitor.hom.hom (cycle.hom (1 : ZMod 3)) = (1 : ZMod 3) :=
  ConcreteCategory.congr_hom unitor.inv_hom_id (1 : ZMod 3)

example : F.map S.f = 0 :=
  (cancel_epi cycle).mp (cycle_closed.trans comp_zero.symm)

end MathlibExtTest.PresentationBoundarySign
