/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.TestComplexes
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Transport
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# Quasi-isomorphisms between adapted complexes

For abelian categories with homs in `Type 0` and abelian Ind categories, consider
the additive Ind extension of a functor preserving finite limits. The lifting
property for represented cycles implies that it sends adapted acyclic complexes
to acyclic complexes. The cone triangle passes this conclusion to quasi-isomorphisms
between adapted complexes.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomotopyCategory CochainComplex

set_option backward.isDefEq.respectTransparency false

section

variable {C D : Type*} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  {P : ObjectProperty C} {A X Y : CochainComplex C ℤ}

private lemma vanish (h : Adapted P X) (hA : A.Acyclic) (ha : ∀ i, P (A.X i))
    (f : (quotient C (.up ℤ)).obj A ⟶ (quotient C (.up ℤ)).obj X) : f = 0 := by
  obtain ⟨g, rfl⟩ := (quotient C (.up ℤ)).map_surjective f
  obtain ⟨H⟩ := h A hA ha g
  rw [HomotopyCategory.eq_of_homotopy _ _ H, Functor.map_zero]

private lemma vanish_shift (h : Adapted P X) (hA : A.Acyclic) (ha : ∀ i, P (A.X i))
    (f : (quotient C (.up ℤ)).obj A ⟶ ((quotient C (.up ℤ)).obj X)⟦(1 : ℤ)⟧) : f = 0 := by
  let Q := quotient C (.up ℤ)
  let e := shiftEquiv (HomotopyCategory C (.up ℤ)) (1 : ℤ)
  let u : Q.obj (A⟦(-1 : ℤ)⟧) ≅ e.inverse.obj (Q.obj A) := (Q.commShiftIso (-1 : ℤ)).app A
  have hA' : (A⟦(-1 : ℤ)⟧).Acyclic := by
    apply (quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mp
    exact (subcategoryAcyclic C).prop_of_iso u.symm
      ((subcategoryAcyclic C).le_shift (-1 : ℤ) _
        ((quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr hA))
  have ha' : ∀ i, P ((A⟦(-1 : ℤ)⟧).X i) := fun i => ha (i + -1)
  apply e.inverse.map_injective
  rw [Functor.map_zero]
  apply (cancel_epi u.hom).mp
  apply (cancel_mono (e.unitIso.inv.app (Q.obj X))).mp
  rw [comp_zero, zero_comp, Category.assoc]
  exact vanish h hA' ha' _

private lemma adapted_cone (f : X ⟶ Y) (hX : Adapted P X) (hY : Adapted P Y) :
    Adapted P (mappingCone f) := by
  intro A hA ha g
  refine ⟨homotopyOfEq _ _ ?_⟩
  rw [Functor.map_zero]
  let t := mappingCone.triangleh f
  obtain ⟨l, hl⟩ := t.coyoneda_exact₃ (mappingCone_triangleh_distinguished f)
    ((quotient C (.up ℤ)).map g) (vanish_shift hX hA ha _)
  rw [hl, vanish hY hA ha l, zero_comp]

private lemma map_quasiIso (F : C ⥤ D) [F.Additive]
    (h : ∀ I : CochainComplex C ℤ, Adapted P I → I.Acyclic →
      ((F.mapHomologicalComplex (.up ℤ)).obj I).Acyclic)
    (f : X ⟶ Y) (hX : Adapted P X) (hY : Adapted P Y) (hf : QuasiIso f) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  change HomologicalComplex.quasiIso C (.up ℤ) f at hf
  change HomologicalComplex.quasiIso D (.up ℤ) _
  rw [← quotient_map_mem_quasiIso_iff, quasiIso_eq_trW_subcategoryAcyclic] at hf ⊢
  have ac := ((subcategoryAcyclic C).trW_iff_of_distinguished _
    (mappingCone_triangleh_distinguished f)).mp hf
  have hc := h _ (adapted_cone f hX hY)
    ((quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mp ac)
  apply ((subcategoryAcyclic D).trW_iff_of_distinguished _
    (mappingCone_triangleh_distinguished ((F.mapHomologicalComplex (.up ℤ)).map f))).mpr
  let e := (F.mapHomotopyCategoryFactors (.up ℤ)).symm.app (mappingCone f) ≪≫
    Triangle.π₃.mapIso (mappingCone.mapTrianglehIso f F)
  exact (subcategoryAcyclic D).prop_of_iso e
    ((quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr hc)

private lemma exact_map (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex C) (hp : Epi (F.map S.toCycles)) : (S.map F).Exact := by
  let R := ShortComplex.mk (F.map S.iCycles) (F.map S.g)
    (by rw [← F.map_comp, ShortComplex.iCycles_g, F.map_zero])
  have hR : R.Exact := R.exact_of_f_is_kernel (KernelFork.mapIsLimit _ S.cyclesIsKernel F)
  let e : S.map F ⟶ R := ShortComplex.homMk (F.map S.toCycles) (𝟙 _) (𝟙 _) (by
    change F.map S.toCycles ≫ F.map S.iCycles = F.map S.f ≫ 𝟙 _
    rw [← F.map_comp, ShortComplex.toCycles_i, Category.comp_id]) (by simp [R])
  have : Epi e.τ₁ := hp
  have : IsIso e.τ₂ := inferInstanceAs (IsIso (𝟙 (F.obj S.X₂)))
  have : Mono e.τ₃ := inferInstanceAs (Mono (𝟙 (F.obj S.X₃)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono e).mpr hR

end

variable {C D : Type*} [Category.{0} C] [Category.{0} D]
  [Abelian C] [Abelian D] [Abelian (Ind C)] [Abelian (Ind D)]

/-- Let `b` preserve finite limits between abelian categories with abelian Ind categories.
An additive left Kan extension of `b ⋙ Ind.yoneda` along Ind Yoneda takes
quasi-isomorphisms between complexes adapted to represented objects to
quasi-isomorphisms. -/
public theorem preserves_adapted {b : C ⥤ D} [PreservesFiniteLimits b]
    (T : Ind C ⥤ Ind D) [T.Additive] (α : b ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T)
    [T.IsLeftKanExtension α] {X Y : CochainComplex (Ind C) ℤ}
    (hX : Adapted (Ind.yoneda (C := C)).essImage X)
    (hY : Adapted (Ind.yoneda (C := C)).essImage Y)
    (f : X ⟶ Y) (hf : QuasiIso f) : QuasiIso ((T.mapHomologicalComplex (.up ℤ)).map f) := by
  have := left_exact T α
  refine map_quasiIso T ?_ f hX hY hf
  intro I ha hI n
  apply exact_map T (I.sc n)
  have h : (ComplexShape.up ℤ).prev n = n - 1 :=
    ComplexShape.prev_eq' _ (show n - 1 + 1 = n by omega)
  change Epi (T.map (I.toCycles ((ComplexShape.up ℤ).prev n) n))
  rw [h]
  exact map_epi_of_lifts T α _ (lift_cycle hI ha)

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
