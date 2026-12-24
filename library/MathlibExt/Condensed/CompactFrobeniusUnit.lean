/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Condensed.FrobeniusCoefficientUnit
import MathlibExt.HomologicalAlgebra.InjectiveSingleHom

/-!
# The compact Frobenius unit

The cone of the reflection unit is left orthogonal to every shift of an analytic
object. This gives invertibility on the finite hull of the analytic generators
without requiring the reflection to preserve distinguished triangles.

A K-injective representative and quasi-full faithfulness of the compact realization
then lift the geometric unit mate to a closed degree-zero arrow.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MathlibExt.DGSource DGHomotopyCategory
open MathlibExt.Condensed
open GeometricScalarRestriction SolidAnalyticModules AdicSolidGenerators GeometricDGModules
open CochainComplex CochainComplex.HomComplex

namespace WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable (A : Type 1) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

open MathlibExt.HomologicalAlgebra.InjectiveSingleHom.DerivedCategory in
private lemma exists_closed_lift {G : Profinite.{0} → GeometricDerived A}
    (B : CompactDGModel A G) (x y : B.objects)
    (g : DerivedCategory.Q.obj (B.realization.obj x).obj ⟶
      DerivedCategory.Q.obj (B.realization.obj y).obj) :
    ∃ (a : DGHom A 0 x y) (_ : dgDifferential A 0 a = 0)
      (c : Cocycle (B.realization.obj x).obj (B.realization.obj y).obj 0),
      c.val = B.realization.dgMap 0 a ∧ DerivedCategory.Q.map c.homOf = g := by
  let F := B.realization
  have hF : EnrichedFunctor.IsQuasiFullyFaithful F := by
    rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
    intro X Y n
    exact (quasiIsoAt_iff_isIso_homologyMap (F.map X Y) n).mp
      ((B.quasi_fully_faithful X Y).quasiIsoAt n)
  have : (F.obj y).obj.IsKInjective := (F.obj y).property
  obtain ⟨f, hf⟩ := Q_map_surjective_of_isKInjective (F.obj x).obj (F.obj y).obj g
  let t : DGHom A 0 (F.obj x) (F.obj y) := Cochain.ofHom f
  have ht : t ∈ dgCycles A (F.obj x) (F.obj y) := by
    rw [mem_dgCycles]
    exact (dgDifferential_linearHomComplex A (F := (F.obj x).obj) (G := (F.obj y).obj)
      0 (Cochain.ofHom f)).trans (δ_ofHom f)
  -- Only the homotopy class needs to lift. The boundary gives the required homotopy.
  obtain ⟨b, hb⟩ := (hF.mapDGHomotopyCategory_map_bijective (of A x) (of A y)).surjective
    (homOf A t ht)
  obtain ⟨a, ha, rfl⟩ := exists_homOf_eq A b
  have he := (F.mapDGHomotopyCategory_map_homOf a ha).symm.trans hb
  obtain ⟨z, hz⟩ := (mem_dgBoundaries A).mp ((homOf_eq_iff A _ _).mp he)
  have hc := F.dgDifferential_dgMap_eq_zero ((mem_dgCycles A).mp ha)
  let c : Cocycle (F.obj x).obj (F.obj y).obj 0 := Cocycle.mk (F.dgMap 0 a) 1 (by omega) (by
    exact (dgDifferential_linearHomComplex A (F := (F.obj x).obj) (G := (F.obj y).obj)
      0 (F.dgMap 0 a)).symm.trans hc)
  refine ⟨a, (mem_dgCycles A).mp ha, c, rfl,
    Eq.trans (DerivedCategory.Q_map_eq_of_homotopy _ ?_) hf⟩
  refine (Cochain.equivHomotopy c.homOf f).symm ⟨z, ?_⟩
  rw [Cocycle.cochain_ofHom_homOf_eq_coe]
  have hd := (dgDifferential_linearHomComplex A (F := (F.obj x).obj) (G := (F.obj y).obj)
    (-1) z).symm.trans hz
  exact sub_eq_iff_eq_add.mp hd.symm

section

variable (S : Subring A) (E : RestrictionInput A S) (L : AnalyticReflection A S E)
  [L.functor.CommShift ℤ]

private lemma unit_precomp_bijective (X Y : GeometricDerived A) (n : ℤ) :
    Function.Bijective (fun a : L.functor.obj X ⟶ (L.functor.obj Y)⟦n⟧ => L.unit.app X ≫ a) := by
  let e := (L.functor.commShiftIso n).app Y
  have b := L.universal X _ (L.complete (Y⟦n⟧))
  constructor
  · intro f g h
    apply (cancel_mono e.inv).mp
    apply b.injective
    simpa only [← Category.assoc] using congrArg (fun a => a ≫ e.inv) h
  · intro f
    obtain ⟨g, hg⟩ := b.surjective (f ≫ e.inv)
    refine ⟨g ≫ e.hom, ?_⟩
    dsimp only at hg ⊢
    rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id]
    exact Category.comp_id f

variable [NatTrans.CommShift L.unit ℤ]

private lemma cone_hom_eq_zero (X Z : GeometricDerived A) (g : L.functor.obj X ⟶ Z)
    (h : Z ⟶ X⟦(1 : ℤ)⟧) (ht : Triangle.mk (L.unit.app X) g h ∈ distTriang (GeometricDerived A))
    (Y : GeometricDerived A) (n : ℤ) (f : Z ⟶ (L.functor.obj Y)⟦n⟧) : f = 0 := by
  have hgf : g ≫ f = 0 := by
    apply (unit_precomp_bijective A S E L X Y n).injective
    change L.unit.app X ≫ g ≫ f = L.unit.app X ≫ 0
    have hh : L.unit.app X ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ ht
    rw [← Category.assoc, hh, zero_comp, comp_zero]
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₃ _ ht f hgf
  obtain ⟨c, hc⟩ := (unit_precomp_bijective A S E L (X⟦(1 : ℤ)⟧) Y n).surjective b
  have hh : h ≫ (L.unit.app X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ ht
  have ht' : h ≫ L.unit.app (X⟦(1 : ℤ)⟧) = 0 := by
    apply (cancel_mono ((L.functor.commShiftIso (1 : ℤ)).hom.app X)).mp
    rw [Category.assoc, ← L.unit.shift_app_comm, zero_comp]
    change h ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, hh]
  change f = h ≫ b at hb
  change L.unit.app _ ≫ c = b at hc
  rw [hb, ← hc, ← Category.assoc, ht', zero_comp]

private lemma isIso_unit_of_finiteHull (X : GeometricDerived A)
    (hx : FiniteHull A (analyticGenerator A S E L) X) : IsIso (L.unit.app X) := by
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle (L.unit.app X)
  let R := fun K : GeometricDerived A => ∀ n : ℤ, ∀ a : Z ⟶ K⟦n⟧, a = 0
  have gen : ∀ Y, R (L.functor.obj Y) := cone_hom_eq_zero A S E L X Z g h ht
  have hr : R X := by
    refine hx R (fun _ => gen _) ?_ ?_ ?_ ?_
    · intro K hz n a
      have he : 𝟙 (K⟦n⟧) = 0 := by
        exact ((CategoryTheory.shiftFunctor (GeometricDerived A) n).map_id K).symm.trans
          ((congrArg (CategoryTheory.shiftFunctor (GeometricDerived A) n).map
            (hz.eq_of_src (𝟙 K) 0)).trans
            ((CategoryTheory.shiftFunctor (GeometricDerived A) n).map_zero _ _))
      exact (Category.comp_id a).symm.trans ((congrArg (a ≫ ·) he).trans (comp_zero))
    · intro K m hk n a
      let e := (shiftFunctorAdd (GeometricDerived A) m n).app K
      exact (cancel_mono e.inv).mp ((hk (m + n) (a ≫ e.inv)).trans (zero_comp.symm))
    · intro T hT ha hb n a
      have han : a ≫ (T⟦n⟧).mor₃ = 0 := by
        apply (cancel_mono ((shiftFunctorAdd _ n (1 : ℤ)).inv.app T.obj₁)).mp
        rw [zero_comp]
        exact ha (n + 1) _
      obtain ⟨b, he⟩ := Triangle.coyoneda_exact₃ _ (T.shift_distinguished hT n) a han
      rw [he, hb n b, zero_comp]
    · intro K Y i r hir hy n a
      have t := hy n (a ≫ i⟦n⟧')
      have b := congrArg (fun q => q ≫ r⟦n⟧') t
      simpa only [Category.assoc, ← CategoryTheory.Functor.map_comp, hir,
        CategoryTheory.Functor.map_id, Category.comp_id, zero_comp] using b
  -- Orthogonality kills the last arrow, so the cone identity factors through the reflection.
  have hh := hr 1 h
  have z : IsZero Z := by
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨b, e⟩ := Triangle.coyoneda_exact₃ _ ht (𝟙 Z) (by change 𝟙 Z ≫ h = 0; simp [hh])
    have hb : b = 0 := by
      let j := (shiftFunctorZero (GeometricDerived A) ℤ).app (L.functor.obj X)
      apply (cancel_mono j.inv).mp
      rw [zero_comp]
      exact gen X 0 _
    rw [e, hb, zero_comp]
  exact (Triangle.isZero₃_iff_isIso₁ _ ht).mp z

end

open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels SolidWeakPerfectModels
open FrobeniusCoefficientUnit

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))

/-- The compact linearization is fixed by the actual geometric unit mate. -/
public noncomputable def compactFrobeniusUnit (M : TorsionModel p P π)
    (F : FrobeniusModel p P π h M) (hF : IsGeometricallyNormalized p P π F)
    (U : UnitInductionModel p P π M) : CompactUnit p P π h M F U := by
  apply Classical.choice
  obtain ⟨N⟩ := hF
  obtain ⟨e⟩ := U.property
  let R := TorsionRing p P π
  let x := (F.compactFunctor.obj (op U.val.unit)).unop
  let y := U.val.unit
  have hx := isIso_unit_of_finiteHull R ⊤ M.restriction M.analytic _ (M.compact.image y)
  have hu : IsIso (M.analytic.unit.app (unitObject R)) := by
    rw [NatTrans.isIso_app_iff_of_iso M.analytic.unit e.symm]
    exact hx
  let mate := (N.extension.functor _ _ ⋙ M.analytic.functor).map e.hom ≫
    M.analytic.functor.map (geometricUnitMap p P π h N.extension) ≫
      inv (M.analytic.unit.app (unitObject R))
  obtain ⟨a, ha, c, hc, hg⟩ := exists_closed_lift R M.compact x y
    ((N.comparison y).inv ≫ mate ≫ e.inv)
  refine ⟨⟨N, e, hu, a, ha, c, hc, ?_⟩⟩
  change (N.comparison y).hom ≫ DerivedCategory.Q.map c.homOf ≫ e.hom = mate
  rw [hg]
  simp

end WantedExt.AlgebraicGeometry.SolidFrobeniusComparison
