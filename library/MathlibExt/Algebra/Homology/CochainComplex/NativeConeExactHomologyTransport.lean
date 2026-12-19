/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSquareHomology
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Exact coefficients retain the actual original cone homology arrows

For an additive exact coefficient `F : C ⥤ D` between independent abelian
categories, native short-complex homology comparison and the native additive
cone comparison give an actual reader from homology of `Cone(Fφ)` to `F` of
homology of the original `Cone(φ)`. Its two inclusion/third-map squares retain
the actual native cone triangle and commShift component.

The coefficient preserves finite limits and colimits. No comparison map,
projective image, faithful reader or derived-functor model is input data.
The native cone and short-complex homology constructors are reused.

Source: derived here from native exact-functor homology and cone comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {I J I' J' : CochainComplex C ℤ}

private theorem nativeHomologySquare {K L : CochainComplex C ℤ} (u : K ⟶ L) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u) n ≫
        ((L.sc n).mapHomologyIso F).hom =
      ((K.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap u n) := by
  simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
    (φ := (shortComplexFunctor C (.up ℤ) n).map u))

/-- **The actual exact-coefficient cone reader uses the original cone homology.**

For `φ : I ⟶ J` and an arbitrary integer `n`, first use homology of the
inverse native additive cone comparison, then the native exact-functor
homology comparison of the original cone. The reader has actual target
`F(Hⁿ(Cone φ))`, without an expected cone-homology model premise.

Source: the two native comparison morphisms. -/
def exactConeHomologyTransport (φ : I ⟶ J) (n : ℤ) :
    (mappingCone ((F.mapHomologicalComplex (.up ℤ)).map φ)).homology n ⟶
      F.obj ((mappingCone φ).homology n) :=
  homologyMap (mappingCone.mapHomologicalComplexIso φ F).inv n ≫
    (((mappingCone φ).sc n).mapHomologyIso F).hom

/-- **The exact-coefficient cone reader is an earned native homology isomorphism.**

For the same actual `φ,F,n`, both reader factors are native Isos: the cone
factor is a chain Iso and exactness of `F` preserves the original cone's
short-complex homology. No invertibility of the desired reader is assumed.

Source: native homology of the actual cone and exact-functor Isos. -/
theorem exactConeHomologyTransport_isIso (φ : I ⟶ J) (n : ℤ) :
    IsIso (exactConeHomologyTransport F φ n) := by
  dsimp only [exactConeHomologyTransport]
  infer_instance

/-- **The exact coefficient reads the original shifted homology object.**

For any actual original cochain complex `K` and integer `n`, homology of the
inverse native commShift component maps `(F_*K)[1]` to `F_*(K[1])`. Native
exact-functor homology then reads this object in `F(Hⁿ(K[1]))`. This retains
the actual shift, without selecting a connecting-map or homology outcome.

Source: native commShift and exact-functor homology comparison. -/
def exactShiftHomologyTransport (K : CochainComplex C ℤ) (n : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj K)⟦(1 : ℤ)⟧).homology n ⟶
      F.obj ((K⟦(1 : ℤ)⟧).homology n) :=
  homologyMap (((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).inv.app K) n ≫
    (((K⟦(1 : ℤ)⟧).sc n).mapHomologyIso F).hom

/-- **The shifted exact-coefficient reader is invertible on the original objects.**

For actual `K,F,n`, native commShift is a chain Iso and exactness preserves
the actual shifted short-complex homology. Their homology reader is therefore
an Iso; no boundedness, replacement or expected shift reader is assumed.

Source: native commShift and exact-functor homology. -/
theorem exactShiftHomologyTransport_isIso (K : CochainComplex C ℤ) (n : ℤ) :
    IsIso (exactShiftHomologyTransport F K n) := by
  dsimp only [exactShiftHomologyTransport]
  infer_instance

/-- **The actual native second cone arrow retains exact coefficient homology.**

For the original `φ`, its native second triangle arrow `inr φ : J ⟶ Cone φ`
and arbitrary degree `n`, the cone reader intertwines the corresponding
arrow of `Cone(Fφ)` with `F(Hⁿ(inr φ))`. The first reader is the native
exact-functor comparison on the original `J`.

Source: native map_inr and exact-functor homology naturality. -/
@[reassoc]
theorem exactConeHomologyTransport_inr (φ : I ⟶ J) (n : ℤ) :
    homologyMap (mappingCone.inr ((F.mapHomologicalComplex (.up ℤ)).map φ)) n ≫
        exactConeHomologyTransport F φ n =
      ((J.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap (mappingCone.inr φ) n) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let e := mappingCone.mapHomologicalComplexIso φ F
  have hi : mappingCone.inr (H.map φ) ≫ e.inv = H.map (mappingCone.inr φ) := by
    rw [← mappingCone.map_inr]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hh : homologyMap (mappingCone.inr (H.map φ)) n ≫ homologyMap e.inv n =
      homologyMap (H.map (mappingCone.inr φ)) n := by
    rw [← homologyMap_comp, hi]
  change homologyMap (mappingCone.inr (H.map φ)) n ≫
      (homologyMap e.inv n ≫ (((mappingCone φ).sc n).mapHomologyIso F).hom) = _
  calc
    _ = (homologyMap (mappingCone.inr (H.map φ)) n ≫ homologyMap e.inv n) ≫
        (((mappingCone φ).sc n).mapHomologyIso F).hom := (Category.assoc _ _ _).symm
    _ = homologyMap (H.map (mappingCone.inr φ)) n ≫
        (((mappingCone φ).sc n).mapHomologyIso F).hom := by rw [hh]
    _ = _ := nativeHomologySquare F (mappingCone.inr φ) n

/-- **The actual native third cone arrow retains its exact-coefficient shift square.**

For original `φ` and degree `n`, the negative native third triangle map of
`Cone(Fφ)` followed by the actual shifted reader equals the original cone
reader followed by `F(Hⁿ(δφ))`. Native `mappingCone.map_δ` supplies the
chain square, including its original commShift component and sign.

Source: native map_δ and exact-functor homology naturality. -/
@[reassoc]
theorem exactConeHomologyTransport_delta (φ : I ⟶ J) (n : ℤ) :
    homologyMap ((mappingCone.triangle ((F.mapHomologicalComplex (.up ℤ)).map φ)).mor₃) n ≫
        exactShiftHomologyTransport F I n =
      exactConeHomologyTransport F φ n ≫
        F.map (homologyMap ((mappingCone.triangle φ).mor₃) n) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let e := mappingCone.mapHomologicalComplexIso φ F
  let s := (H.commShiftIso (1 : ℤ)).app I
  have hd : (mappingCone.triangle (H.map φ)).mor₃ ≫ s.inv =
      e.inv ≫ H.map ((mappingCone.triangle φ).mor₃) := by
    apply (cancel_epi e.hom).1
    rw [← Category.assoc, ← mappingCone.map_δ (φ := φ) F, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hh : homologyMap ((mappingCone.triangle (H.map φ)).mor₃) n ≫ homologyMap s.inv n =
      homologyMap e.inv n ≫ homologyMap (H.map ((mappingCone.triangle φ).mor₃)) n := by
    rw [← homologyMap_comp, hd, homologyMap_comp]
  change homologyMap ((mappingCone.triangle (H.map φ)).mor₃) n ≫
      (homologyMap s.inv n ≫ (((I⟦(1 : ℤ)⟧).sc n).mapHomologyIso F).hom) =
    (homologyMap e.inv n ≫ (((mappingCone φ).sc n).mapHomologyIso F).hom) ≫
      F.map (homologyMap ((mappingCone.triangle φ).mor₃) n)
  calc
    _ = (homologyMap ((mappingCone.triangle (H.map φ)).mor₃) n ≫ homologyMap s.inv n) ≫
        (((I⟦(1 : ℤ)⟧).sc n).mapHomologyIso F).hom := (Category.assoc _ _ _).symm
    _ = (homologyMap e.inv n ≫ homologyMap (H.map ((mappingCone.triangle φ).mor₃)) n) ≫
        (((I⟦(1 : ℤ)⟧).sc n).mapHomologyIso F).hom := by rw [hh]
    _ = homologyMap e.inv n ≫
        ((((mappingCone φ).sc n).mapHomologyIso F).hom ≫
          F.map (homologyMap ((mappingCone.triangle φ).mor₃) n)) := by
      rw [Category.assoc, nativeHomologySquare F ((mappingCone.triangle φ).mor₃) n]
    _ = _ := (Category.assoc _ _ _).symm

end CochainComplex.NativeConeSequence
