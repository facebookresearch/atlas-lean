/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeExactHomologyTransport
public meta import Lean.Elab.Tactic.Omega

/-!
# Original shift-index compatibility of the exact cone-sequence reader

The native commShift component and native shifted short-complex chart commute
with an additive coefficient functor. Exactness then lets homology read this
actual short-complex square. Consequently the shifted cone-sequence reader
retains the native degree-plus-one index, including the signed outer components.

No shift-comparison square or homology outcome is supplied as data. The
original integer index remains arbitrary and the actual native charts are reused.

Source: derived here from native shift components and exact homology naturality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem mapIntUnitSMul {X Y : C} (s : ℤˣ) (f : X ⟶ Y) :
    F.map (s • f) = s • F.map f := by
  change F.map ((s : ℤ) • f) = (s : ℤ) • F.map f
  exact F.map_zsmul

private theorem shiftedShortComplexSquare (K : CochainComplex C ℤ) (n : ℤ) :
    (shortComplexFunctor D (.up ℤ) n).map
        (((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).hom.app K) ≫
      (shiftShortComplexFunctorIso D (1 : ℤ) n (n + 1) (by omega)).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj K) =
      F.mapShortComplex.map
        ((shiftShortComplexFunctorIso C (1 : ℤ) n (n + 1) (by omega)).hom.app K) := by
  ext <;>
    simp [shiftShortComplexFunctorIso, shiftShortComplexFunctor', shiftEval,
      HomologicalComplex.XIsoOfEq, shortComplexFunctor, shortComplexFunctor',
      Functor.mapShortComplex, mapIntUnitSMul]

/-- **The shifted reader retains the actual native degree-plus-one homology chart.**

For exact additive `F`, original `K` and arbitrary integer `n`, compose the
shifted reader with `F` of the native shift-homology chart. This is the native
shift-homology chart of `F_*K`, followed by the original degree-`n+1` exact
homology comparison. The native signed short-complex components prove the
equation; neither comparison equality nor an expected degree model is assumed.

Source: the actual shifted short-complex square and exact homology naturality. -/
@[reassoc]
theorem exactShiftHomologyTransport_index (K : CochainComplex C ℤ) (n : ℤ) :
    exactShiftHomologyTransport F K n ≫
        F.map ((CochainComplex.ShiftSequence.shiftIso C (1 : ℤ) n (n + 1)
          (by omega)).hom.app K) =
      (CochainComplex.ShiftSequence.shiftIso D (1 : ℤ) n (n + 1) (by omega)).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
          ((K.sc (n + 1)).mapHomologyIso F).hom := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let s := (H.commShiftIso (1 : ℤ)).app K
  let tC := (shiftShortComplexFunctorIso C (1 : ℤ) n (n + 1) (by omega)).hom.app K
  let tD := (shiftShortComplexFunctorIso D (1 : ℤ) n (n + 1) (by omega)).hom.app (H.obj K)
  have hs : (shortComplexFunctor D (.up ℤ) n).map s.hom ≫ tD =
      F.mapShortComplex.map tC := shiftedShortComplexSquare F K n
  have hh : homologyMap s.hom n ≫ ShortComplex.homologyMap tD =
      ShortComplex.homologyMap (F.mapShortComplex.map tC) := by
    change ShortComplex.homologyMap ((shortComplexFunctor D (.up ℤ) n).map s.hom) ≫
      ShortComplex.homologyMap tD = _
    rw [← ShortComplex.homologyMap_comp, hs]
  have hn : ShortComplex.homologyMap (F.mapShortComplex.map tC) ≫
        ((K.sc (n + 1)).mapHomologyIso F).hom =
      (((K⟦(1 : ℤ)⟧).sc n).mapHomologyIso F).hom ≫
        F.map (ShortComplex.homologyMap tC) :=
    ShortComplex.mapHomologyIso_hom_naturality (F := F) (φ := tC)
  have hi : homologyMap s.inv n ≫ homologyMap s.hom n = 𝟙 _ := by
    rw [← homologyMap_comp, Iso.inv_hom_id, homologyMap_id]
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app,
    CochainComplex.ShiftSequence.shiftIso_hom_app]
  change (homologyMap s.inv n ≫ (((K⟦(1 : ℤ)⟧).sc n).mapHomologyIso F).hom) ≫
      F.map (ShortComplex.homologyMap tC) =
    ShortComplex.homologyMap tD ≫ ((K.sc (n + 1)).mapHomologyIso F).hom
  calc
    _ = homologyMap s.inv n ≫
        (ShortComplex.homologyMap (F.mapShortComplex.map tC) ≫
          ((K.sc (n + 1)).mapHomologyIso F).hom) := by
      rw [Category.assoc, ← hn]
    _ = homologyMap s.inv n ≫
        ((homologyMap s.hom n ≫ ShortComplex.homologyMap tD) ≫
          ((K.sc (n + 1)).mapHomologyIso F).hom) := by rw [← hh]
    _ = (homologyMap s.inv n ≫ homologyMap s.hom n) ≫
        (ShortComplex.homologyMap tD ≫ ((K.sc (n + 1)).mapHomologyIso F).hom) := by
      simp only [Category.assoc]
    _ = _ := by rw [hi, Category.id_comp]

/-- **Exact coefficients retain the actual native connecting arrow between adjacent degrees.**

For an original cochain map `φ : I ⟶ J`, an additive exact coefficient `F`
and any integer `n`, use the native `shiftMap` of the negative third cone
arrow from degree `n` to degree `n+1`. Its mapped-cone arrow followed by
the original degree-`n+1` homology comparison equals the cone reader followed
by `F` of that original connecting arrow. The actual native shift chart and
commShift component supply the equality; no connecting-map identification
or expected shift comparison is a premise.

Source: native cone third-map and shift-index comparison. -/
@[reassoc]
theorem exactConeHomologyTransport_connecting {I J : CochainComplex C ℤ}
    (φ : I ⟶ J) (n : ℤ) :
    (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
        ((mappingCone.triangle ((F.mapHomologicalComplex (.up ℤ)).map φ)).mor₃)
        n (n + 1) (by omega) ≫ ((I.sc (n + 1)).mapHomologyIso F).hom =
      exactConeHomologyTransport F φ n ≫
        F.map ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega)) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let dC := (mappingCone.triangle φ).mor₃
  let dD := (mappingCone.triangle (H.map φ)).mor₃
  let cC := (CochainComplex.ShiftSequence.shiftIso C (1 : ℤ) n (n + 1)
    (by omega)).hom.app I
  let cD := (CochainComplex.ShiftSequence.shiftIso D (1 : ℤ) n (n + 1)
    (by omega)).hom.app (H.obj I)
  have hindex : exactShiftHomologyTransport F I n ≫ F.map cC =
      cD ≫ ((I.sc (n + 1)).mapHomologyIso F).hom :=
    exactShiftHomologyTransport_index F I n
  have hdelta : homologyMap dD n ≫ exactShiftHomologyTransport F I n =
      exactConeHomologyTransport F φ n ≫ F.map (homologyMap dC n) :=
    exactConeHomologyTransport_delta F φ n
  change homologyMap dD n ≫ cD ≫ ((I.sc (n + 1)).mapHomologyIso F).hom =
    exactConeHomologyTransport F φ n ≫ F.map (homologyMap dC n ≫ cC)
  calc
    _ = homologyMap dD n ≫ (exactShiftHomologyTransport F I n ≫ F.map cC) :=
      congrArg (fun q => homologyMap dD n ≫ q) hindex.symm
    _ = (homologyMap dD n ≫ exactShiftHomologyTransport F I n) ≫ F.map cC :=
      (Category.assoc _ _ _).symm
    _ = (exactConeHomologyTransport F φ n ≫ F.map (homologyMap dC n)) ≫ F.map cC :=
      congrArg (fun q => q ≫ F.map cC) hdelta
    _ = _ := by rw [Category.assoc, F.map_comp]

end CochainComplex.NativeConeSequence
