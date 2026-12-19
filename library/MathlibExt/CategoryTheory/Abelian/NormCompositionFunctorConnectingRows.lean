/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionFunctorLocalIsomorphisms
public import MathlibExt.CategoryTheory.Abelian.NormCompositionFunctorCoefficientSquares

/-!
# Individual quotient preservation supplies the remaining forward rows

The first and composite cokernels suffice to compare the second obstruction
row forward. Adding the last cokernel gives the forward final row, inverse
to the already constructed backward comparison. Arbitrary functor coefficients
remain natural; no inverse coefficient or exact-functor premise is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Abelian

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **Two actual cokernel preservations give the forward second obstruction row.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms,
\(f:X\to Y\), \(g:Y\to Z\), and assume preservation of the colimits
\((f,0),(fg,0)\). There is an actual short-complex morphism
\[F[\ker g\to\operatorname{coker}f\to\operatorname{coker}(fg)]
 \longrightarrow[\ker F(g)\to\operatorname{coker}F(f)
 \to\operatorname{coker}(F(f)F(g))].\]
Its first component is the native kernel comparison. Its two quotient
components are inverses of the earned native cokernel comparisons.

Source: derived here.
-/
def normCompositeSecondObstructionFunctorComparison
    [PreservesColimit (parallelPair f 0) F]
    [PreservesColimit (parallelPair (f ≫ g) 0) F] :
    (normCompositeSecondObstructionRow f g).map F ⟶
      normCompositeSecondObstructionRow (F.map f) (F.map g) := by
  letI : IsIso (normCompositeCokernelFunctorComparison F f g) :=
    normCompositeCokernelFunctorComparison_isIso F f g
  exact
    { τ₁ := kernelComparison g F
      τ₂ := (PreservesCokernel.iso F f).hom
      τ₃ := (asIso (normCompositeCokernelFunctorComparison F f g)).inv
      comm₁₂ := normCompositeBoundary_functor_triangle f g F
      comm₂₃ := by
        apply (cancel_mono (normCompositeCokernelFunctorComparison F f g)).mp
        have hL : ((PreservesCokernel.iso F f).hom ≫
            normCompositeCokernelMap (F.map f) (F.map g)) ≫
              normCompositeCokernelFunctorComparison F f g =
            F.map (normCompositeCokernelMap f g) := by
          calc
            ((PreservesCokernel.iso F f).hom ≫
                normCompositeCokernelMap (F.map f) (F.map g)) ≫
                  normCompositeCokernelFunctorComparison F f g =
              (PreservesCokernel.iso F f).hom ≫
                (cokernelComparison f F ≫ F.map (normCompositeCokernelMap f g)) := by
                  rw [Category.assoc,
                    ← (normCompositeCokernelRowFunctorComparison F f g).comm₁₂]
            _ = F.map (normCompositeCokernelMap f g) := by
              rw [← Category.assoc, ← PreservesCokernel.iso_inv,
                Iso.hom_inv_id, Category.id_comp]
        have hR : (F.map (normCompositeCokernelMap f g) ≫
            (asIso (normCompositeCokernelFunctorComparison F f g)).inv) ≫
              normCompositeCokernelFunctorComparison F f g =
            F.map (normCompositeCokernelMap f g) := by
          change (F.map (normCompositeCokernelMap f g) ≫
              (asIso (normCompositeCokernelFunctorComparison F f g)).inv) ≫
                (asIso (normCompositeCokernelFunctorComparison F f g)).hom = _
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hL.trans hR.symm }

/-- **One individual kernel and two cokernels make the second-row comparison invertible.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and original
\(f:X\to Y\), \(g:Y\to Z\), assume preservation of the limit \((g,0)\)
and colimits \((f,0),(fg,0)\). The actual forward map of
\([\ker g\to\operatorname{coker}f\to\operatorname{coker}(fg)]\)
to the corresponding mapped-factor row is an isomorphism. Every component
is the earned native comparison or its inverse.

Source: derived here.
-/
theorem normCompositeSecondObstructionFunctorComparison_isIso
    [PreservesLimit (parallelPair g 0) F]
    [PreservesColimit (parallelPair f 0) F]
    [PreservesColimit (parallelPair (f ≫ g) 0) F] :
    IsIso (normCompositeSecondObstructionFunctorComparison F f g) := by
  letI : IsIso (normCompositeCokernelFunctorComparison F f g) :=
    normCompositeCokernelFunctorComparison_isIso F f g
  apply (ShortComplex.isIso_iff _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change IsIso (kernelComparison g F)
    rw [← PreservesKernel.iso_hom]
    infer_instance
  · change IsIso (PreservesCokernel.iso F f).hom
    infer_instance
  · change IsIso (asIso (normCompositeCokernelFunctorComparison F f g)).inv
    infer_instance

/-- **The actual individual inputs construct the native second obstruction-row iso.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms,
\(f:X\to Y\), \(g:Y\to Z\), the limit \((g,0)\), and the colimits
\((f,0),(fg,0)\). The constructed native isomorphism is
\[F[\ker g\to\operatorname{coker}f\to\operatorname{coker}(fg)]
 \simeq[\ker F(g)\to\operatorname{coker}F(f)
 \to\operatorname{coker}(F(f)F(g))].\]
Its hom is the actual forward map, without an assumed result-model isomorphism.

Source: derived here.
-/
def normCompositeSecondObstructionFunctorIso
    [PreservesLimit (parallelPair g 0) F]
    [PreservesColimit (parallelPair f 0) F]
    [PreservesColimit (parallelPair (f ≫ g) 0) F] :
    (normCompositeSecondObstructionRow f g).map F ≅
      normCompositeSecondObstructionRow (F.map f) (F.map g) := by
  letI := normCompositeSecondObstructionFunctorComparison_isIso F f g
  exact asIso (normCompositeSecondObstructionFunctorComparison F f g)

/-- **The three original cokernels give the actual forward final quotient row.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and original factors
\(f:X\to Y\), \(g:Y\to Z\), preservation of the colimits
\((f,0),(fg,0),(g,0)\) gives the actual morphism
\[F[\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g]
 \longrightarrow[\operatorname{coker}F(f)\to\operatorname{coker}(F(f)F(g))
 \to\operatorname{coker}F(g)].\]
It is the inverse of the constructed backward quotient-row isomorphism,
so its original projection data are retained.

Source: derived here.
-/
def normCompositeCokernelRowFunctorForward
    [PreservesColimit (parallelPair f 0) F]
    [PreservesColimit (parallelPair (f ≫ g) 0) F]
    [PreservesColimit (parallelPair g 0) F] :
    (normCompositeCokernelRow f g).map F ⟶ normCompositeCokernelRow (F.map f) (F.map g) :=
  (normCompositeCokernelRowFunctorIso F f g).inv

section Coefficients

variable (G : C ⥤ D) [G.PreservesZeroMorphisms]
  [PreservesColimit (parallelPair f 0) F]
  [PreservesColimit (parallelPair (f ≫ g) 0) F]
  [PreservesColimit (parallelPair g 0) F]
  [PreservesColimit (parallelPair f 0) G]
  [PreservesColimit (parallelPair (f ≫ g) 0) G]
  [PreservesColimit (parallelPair g 0) G]

/-- **An arbitrary functor coefficient retains the actual forward final-row square.**
Let \(C,D\) be abelian, \(F,G:C\to D\) preserve zero morphisms and the
three original colimits \((f,0),(fg,0),(g,0)\), with \(f:X\to Y\),
\(g:Y\to Z\). For arbitrary \(\tau:F\to G\), the actual forward
quotient comparisons satisfy
\[Q(\tau);\chi_G^{-1}=\chi_F^{-1};\Phi_\tau,\]
where \(Q(\tau)\) is the original mapped-row transformation and \(\Phi_\tau\)
uses the factor coefficients \((\tau_X,\tau_Y,\tau_Z)\). Cancellation uses
the earned quotient-row isomorphism, not invertibility of \(\tau\).

Source: derived here.
-/
theorem normCompositeCokernelRowFunctorForward_coefficient (τ : F ⟶ G) :
    (normCompositeCokernelRow f g).mapNatTrans τ ≫
        normCompositeCokernelRowFunctorForward G f g =
      normCompositeCokernelRowFunctorForward F f g ≫
        normCompositeCokernelRowHom (F.map f) (F.map g) (G.map f) (G.map g)
          (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g) := by
  apply (cancel_mono (normCompositeCokernelRowFunctorIso G f g).hom).mp
  have hL : ((normCompositeCokernelRow f g).mapNatTrans τ ≫
      normCompositeCokernelRowFunctorForward G f g) ≫
        (normCompositeCokernelRowFunctorIso G f g).hom =
      (normCompositeCokernelRow f g).mapNatTrans τ := by
    rw [normCompositeCokernelRowFunctorForward, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hR : (normCompositeCokernelRowFunctorForward F f g ≫
      normCompositeCokernelRowHom (F.map f) (F.map g) (G.map f) (G.map g)
        (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g)) ≫
        (normCompositeCokernelRowFunctorIso G f g).hom =
      (normCompositeCokernelRow f g).mapNatTrans τ := by
    change ((normCompositeCokernelRowFunctorIso F f g).inv ≫
        normCompositeCokernelRowHom (F.map f) (F.map g) (G.map f) (G.map g)
          (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g)) ≫
        normCompositeCokernelRowFunctorComparison G f g = _
    rw [Category.assoc, normCompositeCokernelRowFunctorComparison_coefficient]
    change ((normCompositeCokernelRowFunctorIso F f g).inv ≫
        (normCompositeCokernelRowFunctorIso F f g).hom) ≫
        (normCompositeCokernelRow f g).mapNatTrans τ = _
    rw [Iso.inv_hom_id, Category.id_comp]
  exact hL.trans hR.symm

end Coefficients

end CategoryTheory.Abelian
