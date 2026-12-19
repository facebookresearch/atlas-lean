/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientComposition

/-!
# Actual coefficient units and native associativity

The identity functor is an actual finite-image coefficient object. Native
functor unitors and associators lift through the native full coefficient
subcategory on the unchanged composite functors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe uS uR vS vR
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]

/-- **The native identity functor is an actual finite-image coefficient object.**
For a ring $S$ and module world $vS$, the original identity functor on
$\mathsf{Mod}_S^{vS}$ preserves every cospan limit and span colimit by native
identity preservation. No finite-image comparison outcome is an input.

Source: derived here.
-/
def actualFiniteImageCoefficientIdentity :
    ActualFiniteImageCoefficient.{uS, uS, vS, vS} (S := S) (R := S) where
  obj := 𝟭 (ModuleCat.{vS} S)
  property := ⟨by intro X Y Z f g; infer_instance, by intro X Y Z f g; infer_instance⟩

/-- **The left coefficient unit is the native unitor on the unchanged underlying functor.**
For rings $S,R$ and an actual finite-image coefficient
$F:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$, compose the original identity coefficient
on $S$ with $F$. Native leftUnitor and full-subcategory isoMk identify the result with $F$.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
def actualFiniteImageCoefficientLeftUnit
    (F : ActualFiniteImageCoefficient.{uS, uR, vS, vR} (S := S) (R := R)) :
    (actualFiniteImageCoefficientComposition (T := S) (S := S) (R := R)).obj
        (actualFiniteImageCoefficientIdentity (S := S), F) ≅ F :=
  ObjectProperty.isoMk (Functor.leftUnitor F.obj)

/-- **The right coefficient unit is the native unitor on the unchanged underlying functor.**
For the same rings, worlds and actual $F$, compose $F$ with the original identity
coefficient on $R$. Native rightUnitor and full-subcategory isoMk identify the
actual composite with $F$, retaining the original coefficient object.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
def actualFiniteImageCoefficientRightUnit
    (F : ActualFiniteImageCoefficient.{uS, uR, vS, vR} (S := S) (R := R)) :
    (actualFiniteImageCoefficientComposition (T := S) (S := R) (R := R)).obj
        (F, actualFiniteImageCoefficientIdentity (S := R)) ≅ F :=
  ObjectProperty.isoMk (Functor.rightUnitor F.obj)

section Associativity

universe uA uB uC uD vA vB vC vD
variable {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
  [Ring A] [Ring B] [Ring C] [Ring D]

/-- **Actual finite-image coefficient composition has the native original associator.**
For rings $A,B,C,D$, actual composable coefficients $F:A\text{-modules}\to B\text{-modules}$,
$G:B\text{-modules}\to C\text{-modules}$ and $H:C\text{-modules}\to D\text{-modules}$,
structural preservation earns both composites. Native Functor.associator, lifted by
ObjectProperty.isoMk, identifies $(H\circ G)\circ F$ and $H\circ(G\circ F)$ in the
actual coefficient category, with independent intermediate module worlds.

Fix rings $A,B,C,D$ and actual composable coefficient functors $F,G,H$
between their module categories with independent carrier worlds $vA,vB,vC,vD$.
Every coefficient preserves all original cospan limits and span colimits.

Source: derived here.
-/
def actualFiniteImageCoefficientAssociator
    (F : ActualFiniteImageCoefficient.{uA, uB, vA, vB} (S := A) (R := B))
    (G : ActualFiniteImageCoefficient.{uB, uC, vB, vC} (S := B) (R := C))
    (H : ActualFiniteImageCoefficient.{uC, uD, vC, vD} (S := C) (R := D)) :
    (actualFiniteImageCoefficientComposition (T := A) (S := C) (R := D)).obj
        ((actualFiniteImageCoefficientComposition (T := A) (S := B) (R := C)).obj (F, G), H) ≅
      (actualFiniteImageCoefficientComposition (T := A) (S := B) (R := D)).obj
        (F, (actualFiniteImageCoefficientComposition (T := B) (S := C) (R := D)).obj (G, H)) :=
  ObjectProperty.isoMk (Functor.associator F.obj G.obj H.obj)

end Associativity

end ModuleCat
