/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientFamilyParameters
public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientQuotientFamilies
public import Mathlib.CategoryTheory.Whiskering

/-!
# Original quotient models natural on the actual category of families

Native product functors and right whiskering make the original models functorial
in every parameter family. The earned comparison is a natural Iso on this
functor category, including arbitrary noninvertible family transformations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace ModuleCat

universe uS uR uA v w vA
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]
  {A : Type uA} [Category.{vA} A]

/-- **The transported original quotient models form a functor on actual parameter families.**
An actual family $\Phi$ is sent to the model which transports each original
arrow before forming its quotient. Native right whiskering retains every family map.

Fix rings $S,R$, an independent category $A$, and the full category $P$ of
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
Actual families are functors $A\to P$, with all native natural transformations retained.

Source: derived here.
-/
def actualFiniteImageQuotientFamilyAfterFunctor :
    (A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) ⥤
      (A × Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R) :=
  actualFiniteImageFamilyParameterFunctor (S := S) (R := R) (A := A) ⋙
    (whiskeringRight (A × Arrow (ModuleCat.{v} S))
      (ActualFiniteImageCoefficient (S := S) (R := R) × Arrow (ModuleCat.{v} S))
      (ModuleCat.{w} R)).obj (actualFiniteImageCoefficientQuotientAfterBifunctor (S := S) (R := R))

/-- **The transported original object models form the other functor on actual families.**
An actual family $\Phi$ is sent to the model which forms each original
quotient before coefficient transport. Native right whiskering retains every family map.

Fix rings $S,R$, an independent category $A$, and the full category $P$ of
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
Actual families are functors $A\to P$, with all native natural transformations retained.

Source: derived here.
-/
def actualFiniteImageQuotientFamilyBeforeFunctor :
    (A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) ⥤
      (A × Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R) :=
  actualFiniteImageFamilyParameterFunctor (S := S) (R := R) (A := A) ⋙
    (whiskeringRight (A × Arrow (ModuleCat.{v} S))
      (ActualFiniteImageCoefficient (S := S) (R := R) × Arrow (ModuleCat.{v} S))
      (ModuleCat.{w} R)).obj (actualFiniteImageCoefficientQuotientBeforeBifunctor (S := S) (R := R))

/-- **The earned original comparison is natural on the entire category of parameter families.**
Native whiskering of the earned coefficient-and-arrow comparison gives a
natural Iso between the two family-model functors. The native product keeps
all original coefficient, parameter and module-arrow maps.

Fix rings $S,R$, an independent category $A$, and the full category $P$ of
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
Actual families are functors $A\to P$, with all native natural transformations retained.

Source: derived here.
-/
def actualFiniteImageQuotientFamilyNaturalIso :
    actualFiniteImageQuotientFamilyAfterFunctor (S := S) (R := R) (A := A) ≅
      actualFiniteImageQuotientFamilyBeforeFunctor (S := S) (R := R) (A := A) :=
  Functor.isoWhiskerLeft
    (actualFiniteImageFamilyParameterFunctor (S := S) (R := R) (A := A))
    ((whiskeringRight (A × Arrow (ModuleCat.{v} S))
      (ActualFiniteImageCoefficient (S := S) (R := R) × Arrow (ModuleCat.{v} S))
      (ModuleCat.{w} R)).mapIso (actualFiniteImageCoefficientQuotientBifunctorIso
        (S := S) (R := R)))

/-- **Every category-of-families component is the original earned family comparison.**
For an actual $\Phi:A\to P$, the component retains its earned original
quotient comparison on $A\times\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Fix rings $S,R$, an independent category $A$, and the full category $P$ of
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
Actual families are functors $A\to P$, with all native natural transformations retained.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageQuotientFamilyNaturalIso_app
    (Φ : A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) :
    (actualFiniteImageQuotientFamilyNaturalIso (S := S) (R := R) (A := A)).app Φ =
      actualFiniteImageFamilyQuotientIso (S := S) (R := R) Φ :=
  rfl

/-- **Arbitrary family transformations satisfy the actual original comparison square.**
For actual $\Phi,\Psi:A\to P$ and any $\nu:\Phi\to\Psi$, both routes between
their original family models agree by native naturality. No invertibility or
expected family square is supplied as a premise.

Fix rings $S,R$, an independent category $A$, and the full category $P$ of
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
Actual families are functors $A\to P$, with all native natural transformations retained.

Source: derived here.
-/
theorem actualFiniteImageQuotientFamilyNaturalIso_naturality
    (Φ Ψ : A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R))
    (ν : Φ ⟶ Ψ) :
    (actualFiniteImageQuotientFamilyAfterFunctor (S := S) (R := R) (A := A)).map ν ≫
        (actualFiniteImageFamilyQuotientIso (S := S) (R := R) Ψ).hom =
      (actualFiniteImageFamilyQuotientIso (S := S) (R := R) Φ).hom ≫
        (actualFiniteImageQuotientFamilyBeforeFunctor (S := S) (R := R) (A := A)).map ν :=
  (actualFiniteImageQuotientFamilyNaturalIso (S := S) (R := R) (A := A)).hom.naturality ν

/-- **The inverse comparison is natural under the same actual family transformations.**
For the same actual $\nu$, native inverse naturality retains the unchanged
family and arrow maps. No inverse component of $\nu$ is assumed.

Fix rings $S,R$, an independent category $A$, and the full category $P$ of
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
Actual families are functors $A\to P$, with all native natural transformations retained.

Source: derived here.
-/
theorem actualFiniteImageQuotientFamilyNaturalIso_inverse_naturality
    (Φ Ψ : A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R))
    (ν : Φ ⟶ Ψ) :
    (actualFiniteImageQuotientFamilyBeforeFunctor (S := S) (R := R) (A := A)).map ν ≫
        (actualFiniteImageFamilyQuotientIso (S := S) (R := R) Ψ).inv =
      (actualFiniteImageFamilyQuotientIso (S := S) (R := R) Φ).inv ≫
        (actualFiniteImageQuotientFamilyAfterFunctor (S := S) (R := R) (A := A)).map ν :=
  (actualFiniteImageQuotientFamilyNaturalIso (S := S) (R := R) (A := A)).inv.naturality ν

end ModuleCat
