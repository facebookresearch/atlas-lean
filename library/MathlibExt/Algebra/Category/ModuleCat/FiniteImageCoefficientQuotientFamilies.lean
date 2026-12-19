/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientOriginalQuotientBifunctor

/-!
# Actual parameterized quotient coefficient comparisons

An arbitrary family of structural coefficient functors retains its actual
parameter morphisms and original module arrows. Native product functors and
Iso whiskering transport the earned two-variable comparison to this family.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod

namespace ModuleCat

universe uS uR uA uB v w vA vB
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]
  {A : Type uA} [Category.{vA} A]
  (Φ : A ⥤ ActualFiniteImageCoefficient (S := S) (R := R))

/-- **The first actual family model forms the original quotient after coefficient transport.**
At $(a,f)$, use the actual functor $(\Phi a).obj$ on the original arrow before
forming its literal quotient. Native product composition retains both variable maps.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
def actualFiniteImageFamilyQuotientAfter : A × Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R :=
  Φ.prod (𝟭 (Arrow (ModuleCat.{v} S))) ⋙
    actualFiniteImageCoefficientQuotientAfterBifunctor (S := S) (R := R)

/-- **The second actual family model transports the original quotient object.**
At $(a,f)$, form the original quotient model of $f$ and then apply $(\Phi a).obj$.
The actual parameter coefficient transformation and original arrow transport are retained.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
def actualFiniteImageFamilyQuotientBefore : A × Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R :=
  Φ.prod (𝟭 (Arrow (ModuleCat.{v} S))) ⋙
    actualFiniteImageCoefficientQuotientBeforeBifunctor (S := S) (R := R)

/-- **The earned original quotient comparison is natural in every actual parameter family.**
Native Iso whiskering transports the two-variable comparison along
$\Phi\times\mathrm{Id}$. No parameter component is assumed invertible and no family square is an
input.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
def actualFiniteImageFamilyQuotientIso :
    actualFiniteImageFamilyQuotientAfter (S := S) (R := R) Φ ≅
      actualFiniteImageFamilyQuotientBefore (S := S) (R := R) Φ :=
  Functor.isoWhiskerLeft (Φ.prod (𝟭 (Arrow (ModuleCat.{v} S))))
    (actualFiniteImageCoefficientQuotientBifunctorIso (S := S) (R := R))

/-- **Each actual family component is the unchanged earned original comparison.**
For $a\in A$ and original $f$, the component is the earned comparison of
$(\Phi a).obj$ at $f$. The parameter does not change either original model.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageFamilyQuotientIso_app (a : A) (f : Arrow (ModuleCat.{v} S)) :
    (actualFiniteImageFamilyQuotientIso (S := S) (R := R) Φ).app (a, f) =
      (actualArrowKernelQuotientExactFunctorIso (Φ.obj a).obj).app f :=
  rfl

/-- **The first family transport uses the actual parameter square and original arrow map.**
For $\rho:a\to b$ and $\alpha:f\to g$, the native product map first uses
the actual coefficient square of $\Phi\rho$ at $f$, then the arrow square under $\Phi b$.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageFamilyQuotientAfter_map {a b : A} {f g : Arrow (ModuleCat.{v} S)}
    (ρ : a ⟶ b) (α : f ⟶ g) :
    (actualFiniteImageFamilyQuotientAfter (S := S) (R := R) Φ).map (ρ ×ₘ α) =
      (actualArrowKernelQuotientFunctor R).map
        (actualArrowCoefficientSquare (Φ.obj a).obj (Φ.obj b).obj (Φ.map ρ).hom f) ≫
        (actualArrowKernelQuotientFunctor R).map ((Φ.obj b).obj.mapArrow.map α) :=
  rfl

/-- **The second family transport uses the coefficient component on the original model.**
For the same actual $\rho$ and $\alpha$, first apply $\Phi\rho$ to the
original quotient of $f$, then apply $\Phi b$ to the original model transport.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageFamilyQuotientBefore_map {a b : A} {f g : Arrow (ModuleCat.{v} S)}
    (ρ : a ⟶ b) (α : f ⟶ g) :
    (actualFiniteImageFamilyQuotientBefore (S := S) (R := R) Φ).map (ρ ×ₘ α) =
      (Φ.map ρ).hom.app ((actualArrowKernelQuotientFunctor S).obj f) ≫
        (Φ.obj b).obj.map ((actualArrowKernelQuotientFunctor S).map α) :=
  rfl

/-- **The original family comparison satisfies its actual parameter and arrow naturality square.**
For arbitrary $\rho:a\to b$ and original $\alpha:f\to g$, the two actual
routes through the earned components agree by the product comparison naturality.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageFamilyQuotientIso_pair_naturality
    {a b : A} {f g : Arrow (ModuleCat.{v} S)} (ρ : a ⟶ b) (α : f ⟶ g) :
    (actualArrowKernelQuotientFunctor R).map
        (actualArrowCoefficientSquare (Φ.obj a).obj (Φ.obj b).obj (Φ.map ρ).hom f) ≫
        (actualArrowKernelQuotientFunctor R).map ((Φ.obj b).obj.mapArrow.map α) ≫
        ((actualArrowKernelQuotientExactFunctorIso (Φ.obj b).obj).app g).hom =
      ((actualArrowKernelQuotientExactFunctorIso (Φ.obj a).obj).app f).hom ≫
        (Φ.map ρ).hom.app ((actualArrowKernelQuotientFunctor S).obj f) ≫
        (Φ.obj b).obj.map ((actualArrowKernelQuotientFunctor S).map α) :=
  actualFiniteImageCoefficientQuotientBifunctorIso_pair_naturality (S := S) (R := R)
    (Φ.obj a) (Φ.obj b) (Φ.map ρ) α

/-- **The inverse comparison retains the same actual family and original arrow maps.**
For arbitrary parameter and arrow morphisms, the inverse components satisfy
the native mixed-variable square. No inverse parameter component is assumed.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageFamilyQuotientIso_inverse_pair_naturality
    {a b : A} {f g : Arrow (ModuleCat.{v} S)} (ρ : a ⟶ b) (α : f ⟶ g) :
    (Φ.map ρ).hom.app ((actualArrowKernelQuotientFunctor S).obj f) ≫
        (Φ.obj b).obj.map ((actualArrowKernelQuotientFunctor S).map α) ≫
        ((actualArrowKernelQuotientExactFunctorIso (Φ.obj b).obj).app g).inv =
      ((actualArrowKernelQuotientExactFunctorIso (Φ.obj a).obj).app f).inv ≫
        (actualArrowKernelQuotientFunctor R).map
          (actualArrowCoefficientSquare (Φ.obj a).obj (Φ.obj b).obj (Φ.map ρ).hom f) ≫
        (actualArrowKernelQuotientFunctor R).map ((Φ.obj b).obj.mapArrow.map α) :=
  actualFiniteImageCoefficientQuotientBifunctorIso_inverse_pair_naturality (S := S) (R := R)
    (Φ.obj a) (Φ.obj b) (Φ.map ρ) α

/-- **Reindexing the actual parameter family retains the original comparison component.**
For another independent category $B$, an actual $\Psi:B\to A$, $b\in B$,
and original $f$, the comparison for $\Phi\Psi$ equals the original component
at $(\Psi b,f)$. This is literal parameter reindexing, not a replacement model.

Fix rings $S,R$, an independent parameter category $A$, and a functor
$\Phi:A\to P$, where $P$ is the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ functors preserving every cospan limit and span colimit.
The original arrows lie in $\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageFamilyQuotientIso_reindex_app
    {B : Type uB} [Category.{vB} B] (Ψ : B ⥤ A) (b : B)
    (f : Arrow (ModuleCat.{v} S)) :
    (actualFiniteImageFamilyQuotientIso (S := S) (R := R) (Ψ ⋙ Φ)).app (b, f) =
      (actualFiniteImageFamilyQuotientIso (S := S) (R := R) Φ).app (Ψ.obj b, f) :=
  rfl

end ModuleCat
