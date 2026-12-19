/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientScalarFamilies
public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientUnits
public import MathlibExtTest.Algebra.Category.ModuleCat.ExactFunctorRangeIntegerTransformationTests
public meta import Mathlib.Tactic.NormNum

/-!
# Integer controls for both actual coefficient and arrow variables

The actual coefficient category has the identity module functor and its
noninvertible scalar-two morphism. Paired with the original scalar-three
to scalar-six arrow square, its original range and quotient transports have
target value twelve. The native scalar family alone retains value six.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped CategoryTheory.Prod
open MathlibExtTest.ModuleArrowInteger
  (Z f g α originalClass originalRange originalClass_chart_three)

namespace MathlibExtTest.FiniteImageFamilyInteger

/-- **The actual parameter category consists of finite-image integer coefficients.**
Objects are original integer-module functors preserving every cospan limit
and span colimit; morphisms are all actual natural transformations.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
abbrev P := ModuleCat.ActualFiniteImageCoefficient.{0, 0, 0, 0} (S := ℤ) (R := ℤ)

/-- **The original integer identity functor is an actual structural coefficient object.**
Native identity preservation supplies its finite-image property without
a chosen comparison map or quotient model.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
def F0 : P := ModuleCat.actualFiniteImageCoefficientIdentity (S := ℤ)

/-- **The actual scalar-two coefficient morphism is retained on the original identity functor.**
For the coefficient object F0, native functor-category scalar multiplication
gives the original component two times the identity on each integer module.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
def θ : F0 ⟶ F0 := ModuleCat.actualFiniteImageCoefficientScalar (S := ℤ) (R := ℤ) 2 F0

/-- **The mixed morphism pairs the actual coefficient and original scalar-arrow square.**
The original scalar-three arrow f and scalar-six arrow g have square α with
target scalar two. Pair it with θ on F0 in the native product category.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
def mixed : (F0, f) ⟶ (F0, g) := θ ×ₘ α

/-- **The native scalar-two family is a transformation on the full integer coefficient category.**
For the actual parameter category P, scalar two gives a natural transformation
of its identity family, retaining all coefficient objects and maps.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
def ν : 𝟭 P ⟶ 𝟭 P :=
  ModuleCat.actualFiniteImageCoefficientScalarFamily (S := ℤ) (R := ℤ) 2

/-- **The retained coefficient is exactly the already-defined original scalar-two transformation.**
The actual underlying functor of F0 is the integer identity. Native scalar
components agree with the original transformation on every module, including Z.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem scalar_coefficient_eq_original :
    θ.hom = MathlibExtTest.ExactFunctorRangeInteger.θ := by
  apply NatTrans.ext
  funext M
  exact ModuleCat.actualFiniteImageCoefficientScalar_app (S := ℤ) (R := ℤ) 2 F0 M

/-- **The actual native coefficient square retains the original scalar-two arrow square.**
For F0, θ and the original scalar-three f, native mapArrowFunctor gives the
same original source and target maps as the existing coefficient square.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem coefficient_square_eq_original :
    ModuleCat.actualArrowCoefficientSquare F0.obj F0.obj θ.hom f =
      MathlibExtTest.ExactFunctorRangeInteger.square := by
  change ModuleCat.actualArrowCoefficientSquare
      MathlibExtTest.ExactFunctorRangeInteger.F MathlibExtTest.ExactFunctorRangeInteger.F
      θ.hom f =
    ModuleCat.actualArrowCoefficientSquare
      MathlibExtTest.ExactFunctorRangeInteger.F MathlibExtTest.ExactFunctorRangeInteger.F
      MathlibExtTest.ExactFunctorRangeInteger.θ f
  rw [scalar_coefficient_eq_original]

/-- **The actual coefficient component at the original integer module is nonsurjective.**
The retained scalar-two component misses one in Z, so the mixed comparison
uses a genuinely noninvertible coefficient rather than an assumed isomorphism.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem actual_coefficient_Z_not_surjective :
    ¬ Function.Surjective (θ.hom.app Z).hom := by
  rw [scalar_coefficient_eq_original]
  exact MathlibExtTest.ExactFunctorRangeInteger.theta_Z_not_surjective

/-- **The actual mixed range transport sends the original range three to twelve.**
For F0, θ and α:f→g, the native product first applies the scalar-two coefficient
square and then the original scalar-two target of α. The preformed original
range element three therefore has actual target value twelve.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem mixed_original_range_twelve :
    (((ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor (S := ℤ) (R := ℤ)).map
      mixed).hom originalRange : ℤ) = 12 := by
  change (((ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
    (S := ℤ) (R := ℤ)).map (θ ×ₘ α)).hom originalRange : ℤ) = 12
  rw [ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor_map]
  change (α.right.hom
    (((ModuleCat.actualArrowRangeFunctor ℤ).map
      (ModuleCat.actualArrowCoefficientSquare F0.obj F0.obj θ.hom f)).hom originalRange)) = 12
  rw [coefficient_square_eq_original]
  change (2 : ℤ) *
    (((ModuleCat.actualArrowRangeFunctor ℤ).map
      MathlibExtTest.ExactFunctorRangeInteger.square).hom originalRange : ℤ) = 12
  rw [MathlibExtTest.ExactFunctorRangeInteger.actual_range_map_three]
  norm_num

/-- **The earned mixed range-comparison source route has original-target value twelve.**
For the same original f, g, F0 and mixed map, transport range three and apply
the earned comparison at g. The original range inclusion into g.right reads twelve.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem mixed_range_comparison_source_twelve :
    ((ModuleCat.actualArrowRangeInclusion ℤ).app g).hom
      (((ModuleCat.actualFiniteImageCoefficientRangeBifunctorIso (S := ℤ) (R := ℤ)).app
        (F0, g)).hom.hom
          (((ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
            (S := ℤ) (R := ℤ)).map mixed).hom originalRange)) = (12 : ℤ) := by
  let x := ((ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
    (S := ℤ) (R := ℤ)).map mixed).hom originalRange
  have h := ModuleCat.actualArrowRangeExactFunctorIsoApp_hom_inclusion F0.obj g
  have hv := congrArg
    (fun u : (ModuleCat.actualArrowRangeFunctor ℤ).obj (F0.obj.mapArrow.obj g) ⟶
      F0.obj.obj g.right => u.hom x) h
  change ((ModuleCat.actualArrowRangeInclusion ℤ).app g).hom
      (((ModuleCat.actualFiniteImageCoefficientRangeBifunctorIso (S := ℤ) (R := ℤ)).app
        (F0, g)).hom.hom x) = (x : ℤ) at hv
  exact hv.trans mixed_original_range_twelve

/-- **The other earned mixed range route has the same original-target value twelve.**
First apply the earned comparison at f and then the actual before-model
transport of the mixed coefficient and arrow map. Native product naturality
and the original target inclusion give the same twelve without an assumed square.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem mixed_range_comparison_target_twelve :
    ((ModuleCat.actualArrowRangeInclusion ℤ).app g).hom
      (((ModuleCat.actualFiniteImageCoefficientRangeBeforeBifunctor
        (S := ℤ) (R := ℤ)).map mixed).hom
          (((ModuleCat.actualFiniteImageCoefficientRangeBifunctorIso (S := ℤ) (R := ℤ)).app
            (F0, f)).hom.hom originalRange)) = (12 : ℤ) := by
  have h := (ModuleCat.actualFiniteImageCoefficientRangeBifunctorIso
    (S := ℤ) (R := ℤ)).hom.naturality mixed
  have hv := congrArg
    (fun u : (ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
      (S := ℤ) (R := ℤ)).obj (F0, f) ⟶
        (ModuleCat.actualFiniteImageCoefficientRangeBeforeBifunctor
          (S := ℤ) (R := ℤ)).obj (F0, g) =>
      ((ModuleCat.actualArrowRangeInclusion ℤ).app g).hom (u.hom originalRange)) h
  change ((ModuleCat.actualArrowRangeInclusion ℤ).app g).hom
      (((ModuleCat.actualFiniteImageCoefficientRangeBifunctorIso (S := ℤ) (R := ℤ)).app
        (F0, g)).hom.hom
          (((ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
            (S := ℤ) (R := ℤ)).map mixed).hom originalRange)) =
    ((ModuleCat.actualArrowRangeInclusion ℤ).app g).hom
      (((ModuleCat.actualFiniteImageCoefficientRangeBeforeBifunctor
        (S := ℤ) (R := ℤ)).map mixed).hom
          (((ModuleCat.actualFiniteImageCoefficientRangeBifunctorIso (S := ℤ) (R := ℤ)).app
            (F0, f)).hom.hom originalRange)) at hv
  exact hv.symm.trans mixed_range_comparison_source_twelve

/-- **The actual mixed quotient map has native original-chart value twelve.**
For the preformed original quotient class of one, use the actual mixed
quotient transport and then the native quotient-to-range chart at g. Native
chart naturality compares this route with the actual range transport of three.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem mixed_original_quotient_chart_twelve :
    (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app (F0.obj.mapArrow.obj g)).hom.hom
      (((ModuleCat.actualFiniteImageCoefficientQuotientAfterBifunctor
        (S := ℤ) (R := ℤ)).map mixed).hom originalClass) : ℤ) = 12 := by
  let a := ModuleCat.actualArrowCoefficientSquare F0.obj F0.obj θ.hom f ≫
    F0.obj.mapArrow.map α
  have h := (ModuleCat.actualArrowKernelQuotientRangeIso ℤ).hom.naturality a
  simp only [a, Functor.map_comp] at h
  have hv := congrArg
    (fun u : (ModuleCat.actualFiniteImageCoefficientQuotientAfterBifunctor
      (S := ℤ) (R := ℤ)).obj (F0, f) ⟶
        (ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
          (S := ℤ) (R := ℤ)).obj (F0, g) => (u.hom originalClass : ℤ)) h
  change (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app
      (F0.obj.mapArrow.obj g)).hom.hom
        (((ModuleCat.actualFiniteImageCoefficientQuotientAfterBifunctor
          (S := ℤ) (R := ℤ)).map mixed).hom originalClass) : ℤ) =
    (((ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
      (S := ℤ) (R := ℤ)).map mixed).hom
        (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app
          (F0.obj.mapArrow.obj f)).hom.hom originalClass) : ℤ) at hv
  have hc : ((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app
      (F0.obj.mapArrow.obj f)).hom.hom originalClass = originalRange := by
    apply Subtype.ext
    exact originalClass_chart_three
  rw [hc] at hv
  exact hv.trans mixed_original_range_twelve

/-- **The full-category scalar family has actual original-range value six.**
For the identity parameter family on P, apply its native scalar-two family
transformation to the original pair (F0,f). The actual family model sends
the original range element three to six, retaining the original arrow.

Here $P$ is the full finite-image integer coefficient category and $F0$ its identity object.
The original arrows are $f(x)=3x$, $g(x)=6x$, with square $\alpha$ having source identity
and target scalar two. Let $\theta=2\,\mathrm{id}_{F0}$, mixed $=(\theta,\alpha)$,
$\nu$ the scalar-two identity family, $q=[1]\in\mathbb Z/\ker f$ and $x=3\in\operatorname{range}f$.

Source: derived here.
-/
theorem scalar_family_original_range_six :
    ((((ModuleCat.actualFiniteImageRangeFamilyAfterFunctor
      (S := ℤ) (R := ℤ) (A := P)).map ν).app (F0, f)).hom originalRange : ℤ) = 6 := by
  change (((ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor
    (S := ℤ) (R := ℤ)).map (θ ×ₘ 𝟙 f)).hom originalRange : ℤ) = 6
  rw [ModuleCat.actualFiniteImageCoefficientRangeAfterBifunctor_map]
  simp only [Functor.map_id, Category.comp_id]
  rw [coefficient_square_eq_original]
  exact MathlibExtTest.ExactFunctorRangeInteger.actual_range_map_three

end MathlibExtTest.FiniteImageFamilyInteger
