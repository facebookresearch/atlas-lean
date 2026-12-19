/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeCoefficientTransformation
public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorQuotientCoefficientTransformation
public import MathlibExtTest.Algebra.Category.ModuleCat.ArrowQuotientRangeIntegerClients
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# A noninvertible integer coefficient transformation on actual range charts

The identity coefficient functor has the scalar-two natural transformation.
On the original scalar-three arrow Z → Z, its native arrow square sends
the original range element three to six. The actual finite-image quotient
and range comparisons give the same value on the preformed quotient class.

The coefficient transformation is genuinely nonsurjective at Z, so this
control cannot be replaced by a result requiring invertible coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open MathlibExtTest.ModuleArrowInteger (Z f originalClass originalRange originalClass_chart_three)

namespace MathlibExtTest.ExactFunctorRangeInteger

/-- **The actual integer coefficient functor is the identity functor.**
It preserves all native finite cospan limits and span colimits on integer modules.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
abbrev F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := 𝟭 _

/-- **Scalar two is an actual natural coefficient transformation of the identity.**
For every integer module $M$, set $\theta_M=2\,\mathrm{id}_M$.
Native preadditive composition laws prove naturality for every original module map.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
def θ : F ⟶ F where
  app M := (2 : ℕ) • 𝟙 M
  naturality {M N} u := by
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.comp_id, Category.id_comp]

/-- **The original scalar-three arrow carries the actual scalar-two coefficient square.**
The square is the native mapArrowFunctor image of the scalar-two natural transformation.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
def square : F.mapArrow.obj f ⟶ F.mapArrow.obj f :=
  ModuleCat.actualArrowCoefficientSquare F F θ f

/-- **The actual coefficient arrow-square target sends the original integer three to six.**
The native mapArrowFunctor square of $\theta$ has actual target component
$2\,\mathrm{id}_{\mathbb Z}$. Its original value on $3$ is $6\ne0$.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem square_target_three : square.right.hom (3 : ℤ) = 6 := by
  change ((2 : ℕ) • (𝟙 Z : Z ⟶ Z)).hom 3 = 6
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.nsmul_apply, LinearMap.id_apply]
  norm_num

/-- **The original range map of the noninvertible coefficient transformation is nonzero.**
For the preformed range element $3$ of the scalar-three arrow, the native
range functor applied to the actual coefficient square has value $6$.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem actual_range_map_three :
    (((ModuleCat.actualArrowRangeFunctor ℤ).map square).hom originalRange : ℤ) = 6 := by
  rw [ModuleCat.actualArrowRangeFunctor_map_coe]
  exact square_target_three

/-- **The actual coefficient component at the integer module is not surjective.**
Its map is scalar two and misses $1\in\mathbb Z$, so the natural transformation
used by the original comparison has a genuinely noninvertible component.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem theta_Z_not_surjective : ¬ Function.Surjective (θ.app Z).hom := by
  change ¬ Function.Surjective
    (((2 : ℕ) • (𝟙 Z : Z ⟶ Z)).hom)
  intro hs
  obtain ⟨x, hx⟩ := hs 1
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.nsmul_apply, LinearMap.id_apply, two_nsmul] at hx
  omega

/-- **The native coefficient range-comparison square commutes on the original range element.**
For the actual noninvertible $\theta$ and original scalar-three arrow, both
routes act on the preformed value three through the earned identity-functor
range comparisons. This equation is derived from arbitrary-transformation naturality.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem actual_range_comparison_square :
    (((ModuleCat.actualArrowRangeExactFunctorIso F).app f).hom.hom
      (((ModuleCat.actualArrowRangeFunctor ℤ).map square).hom originalRange)) =
      (θ.app ((ModuleCat.actualArrowRangeFunctor ℤ).obj f)).hom
        (((ModuleCat.actualArrowRangeExactFunctorIso F).app f).hom.hom originalRange) := by
  have h := ModuleCat.actualArrowRangeExactFunctorIso_coefficient_transformation F F θ f
  exact congrArg
    (fun u : (ModuleCat.actualArrowRangeFunctor ℤ).obj (F.mapArrow.obj f) ⟶
      F.obj ((ModuleCat.actualArrowRangeFunctor ℤ).obj f) => u.hom originalRange) h

/-- **The range-comparison source route has actual original-target value six.**
For the noninvertible scalar-two $\theta$, first transport the preformed range
element $3$ through its native arrow square and then apply the earned comparison.
The original range inclusion reads $6$, so the route is neither zero nor the original $3$.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem actual_range_comparison_source_value :
    (((ModuleCat.actualArrowRangeInclusion ℤ).app f).hom
      (((ModuleCat.actualArrowRangeExactFunctorIso F).app f).hom.hom
        (((ModuleCat.actualArrowRangeFunctor ℤ).map square).hom originalRange))) = 6 := by
  have h := ModuleCat.actualArrowRangeExactFunctorIsoApp_hom_inclusion F f
  have hv := congrArg
    (fun u : (ModuleCat.actualArrowRangeFunctor ℤ).obj (F.mapArrow.obj f) ⟶ F.obj f.right =>
      u.hom (((ModuleCat.actualArrowRangeFunctor ℤ).map square).hom originalRange)) h
  change (((ModuleCat.actualArrowRangeInclusion ℤ).app f).hom
      (((ModuleCat.actualArrowRangeExactFunctorIso F).app f).hom.hom
        (((ModuleCat.actualArrowRangeFunctor ℤ).map square).hom originalRange))) =
      (((ModuleCat.actualArrowRangeFunctor ℤ).map square).hom originalRange : ℤ) at hv
  exact hv.trans actual_range_map_three

/-- **The other actual coefficient range route has the same original-target value six.**
For the same original $3$, first apply the earned comparison and then the actual
scalar-two component on the range. The original inclusion reads $6$ by the derived
coefficient square and the nonzero source-route calculation.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem actual_range_comparison_target_value :
    (((ModuleCat.actualArrowRangeInclusion ℤ).app f).hom
      ((θ.app ((ModuleCat.actualArrowRangeFunctor ℤ).obj f)).hom
        (((ModuleCat.actualArrowRangeExactFunctorIso F).app f).hom.hom originalRange))) = 6 := by
  have h := congrArg
    (fun y : F.obj ((ModuleCat.actualArrowRangeFunctor ℤ).obj f) =>
      ((ModuleCat.actualArrowRangeInclusion ℤ).app f).hom y) actual_range_comparison_square
  exact h.symm.trans actual_range_comparison_source_value

/-- **The original quotient coefficient square commutes on the preformed class of one.**
For the same actual $\theta$ and scalar-three arrow, the two routes retain the
original class $[1]$ and the earned quotient comparisons. No quotient square or
invertibility of the coefficient component is assumed.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem actual_quotient_comparison_square :
    (((ModuleCat.actualArrowKernelQuotientExactFunctorIso F).app f).hom.hom
      (((ModuleCat.actualArrowKernelQuotientFunctor ℤ).map square).hom originalClass)) =
      (θ.app ((ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj f)).hom
        (((ModuleCat.actualArrowKernelQuotientExactFunctorIso F).app f).hom.hom
          originalClass) := by
  have h := ModuleCat.actualArrowKernelQuotientExactFunctorIso_coefficient_transformation F F θ f
  exact congrArg
    (fun u : (ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj (F.mapArrow.obj f) ⟶
      F.obj ((ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj f) => u.hom originalClass) h


/-- **The original quotient is read into the original integer target through native charts.**
First use the quotient-to-range chart and then the original range inclusion, both under F.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
def quotientTargetReader :
    F.obj ((ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj f) ⟶ F.obj f.right :=
  F.map ((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app f).hom ≫
    F.map ((ModuleCat.actualArrowRangeInclusion ℤ).app f)

/-- **The original quotient source route has actual target-reader value six.**
For the actual scalar-two coefficient transformation and preformed quotient class
$[1]$ of the scalar-three arrow, native quotient transport followed by the earned
finite-image comparison and original target reader has value $6\ne0$.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem actual_quotient_comparison_source_value :
    quotientTargetReader.hom
      (((ModuleCat.actualArrowKernelQuotientExactFunctorIso F).app f).hom.hom
        (((ModuleCat.actualArrowKernelQuotientFunctor ℤ).map square).hom originalClass)) =
      (6 : ℤ) := by
  let x := ((ModuleCat.actualArrowKernelQuotientFunctor ℤ).map square).hom originalClass
  have hc := ModuleCat.actualArrowKernelQuotientExactFunctorIso_hom_chart F f
  have h := congrArg
    (fun u : (ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj (F.mapArrow.obj f) ⟶
      F.obj ((ModuleCat.actualArrowRangeFunctor ℤ).obj f) =>
      ((ModuleCat.actualArrowRangeInclusion ℤ).app f).hom (u.hom x)) hc
  change quotientTargetReader.hom
      (((ModuleCat.actualArrowKernelQuotientExactFunctorIso F).app f).hom.hom x) =
    (((ModuleCat.actualArrowRangeInclusion ℤ).app f).hom
      (((ModuleCat.actualArrowRangeExactFunctorIso F).app f).hom.hom
        (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app (F.mapArrow.obj f)).hom.hom x)))
      at h
  have hn := (ModuleCat.actualArrowKernelQuotientRangeIso ℤ).hom.naturality square
  have hv := congrArg
    (fun u : (ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj (F.mapArrow.obj f) ⟶
      (ModuleCat.actualArrowRangeFunctor ℤ).obj (F.mapArrow.obj f) =>
        u.hom originalClass) hn
  change ((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app (F.mapArrow.obj f)).hom.hom x =
    ((ModuleCat.actualArrowRangeFunctor ℤ).map square).hom
      (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app (F.mapArrow.obj f)).hom.hom
        originalClass) at hv
  have chartOriginal :
      ((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app (F.mapArrow.obj f)).hom.hom
        originalClass = originalRange := by
    apply Subtype.ext
    exact originalClass_chart_three
  rw [chartOriginal] at hv
  rw [hv] at h
  exact h.trans actual_range_comparison_source_value

/-- **The other actual quotient coefficient route has target-reader value six.**
For the same original class and noninvertible $\theta$, first apply the earned
quotient comparison and then the actual scalar-two coefficient component.
The original chart-to-target reader gives $6$, by the derived coefficient square.

Here $Z=\mathrm{ModuleCat.of}\,\mathbb Z\,\mathbb Z$, $f:Z\to Z$ sends $x\mapsto3x$,
$F=\mathrm{Id}$, and $\theta_M=2\,\mathrm{id}_M$. Fix $q=[1]\in Z/\ker f$ and
$x=3\in\operatorname{range}f$; $\beta$ is native mapArrowFunctor applied to $\theta$ at $f$.

Source: derived here.
-/
theorem actual_quotient_comparison_target_value :
    quotientTargetReader.hom
      ((θ.app ((ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj f)).hom
        (((ModuleCat.actualArrowKernelQuotientExactFunctorIso F).app f).hom.hom
          originalClass)) = (6 : ℤ) := by
  have h := congrArg
    (fun y : F.obj ((ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj f) =>
      quotientTargetReader.hom y) actual_quotient_comparison_square
  exact h.symm.trans actual_quotient_comparison_source_value

end MathlibExtTest.ExactFunctorRangeInteger
