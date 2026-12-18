/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorKernels
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonflatReadoutKernelImages
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Actual exact faithful nonfull two-point postfunctor controls

The native constant functor on the discrete two-point category preserves limits
and colimits and is faithful. An actual one-point reset of the constant free
module is outside its map image, so it is not full. The general postfunctor
formula retains the existing nonzero nonflat projection readout and the genuine
loss of the original nonprojective-source class in every integer degree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourTwoPointPostFunctorReadouts

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourNonprojectiveHomologyComparison
open MathlibExtTest.ModFourNonflatReadoutKernelImages

/-- **The actual two-point postfunctor is the native constant diagram functor.**
Fix $R=\mathbb Z/4$ and $C=\operatorname{ModuleCat}_R^0$. The native
$G:C\to(\operatorname{Discrete}\{\mathrm{false},\mathrm{true}\}\to C)$
sends each original $X$ and morphism $f$ to the constant two-point diagram and
constant natural map. It retains both original components without a new factory.

Source: derived here. -/
def twoPointPostFunctor : C ⥤ (Discrete Bool ⥤ C) := Functor.const (Discrete Bool)

private instance : twoPointPostFunctor.Additive := by
  constructor
  intro X Y f g
  rfl

private instance : twoPointPostFunctor.Faithful := by infer_instance
private instance : PreservesFiniteLimits twoPointPostFunctor := by infer_instance
private instance : PreservesFiniteColimits twoPointPostFunctor := by infer_instance
private instance : U.Additive := by infer_instance
private instance : T.Additive := by infer_instance

/-- **The actual two-point reset retains the false component and kills the true component.**
For $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R^0$, native two-point
constant functor $G$ and original $X\in C$, the natural endomorphism $e_X$
has $e_{\mathrm{false}}=\mathrm{id}_X$ and $e_{\mathrm{true}}=0$.
The discrete category has only identity morphisms, so these actual components
define a natural map without a fullness or invertibility premise.

Source: derived here. -/
def twoPointReset (X : C) : twoPointPostFunctor.obj X ⟶ twoPointPostFunctor.obj X where
  app b := if b.as = true then 0 else 𝟙 X
  naturality {a b} h := by
    have hab : a = b := Discrete.eq_of_hom h
    subst b
    change (𝟙 X) ≫ (if a.as = true then 0 else 𝟙 X) =
      (if a.as = true then 0 else 𝟙 X) ≫ (𝟙 X)
    rw [Category.id_comp, Category.comp_id]

/-- **The actual two-point postfunctor is not full.**
Fix $R=\mathbb Z/4$, free $P=R$ and native constant two-point $G$.
The actual reset $e_P$ cannot be $G(f)$ for any original $f:P\to P$:
its false component forces $f=\mathrm{id}_P$, while its true component forces
$f=0$. Evaluation at $1\in R$ contradicts $1\ne0$.
Thus $G$ is not full, despite its native faithfulness and exactness.

Source: derived here. -/
lemma twoPointPostFunctor_not_full : ¬ twoPointPostFunctor.Full := by
  intro h
  letI : twoPointPostFunctor.Full := h
  let f : P ⟶ P := twoPointPostFunctor.preimage (twoPointReset P)
  have hf := twoPointPostFunctor.map_preimage (twoPointReset P)
  have hfalse := congrArg (fun θ : twoPointPostFunctor.obj P ⟶ twoPointPostFunctor.obj P =>
    θ.app (Discrete.mk false)) hf
  have htrue := congrArg (fun θ : twoPointPostFunctor.obj P ⟶ twoPointPostFunctor.obj P =>
    θ.app (Discrete.mk true)) hf
  change f = 𝟙 P at hfalse
  change f = 0 at htrue
  have hi : 𝟙 P = 0 := hfalse.symm.trans htrue
  have hv := congrArg (fun q : P ⟶ P => q (1 : R)) hi
  change (1 : R) = 0 at hv
  exact (by decide : (1 : R) ≠ 0) hv

/-- **The actual nonfull postfunctor has the native exact and faithful properties.**
For $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R^0$ and native constant
two-point $G$, finite limits and colimits are preserved and $G$ is faithful,
while $G$ is not full. Native pointwise diagram limits and the inhabited index
give the positive properties; the preceding actual reset proves nonfullness.

Source: derived here. -/
lemma twoPointPostFunctor_exact_faithful_nonfull :
    PreservesFiniteLimits twoPointPostFunctor ∧ PreservesFiniteColimits twoPointPostFunctor ∧
      twoPointPostFunctor.Faithful ∧ ¬ twoPointPostFunctor.Full :=
  ⟨inferInstance, inferInstance, inferInstance, twoPointPostFunctor_not_full⟩

/-- **The actual exact faithful nonfull postfunctor retains the nonzero nonflat projection readout.**
Fix $R=\mathbb Z/4$, free $P=R$, quotient $M=\mathbb Z/2$, actual
nonflat tensor coefficients $U=M^2\otimes_R-$, $T=M\otimes_R-$,
projection $\pi:U\to T$, original unbounded $Z^n=P,d_Z=0$, and
$n\in\mathbb Z$. Postcomposing both coefficients and $\pi$ by native
two-point $G$ gives a nonzero readout of $[\mathrm{id}_P]$.
The actual faithful postfunctor zero criterion reflects the retained nonzero
original projection readout, with no fullness or mapped-source projectivity.

Source: derived here. -/
lemma twoPoint_projection_identity_readout_ne_zero (n : ℤ) :
    coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
      (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
      (identityClass n) ≠ 0 := by
  intro h
  exact nonflat_projection_identity_readout_ne_zero n
    ((coefficientHomologyReadout_postFunctor_zero_iff U T projectionCoefficient
      twoPointPostFunctor P zeroComplex n (identityClass n)).1 h)

/-- **The actual exact faithful nonfull postfunctor retains genuine nonflat original class loss.**
For $R=\mathbb Z/4$, quotient source $M=\mathbb Z/2$, actual nonflat
$U=M^2\otimes_R-$, $T=M\otimes_R-$, projection $\pi$, original unbounded
$K^n=R,d_K=2$, $n\in\mathbb Z$ and retained nonzero
$z_n=[i]\in H^n\operatorname{Hom}(M[0],K)$ with $i(1)=2$, the direct
postcomposed $G$-projection readout is zero. Native exact faithful nonfull $G$
retains this actual readout kernel; it does not make the original class zero
or supply projectivity of the mapped source.

Source: derived here. -/
lemma twoPoint_nonprojective_class_loss (n : ℤ) :
    nonprojectiveClass n ≠ 0 ∧
      coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) M doubleComplex n
        (nonprojectiveClass n) = 0 := by
  have h := split_nonexact_kills_genuine_class n
  exact ⟨h.1, (coefficientHomologyReadout_postFunctor_zero_iff U T projectionCoefficient
    twoPointPostFunctor M doubleComplex n (nonprojectiveClass n)).2 h.2.1⟩

end MathlibExtTest.ModFourTwoPointPostFunctorReadouts
