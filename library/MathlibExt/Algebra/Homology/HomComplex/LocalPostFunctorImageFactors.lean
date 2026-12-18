/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.LocalPostFunctorReadoutReflection
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorKernels
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actual postfunctor image factors under target-local preservation

The local native comparison preserves the original readout kernel, so its native
quotient descends to the actual compared image. Faithfulness makes this specified
factor injective; actual original witnesses make it surjective. On the globally
exact inputs it agrees with the published factor, without another group or
comparison-isomorphism factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (G : D ⥤ E) [G.Additive] (P : C) (K : CochainComplex C ℤ) (n : ℤ)
  [G.PreservesLeftHomologyOf (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n)]

/-- **The actual locally preserved postfunctor image factors through the original native kernel quotient.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive $G$, arbitrary $P$, integer $K$ and $n\in\mathbb Z$.
Assume only native local outgoing-kernel and boundary-cokernel preservation at
$\Psi K$ degree $n$. The original quotient by $\ker r_\tau$ maps additively
to the actual direct postfunctor range by $[x]\mapsto r_{\tau G}^{\mathrm{range}}(x)$.
The local comparison earns descent, without global exactness or faithfulness.

Source: derived here. -/
def localPostFunctor_image_factor :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker →+
        (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n).range :=
  QuotientAddGroup.lift (coefficientHomologyReadout Φ Ψ τ P K n).ker
    (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n).rangeRestrict (by
      intro x hx
      apply Subtype.ext
      rw [localPostFunctorReadout_comparison, hx, G.map_zero, zero_comp, zero_comp])

/-- **The actual local native image factor retains every original compared generator.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive target-locally-preserving $G$, arbitrary $P$, integer $K$,
$n\in\mathbb Z$ and original $x$, the native image factor sends $[x]$
to $r_{\tau G}^{\mathrm{range}}(x)$. This is its literal native quotient-lift
characteristic, without a larger mapped-class lift or comparison factory.

Source: derived here. -/
lemma localPostFunctor_image_factor_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    localPostFunctor_image_factor Φ Ψ τ G P K n (QuotientAddGroup.mk x) =
      (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n).rangeRestrict x := rfl

/-- **Every actual locally compared image has its original quotient preimage.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive target-locally-preserving $G$, arbitrary $P$, integer $K$
and $n\in\mathbb Z$. The native image factor is surjective onto the specified
actual range: each original range witness gives the same quotient generator.
No global exactness or surjectivity onto a larger Hom group is asserted.

Source: derived here. -/
lemma localPostFunctor_image_factor_surjective :
    Function.Surjective (localPostFunctor_image_factor Φ Ψ τ G P K n) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  apply Subtype.ext
  exact hx

/-- **Faithfulness makes the actual locally compared image factor injective.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive faithful target-locally-preserving $G$, arbitrary $P$,
integer $K$ and $n\in\mathbb Z$, the specified native image factor is injective.
Equal compared images kill the original difference after postcomposition; the
proved local faithful criterion reflects its original readout zero, without fullness.

Source: derived here. -/
lemma localPostFunctor_image_factor_injective [G.Faithful] :
    Function.Injective (localPostFunctor_image_factor Φ Ψ τ G P K n) := by
  intro z z' hz
  refine Quotient.inductionOn₂ z z' (fun x y hz => ?_) hz
  have hxy : coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
      coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n y :=
    congrArg (fun z => z.val) hz
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change coefficientHomologyReadout Φ Ψ τ P K n (x - y) = 0
  apply (localPostFunctorReadout_zero_iff Φ Ψ τ G P K n (x - y)).1
  simp only [map_sub, hxy, sub_self]

/-- **The actual local native image factor is bijective onto its compared range.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive faithful target-locally-preserving $G$, arbitrary $P$,
integer $K$ and $n\in\mathbb Z$. The original readout kernel quotient maps
bijectively to the actual direct postfunctor image. Original witnesses give
surjectivity and local faithful reflection gives injectivity, with no global
exactness, fullness or group-isomorphism factory.

Source: derived here. -/
lemma localPostFunctor_image_factor_bijective [G.Faithful] :
    Function.Bijective (localPostFunctor_image_factor Φ Ψ τ G P K n) :=
  ⟨localPostFunctor_image_factor_injective Φ Ψ τ G P K n,
    localPostFunctor_image_factor_surjective Φ Ψ τ G P K n⟩

/-- **The actual local image factor is the published global-exact factor on common inputs.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive exact $G$, arbitrary $P$, integer $K$ and $n\in\mathbb Z$,
the locally constructed native image factor equals the published postfunctor
factor. Both are the same native original-quotient lift to the actual compared
range; their generator characteristic proves equality without an assumed map identity.

Source: derived here. -/
lemma localPostFunctor_image_factor_eq_published [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    localPostFunctor_image_factor Φ Ψ τ G P K n =
      coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  rfl

end CochainComplex.HomComplex
