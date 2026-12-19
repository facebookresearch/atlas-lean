/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.NormSelectedFunctorComponentIsomorphisms
public import MathlibExt.CategoryTheory.Abelian.NormCompositionSharpOuterRows

/-!
# Actual mapped norm obstructions under coefficient-functor isomorphisms

The original natural isomorphism gives an isomorphism of the two mapped
diagrams. The actual chosen-limit coefficient is therefore invertible,
and the positive native norm boundary square has invertible kernel and
cokernel coefficients. Its zero-obstruction and sharp short-exactness tests
are equivalent without exactness or preservation of limits by either functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (A : J ⥤ C) (F G : C ⥤ D)
  [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]
  (θ : A ⟶ A) (τ : F ⟶ G) (d k l : ℕ)

/-- **The actual mapped-limit coefficient retains the positive norm boundary square.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\), \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the two actual mapped diagram limits.
Put \(a_F=N_d^k(\lim(\theta F))\), \(b_F=N_{dk}^l(\lim(\theta F))\),
and define \(a_G,b_G\) likewise. For \(p=\lim(A\tau)\),
\[\ker(p);\delta_G=\delta_F;\operatorname{coker}(p).\]
The two norm squares are earned by original component naturality.
The connecting maps are the original positive native boundaries, with no
expected square, additive-functor or exactness hypothesis.

Source: derived here.
-/
theorem actualLimit_functor_coefficient_boundary_naturality :
    kernel.map (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
        (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) ≫
      normCompositeBoundary (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l) =
    normCompositeBoundary (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) ≫
      cokernel.map (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ G)) d k)
        (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
        (actualLimit_norm_functor_coefficient A F G θ τ d k) :=
  normCompositeBoundary_naturality _ _ _ _ _ _ _ _ _

/-- **Selected coefficient isomorphisms transfer the actual zero norm obstruction.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\), \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the two mapped diagram limits and
invertibility of \(\tau_{A(j)}\) for every original diagram object \(j\).
Then the native positive boundaries satisfy
\[\delta_{\theta F}=0\quad\Longleftrightarrow\quad\delta_{\theta G}=0.\]
The selected components earn invertibility of \(\lim(A\tau)\), and the
actual kernel/cokernel coefficients cancel in the proved boundary square.
Neither global invertibility of \(\tau\) nor exactness of \(F,G\) is required.

Source: derived here.
-/
theorem actualLimit_selected_components_boundary_zero_iff
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    normCompositeBoundary (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) = 0 ↔
      normCompositeBoundary (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l) = 0 := by
  letI := actualLimit_selected_functor_components_isIso A τ hτ
  let κ := kernel.map (normMap (limMap (whiskerRight θ F)) (d * k) l)
    (normMap (limMap (whiskerRight θ G)) (d * k) l)
    (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
    (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l)
  let q := cokernel.map (normMap (limMap (whiskerRight θ F)) d k)
    (normMap (limMap (whiskerRight θ G)) d k)
    (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
    (actualLimit_norm_functor_coefficient A F G θ τ d k)
  haveI : IsIso κ := by dsimp [κ]; infer_instance
  haveI : IsIso q := by dsimp [q]; infer_instance
  have h := actualLimit_functor_coefficient_boundary_naturality A F G θ τ d k l
  change κ ≫ _ = _ ≫ q at h
  constructor
  · intro hz
    apply (cancel_epi κ).1
    simpa only [hz, Limits.zero_comp, Limits.comp_zero] using h
  · intro hz
    apply (cancel_mono q).1
    simpa only [hz, Limits.zero_comp, Limits.comp_zero] using h.symm


/-- **A coefficient-functor isomorphism preserves the actual zero obstruction.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), and \(\tau:F\to G\) be an actual natural isomorphism.
Assume the two mapped diagrams have limits. For \(d,k,l\in\mathbb N\),
\[\delta_{\theta F}=0\quad\Longleftrightarrow\quad\delta_{\theta G}=0.\]
The original isomorphism makes \(\lim(A\tau)\), and hence both native
coefficients in the positive boundary square, invertible. This concerns
the actual mapped diagrams and needs no additive, exact or limit-preserving
functor premise.

Source: derived here.
-/
theorem actualLimit_functor_coefficient_boundary_zero_iff [IsIso τ] :
    normCompositeBoundary (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) = 0 ↔
      normCompositeBoundary (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l) = 0 :=
  actualLimit_selected_components_boundary_zero_iff A F G θ τ d k l
    (fun j => inferInstance)

/-- **Coefficient-functor isomorphisms preserve sharp actual norm-kernel exactness.**
Let \(A:J\to C\), \(C,D\) abelian, \(F,G:C\to D\),
\(\theta:A\to A\), and \(\tau:F\to G\) be an actual natural isomorphism.
With the two mapped limits existing and \(d,k,l\in\mathbb N\),
the kernel row of \(N_d^k(\lim(\theta F)),N_{dk}^l(\lim(\theta F))\)
is short exact if and only if the corresponding \(\theta G\) row is short exact.
The original sharp zero-boundary criterion and actual coefficient square
prove the equivalence, without exactness or additive assumptions on \(F,G\).

Source: derived here.
-/
theorem actualLimit_functor_coefficient_kernelRow_shortExact_iff [IsIso τ] :
    (normCompositeKernelRow (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)).ShortExact ↔
    (normCompositeKernelRow (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)).ShortExact := by
  rw [normCompositeKernelRow_shortExact_iff, normCompositeKernelRow_shortExact_iff]
  exact actualLimit_functor_coefficient_boundary_zero_iff A F G θ τ d k l

/-- **Coefficient-functor isomorphisms preserve sharp actual norm-quotient exactness.**
Let \(C,D\) be abelian, \(A:J\to C\), \(F,G:C\to D\),
\(\theta:A\to A\), and \(\tau:F\to G\) be an actual natural isomorphism.
For the two actual mapped limits and \(d,k,l\in\mathbb N\), the quotient row
of the \(\theta F\) norm pair is short exact if and only if the \(\theta G\)
quotient row is short exact. The native positive obstruction is retained,
and neither coefficient functor is assumed additive or exact.

Source: derived here.
-/
theorem actualLimit_functor_coefficient_cokernelRow_shortExact_iff [IsIso τ] :
    (normCompositeCokernelRow (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)).ShortExact ↔
    (normCompositeCokernelRow (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)).ShortExact := by
  rw [normCompositeCokernelRow_shortExact_iff, normCompositeCokernelRow_shortExact_iff]
  exact actualLimit_functor_coefficient_boundary_zero_iff A F G θ τ d k l

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
