/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitPostFunctorCoefficients

/-!
# Mixed index and coefficient-functor transport of actual limits

The native pre/post identity and naturality of a coefficient-functor
transformation give the same actual restricted mapped limit. Both the
original intermediate objects and the order of coefficients remain
visible. Both identities use the displayed actual limits, including their
reassociated copies; the second also uses the original target-mapped diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

universe uJ vJ uK vK uC vC uD vD

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (E : K ⥤ J) (A : J ⥤ C) {F G : C ⥤ D} (τ : F ⟶ G)
  [HasLimit A] [HasLimit (E ⋙ A)] [HasLimit (A ⋙ F)]
  [HasLimit ((E ⋙ A) ⋙ F)] [HasLimit ((E ⋙ A) ⋙ G)]
  [HasLimit (E ⋙ (A ⋙ F))]

/-- **Mixed native pre/post transport commutes with an original functor coefficient.**
Let \(J,K,C,D\) be categories, \(E:K\to J\), \(A:J\to C\),
\(F,G:C\to D\), and \(\tau:F\to G\). Assume the displayed actual limits
of \(A,EA,AF,(EA)F,(EA)G\), including the reassociated copies.
The original objects and maps satisfy
\[(\tau_{\lim A};G(\operatorname{pre}_{A,E}));\operatorname{post}_{EA,G}
 =(\operatorname{post}_{A,F};\operatorname{pre}_{AF,E});\lim((EA)\tau).\]
Naturality at the actual pre map and the native pre/post identity earn
this equality. Additivity, exactness, initiality, and expected output
squares or limit models are not hypotheses.

Source: derived here.
-/
theorem actualLimit_pre_post_functor_coefficient :
    (τ.app (limit A) ≫ G.map (limit.pre A E)) ≫ limit.post (E ⋙ A) G =
      (limit.post A F ≫ limit.pre (A ⋙ F) E) ≫ limMap (whiskerLeft (E ⋙ A) τ) := by
  calc
    (τ.app (limit A) ≫ G.map (limit.pre A E)) ≫ limit.post (E ⋙ A) G =
        (F.map (limit.pre A E) ≫ τ.app (limit (E ⋙ A))) ≫
          limit.post (E ⋙ A) G := by
      exact congrArg (fun f => f ≫ limit.post (E ⋙ A) G)
        (τ.naturality (limit.pre A E)).symm
    _ = F.map (limit.pre A E) ≫
        (τ.app (limit (E ⋙ A)) ≫ limit.post (E ⋙ A) G) := by
      rw [Category.assoc]
    _ = F.map (limit.pre A E) ≫
        (limit.post (E ⋙ A) F ≫ limMap (whiskerLeft (E ⋙ A) τ)) := by
      rw [actualLimit_post_functor_coefficient (E ⋙ A) τ]
    _ = (F.map (limit.pre A E) ≫ limit.post (E ⋙ A) F) ≫
        limMap (whiskerLeft (E ⋙ A) τ) := by
      rw [Category.assoc]
    _ = (limit.post A F ≫ limit.pre (A ⋙ F) E) ≫
        limMap (whiskerLeft (E ⋙ A) τ) := by
      rw [limit.pre_post]

/-- **The coefficient-functor square retains both original mapped limits.**
Let \(J,K,C,D\) be categories, \(E:K\to J\), \(A:J\to C\),
\(F,G:C\to D\), and \(\tau:F\to G\). Assume the displayed actual limits
of \(A,EA,AF,AG,(EA)F,(EA)G\), including the reassociated copies. Then
\[\tau_{\lim A};(\operatorname{post}_{A,G};\operatorname{pre}_{AG,E})
 =(\operatorname{post}_{A,F};\operatorname{pre}_{AF,E});\lim((EA)\tau).\]
The two mapped chosen limits stay distinct from functor images of
\(\lim A\). Native pre/post naturality and the preceding mixed square
earn the identity, with no additional output-square premise.

Source: derived here.
-/
theorem actualLimit_post_pre_functor_coefficient [HasLimit (A ⋙ G)]
    [HasLimit (E ⋙ (A ⋙ G))] :
    τ.app (limit A) ≫ (limit.post A G ≫ limit.pre (A ⋙ G) E) =
      (limit.post A F ≫ limit.pre (A ⋙ F) E) ≫ limMap (whiskerLeft (E ⋙ A) τ) := by
  calc
    τ.app (limit A) ≫ (limit.post A G ≫ limit.pre (A ⋙ G) E) =
        τ.app (limit A) ≫ (G.map (limit.pre A E) ≫ limit.post (E ⋙ A) G) := by
      rw [← limit.pre_post]
    _ = (τ.app (limit A) ≫ G.map (limit.pre A E)) ≫ limit.post (E ⋙ A) G := by
      rw [Category.assoc]
    _ = (limit.post A F ≫ limit.pre (A ⋙ F) E) ≫
        limMap (whiskerLeft (E ⋙ A) τ) :=
      actualLimit_pre_post_functor_coefficient E A τ

end CategoryTheory.Limits
