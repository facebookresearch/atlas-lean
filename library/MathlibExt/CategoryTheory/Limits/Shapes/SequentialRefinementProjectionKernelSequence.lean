/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordQuotientNaturality
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The actual short exact sequence of a word-refinement quotient projection

The native kernel sequence of the reverse projection is short exact because
the projection is actually epic. Original word coefficients give actual
morphisms of these native sequences. No relative-quotient model or kernel
comparison isomorphism is supplied as a hypothesis.

Source: native ShortComplex.kernelSequence and the proved quotient projection.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The native projection kernel sequence is actually short exact.**
For modules over a ring, a positive finite word, and actual endomorphisms
`t,u` intertwining its letters, every `k : ℕ` has
\[
 0\longrightarrow\ker P_Q\longrightarrow\operatorname{coker}\rho_{dk}
   \xrightarrow{P_Q}\operatorname{coker}\rho_d\longrightarrow0.
\]
The sequence is the existing native kernelSequence, and epicness is earned
from the original quotient representatives.

Source: native kernelSequence_exact and refinementQuotientProjection_epi. -/
theorem refinementProjection_kernelSequence_shortExact
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) (k : ℕ) :
    (ShortComplex.kernelSequence
      (refinementQuotientProjection M N t u d hd w hw k)).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact
      (refinementQuotientProjection M N t u d hd w hw k))
    inferInstance (refinementQuotientProjection_epi M N t u d hd w hw k)

/-- **Original word coefficients act on the actual projection kernel sequence.**
For positive words `w,w'` over a ring and actual intertwiners `a,b`, choose
compatible auxiliary endomorphisms for each word. The native sequence map has
\[
 \ker P_Q\longrightarrow\ker P'_Q,\qquad
 C_k(a,b):Q_{dk}\to Q'_{dk},\qquad C(a,b):Q_d\to Q'_d.
\]
Its kernel component is the native kernel.map on the earned projection square.
No additional coefficient/end-point square is assumed.

Source: native homMk and kernel.map on refinementQuotientProjection_coefficients. -/
def refinementProjection_kernelSequence_coefficients
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    ShortComplex.kernelSequence (refinementQuotientProjection M N t u d hd w hwu k) ⟶
      ShortComplex.kernelSequence
        (refinementQuotientProjection M' N' t' u' d hd w' hwu' k) := by
  let cr := repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw k
  let cb := finiteWordQuotientCoefficientMap t t' d hd w w' a b ht hw
  have hs : cr ≫ refinementQuotientProjection M' N' t' u' d hd w' hwu' k =
      refinementQuotientProjection M N t u d hd w hwu k ≫ cb :=
    refinementQuotientProjection_coefficients t t' u u' d hd w w' hwu hwu'
      a b ht hw k
  refine ShortComplex.homMk (kernel.map _ _ cr cb hs.symm) cr cb ?_ hs
  change kernel.map _ _ cr cb hs.symm ≫
      kernel.ι (refinementQuotientProjection M' N' t' u' d hd w' hwu' k) =
    kernel.ι (refinementQuotientProjection M N t u d hd w hwu k) ≫ cr
  simp only [kernel.map, kernel.lift_ι]

/-- **The middle native kernel-sequence component is the actual repeated coefficient.**
For positive words over a ring and actual original coefficient intertwiners,
\[
 (\operatorname{kernelSequenceMap}(a,b))_2=C_k(a,b).
\]
All modules and quotient maps are the original native objects.

Source: the actual homMk component definition. -/
@[simp] theorem refinementProjection_kernelSequence_coefficients_τ₂
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    (refinementProjection_kernelSequence_coefficients t t' u u' d hd w w'
      hwu hwu' a b ht hw k).τ₂ =
      repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw k := rfl

/-- **The right native kernel-sequence component is the actual base coefficient.**
For positive words over a ring and actual original coefficient intertwiners,
\[
 (\operatorname{kernelSequenceMap}(a,b))_3=C(a,b).
\]
The actual native projection square is retained by this same sequence map.

Source: the actual homMk component definition. -/
@[simp] theorem refinementProjection_kernelSequence_coefficients_τ₃
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    (refinementProjection_kernelSequence_coefficients t t' u u' d hd w w'
      hwu hwu' a b ht hw k).τ₃ =
      finiteWordQuotientCoefficientMap t t' d hd w w' a b ht hw := rfl

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
