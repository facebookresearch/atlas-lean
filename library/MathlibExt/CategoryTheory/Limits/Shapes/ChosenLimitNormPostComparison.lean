/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionFunctorConnectingRows
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialChosenLimitNormComposition
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# The original limit model maps to the actual mapped-limit norm model

The native limit.post compares F(lim A) with lim(A⋙F). Its actual
endomorphism square gives coefficient maps between the two finite norm
sequences. Kernel-row and individually preserved quotient-row comparisons
then map F of the original sequence to the actual mapped-limit sequence.
Individual diagram-limit preservation makes the post coefficient invertible;
no equality of the two limit objects or global exactness is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasLimitsOfShape J C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasLimitsOfShape J D]

/-- **The native post comparison intertwines the two actual limit endomorphisms.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), and \(F:C\to D\) arbitrary. The native map
\(p:F(\lim A)\to\lim(A F)\) satisfies
\[F(\lim\theta);p=p;\lim(\theta F).\]
Actual limit projections and the original natural transformation prove the square.
No preservation of the diagram limit or additive-functor premise is used here.

Source: derived here.
-/
theorem chosenLimitPost_endomorphism {A : J ⥤ C} (θ : A ⟶ A) (F : C ⥤ D) :
    F.map (limMap θ) ≫ limit.post A F =
      limit.post A F ≫ limMap (whiskerRight θ F) := by
  exact limit.map_post θ F

section Additive

variable {A : J ⥤ C} (θ : A ⟶ A) (F : C ⥤ D) [F.Additive] (d k l : ℕ)

/-- **The original finite norm maps through the actual mapped-limit post coefficient.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), and \(F:C\to D\) additive. For \(d,k\in\mathbb N\),
\[F(N_d^k(\lim\theta));p=p;N_d^k(\lim(\theta F)),\qquad
 p:F(\lim A)\to\lim(A F).\]
Additivity transports the actual finite sum of powers, and the proved native
post endomorphism square earns norm naturality. No expected comparison is assumed.

Source: derived here.
-/
theorem chosenLimitPost_norm_square :
    F.map (normMap (limMap θ) d k) ≫ limit.post A F =
      limit.post A F ≫ normMap (limMap (whiskerRight θ F)) d k := by
  rw [map_normMap]
  exact normMap_naturality (F.map (limMap θ)) (limMap (whiskerRight θ F))
    (limit.post A F) (chosenLimitPost_endomorphism θ F) d k

/-- **The actual post coefficient gives the norm kernel-row map between the limit models.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits,
\(A:J\to C\), \(\theta:A\to A\), additive \(F:C\to D\), and
\(d,k,l\in\mathbb N\). Put \(a=N_d^k(\lim\theta)\),
\(b=N_{dk}^l(\lim\theta)\), and use the corresponding norms \(a',b'\)
on \(\lim(A F)\). The actual post coefficient gives
\[[\ker F(a)\to\ker(F(a)F(b))\to\ker F(b)]
 \longrightarrow[\ker a'\to\ker(a'b')\to\ker b'].\]
The two norm squares are derived from the actual limit endomorphisms.

Source: derived here.
-/
def chosenLimitPostKernelRowHom :
    normCompositeKernelRow (F.map (normMap (limMap θ) d k))
        (F.map (normMap (limMap θ) (d * k) l)) ⟶
      normCompositeKernelRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeKernelRowHom _ _ _ _ (limit.post A F) (limit.post A F) (limit.post A F)
    (chosenLimitPost_norm_square θ F d k) (chosenLimitPost_norm_square θ F (d * k) l)

/-- **The actual post coefficient gives the first norm-obstruction row map.**
For \(J\), abelian \(C,D\) with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), additive \(F:C\to D\), and \(d,k,l\in\mathbb N\),
let \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\), with
\(a',b'\) defined on the actual mapped limit. The native post map induces
\[[\ker(F(a)F(b))\to\ker F(b)\to\operatorname{coker}F(a)]
 \longrightarrow[\ker(a'b')\to\ker b'\to\operatorname{coker}a'].\]
Its positive connecting square retains the actual post coefficient.

Source: derived here.
-/
def chosenLimitPostFirstObstructionRowHom :
    normCompositeFirstObstructionRow (F.map (normMap (limMap θ) d k))
        (F.map (normMap (limMap θ) (d * k) l)) ⟶
      normCompositeFirstObstructionRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeFirstObstructionRowHom _ _ _ _
    (limit.post A F) (limit.post A F) (limit.post A F)
    (chosenLimitPost_norm_square θ F d k) (chosenLimitPost_norm_square θ F (d * k) l)

/-- **The actual post coefficient gives the second norm-obstruction row map.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits,
\(A:J\to C\), \(\theta:A\to A\), additive \(F:C\to D\), and
\(d,k,l\in\mathbb N\). With original limit norms \(a,b\) and actual
mapped-limit norms \(a',b'\), the post coefficient gives
\[[\ker F(b)\to\operatorname{coker}F(a)\to\operatorname{coker}(F(a)F(b))]
 \longrightarrow[\ker b'\to\operatorname{coker}a'\to\operatorname{coker}(a'b')].\]
All components are the native coefficient maps of the two earned norm squares.

Source: derived here.
-/
def chosenLimitPostSecondObstructionRowHom :
    normCompositeSecondObstructionRow (F.map (normMap (limMap θ) d k))
        (F.map (normMap (limMap θ) (d * k) l)) ⟶
      normCompositeSecondObstructionRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeSecondObstructionRowHom _ _ _ _
    (limit.post A F) (limit.post A F) (limit.post A F)
    (chosenLimitPost_norm_square θ F d k) (chosenLimitPost_norm_square θ F (d * k) l)

/-- **The actual post coefficient gives the final norm quotient-row map.**
For a category \(J\), abelian \(C,D\) with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), additive \(F:C\to D\), and \(d,k,l\in\mathbb N\),
the post map induces
\[[\operatorname{coker}F(a)\to\operatorname{coker}(F(a)F(b))\to\operatorname{coker}F(b)]
 \longrightarrow[\operatorname{coker}a'\to\operatorname{coker}(a'b')
 \to\operatorname{coker}b'],\]
where \(a,b\) are the original chosen-limit norms and primes use \(\lim(A F)\).
No diagram-limit preservation is needed for these actual coefficient maps.

Source: derived here.
-/
def chosenLimitPostCokernelRowHom :
    normCompositeCokernelRow (F.map (normMap (limMap θ) d k))
        (F.map (normMap (limMap θ) (d * k) l)) ⟶
      normCompositeCokernelRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeCokernelRowHom _ _ _ _
    (limit.post A F) (limit.post A F) (limit.post A F)
    (chosenLimitPost_norm_square θ F d k) (chosenLimitPost_norm_square θ F (d * k) l)

/-- **The functor-applied original kernel row maps to the actual mapped-limit norm row.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), additive \(F:C\to D\), and \(d,k,l\in\mathbb N\).
For the original limit norms \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\) and actual
mapped-limit norms \(a',b'\), there is the constructed map
\[F[\ker a\to\ker(ab)\to\ker b]\longrightarrow[\ker a'\to\ker(a'b')\to\ker b'].\]
It composes the native forward kernel comparison with the actual post row map.
The objects \(F(\lim A)\) and \(\lim(A F)\) remain distinct.

Source: derived here.
-/
def chosenLimitPostKernelFunctorRow :
    (normCompositeKernelRow (normMap (limMap θ) d k)
      (normMap (limMap θ) (d * k) l)).map F ⟶
      normCompositeKernelRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeKernelRowFunctorComparison F _ _ ≫ chosenLimitPostKernelRowHom θ F d k l

/-- **One original norm cokernel gives the actual mapped-limit first obstruction map.**
For a category \(J\), abelian \(C,D\) with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), additive \(F:C\to D\), and \(d,k,l\in\mathbb N\),
put \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\). Assume only
that \(F\) preserves the colimit of \((a,0)\). Then the actual map is
\[F[\ker(ab)\to\ker b\to\operatorname{coker}a]
 \longrightarrow[\ker(a'b')\to\ker b'\to\operatorname{coker}a'],\]
with primes defined on \(\lim(A F)\). It retains both the positive original
boundary triangle and the actual post coefficient.

Source: derived here.
-/
def chosenLimitPostFirstObstructionFunctorRow
    [PreservesColimit (parallelPair (normMap (limMap θ) d k) 0) F] :
    (normCompositeFirstObstructionRow (normMap (limMap θ) d k)
      (normMap (limMap θ) (d * k) l)).map F ⟶
      normCompositeFirstObstructionRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeFirstObstructionFunctorComparison F _ _ ≫
    chosenLimitPostFirstObstructionRowHom θ F d k l

/-- **Two original norm cokernels give the actual mapped-limit second obstruction map.**
In the abelian chosen-limit setting \(J,C,D,A,\theta\), additive \(F:C\to D\),
and \(d,k,l\in\mathbb N\), set \(a=N_d^k(\lim\theta)\),
\(b=N_{dk}^l(\lim\theta)\). Preservation of the original colimits
\((a,0),(ab,0)\) gives
\[F[\ker b\to\operatorname{coker}a\to\operatorname{coker}(ab)]
 \longrightarrow[\ker b'\to\operatorname{coker}a'\to\operatorname{coker}(a'b')].\]
The quotient inverses come from these individual inputs, and primes use the
actual mapped limit. No inverse post map is assumed.

Source: derived here.
-/
def chosenLimitPostSecondObstructionFunctorRow
    [PreservesColimit (parallelPair (normMap (limMap θ) d k) 0) F]
    [PreservesColimit (parallelPair
      (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) 0) F] :
    (normCompositeSecondObstructionRow (normMap (limMap θ) d k)
      (normMap (limMap θ) (d * k) l)).map F ⟶
      normCompositeSecondObstructionRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeSecondObstructionFunctorComparison F _ _ ≫
    chosenLimitPostSecondObstructionRowHom θ F d k l

/-- **Three individual norm cokernels give the actual mapped-limit final quotient map.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), additive \(F:C\to D\), and \(d,k,l\in\mathbb N\).
For original limit norms \(a,b\), preservation of the colimits
\((a,0),(ab,0),(b,0)\) gives
\[F[\operatorname{coker}a\to\operatorname{coker}(ab)\to\operatorname{coker}b]
 \longrightarrow[\operatorname{coker}a'\to\operatorname{coker}(a'b')\to\operatorname{coker}b'].\]
The forward quotient comparison and native post coefficient are the actual
constructed maps. Primes use \(\lim(A F)\), with no equality of limit models imposed.

Source: derived here.
-/
def chosenLimitPostCokernelFunctorRow
    [PreservesColimit (parallelPair (normMap (limMap θ) d k) 0) F]
    [PreservesColimit (parallelPair
      (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) 0) F]
    [PreservesColimit (parallelPair (normMap (limMap θ) (d * k) l) 0) F] :
    (normCompositeCokernelRow (normMap (limMap θ) d k)
      (normMap (limMap θ) (d * k) l)).map F ⟶
      normCompositeCokernelRow (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) :=
  normCompositeCokernelRowFunctorForward F _ _ ≫ chosenLimitPostCokernelRowHom θ F d k l

/-- **Preservation of the actual original diagram limit makes the post norm kernel map invertible.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), additive \(F:C\to D\), and \(d,k,l\in\mathbb N\).
Assume only that \(F\) preserves the limit of the original diagram \(A\).
The actual post coefficient \(F(\lim A)\to\lim(A F)\) is then a native
isomorphism, so its constructed norm kernel-row map is an isomorphism.
No intended norm-kernel model or global finite-exactness premise is supplied.

Source: derived here.
-/
theorem chosenLimitPostKernelRowHom_isIso [PreservesLimit A F] :
    IsIso (chosenLimitPostKernelRowHom θ F d k l) := by
  unfold chosenLimitPostKernelRowHom
  exact normCompositeKernelRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **Preservation of the original diagram limit makes the post norm quotient map invertible.**
Let \(J\) be a category, \(C,D\) abelian with \(J\)-limits,
\(A:J\to C\), \(\theta:A\to A\), additive \(F:C\to D\), and
\(d,k,l\in\mathbb N\). If \(F\) preserves the limit of \(A\), the actual
post coefficient is invertible, and the constructed final norm quotient-row map
is an isomorphism. This hypothesis concerns the original diagram rather than a desired result map.

Source: derived here.
-/
theorem chosenLimitPostCokernelRowHom_isIso [PreservesLimit A F] :
    IsIso (chosenLimitPostCokernelRowHom θ F d k l) := by
  unfold chosenLimitPostCokernelRowHom
  exact normCompositeCokernelRowHom_isIso _ _ _ _ _ _ _ _ _

end Additive

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
