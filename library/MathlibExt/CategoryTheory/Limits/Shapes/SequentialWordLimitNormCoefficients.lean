/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialWordNormTowerEndomorphisms
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeLimitNormTransport

/-!
# Original endpoint operators and norms on a finite-word limit

The actual endpoint operator of a finite word induces an endomorphism of
its native chosen limit. Both endpoint coefficient squares give naturality
of this operator and every finite norm. The norm retains the original
coordinate projections; no kernel model or vanishing hypothesis is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **Both endpoint intertwiners carry the actual word-tower operator.**
For modules over a ring, positive words `w,w'` of length `d`, respecting
operators `t,u,t',u'`, and original word intertwiners `a,b`, assume
`t ≫ a = a ≫ t'` and `u ≫ b = b ≫ u'`. Then
\[
 \theta_A T(a,b)=T(a,b)\theta_{A'}.
\]
The equality is on the original towers and is earned componentwise from
the two actual endpoint squares.

Source: native natural-transformation and module-pair extensionality. -/
theorem wordEndpointTowerEnd_coefficients {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hu : u ≫ b = b ≫ u') (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    wordEndpointTowerEnd M N t u d hd w hwu ≫ finiteTowerMap t t' d hd w w' a b ht hw =
      finiteTowerMap t t' d hd w w' a b ht hw ≫
        wordEndpointTowerEnd M' N' t' u' d hd w' hwu' := by
  apply NatTrans.ext
  funext j
  change PeriodTwo.pairMap t u ≫ PeriodTwo.pairMap a b =
    PeriodTwo.pairMap a b ≫ PeriodTwo.pairMap t' u'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact Prod.ext (congrArg (fun f : M ⟶ M' => f.hom z.1) ht)
    (congrArg (fun f : N ⟶ N' => f.hom z.2) hu)

/-- **Original coefficient squares carry every actual tower norm.**
For the preceding positive words and actual endpoint intertwiners over a
ring, every `e,k : ℕ` has
\[
 \theta_{A,e,k}T(a,b)=T(a,b)\theta_{A',e,k}.
\]
The exponent `e` is independent of the word period `d`. The norm square
is proved from the original operator square, not supplied as a premise.

Source: native norm naturality in the original inverse-sequence category. -/
theorem wordNormTowerEnd_coefficients {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hu : u ≫ b = b ≫ u') (hw : ∀ i, w i ≫ a = b ≫ w' i) (e k : ℕ) :
    wordNormTowerEnd M N t u d hd w hwu e k ≫ finiteTowerMap t t' d hd w w' a b ht hw =
      finiteTowerMap t t' d hd w w' a b ht hw ≫
        wordNormTowerEnd M' N' t' u' d hd w' hwu' e k := by
  rw [wordNormTowerEnd_eq_normMap, wordNormTowerEnd_eq_normMap]
  exact normMap_naturality _ _ _
    (wordEndpointTowerEnd_coefficients t t' u u' d hd w w' hwu hwu' a b ht hu hw) e k

/-- **The actual endpoint operator acts on the original chosen limit.**
For modules `M,N` over a ring, a positive word `w`, and operators `t,u`
with `u ≫ w i = w i ≫ t`, put
\[
 L\theta=\lim(\theta_A):\lim A\longrightarrow\lim A.
\]
Here `A` is the original finite-word tower. This is its native limit map,
with no zero-left-limit or comparison-model hypothesis.

Source: the actual word-tower endomorphism and native limMap. -/
def wordLimitEnd (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) :
    limit (finiteTower M N t d hd w) ⟶ limit (finiteTower M N t d hd w) :=
  limMap (wordEndpointTowerEnd M N t u d hd w hw)

/-- **The original chosen-limit operator is natural in both coefficients.**
For positive finite words over a ring and actual word intertwiners `a,b`
respecting both endpoint operators,
\[
 L\theta_A\lim T(a,b)=\lim T(a,b)L\theta_{A'}.
\]
The equality follows by applying the native limit functor to the earned
original tower square.

Source: wordEndpointTowerEnd_coefficients and native limit functoriality. -/
theorem wordLimitEnd_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hu : u ≫ b = b ≫ u') (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    wordLimitEnd M N t u d hd w hwu ≫ limMap (finiteTowerMap t t' d hd w w' a b ht hw) =
      limMap (finiteTowerMap t t' d hd w w' a b ht hw) ≫
        wordLimitEnd M' N' t' u' d hd w' hwu' := by
  change lim.map (wordEndpointTowerEnd M N t u d hd w hwu) ≫ lim.map _ =
    lim.map _ ≫ lim.map (wordEndpointTowerEnd M' N' t' u' d hd w' hwu')
  rw [← Functor.map_comp, ← Functor.map_comp,
    wordEndpointTowerEnd_coefficients t t' u u' d hd w w' hwu hwu' a b ht hu hw]

/-- **The native norm of the chosen-limit operator is the actual tower norm map.**
For a positive finite word over a ring, respecting endpoint operators, and
any `e,k : ℕ`,
\[
 \lim(\theta_{A,e,k})=N_{e,k}(L\theta_A).
\]
Both endomorphisms act on the original native chosen limit.

Source: wordNormTowerEnd_eq_normMap and native limit norm transport. -/
theorem wordNormTowerEnd_limMap (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (e k : ℕ) :
    limMap (wordNormTowerEnd M N t u d hd w hw e k) =
      normMap (wordLimitEnd M N t u d hd w hw) e k := by
  simpa only [wordNormTowerEnd_eq_normMap, wordLimitEnd] using
    limMap_normMap (wordEndpointTowerEnd M N t u d hd w hw) e k

/-- **Every original coordinate records the actual limit norm.**
For a positive finite word over a ring, respecting endpoint operators,
and `e,k,n : ℕ`,
\[
 N_{e,k}(L\theta_A)\pi_n=\pi_n B_{e,k}(t,u).
\]
This uses the native projection from the original limit to its original
middle module in degree `n`.

Source: the native limit map projection and actual norm-pair component. -/
@[reassoc] theorem wordLimitNorm_π (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (e k n : ℕ) :
    normMap (wordLimitEnd M N t u d hd w hw) e k ≫
        limit.π (finiteTower M N t d hd w) (op n) =
      limit.π (finiteTower M N t d hd w) (op n) ≫ periodNormPair t u e k := by
  rw [← wordNormTowerEnd_limMap]
  exact limMap_π (wordNormTowerEnd M N t u d hd w hw e k) (op n)

/-- **Every finite chosen-limit norm is natural under the actual endpoint squares.**
For positive words over a ring and actual word coefficient maps `a,b`
intertwining `t,t'` and `u,u'`, any `e,k : ℕ` has
\[
 N_{e,k}(L\theta_A)\lim T(a,b)=\lim T(a,b)N_{e,k}(L\theta_{A'}).
\]
No naturality square between kernel models or norm maps is assumed.

Source: wordLimitEnd_naturality and the actual native norm law. -/
theorem wordLimitNorm_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t') (hu : u ≫ b = b ≫ u')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (e k : ℕ) :
    normMap (wordLimitEnd M N t u d hd w hwu) e k ≫
        limMap (finiteTowerMap t t' d hd w w' a b ht hw) =
      limMap (finiteTowerMap t t' d hd w w' a b ht hw) ≫
        normMap (wordLimitEnd M' N' t' u' d hd w' hwu') e k := by
  exact normMap_naturality _ _ _
    (wordLimitEnd_naturality t t' u u' d hd w w' hwu hwu' a b ht hu hw) e k

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
