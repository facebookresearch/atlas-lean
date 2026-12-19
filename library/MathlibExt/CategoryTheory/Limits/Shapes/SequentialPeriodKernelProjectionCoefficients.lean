/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordQuotientNaturality

/-!
# Mixed coefficient squares for actual reverse kernel projections

The reverse quotient projection needs no coefficient square on the auxiliary
endpoint endomorphism. The kernel projection retains that endomorphism's norm.
Both original endpoint squares are therefore used to prove the actual mixed
kernel coefficient law. All finite-word relation squares are earned from the
original intertwiners, including the zero repetition.

Source: native norm naturality and actual finite-word kernel maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **Both original endpoint intertwiners carry the actual product norm.**
For modules over a ring, endomorphisms `t,u,t',u'`, and maps `a,b` satisfying
the actual squares `t ≫ a = a ≫ t'`, `u ≫ b = b ≫ u'`, every `d,k : ℕ` has
\[
 (a\times b)B_{d,k}(t',u')=B_{d,k}(t,u)(a\times b).
\]
This is an equality of the original module product maps.

Source: native norm naturality at the two actual endpoint maps. -/
theorem periodNormPair_coefficients {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (a : M ⟶ M') (b : N ⟶ N')
    (ht : t ≫ a = a ≫ t') (hu : u ≫ b = b ≫ u') (d k : ℕ) :
    PeriodTwo.pairMap a b ≫ periodNormPair t' u' d k =
      periodNormPair t u d k ≫ PeriodTwo.pairMap a b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hm := congrArg (fun f : M ⟶ M' => f.hom z.1)
    (normMap_naturality t t' a ht d k)
  have hn := congrArg (fun f : N ⟶ N' => f.hom z.2)
    (normMap_naturality u u' b hu d k)
  exact Prod.ext hm.symm hn.symm

/-- **Original word intertwiners act on every repeated-word kernel.**
For modules over a ring, positive words `w,w'` and actual original
intertwiners `a,b`, every `k : ℕ` has the native kernel map
\[
 K_k(a,b):\ker\rho_{dk}(\operatorname{repeat}_k w)
   \longrightarrow\ker\rho'_{dk}(\operatorname{repeat}_k w').
\]
Its actual ambient map is `a × b`; the repeated relation square is proved.
The zero repetition requires no positive refined-word premise.

Source: native kernel.map on repeatedRelation_coefficient_naturality. -/
def repeatedWordKernelCoefficientMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    kernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) ⟶
      kernel (finiteRelation M' N' t' (d * k) (repeatedWord hd w' k)) :=
  kernel.map _ _ (PeriodTwo.pairMap a b) a
    (repeatedRelation_coefficient_naturality t t' d hd w w' a b ht hw k).symm

/-- **The actual repeated kernel coefficient retains its ambient arrows.**
For a positive finite word over a ring and actual module intertwiners,
\[
 K_k(a,b)\iota'_{dk}=\iota_{dk}(a\times b).
\]
The same original module pair and native chosen kernel inclusions are retained.

Source: the native kernel lift characteristic. -/
@[reassoc] theorem repeatedWordKernelCoefficientMap_ι
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k ≫
        kernel.ι (finiteRelation M' N' t' (d * k) (repeatedWord hd w' k)) =
      kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        PeriodTwo.pairMap a b := by
  simp only [repeatedWordKernelCoefficientMap, kernel.map, kernel.lift_ι]

/-- **Both endpoint squares earn naturality of the actual reverse kernel projection.**
For modules over a ring, positive words `w,w'`, and original coefficient
intertwiners `a,b`, suppose `u,u'` respect the respective words and
`u ≫ b = b ≫ u'`. For every `k : ℕ`,
\[
 K_k(a,b)P'_K=P_KK(a,b).
\]
The auxiliary endpoint square is genuine structural input to this kernel law.
No commutation of descended kernel maps or expected isomorphism is assumed.

Source: the actual kernel characteristics and both endpoint norm squares. -/
theorem refinementKernelProjection_coefficients
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hu : u ≫ b = b ≫ u') (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k ≫
        refinementKernelProjection M' N' t' u' d hd w' hwu' k =
      refinementKernelProjection M N t u d hd w hwu k ≫
        finiteKernelMap t t' d hd w w' a b ht hw := by
  apply (cancel_mono (kernel.ι (finiteRelation M' N' t' d w'))).1
  calc
    _ = (kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
          PeriodTwo.pairMap a b) ≫ periodNormPair t' u' d k := by
      rw [Category.assoc, refinementKernelProjection_ι, ← Category.assoc,
        repeatedWordKernelCoefficientMap_ι]
    _ = kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
          (periodNormPair t u d k ≫ PeriodTwo.pairMap a b) := by
      rw [Category.assoc, periodNormPair_coefficients t t' u u' a b ht hu d k]
    _ = (refinementKernelProjection M N t u d hd w hwu k ≫
          finiteKernelMap t t' d hd w w' a b ht hw) ≫
          kernel.ι (finiteRelation M' N' t' d w') := by
      rw [Category.assoc (refinementKernelProjection M N t u d hd w hwu k)
          (finiteKernelMap t t' d hd w w' a b ht hw)
          (kernel.ι (finiteRelation M' N' t' d w')),
        finiteKernelMap_ι,
        ← Category.assoc (refinementKernelProjection M N t u d hd w hwu k)
          (kernel.ι (finiteRelation M N t d w)) (PeriodTwo.pairMap a b),
        refinementKernelProjection_ι, Category.assoc]

/-- **Identity coefficients retain the actual repeated-word kernel.**
For modules over a ring, positive word `w` and any repetition `k`,
\[
 K_k(1_M,1_N)=1_{\ker\rho_{dk}}.
\]
The original ambient pair map is the actual identity.

Source: native kernel inclusion extensionality and the componentwise pair identity. -/
theorem repeatedWordKernelCoefficientMap_id (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    repeatedWordKernelCoefficientMap t t d hd w w (𝟙 M) (𝟙 N)
      (by simp) (by intro i; simp) k = 𝟙 _ := by
  apply (cancel_mono
    (kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1
  rw [repeatedWordKernelCoefficientMap_ι, Category.id_comp]
  have hpair : PeriodTwo.pairMap (𝟙 M) (𝟙 N) = 𝟙 (PeriodTwo.middle M N) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl
  rw [hpair, Category.comp_id]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
