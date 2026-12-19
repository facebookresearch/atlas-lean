/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinedQuotientTower
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Original coefficient maps and the actual finite-word completion cone

The maps on repeated-word quotient representatives assemble to a genuine
natural transformation of the dyadic inverse towers. Identities and compositions
retain their actual module maps. The auxiliary endpoint endomorphisms are used
to earn the projection bonds and require no additional coefficient square.

The ambient module has an actual compatible cone over its quotient tower.
Its map into the native chosen limit is natural under these original word
coefficients. This constructs the completion map, without assuming a model
isomorphism or a completeness property of the ambient module.

Source: native inverse-sequence natural transformations and chosen limits.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The original coefficients assemble to an actual quotient-tower map.**
For modules over a ring, positive words `w,w'` of length `d`, and original
intertwiners `a,b` respecting `t,t'` and every letter, choose actual auxiliary
endomorphisms `u,u'` respecting their respective words. Then
\[
 C_\bullet(a,b):Q(w)\longrightarrow Q(w')
\]
has component `C_{m_n}(a,b)` at each natural index `n`. Its successor square
is proved from the actual quotient representatives. No `u,b,u'` square is needed.

Source: native NatTrans.ofOpSequence and the earned projection characteristics. -/
def refinedWordQuotientTowerCoefficientMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    refinedWordQuotientTower M N t u d hd w hwu ⟶
      refinedWordQuotientTower M' N' t' u' d hd w' hwu' := by
  refine NatTrans.ofOpSequence
    (fun n => repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw
      (dyadicWordMultiplicity n)) ?_
  intro n
  rw [refinedWordQuotientTower_step, refinedWordQuotientTower_step]
  apply (cancel_epi (cokernel.π (finiteRelation M N t
    (d * dyadicWordMultiplicity (n + 1))
    (repeatedWord hd w (dyadicWordMultiplicity (n + 1)))))).1
  calc
    _ = cokernel.π (finiteRelation M N t (d * dyadicWordMultiplicity n)
        (repeatedWord hd w (dyadicWordMultiplicity n))) ≫
        repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw
          (dyadicWordMultiplicity n) := by
      rw [← Category.assoc, π_refinedWordQuotientBond]
    _ = a ≫ cokernel.π (finiteRelation M' N' t' (d * dyadicWordMultiplicity n)
        (repeatedWord hd w' (dyadicWordMultiplicity n))) :=
      π_repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw _
    _ = a ≫ (cokernel.π (finiteRelation M' N' t'
          (d * dyadicWordMultiplicity (n + 1))
          (repeatedWord hd w' (dyadicWordMultiplicity (n + 1)))) ≫
          refinedWordQuotientBond M' N' t' u' d hd w' hwu' n) := by
      rw [π_refinedWordQuotientBond]
    _ = _ := by rw [← Category.assoc, π_repeatedWordQuotientCoefficientMap,
      Category.assoc]

/-- **The tower coefficient component is the original repeated-word coefficient.**
For the actual positive word intertwiners over a ring and `n : ℕ`,
\[
 C_\bullet(a,b)_n=C_{m_n}(a,b).
\]
This is the defining component of the native natural transformation.

Source: the native ofOpSequence component definition. -/
@[simp] theorem refinedWordQuotientTowerCoefficientMap_app
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (n : ℕ) :
    (refinedWordQuotientTowerCoefficientMap t t' u u' d hd w w' hwu hwu'
      a b ht hw).app (op n) =
      repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw
        (dyadicWordMultiplicity n) := rfl

/-- **Identity original coefficients give the actual identity tower map.**
For modules over a ring, a positive word and actual endpoint intertwining,
\[
 C_\bullet(1_M,1_N)=1_Q.
\]
The identity holds on the original objects and maps of the inverse tower.

Source: native natural-transformation extensionality and repeated quotient identities. -/
theorem refinedWordQuotientTowerCoefficientMap_id (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) :
    refinedWordQuotientTowerCoefficientMap t t u u d hd w w hw hw
      (𝟙 M) (𝟙 N) (by simp) (by intro i; simp) = 𝟙 _ := by
  apply NatTrans.ext
  funext j
  change repeatedWordQuotientCoefficientMap t t d hd w w (𝟙 M) (𝟙 N)
    (by simp) (by intro i; simp) (dyadicWordMultiplicity j.unop) = 𝟙 _
  exact repeatedWordQuotientCoefficientMap_id M N t d hd w _

/-- **Original coefficient composition is actual inverse-tower composition.**
For three positive words over a ring and original word intertwiners `(a,b)`
and `(a',b')`, with arbitrary compatible auxiliary endpoint choices,
\[
 C_\bullet(a,b)C_\bullet(a',b')=C_\bullet(aa',bb').
\]
The composite structural squares are proved from the two supplied squares.

Source: repeated quotient coefficient composition at each native index. -/
theorem refinedWordQuotientTowerCoefficientMap_comp
    {M N M' N' M'' N'' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (t'' : M'' ⟶ M'')
    (u : N ⟶ N) (u' : N' ⟶ N') (u'' : N'' ⟶ N'') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (w'' : Fin d → (N'' ⟶ M''))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (hwu'' : ∀ i, u'' ≫ w'' i = w'' i ≫ t'')
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'')
    (ht : t ≫ a = a ≫ t') (ht' : t' ≫ a' = a' ≫ t'')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (hw' : ∀ i, w' i ≫ a' = b' ≫ w'' i) :
    refinedWordQuotientTowerCoefficientMap t t' u u' d hd w w' hwu hwu' a b ht hw ≫
        refinedWordQuotientTowerCoefficientMap t' t'' u' u'' d hd w' w''
          hwu' hwu'' a' b' ht' hw' =
      refinedWordQuotientTowerCoefficientMap t t'' u u'' d hd w w'' hwu hwu''
        (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, ht, Category.assoc, ht', ← Category.assoc])
        (by intro i; rw [← Category.assoc, hw i, Category.assoc, hw' i,
          ← Category.assoc]) := by
  apply NatTrans.ext
  funext j
  change repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw
      (dyadicWordMultiplicity j.unop) ≫
      repeatedWordQuotientCoefficientMap t' t'' d hd w' w'' a' b' ht' hw'
        (dyadicWordMultiplicity j.unop) = _
  exact repeatedWordQuotientCoefficientMap_comp t t' t'' d hd w w' w''
    a b a' b' ht ht' hw hw' _

/-- **Auxiliary endpoint choices give the same actual projection bonds.**
For a positive word over a ring, if `u,u'` both satisfy the structural word
equations with `t`, then for every `n : ℕ`,
\[
 q_n(t,u)=q_n(t,u').
\]
Both maps have the same identity on original quotient representatives.

Source: the native epic quotient projection and the two bond characteristics. -/
theorem refinedWordQuotientBond_choice (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u u' : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t)
    (hw' : ∀ i, u' ≫ w i = w i ≫ t) (n : ℕ) :
    refinedWordQuotientBond M N t u d hd w hw n =
      refinedWordQuotientBond M N t u' d hd w hw' n := by
  apply (cancel_epi (cokernel.π (finiteRelation M N t
    (d * dyadicWordMultiplicity (n + 1))
    (repeatedWord hd w (dyadicWordMultiplicity (n + 1)))))).1
  rw [π_refinedWordQuotientBond, π_refinedWordQuotientBond]

/-- **The actual quotient tower is independent of auxiliary endpoint choice.**
For positive `d`, a word over a ring, and `u,u'` respecting the same original
word and `t`,
\[
 Q(t,u)=Q(t,u')
\]
as functors, including every original transition map. This is proved from the
actual bond equality, not from a supplied tower isomorphism.

Source: native ofOpSequence congruence and the original bond choice law. -/
theorem refinedWordQuotientTower_choice (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u u' : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t)
    (hw' : ∀ i, u' ≫ w i = w i ≫ t) :
    refinedWordQuotientTower M N t u d hd w hw =
      refinedWordQuotientTower M N t u' d hd w hw' := by
  have h : (fun n => refinedWordQuotientBond M N t u d hd w hw n) =
      (fun n => refinedWordQuotientBond M N t u' d hd w hw' n) := by
    funext n
    exact refinedWordQuotientBond_choice M N t u u' d hd w hw hw' n
  unfold refinedWordQuotientTower
  rw [h]

/-- **The ambient module supplies its actual compatible quotient cone.**
For a ring, positive word and structural endpoint data, the cone with point
`M` has legs
\[
 \pi_n:M\longrightarrow Q_n,\qquad \pi_{n+1}q_n=\pi_n.
\]
Its naturality is constructed by the native inverse-sequence constructor.

Source: NatTrans.ofOpSequence and the actual bond representative law. -/
def refinedWordAmbientCone (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) :
    Cone (refinedWordQuotientTower M N t u d hd w hw) where
  pt := M
  π := NatTrans.ofOpSequence
    (fun n => cokernel.π (finiteRelation M N t (d * dyadicWordMultiplicity n)
      (repeatedWord hd w (dyadicWordMultiplicity n)))) (fun n => by
        rw [refinedWordQuotientTower_step]
        change (𝟙 M) ≫ _ = _
        rw [Category.id_comp, π_refinedWordQuotientBond])

/-- **The actual finite-word completion map of the ambient module.**
For modules over a ring, a positive finite word and actual endpoint data, the
constructed compatible cone gives
\[
 \widehat\pi:M\longrightarrow\lim Q.
\]
The target is the native chosen limit of the original quotient tower. No
injectivity, surjectivity or completeness of the ambient module is assumed.

Source: the native chosen-limit lift of refinedWordAmbientCone. -/
def refinedWordCompletionMap (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) :
    M ⟶ limit (refinedWordQuotientTower M N t u d hd w hw) :=
  limit.lift _ (refinedWordAmbientCone M N t u d hd w hw)

/-- **The completion map has the original quotient at every stage.**
For a positive word over a ring and actual endpoint data, with `n : ℕ`,
\[
 \widehat\pi\,\operatorname{limit.\pi}_n=\pi_n.
\]
This is the actual chosen-limit characteristic of the constructed cone.

Source: native limit.lift_π. -/
@[reassoc] theorem refinedWordCompletionMap_π
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) (n : ℕ) :
    refinedWordCompletionMap M N t u d hd w hw ≫
        limit.π (refinedWordQuotientTower M N t u d hd w hw) (op n) =
      cokernel.π (finiteRelation M N t (d * dyadicWordMultiplicity n)
        (repeatedWord hd w (dyadicWordMultiplicity n))) := by
  exact limit.lift_π (refinedWordAmbientCone M N t u d hd w hw) (op n)

/-- **Original coefficient intertwiners commute with actual completion maps.**
For positive words over a ring and original structural intertwiners `a,b`,
choose any actual compatible endpoint data for each word. Then
\[
 \widehat\pi\,\lim(C_\bullet(a,b))=a\,\widehat\pi'.
\]
The equality is verified on every original quotient projection. It does not
assume that a coefficient functor preserves an inverse limit.

Source: native limit extensionality and the actual quotient representative square. -/
theorem refinedWordCompletionMap_coefficients
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    refinedWordCompletionMap M N t u d hd w hwu ≫
        limMap (refinedWordQuotientTowerCoefficientMap t t' u u' d hd w w'
          hwu hwu' a b ht hw) =
      a ≫ refinedWordCompletionMap M' N' t' u' d hd w' hwu' := by
  apply limit.hom_ext
  intro j
  calc
    _ = refinedWordCompletionMap M N t u d hd w hwu ≫
        (limit.π (refinedWordQuotientTower M N t u d hd w hwu) j ≫
          (refinedWordQuotientTowerCoefficientMap t t' u u' d hd w w'
            hwu hwu' a b ht hw).app j) := by
      rw [Category.assoc, limMap_π]
    _ = cokernel.π (finiteRelation M N t (d * dyadicWordMultiplicity j.unop)
        (repeatedWord hd w (dyadicWordMultiplicity j.unop))) ≫
        repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw
          (dyadicWordMultiplicity j.unop) := by
      rw [← Category.assoc]
      change (refinedWordCompletionMap M N t u d hd w hwu ≫
        limit.π (refinedWordQuotientTower M N t u d hd w hwu) (op j.unop)) ≫ _ = _
      rw [refinedWordCompletionMap_π]
      rfl
    _ = a ≫ cokernel.π (finiteRelation M' N' t' (d * dyadicWordMultiplicity j.unop)
        (repeatedWord hd w' (dyadicWordMultiplicity j.unop))) :=
      π_repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw _
    _ = _ := by
      rw [Category.assoc]
      change _ = a ≫ (refinedWordCompletionMap M' N' t' u' d hd w' hwu' ≫
        limit.π (refinedWordQuotientTower M' N' t' u' d hd w' hwu') (op j.unop))
      rw [refinedWordCompletionMap_π]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
