/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordReverseNormMaps

/-!
# Coefficient naturality of finite-word quotient projections

Actual module maps intertwining the endomorphisms and every finite word
component induce maps on the native quotient models. The repeated-word square
is earned by the original relation square and norm naturality. These maps
commute with the reverse quotient projections, without requiring a coefficient
map to intertwine the auxiliary endomorphisms used to construct those projections.

Source: native cokernel maps, finite relation naturality and norm naturality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **Actual word intertwiners induce quotient coefficient maps.**
Let `R` be a ring, `M,N,M',N'` modules, `d>0`, and let `w,w'` be words
of length `d`. Module maps `a : M ⟶ M'`, `b : N ⟶ N'` satisfying
`t ≫ a = a ≫ t'` and `w i ≫ a = b ≫ w' i` induce
\[
 C(a,b):\operatorname{coker}\rho_d(w)\longrightarrow
          \operatorname{coker}\rho_d(w').
\]
The actual map on quotient representatives is `a`.

Source: native `cokernel.map` and the finite relation square. -/
def finiteWordQuotientCoefficientMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    cokernel (finiteRelation M N t d w) ⟶ cokernel (finiteRelation M' N' t' d w') :=
  cokernel.map _ _ (PeriodTwo.pairMap a b) a
    (finiteRelation_naturality t t' d hd w w' a b ht hw).symm

/-- **The quotient coefficient map retains the original representative.**
For finite words over an arbitrary ring and actual intertwiners `a,b`,
\[
 \pi_d\,C(a,b)=a\,\pi'_d.
\]
Both projections belong to the native chosen cokernels.

Source: native cokernel descent characteristic. -/
@[reassoc] theorem π_finiteWordQuotientCoefficientMap
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    cokernel.π (finiteRelation M N t d w) ≫
        finiteWordQuotientCoefficientMap t t' d hd w w' a b ht hw =
      a ≫ cokernel.π (finiteRelation M' N' t' d w') := by
  simp only [finiteWordQuotientCoefficientMap, cokernel.map, cokernel.π_desc]

/-- **Identity intertwiners give the identity on the actual quotient.**
For modules `M,N` over a ring, an endomorphism `t`, and a word `w` of
positive length `d`,
\[
 C(1_M,1_N)=1_{\operatorname{coker}\rho_d(w)}.
\]
The identity follows from the original representative equation.

Source: the native epic cokernel projection. -/
theorem finiteWordQuotientCoefficientMap_id (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) :
    finiteWordQuotientCoefficientMap t t d hd w w (𝟙 M) (𝟙 N)
      (by simp) (by intro i; simp) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (finiteRelation M N t d w))).1
  rw [π_finiteWordQuotientCoefficientMap, Category.id_comp, Category.comp_id]

/-- **Successive actual word intertwiners compose on native quotients.**
For three pairs of modules over a ring and positive words `w,w',w''` of
length `d`, take actual intertwiners `(a,b)` and `(a',b')`. Then
\[
 C(a,b)\,C(a',b')=C(aa',bb').
\]
The composite endomorphism and word squares are proved from the supplied
component squares, without an assumed quotient comparison.

Source: the three native quotient representative characteristics. -/
theorem finiteWordQuotientCoefficientMap_comp
    {M N M' N' M'' N'' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (t'' : M'' ⟶ M'') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (w'' : Fin d → (N'' ⟶ M''))
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'')
    (ht : t ≫ a = a ≫ t') (ht' : t' ≫ a' = a' ≫ t'')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (hw' : ∀ i, w' i ≫ a' = b' ≫ w'' i) :
    finiteWordQuotientCoefficientMap t t' d hd w w' a b ht hw ≫
        finiteWordQuotientCoefficientMap t' t'' d hd w' w'' a' b' ht' hw' =
      finiteWordQuotientCoefficientMap t t'' d hd w w'' (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, ht, Category.assoc, ht', ← Category.assoc])
        (by intro i; rw [← Category.assoc, hw i, Category.assoc, hw' i,
          ← Category.assoc]) := by
  apply (cancel_epi (cokernel.π (finiteRelation M N t d w))).1
  calc
    _ = a ≫ (cokernel.π (finiteRelation M' N' t' d w') ≫
          finiteWordQuotientCoefficientMap t' t'' d hd w' w'' a' b' ht' hw') := by
      rw [← Category.assoc, π_finiteWordQuotientCoefficientMap, Category.assoc]
    _ = a ≫ (a' ≫ cokernel.π (finiteRelation M'' N'' t'' d w'')) := by
      rw [π_finiteWordQuotientCoefficientMap]
    _ = (a ≫ a') ≫ cokernel.π (finiteRelation M'' N'' t'' d w'') :=
      (Category.assoc _ _ _).symm
    _ = _ := (π_finiteWordQuotientCoefficientMap t t'' d hd w w''
      (a ≫ a') (b ≫ b') _ _).symm

/-- **The repeated-word relation retains actual coefficient intertwiners.**
For positive words `w,w'` over a ring and actual module intertwiners `a,b`,
every `k : ℕ` satisfies
\[
 (a\times b)\,\rho'_{dk}(\operatorname{repeat}_k w')
   =\rho_{dk}(\operatorname{repeat}_k w)\,a.
\]
The degree-zero repetition is included. The square follows from the actual
base-word square and norm naturality.

Source: repeated-word factorization and native norm naturality. -/
theorem repeatedRelation_coefficient_naturality
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    PeriodTwo.pairMap a b ≫ finiteRelation M' N' t' (d * k) (repeatedWord hd w' k) =
      finiteRelation M N t (d * k) (repeatedWord hd w k) ≫ a := by
  rw [finiteRelation_repeatedWord, finiteRelation_repeatedWord]
  calc
    _ = (finiteRelation M N t d w ≫ a) ≫ normMap t' d k := by
      rw [← Category.assoc, finiteRelation_naturality t t' d hd w w' a b ht hw]
    _ = finiteRelation M N t d w ≫ (normMap t d k ≫ a) := by
      rw [Category.assoc, ← normMap_naturality t t' a ht d k]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Actual coefficients act on every repeated-word quotient.**
For modules over an arbitrary ring, positive words `w,w'`, actual
intertwiners `a,b`, and any `k : ℕ`, the earned repeated-word square defines
\[
 C_k(a,b):\operatorname{coker}\rho_{dk}(\operatorname{repeat}_k w)
   \longrightarrow\operatorname{coker}\rho'_{dk}(\operatorname{repeat}_k w').
\]
The underlying quotient representative map remains `a`.

Source: native cokernel map on the proved repeated-word coefficient square. -/
def repeatedWordQuotientCoefficientMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    cokernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) ⟶
      cokernel (finiteRelation M' N' t' (d * k) (repeatedWord hd w' k)) :=
  cokernel.map _ _ (PeriodTwo.pairMap a b) a
    (repeatedRelation_coefficient_naturality t t' d hd w w' a b ht hw k).symm

/-- **Repeated-word coefficient maps preserve actual quotient representatives.**
With positive words and actual intertwiners over an arbitrary ring, for
every `k : ℕ` one has
\[
 \pi_{dk}\,C_k(a,b)=a\,\pi'_{dk}.
\]
The original native chosen quotient projections occur on both sides.

Source: native cokernel descent characteristic. -/
@[reassoc] theorem π_repeatedWordQuotientCoefficientMap
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw k =
      a ≫ cokernel.π (finiteRelation M' N' t' (d * k) (repeatedWord hd w' k)) := by
  simp only [repeatedWordQuotientCoefficientMap, cokernel.map, cokernel.π_desc]

/-- **Reverse quotient projections are independent of auxiliary endpoint choice.**
For a word `w` of positive length over a ring, suppose `u,u' : N ⟶ N`
both satisfy the actual component equations with `t`. For every `k : ℕ`,
\[
 P_Q(t,u)=P_Q(t,u').
\]
The equality follows from their common identity map on quotient representatives.
It makes no analogous claim for the kernel projections.

Source: the native epic quotient projection and the two representative laws. -/
theorem refinementQuotientProjection_choice (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u u' : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t)
    (hw' : ∀ i, u' ≫ w i = w i ≫ t) (k : ℕ) :
    refinementQuotientProjection M N t u d hd w hw k =
      refinementQuotientProjection M N t u' d hd w hw' k := by
  apply (cancel_epi
    (cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1
  rw [π_refinementQuotientProjection, π_refinementQuotientProjection]

/-- **Actual coefficients commute with reverse quotient projection.**
Let `R` be a ring, `w,w'` positive words of common length `d`, and let
`a,b` intertwine `t,t'` and every word component. Choose actual endpoint
endomorphisms `u,u'` intertwining their respective words. Then
\[
 C_k(a,b)\,P'_Q=P_Q\,C(a,b).
\]
No equation between `b` and the auxiliary endomorphisms `u,u'` is required.

Source: the four actual quotient representative characteristics. -/
theorem refinementQuotientProjection_coefficients
    {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) :
    repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw k ≫
        refinementQuotientProjection M' N' t' u' d hd w' hwu' k =
      refinementQuotientProjection M N t u d hd w hwu k ≫
        finiteWordQuotientCoefficientMap t t' d hd w w' a b ht hw := by
  apply (cancel_epi
    (cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1
  calc
    _ = a ≫ (cokernel.π (finiteRelation M' N' t' (d * k) (repeatedWord hd w' k)) ≫
          refinementQuotientProjection M' N' t' u' d hd w' hwu' k) := by
      rw [← Category.assoc, π_repeatedWordQuotientCoefficientMap, Category.assoc]
    _ = a ≫ cokernel.π (finiteRelation M' N' t' d w') := by
      rw [π_refinementQuotientProjection]
    _ = cokernel.π (finiteRelation M N t d w) ≫
          finiteWordQuotientCoefficientMap t t' d hd w w' a b ht hw :=
      (π_finiteWordQuotientCoefficientMap t t' d hd w w' a b ht hw).symm
    _ = _ := by rw [← Category.assoc, π_refinementQuotientProjection]

/-- **Identity coefficients retain every repeated-word quotient.**
For an arbitrary ring, a positive word `w` and any repetition `k : ℕ`,
\[
 C_k(1_M,1_N)=1_{\operatorname{coker}\rho_{dk}}.
\]
The zero repetition is included through the actual native quotient.

Source: the native epic projection and repeated representative characteristic. -/
theorem repeatedWordQuotientCoefficientMap_id (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    repeatedWordQuotientCoefficientMap t t d hd w w (𝟙 M) (𝟙 N)
      (by simp) (by intro i; simp) k = 𝟙 _ := by
  apply (cancel_epi
    (cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1
  rw [π_repeatedWordQuotientCoefficientMap, Category.id_comp, Category.comp_id]

/-- **Successive coefficients compose at every repeated-word quotient.**
For three module pairs over a ring, positive words `w,w',w''`, and actual
intertwiners `(a,b),(a',b')`, every `k : ℕ` satisfies
\[
 C_k(a,b)C_k(a',b')=C_k(aa',bb').
\]
Only the structural endomorphism and word equations are inputs.

Source: the three repeated quotient representative characteristics. -/
theorem repeatedWordQuotientCoefficientMap_comp
    {M N M' N' M'' N'' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (t'' : M'' ⟶ M'') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (w'' : Fin d → (N'' ⟶ M''))
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'')
    (ht : t ≫ a = a ≫ t') (ht' : t' ≫ a' = a' ≫ t'')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (hw' : ∀ i, w' i ≫ a' = b' ≫ w'' i) (k : ℕ) :
    repeatedWordQuotientCoefficientMap t t' d hd w w' a b ht hw k ≫
        repeatedWordQuotientCoefficientMap t' t'' d hd w' w'' a' b' ht' hw' k =
      repeatedWordQuotientCoefficientMap t t'' d hd w w'' (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, ht, Category.assoc, ht', ← Category.assoc])
        (by intro i; rw [← Category.assoc, hw i, Category.assoc, hw' i,
          ← Category.assoc]) k := by
  apply (cancel_epi
    (cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1
  calc
    _ = a ≫ (cokernel.π (finiteRelation M' N' t' (d * k) (repeatedWord hd w' k)) ≫
          repeatedWordQuotientCoefficientMap t' t'' d hd w' w'' a' b' ht' hw' k) := by
      rw [← Category.assoc, π_repeatedWordQuotientCoefficientMap, Category.assoc]
    _ = a ≫ (a' ≫ cokernel.π
        (finiteRelation M'' N'' t'' (d * k) (repeatedWord hd w'' k))) := by
      rw [π_repeatedWordQuotientCoefficientMap]
    _ = (a ≫ a') ≫ cokernel.π
        (finiteRelation M'' N'' t'' (d * k) (repeatedWord hd w'' k)) :=
      (Category.assoc _ _ _).symm
    _ = _ := (π_repeatedWordQuotientCoefficientMap t t'' d hd w w''
      (a ≫ a') (b ≫ b') _ _ k).symm

/-- **Actual endpoint isomorphisms give the native quotient isomorphism.**
For modules over a ring, a positive word, and actual endpoint isomorphisms
`a : M ≅ M'`, `b : N ≅ N'` respecting `t,t'` and all letters,
\[
 \operatorname{coker}\rho_d(w)\cong\operatorname{coker}\rho_d(w').
\]
The ambient pair isomorphism and original finite relation square construct
the isomorphism; the output is not assumed.

Source: native cokernel.mapIso and the published actual endpointPairIso. -/
def finiteWordQuotientCoefficientIso {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ≅ M') (b : N ≅ N') (ht : t ≫ a.hom = a.hom ≫ t')
    (hw : ∀ i, w i ≫ a.hom = b.hom ≫ w' i) :
    cokernel (finiteRelation M N t d w) ≅ cokernel (finiteRelation M' N' t' d w') :=
  cokernel.mapIso _ _ (endpointPairIso a b) a
    (finiteRelation_naturality t t' d hd w w' a.hom b.hom ht hw).symm

/-- **The native quotient isomorphism has the original coefficient map.**
For actual endpoint isomorphisms and word intertwiners over a ring,
\[
 (\operatorname{quotientIso}(a,b)).\mathrm{hom}=C(a.\mathrm{hom},b.\mathrm{hom}).
\]
The statement retains the actual native chosen quotient objects.

Source: the defining native cokernel.mapIso component. -/
theorem finiteWordQuotientCoefficientIso_hom {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ≅ M') (b : N ≅ N') (ht : t ≫ a.hom = a.hom ≫ t')
    (hw : ∀ i, w i ≫ a.hom = b.hom ≫ w' i) :
    (finiteWordQuotientCoefficientIso t t' d hd w w' a b ht hw).hom =
      finiteWordQuotientCoefficientMap t t' d hd w w' a.hom b.hom ht hw := rfl

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
