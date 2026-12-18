/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import MathlibExt.CategoryTheory.Functor.Derived.ComparisonAlongResolution
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceTransport
public import MathlibExt.CategoryTheory.Functor.Derived.FunctorialResolutionChoiceComparison

/-!
# Coefficients are natural in actual resolution choices

Let \(L:C\to D\) localize \(W_2\), and let \(\theta:T\Rightarrow T'\)
be an actual natural transformation of functors \(C\to H\). Native right
derivation gives \(R\theta:R T\Rightarrow R T'\) from the canonical units.
The comparison along \(u:K\to I\) in \(W_2\) satisfies
\(c_u^{T'}\circ\theta_I=(R\theta)_{L(K)}\circ c_u^T\).

If a native right-derivability structure \(\Phi\) derives both functors,
the actual resolution-model transports satisfy the coefficient square for
every source map. The choice isomorphisms for two actual functorial resolutions
also commute with \(\theta\). The coefficient map need not be invertible.
All original maps, units and resolution components are retained.

The four categories have independent object and morphism universes. Unit
invertibility is earned from the native structural data for the model choices;
it is not an input to the coefficient comparison.

Source: derived here.
-/

@[expose] public noncomputable section

universe uA vA uC vC uD vD uH vH

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}

/-- **Canonical resolution comparisons are coefficient-natural.** For the
native derived coefficient map \(R\theta\), the actual resolution map
\(u:K\to I\) satisfies \(c_u^{T'}\circ\theta_I=(R\theta)_{L(K)}\circ c_u^T\).
Both comparison maps use their original canonical units.

**Hypotheses.** \(L:C\to D\) localizes \(W_2\), \(T,T':C\to H\) have native
total right-derived functors, and \(\theta:T\Rightarrow T'\) is arbitrary.
The actual map \(u\) belongs to \(W_2\). No unit or coefficient isomorphism
is assumed.

**Local data.** \(C,D,H\) are arbitrary categories with independent object
and morphism universes, \(W_2\) is a morphism property on \(C\), and
\(L:C\to D\) localizes \(W_2\). The native total derived functors are
\(R_T,R_{T'}:D\to H\), with \(T,T':C\to H\) and units
\(\eta^T:T\Rightarrow R_T\circ L\), \(\eta^{T'}:T'\Rightarrow R_{T'}\circ L\).
The actual coefficient \(\theta:T\Rightarrow T'\) induces \(R\theta:R_T\Rightarrow R_{T'}\)
characterized by \((R\theta)_{L(I)}\circ\eta^T_I=\eta^{T'}_I\circ\theta_I\).
For the actual \(K,I\in C\) and \(u:K\to I\) in \(W_2\), write
\(c_u^T=R_T(L(u)^{-1})\circ\eta^T_I:T(I)\to R_T(L(K))\), and similarly for \(T'\).
The result \(c_u^{T'}\circ\theta_I=(R\theta)_{L(K)}\circ c_u^T\) is an equality
of actual morphisms \(T(I)\to R_{T'}(L(K))\).

Source: derived here. -/
theorem totalRightDerivedResolutionComparison_coefficient_naturality
    (T T' : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂]
    [T.HasRightDerivedFunctor W₂] [T'.HasRightDerivedFunctor W₂] (θ : T ⟶ T')
    {K I : C} (u : K ⟶ I) (hu : W₂ u) :
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ;
    θ.app I ≫ totalRightDerivedResolutionComparison T' L W₂ u hu =
      totalRightDerivedResolutionComparison T L W₂ u hu ≫ δ.app (L.obj K) := by
  let R := T.totalRightDerived L W₂
  let R' := T'.totalRightDerived L W₂
  let α := T.totalRightDerivedUnit L W₂
  let α' := T'.totalRightDerivedUnit L W₂
  let δ := rightDerivedNatTrans R R' α α' W₂ θ
  letI : IsIso (L.map u) := Localization.inverts L W₂ u hu
  let e := asIso (L.map u)
  change θ.app I ≫ (α'.app I ≫ R'.map e.inv) =
    (α.app I ≫ R.map e.inv) ≫ δ.app (L.obj K)
  calc
    θ.app I ≫ (α'.app I ≫ R'.map e.inv) =
        (θ.app I ≫ α'.app I) ≫ R'.map e.inv := (Category.assoc _ _ _).symm
    _ = (α.app I ≫ δ.app (L.obj I)) ≫ R'.map e.inv := by
      rw [← rightDerivedNatTrans_app R R' α α' W₂ θ I]
    _ = α.app I ≫ (R.map e.inv ≫ δ.app (L.obj K)) := by
      rw [Category.assoc, ← δ.naturality e.inv]
    _ = (α.app I ≫ R.map e.inv) ≫ δ.app (L.obj K) :=
      (Category.assoc _ _ _).symm

private theorem hasRF_of_derives (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (h : Φ.Derives T) :
    T.HasRightDerivedFunctor W₂ := by
  letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor
  exact T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂

private theorem modelTransport_normalizes (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [T.HasRightDerivedFunctor W₂] [L.IsLocalization W₂] (h : Φ.Derives T)
    (X Y : A) {K K' : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (f : K ⟶ K') :
    totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f ≫
        totalRightDerivedResolutionComparison T L W₂ v hv =
      totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map f) := by
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso cv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  let e := asIso cv
  change ((totalRightDerivedResolutionComparison T L W₂ u hu ≫
    (T.totalRightDerived L W₂).map (L.map f)) ≫ e.inv) ≫ e.hom =
      totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map f)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Actual model transports commute with coefficients.** For
\(f:K\to K'\), the two native transports satisfy
\(t_f^{T'}\circ\theta_{\Phi(X)}=\theta_{\Phi(Y)}\circ t_f^T\).
The proof retains the actual source map and both resolution components.

**Hypotheses.** \(\Phi:W_1\to W_2\) is a right-derivability structure deriving
both \(T,T'\), \(L\) localizes \(W_2\), and \(\theta:T\Rightarrow T'\) is
arbitrary. The actual \(u:K\to\Phi(X)\) and \(v:K'\to\Phi(Y)\) belong to
\(W_2\). Only the earned target comparison is cancelled.

**Local data.** \(A,C,D,H\) are arbitrary categories with independent worlds;
\(W_1,W_2\) are morphism properties on \(A,C\), and \(\Phi:W_1\to W_2\)
is a right-derivability structure with underlying \(\Phi:A\to C\). The actual
data \(h,h'\) say \(T\circ\Phi\) and \(T'\circ\Phi\) invert \(W_1\), with
\(T,T':C\to H\), \(\theta:T\Rightarrow T'\), and \(L:C\to D\) localizing \(W_2\).
Their native \(R_T,R_{T'}\) and units induce \(R\theta\) by the unit square.
Let \(X,Y\in A\), \(K,K'\in C\), \(u:K\to\Phi(X)\), \(v:K'\to\Phi(Y)\)
belong to \(W_2\), and let \(f:K\to K'\) be actual. From their canonical \(c_u,c_v\)
define \(t_f^T=(c_v^T)^{-1}\circ R_T(L(f))\circ c_u^T:T(\Phi(X))\to T(\Phi(Y))\),
and similarly \(t_f^{T'}\). The coefficient components are
\(\theta_{\Phi(X)}:T(\Phi(X))\to T'(\Phi(X))\) and likewise at \(Y\).
The result \(t_f^{T'}\circ\theta_{\Phi(X)}=\theta_{\Phi(Y)}\circ t_f^T\) has
type \(T(\Phi(X))\to T'(\Phi(Y))\).

Source: derived here. -/
theorem totalRightDerivedResolutionTransport_coefficient_naturality
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T T' : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂]
    (h : Φ.Derives T) (h' : Φ.Derives T') (θ : T ⟶ T')
    (X Y : A) {K K' : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (f : K ⟶ K') :
    θ.app (Φ.functor.obj X) ≫
        totalRightDerivedResolutionTransport Φ T' L h' X Y u hu v hv f =
      totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f ≫
        θ.app (Φ.functor.obj Y) := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derives Φ T h
  letI : T'.HasRightDerivedFunctor W₂ := hasRF_of_derives Φ T' h'
  let R := T.totalRightDerived L W₂
  let R' := T'.totalRightDerived L W₂
  let α := T.totalRightDerivedUnit L W₂
  let α' := T'.totalRightDerivedUnit L W₂
  let δ := rightDerivedNatTrans R R' α α' W₂ θ
  let cu := totalRightDerivedResolutionComparison T L W₂ u hu
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  let cu' := totalRightDerivedResolutionComparison T' L W₂ u hu
  let cv' := totalRightDerivedResolutionComparison T' L W₂ v hv
  let t := totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f
  let t' := totalRightDerivedResolutionTransport Φ T' L h' X Y u hu v hv f
  letI : IsIso cv' :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T' L h' Y v hv
  have hcu : θ.app (Φ.functor.obj X) ≫ cu' = cu ≫ δ.app (L.obj K) :=
    totalRightDerivedResolutionComparison_coefficient_naturality T T' L θ u hu
  have hcv : θ.app (Φ.functor.obj Y) ≫ cv' = cv ≫ δ.app (L.obj K') :=
    totalRightDerivedResolutionComparison_coefficient_naturality T T' L θ v hv
  apply (cancel_mono cv').mp
  calc
    (θ.app (Φ.functor.obj X) ≫ t') ≫ cv' =
        θ.app (Φ.functor.obj X) ≫ (cu' ≫ R'.map (L.map f)) := by
      rw [Category.assoc, modelTransport_normalizes Φ T' L h' X Y u hu v hv f]
    _ = (cu ≫ δ.app (L.obj K)) ≫ R'.map (L.map f) := by
      rw [← Category.assoc, hcu]
    _ = (cu ≫ R.map (L.map f)) ≫ δ.app (L.obj K') := by
      rw [Category.assoc, ← δ.naturality (L.map f), ← Category.assoc]
    _ = (t ≫ cv) ≫ δ.app (L.obj K') := by
      rw [modelTransport_normalizes Φ T L h X Y u hu v hv f]
    _ = t ≫ (θ.app (Φ.functor.obj Y) ≫ cv') := by
      rw [Category.assoc, ← hcv]
    _ = (t ≫ θ.app (Φ.functor.obj Y)) ≫ cv' := by rw [Category.assoc]

private theorem choice_hom_eq_transport (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X Y : A)
    {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom =
      totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv (𝟙 K) := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derives Φ T h
  let cu := totalRightDerivedResolutionComparison T L W₂ u hu
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso cu :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso cv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  change cu ≫ inv cv = (cu ≫ (T.totalRightDerived L W₂).map (L.map (𝟙 K))) ≫ inv cv
  rw [L.map_id, (T.totalRightDerived L W₂).map_id, Category.comp_id]

private theorem pointChoice_coefficient_naturality
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T T' : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂]
    (h : Φ.Derives T) (h' : Φ.Derives T') (θ : T ⟶ T')
    (X Y : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    θ.app (Φ.functor.obj X) ≫
        (totalRightDerivedResolutionChoiceIso Φ T' L h' X Y u hu v hv).hom =
      (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom ≫
        θ.app (Φ.functor.obj Y) := by
  rw [choice_hom_eq_transport Φ T' L h' X Y u hu v hv,
    choice_hom_eq_transport Φ T L h X Y u hu v hv]
  exact totalRightDerivedResolutionTransport_coefficient_naturality
    Φ T T' L h h' θ X Y u hu v hv (𝟙 K)

/-- **Functorial resolution-choice isomorphisms are coefficient-natural.**
For two actual functorial resolutions \(S,u\) and \(S',v\), their model
choice maps satisfy \(\chi^{T'}\circ\theta_S=\theta_{S'}\circ\chi^T\), where
\(\theta_S\) is the image of the original coefficient transformation on
\(\Phi\circ S\). Both natural resolution maps and every coefficient
component are retained.

**Hypotheses.** \(\Phi\) is a right-derivability structure deriving both
\(T,T'\), \(L\) localizes \(W_2\), and \(\theta:T\Rightarrow T'\) is arbitrary.
The actual natural \(u:\mathrm{Id}_C\Rightarrow\Phi\circ S\) and
\(v:\mathrm{Id}_C\Rightarrow\Phi\circ S'\) have components in \(W_2\). No
coefficient isomorphism or unbounded replacement factory is assumed.

**Local data.** \(A,C,D,H\) are arbitrary categories with independent worlds,
\(W_1,W_2\) are morphism properties on \(A,C\), \(\Phi:W_1\to W_2\) is an actual
right-derivability structure, and \(h,h'\) derive \(T,T':C\to H\). The arbitrary
\(L:C\to D\) localizes \(W_2\); \(\theta:T\Rightarrow T'\) induces the native \(R\theta\)
from \(R_T,R_{T'}:D\to H\) and their unit square.
The actual \(S,S':C\to A\), \(u:\mathrm{Id}_C\Rightarrow\Phi\circ S\) and
\(v:\mathrm{Id}_C\Rightarrow\Phi\circ S'\) have components in \(W_2\). Put
\(\mathcal M_S^T=T\circ\Phi\circ S\), and similarly for \(S',T'\).
The canonical choices are \(\chi^T:\mathcal M_S^T\cong\mathcal M_{S'}^T\) and
\(\chi^{T'}:\mathcal M_S^{T'}\cong\mathcal M_{S'}^{T'}\). Native whiskering gives
\(\theta_S:\mathcal M_S^T\Rightarrow\mathcal M_S^{T'}\), with component
\(\theta_{\Phi(S(X))}\), and likewise \(\theta_{S'}\). The result
\(\chi^{T'}.\mathrm{hom}\circ\theta_S=\theta_{S'}\circ\chi^T.\mathrm{hom}\) is an equality
of actual natural transformations \(\mathcal M_S^T\Rightarrow\mathcal M_{S'}^{T'}\).

Source: derived here. -/
theorem totalRightDerivedFunctorialResolutionChoiceIso_coefficient_naturality
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T T' : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂]
    (h : Φ.Derives T) (h' : Φ.Derives T') (θ : T ⟶ T') (S S' : C ⥤ A)
    (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X, W₂ (u.app X))
    (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X, W₂ (v.app X)) :
    CategoryTheory.Functor.whiskerLeft (S ⋙ Φ.functor) θ ≫
        (totalRightDerivedFunctorialResolutionChoiceIso Φ T' L h' S S' u hu v hv).hom =
      (totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv).hom ≫
        CategoryTheory.Functor.whiskerLeft (S' ⋙ Φ.functor) θ := by
  apply NatTrans.ext'
  funext X
  change θ.app (Φ.functor.obj (S.obj X)) ≫
      (totalRightDerivedResolutionChoiceIso Φ T' L h' (S.obj X) (S'.obj X)
        (u.app X) (hu X) (v.app X) (hv X)).hom =
    (totalRightDerivedResolutionChoiceIso Φ T L h (S.obj X) (S'.obj X)
      (u.app X) (hu X) (v.app X) (hv X)).hom ≫ θ.app (Φ.functor.obj (S'.obj X))
  exact pointChoice_coefficient_naturality Φ T T' L h h' θ (S.obj X) (S'.obj X)
    (u.app X) (hu X) (v.app X) (hv X)

end CategoryTheory.Functor
