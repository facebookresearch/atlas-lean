/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeResolutionModels

/-!
# Naturality of actual relative replacement-model readers

For replacements $u:K\to I$, $u':K'\to I'$ and target replacements
$v:\Gamma I\to J$, $v':\Gamma I'\to J'$, retain actual maps
$f:K\to K'$, $g:I\to I'$ and $q:J\to J'$ with the original two commuting
replacement squares. The relative target forward model $d_{u,v}$ is natural
for these maps, and the actual original coefficient map has the matching square.
Together they give a rectangle for the relative derived-model reader.

These laws use only the original forward comparisons and native naturality.
No inverse comparison, target adaptedness, or naturality outcome is a premise.
All category object and morphism universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A : MorphismProperty A}
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')

private lemma localized_replacement_inverse_square
    {K K' I I' : C} (u : K ⟶ I) (u' : K' ⟶ I')
    [IsIso (L.map u)] [IsIso (L.map u')]
    (f : K ⟶ K') (g : I ⟶ I') (hs : u ≫ g = f ≫ u') :
    inv (L.map u) ≫ L.map f = L.map g ≫ inv (L.map u') := by
  have hsL : L.map u ≫ L.map g = L.map f ≫ L.map u' := by
    simpa only [L.map_comp] using congrArg L.map hs
  apply (cancel_epi (L.map u)).1
  calc
    _ = L.map f := by rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    _ = L.map u ≫ (L.map g ≫ inv (L.map u')) := by
      rw [← Category.assoc, hsL, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **The original target forward relative model is natural in both replacement squares.**
Suppose $g\circ u=u'\circ f$ and $q\circ v=v'\circ\Gamma(g)$.
Then $d_{u',v'}\circ T'(q)=RF'(B(Lf))\circ d_{u,v}$.
The published target forward comparison, the actual localization square and
the inverse of $Lu$ prove the equation without target comparison invertibility.

Source: derived here. -/
theorem relativeTargetResolutionComparison_naturality
    {K K' I I' : C} {J J' : C'}
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ J') (hv' : W' v')
    (f : K ⟶ K') (g : I ⟶ I') (q : J ⟶ J')
    (hs : u ≫ g = f ≫ u') (ht : Γ.functor.map g ≫ v' = v ≫ q) :
    T'.map q ≫ relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
        (B := B) (ω := ω) (T' := T') u' hu' v' hv' =
      relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
        (B := B) (ω := ω) (T' := T') u hu v hv ≫
          (T'.totalRightDerived L' W').map (B.map (L.map f)) := by
  let RF' := T'.totalRightDerived L' W'
  let c := totalRightDerivedResolutionComparison T' L' W' v hv
  let c' := totalRightDerivedResolutionComparison T' L' W' v' hv'
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  letI : IsIso (L.map u') := Localization.inverts L W u' hu'
  have hc : T'.map q ≫ c' = c ≫ RF'.map (L'.map (Γ.functor.map g)) :=
    totalRightDerivedResolutionComparison_naturality T' L' W' v hv v' hv'
      (Γ.functor.map g) q ht.symm
  have hω : L'.map (Γ.functor.map g) ≫ ω.inv.app I' =
      ω.inv.app I ≫ B.map (L.map g) := ω.inv.naturality g
  have hloc := localized_replacement_inverse_square L u u' f g hs
  change T'.map q ≫ (c' ≫ RF'.map (ω.inv.app I') ≫ RF'.map (B.map (inv (L.map u')))) =
    (c ≫ RF'.map (ω.inv.app I) ≫ RF'.map (B.map (inv (L.map u)))) ≫
      RF'.map (B.map (L.map f))
  calc
    _ = (c ≫ RF'.map (L'.map (Γ.functor.map g))) ≫
        RF'.map (ω.inv.app I') ≫ RF'.map (B.map (inv (L.map u'))) := by
      simpa only [Category.assoc] using congrArg
        (fun m => m ≫ RF'.map (ω.inv.app I') ≫ RF'.map (B.map (inv (L.map u')))) hc
    _ = c ≫ RF'.map (ω.inv.app I) ≫ RF'.map (B.map (L.map g)) ≫
        RF'.map (B.map (inv (L.map u'))) := by
      simpa only [RF'.map_comp, Category.assoc] using congrArg
        (fun m => c ≫ m ≫ RF'.map (B.map (inv (L.map u')))) (congrArg RF'.map hω)
    _ = _ := by
      simpa only [B.map_comp, RF'.map_comp, Category.assoc] using congrArg
        (fun m => c ≫ RF'.map (ω.inv.app I) ≫ RF'.map (B.map m)) hloc.symm

variable (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

/-- **The actual original coefficient and target replacement map have the matching square.**
If $q\circ v=v'\circ\Gamma(g)$, then
$(T'(v')\circ\mu_{I'})\circ H(Tg)=T'(q)\circ(T'(v)\circ\mu_I)$.
This is native coefficient naturality followed by the original target replacement square.

Source: derived here. -/
theorem relativeOriginalReplacementCoefficient_naturality
    {I I' : C} {J J' : C'}
    (v : Γ.functor.obj I ⟶ J) (v' : Γ.functor.obj I' ⟶ J')
    (g : I ⟶ I') (q : J ⟶ J') (ht : Γ.functor.map g ≫ v' = v ≫ q) :
    H.map (T.map g) ≫ (μ.app I' ≫ T'.map v') =
      (μ.app I ≫ T'.map v) ≫ T'.map q := by
  calc
    _ = μ.app I ≫ T'.map (Γ.functor.map g) ≫ T'.map v' := by
      simpa only [Functor.comp_map, Category.assoc] using congrArg
        (fun m => m ≫ T'.map v') (μ.naturality g)
    _ = _ := by
      simpa only [T'.map_comp, Category.assoc] using congrArg
        (fun m => μ.app I ≫ T'.map m) ht

variable (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
  (h : Φ.Derives T)

/-- **The actual relative derived reader commutes with source replacement morphisms.**
For $g\circ u=u'\circ f$, postreading the original source comparison and
then the relative map gives the same rectangle as postcomposing by $RF'(B(Lf))$.
The published source comparison and native relative-map naturality prove this
statement at the original model endpoints.

Source: derived here. -/
theorem relativeRightDerivedMap_resolution_naturality
    {K K' I I' : C} (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (f : K ⟶ K') (g : I ⟶ I') (hs : u ≫ g = f ≫ u') :
    H.map (T.map g) ≫
        (H.map (totalRightDerivedResolutionComparison T L W u' hu') ≫
          (relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
            Φ h (T.totalRightDerivedUnit L W)).app (L.obj K')) =
      (H.map (totalRightDerivedResolutionComparison T L W u hu) ≫
        (relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
          Φ h (T.totalRightDerivedUnit L W)).app (L.obj K)) ≫
            (T'.totalRightDerived L' W').map (B.map (L.map f)) := by
  let δ := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
    Φ h (T.totalRightDerivedUnit L W)
  let c := totalRightDerivedResolutionComparison T L W u hu
  let c' := totalRightDerivedResolutionComparison T L W u' hu'
  let RF := T.totalRightDerived L W
  have hc : T.map g ≫ c' = c ≫ RF.map (L.map f) :=
    totalRightDerivedResolutionComparison_naturality T L W u hu u' hu' f g hs
  change H.map (T.map g) ≫ (H.map c' ≫ δ.app (L.obj K')) =
    (H.map c ≫ δ.app (L.obj K)) ≫ (T'.totalRightDerived L' W').map (B.map (L.map f))
  calc
    _ = H.map c ≫ (H.map (RF.map (L.map f)) ≫ δ.app (L.obj K')) := by
      simpa only [H.map_comp, Category.assoc] using congrArg
        (fun m => H.map m ≫ δ.app (L.obj K')) hc
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun m => H.map c ≫ m)
        (δ.naturality (L.map f))

end CategoryTheory.Functor
