/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalUnits
public import MathlibExt.CategoryTheory.Functor.Derived.ComparisonAlongResolution
public import Mathlib.CategoryTheory.Iso

/-!
# Actual replacement models for the changing-localizer derived map

For $u:K\to I$ in $W$ and $v:\Gamma(I)\to J$ in $W'$, retain the
published forward comparisons $c_u,c'_v$. The target forward model map is
$c'_v$ followed by the inverse localization square at $I$ and the localized
image under $B$ of $u^{-1}$. The source model map is $\mu_I$ followed by
the original target coefficient map $T'(v)$.

The original-unit relative map is read by these actual models. Structural
source and target derivability earn their isomorphisms, so any reader detects
invertibility of the relative map exactly on $T'(v)\circ\mu_I$.
No preservation of weak equivalences by $T'$ or comparison outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

private theorem original_resolution_unit_fac {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    (T : C ⥤ E) (L : C ⥤ D) (W : MorphismProperty C)
    [T.HasRightDerivedFunctor W] [L.IsLocalization W]
    {K I : C} (u : K ⟶ I) (hu : W u) :
    T.map u ≫ totalRightDerivedResolutionComparison T L W u hu =
      (T.totalRightDerivedUnit L W).app K := by
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  change T.map u ≫ ((T.totalRightDerivedUnit L W).app I ≫
    (T.totalRightDerived L W).map (inv (L.map u))) = _
  rw [← Category.assoc, (T.totalRightDerivedUnit L W).naturality u, Category.assoc,
    ← (T.totalRightDerived L W).map_comp, IsIso.hom_inv_id,
    (T.totalRightDerived L W).map_id, Category.comp_id]

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {Z : Type uZ} [Category.{vZ} Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'}
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')

/-- **The target replacement gives its actual forward relative model map.**
For $u:K\to I$ and $v:\Gamma I\to J$ in the original weak classes, the map
$d_{u,v}:T'(J)\to RF'B(LK)$ is $c'_v$ followed by
$RF'(B((Lu)^{-1})\circ\omega_I^{-1})$.
Only the original forward comparison and actual localization isomorphisms are used.

Source: derived here. -/
def relativeTargetResolutionComparison {K I : C} {J : C'}
    (u : K ⟶ I) (hu : W u) (v : Γ.functor.obj I ⟶ J) (hv : W' v) :
    T'.obj J ⟶ (T'.totalRightDerived L' W').obj (B.obj (L.obj K)) := by
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  exact totalRightDerivedResolutionComparison T' L' W' v hv ≫
    (T'.totalRightDerived L' W').map (ω.inv.app I) ≫
      (T'.totalRightDerived L' W').map (B.map (inv (L.map u)))

variable (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
  (h : Φ.Derives T) (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

/-- **The relative derived map has the actual original replacement-model equation.**
For the specified $u,v$, the native relative map satisfies
$$
\delta_{LK}\circ H(c_u)=d_{u,v}\circ T'(v)\circ\mu_I.
$$
The source comparison, original coefficient, target replacement and localization
square all retain their original endpoints. Target adaptedness is not needed for this equation.

Source: derived here. -/
theorem relativeRightDerivedMap_resolution_reader {K I : C} {J : C'}
    (u : K ⟶ I) (hu : W u) (v : Γ.functor.obj I ⟶ J) (hv : W' v) :
    H.map (totalRightDerivedResolutionComparison T L W u hu) ≫
        (relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ Φ h
          (T.totalRightDerivedUnit L W)).app (L.obj K) =
      (μ.app I ≫ T'.map v) ≫ relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u hu v hv := by
  let RF := T.totalRightDerived L W
  let RF' := T'.totalRightDerived L' W'
  let α := T.totalRightDerivedUnit L W
  let α' := T'.totalRightDerivedUnit L' W'
  let δ := relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  change H.map (α.app I ≫ RF.map (inv (L.map u))) ≫ δ.app (L.obj K) =
    (μ.app I ≫ T'.map v) ≫
      (totalRightDerivedResolutionComparison T' L' W' v hv ≫
        RF'.map (ω.inv.app I) ≫ RF'.map (B.map (inv (L.map u))))
  calc
    _ = H.map (α.app I) ≫ (H.map (RF.map (inv (L.map u))) ≫ δ.app (L.obj K)) := by
      rw [H.map_comp, Category.assoc]
    _ = H.map (α.app I) ≫
        (δ.app (L.obj I) ≫ RF'.map (B.map (inv (L.map u)))) :=
      congrArg (fun f => H.map (α.app I) ≫ f) (δ.naturality (inv (L.map u)))
    _ = (μ.app I ≫ α'.app (Γ.functor.obj I) ≫ RF'.map (ω.inv.app I)) ≫
        RF'.map (B.map (inv (L.map u))) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ RF'.map (B.map (inv (L.map u))))
        (relativeRightDerivedMap_original_unit Γ L L' B ω H α' μ Φ h α I)
    _ = (μ.app I ≫ (T'.map v ≫ totalRightDerivedResolutionComparison T' L' W' v hv)) ≫
        RF'.map (ω.inv.app I) ≫ RF'.map (B.map (inv (L.map u))) := by
      simpa only [Category.assoc] using congrArg
        (fun f => μ.app I ≫ f ≫ RF'.map (ω.inv.app I) ≫
          RF'.map (B.map (inv (L.map u)))) (original_resolution_unit_fac T' L' W' v hv).symm
    _ = _ := by simp only [Category.assoc]

variable (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h' : Φ'.Derives T')

include h' in
/-- **Structural target adaptedness earns the forward relative model isomorphism.**
When $v:\Gamma I\to\Phi'(J)$ is an actual target replacement, $d_{u,v}$ is an isomorphism.
The published structural theorem earns $c'_v$, and the remaining maps are actual
localization isomorphisms preserved by $B$ and $RF'$.

Source: derived here. -/
theorem isIso_relativeTargetResolutionComparison (J : A') {K I : C}
    (u : K ⟶ I) (hu : W u) (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) :
    IsIso (relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u hu v hv) := by
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  letI : IsIso (totalRightDerivedResolutionComparison T' L' W' v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ' T' L' h' J v hv
  unfold relativeTargetResolutionComparison
  infer_instance

include h' in
/-- **Every reader detects the obstruction on the original coefficient and replacement.**
For $u:K\to\Phi(I)$, $v:\Gamma\Phi(I)\to\Phi'(J)$ and any $P:E'\to Z$,
$$
P(\delta_{LK})\text{ is invertible}
 \quad\Longleftrightarrow\quad P(T'(v)\circ\mu_{\Phi(I)})\text{ is invertible}.
$$
Source and target structural derivability earn the model comparison isomorphisms.
The original coefficient and target replacement image remain the entire obstruction;
neither their invertibility nor exactness of $P$ is assumed.

Source: derived here. -/
theorem relativeRightDerivedMap_resolution_reader_isIso_iff
    (I : A) (J : A') {K : C} (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (v : Γ.functor.obj (Φ.functor.obj I) ⟶ Φ'.functor.obj J) (hv : W' v) (P : E' ⥤ Z) :
    IsIso (P.map ((relativeRightDerivedMap Γ L L' B ω H
      (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)).app (L.obj K))) ↔
      IsIso (P.map (μ.app (Φ.functor.obj I) ≫ T'.map v)) := by
  let c := totalRightDerivedResolutionComparison T L W u hu
  let d := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u hu v hv
  let δ := relativeRightDerivedMap Γ L L' B ω H
    (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)
  let m := μ.app (Φ.functor.obj I) ≫ T'.map v
  letI : IsIso c :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h I u hu
  letI : IsIso d := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') (Φ' := Φ') (h' := h') J u hu v hv
  have hm : H.map c ≫ δ.app (L.obj K) = m ≫ d :=
    relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu v hv
  change IsIso (P.map (δ.app (L.obj K))) ↔ IsIso (P.map m)
  calc
    _ ↔ IsIso (P.map (H.map c) ≫ P.map (δ.app (L.obj K))) :=
      (isIso_comp_left_iff _ _).symm
    _ ↔ IsIso (P.map m ≫ P.map d) := by rw [← P.map_comp, hm, P.map_comp]
    _ ↔ _ := isIso_comp_right_iff _ _

end CategoryTheory.Functor
