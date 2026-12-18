/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeCombinedResolutionModels
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceTransport

/-!
# Native refinement transport for actual relative replacement models

The native target resolution transport is applied to the original combined
weak maps $v\circ\Gamma(u)$ and $v'\circ\Gamma(u')$.
It has the actual relative-model reader
$d_{u',v'}\circ t=RF'(B(Lf))\circ d_{u,v}$.
Structural target derivability earns the forward model isomorphism and hence
uniqueness. The transport depends only on the literal localized source map $Lf$.

An actual cochain map $q$ whose original localized square commutes gives exactly
the same reader. No duplicate transport factory, chosen lift or desired-map
isomorphism premise is introduced. All category universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA' vA' uC vC uC' vC' uD vD uD' vD' uE' vE'

namespace CategoryTheory.Functor

variable {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A' : MorphismProperty A'} [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T' : C' ⥤ E') [T'.HasRightDerivedFunctor W']
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')

/-- **The existing native combined-target transport has the actual relative-model reader.**
For $f:K\to K'$, use the published target transport on the literal weak maps
$w=v\circ\Gamma(u)$ and $w'=v'\circ\Gamma(u')$ and on $\Gamma(f)$.
It satisfies $d_{u',v'}\circ t=RF'(B(Lf))\circ d_{u,v}$.
The source and target replacements, coefficient functor and localized morphism
retain their original endpoints.

Source: derived here. -/
theorem relativeTarget_nativeTransport_reader {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') (f : K ⟶ K') :
    totalRightDerivedResolutionTransport Φ' T' L' h' J J'
      (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
      (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f) ≫
        relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
          (B := B) (ω := ω) (T' := T') u' hu' v' hv' =
      relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
        (B := B) (ω := ω) (T' := T') u hu v hv ≫
          (T'.totalRightDerived L' W').map (B.map (L.map f)) := by
  let RF' := T'.totalRightDerived L' W'
  let w := Γ.functor.map u ≫ v
  let w' := Γ.functor.map u' ≫ v'
  let hw : W' w := W'.comp_mem _ _ (Γ.map u hu) hv
  let hw' : W' w' := W'.comp_mem _ _ (Γ.map u' hu') hv'
  let c := totalRightDerivedResolutionComparison T' L' W' w hw
  let c' := totalRightDerivedResolutionComparison T' L' W' w' hw'
  letI : IsIso c' :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ' T' L' h' J' w' hw'
  rw [relativeTargetResolutionComparison_eq_combined Γ L L' B ω T' u hu v hv,
    relativeTargetResolutionComparison_eq_combined Γ L L' B ω T' u' hu' v' hv']
  simp only [totalRightDerivedResolutionTransport, Category.assoc]
  change c ≫ RF'.map (L'.map (Γ.functor.map f)) ≫ inv c' ≫
      c' ≫ RF'.map (ω.inv.app K') =
    c ≫ RF'.map (ω.inv.app K) ≫ RF'.map (B.map (L.map f))
  calc
    _ = c ≫ RF'.map (L'.map (Γ.functor.map f)) ≫ RF'.map (ω.inv.app K') := by
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = _ := by
      simpa only [RF'.map_comp, Category.assoc] using congrArg (fun m => c ≫ RF'.map m)
        (ω.inv.naturality f)

/-- **The original relative-model reader uniquely determines the native transport.**
Any map $t$ with the same composite against $d_{u',v'}$ equals the existing
combined-target resolution transport. Structural target adaptedness earns
invertibility of $d_{u',v'}$, so this is cancellation of an actual model map.

Source: derived here. -/
theorem relativeTarget_nativeTransport_unique {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') (f : K ⟶ K')
    (t : T'.obj (Φ'.functor.obj J) ⟶ T'.obj (Φ'.functor.obj J'))
    (ht : t ≫ relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u' hu' v' hv' =
      relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
        (B := B) (ω := ω) (T' := T') u hu v hv ≫
          (T'.totalRightDerived L' W').map (B.map (L.map f))) :
    t = totalRightDerivedResolutionTransport Φ' T' L' h' J J'
      (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
      (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f) := by
  let d' := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') u' hu' v' hv'
  letI : IsIso d' := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') (Φ' := Φ') (h' := h') J' u' hu' v' hv'
  apply (cancel_mono d').1
  exact ht.trans (relativeTarget_nativeTransport_reader Γ L L' B ω T' Φ' h'
    J J' u hu u' hu' v hv v' hv' f).symm

/-- **The native relative-model transport depends only on the literal localized source map.**
If $Lf=Lg$, the two combined-target transports agree. This does not identify
the original cochain maps $f,g$ or assume a chosen lift; the actual model reader
and its earned isomorphism provide the equality.

Source: derived here. -/
theorem relativeTarget_nativeTransport_eq_of_localization_eq
    {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v')
    (f g : K ⟶ K') (hfg : L.map f = L.map g) :
    totalRightDerivedResolutionTransport Φ' T' L' h' J J'
      (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
      (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f) =
    totalRightDerivedResolutionTransport Φ' T' L' h' J J'
      (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
      (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map g) := by
  let d' := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') u' hu' v' hv'
  letI : IsIso d' := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') (Φ' := Φ') (h' := h') J' u' hu' v' hv'
  apply (cancel_mono d').1
  rw [relativeTarget_nativeTransport_reader Γ L L' B ω T' Φ' h'
    J J' u hu u' hu' v hv v' hv' f,
    relativeTarget_nativeTransport_reader Γ L L' B ω T' Φ' h'
      J J' u hu u' hu' v hv v' hv' g, hfg]

/-- **An actual localized refinement square gives the original cochain-map reader.**
For $q:\Phi'J\to\Phi'J'$ with $L'(w)\,L'(q)=L'(\Gamma f)\,L'(w')$,
the map $T'(q)$ has the same actual relative-model reader as native transport.
The published localized-square theorem supplies this cochain value without
assuming that the original replacement squares commute before localization.

Source: derived here. -/
theorem relativeTarget_actualRefinement_reader {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') (f : K ⟶ K')
    (q : Φ'.functor.obj J ⟶ Φ'.functor.obj J')
    (hq : L'.map (Γ.functor.map u ≫ v) ≫ L'.map q =
      L'.map (Γ.functor.map f) ≫ L'.map (Γ.functor.map u' ≫ v')) :
    T'.map q ≫ relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u' hu' v' hv' =
      relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
        (B := B) (ω := ω) (T' := T') u hu v hv ≫
          (T'.totalRightDerived L' W').map (B.map (L.map f)) := by
  have heq := totalRightDerivedResolutionTransport_eq_map_of_localized_square Φ' T' L' h'
    J J' (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
    (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f) q hq
  rw [← heq]
  exact relativeTarget_nativeTransport_reader Γ L L' B ω T' Φ' h'
    J J' u hu u' hu' v hv v' hv' f

end CategoryTheory.Functor
