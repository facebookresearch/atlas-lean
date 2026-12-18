/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Right-derived comparisons along actual resolution maps

Let \(L:C\to D\) localize a morphism property \(W\), and let \(T:C\to H\)
have a total right-derived functor \(R T:D\to H\), with canonical unit
\(\eta:T\Rightarrow R T\circ L\). An actual map \(u:K\to I\) belonging to
\(W\) gives a canonical comparison \(T(I)\to R T(L(K))\), obtained from
\(\eta_I\) and the inverse of \(L(u)\).

A commuting square of actual resolution maps gives the corresponding
naturality square for these comparisons. If \(I\) lies in the image of a
right-derivability structure \(\Phi\), and \(T\circ\Phi\) inverts its source
morphism property, native derivability constructs the right-derived functor
and makes the comparison an isomorphism. No unit isomorphism is a hypothesis.
All category object and morphism universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

universe uA vA uC vC uD vD uH vH

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {H : Type uH} [Category.{vH} H]

/-- **Canonical comparison along a resolution.** For an actual map
\(u:K\to I\) inverted by \(L\), the comparison sends \(T(I)\) to
\(R T(L(K))\) by \(\eta_I\) followed by \(R T(L(u)^{-1})\).

**Hypotheses.** \(L:C\to D\) localizes \(W\), \(T:C\to H\) has a native
total right-derived functor, and \(u\in W\). No invertibility of the unit at
\(I\) is required to define the map.

Source: derived here. -/
def totalRightDerivedResolutionComparison (T : C ⥤ H) (L : C ⥤ D)
    (W : MorphismProperty C) [T.HasRightDerivedFunctor W] [L.IsLocalization W]
    {K I : C} (u : K ⟶ I) (hu : W u) :
    T.obj I ⟶ (T.totalRightDerived L W).obj (L.obj K) := by
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  exact (T.totalRightDerivedUnit L W).app I ≫
    (T.totalRightDerived L W).map (inv (L.map u))

private theorem resolutionComparison_comp_map (T : C ⥤ H) (L : C ⥤ D)
    (W : MorphismProperty C) [T.HasRightDerivedFunctor W] [L.IsLocalization W]
    {K I : C} (u : K ⟶ I) (hu : W u) :
    totalRightDerivedResolutionComparison T L W u hu ≫
        (T.totalRightDerived L W).map (L.map u) =
      (T.totalRightDerivedUnit L W).app I := by
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  let e : L.obj K ≅ L.obj I := asIso (L.map u)
  change ((T.totalRightDerivedUnit L W).app I ≫
    (T.totalRightDerived L W).map e.inv) ≫
      (T.totalRightDerived L W).map e.hom = (T.totalRightDerivedUnit L W).app I
  rw [Category.assoc, ← (T.totalRightDerived L W).map_comp, Iso.inv_hom_id,
    (T.totalRightDerived L W).map_id, Category.comp_id]

/-- **Naturality for an actual resolution square.** If \(u:K\to I\) and
\(v:K'\to I'\) belong to \(W\), and \(g\circ u=v\circ f\), the comparison maps
satisfy \(c_v\circ T(g)=R T(L(f))\circ c_u\). Thus the original map \(f\) and its
actual resolution morphism \(g\) remain part of the computation.

**Hypotheses.** \(L\) localizes \(W\), \(T\) has a total right-derived
functor, and the displayed square commutes in \(C\). The categories are
arbitrary; no replacement or unit-isomorphism outcome is assumed.

Source: derived here. -/
theorem totalRightDerivedResolutionComparison_naturality
    (T : C ⥤ H) (L : C ⥤ D) (W : MorphismProperty C)
    [T.HasRightDerivedFunctor W] [L.IsLocalization W]
    {K K' I I' : C} (u : K ⟶ I) (hu : W u) (v : K' ⟶ I') (hv : W v)
    (f : K ⟶ K') (g : I ⟶ I') (hSquare : u ≫ g = f ≫ v) :
    T.map g ≫ totalRightDerivedResolutionComparison T L W v hv =
      totalRightDerivedResolutionComparison T L W u hu ≫
        (T.totalRightDerived L W).map (L.map f) := by
  let R := T.totalRightDerived L W
  let η := T.totalRightDerivedUnit L W
  letI : IsIso (L.map v) := Localization.inverts L W v hv
  letI : IsIso (R.map (L.map v)) := by infer_instance
  apply (cancel_mono (R.map (L.map v))).mp
  calc
    (T.map g ≫ totalRightDerivedResolutionComparison T L W v hv) ≫
        R.map (L.map v) = T.map g ≫ η.app I' := by
      rw [Category.assoc, resolutionComparison_comp_map T L W v hv]
    _ = η.app I ≫ R.map (L.map g) := by exact η.naturality g
    _ = (totalRightDerivedResolutionComparison T L W u hu ≫ R.map (L.map u)) ≫
        R.map (L.map g) := by
      rw [resolutionComparison_comp_map T L W u hu]
    _ = totalRightDerivedResolutionComparison T L W u hu ≫ R.map (L.map (u ≫ g)) := by
      rw [Category.assoc, ← R.map_comp, ← L.map_comp]
    _ = totalRightDerivedResolutionComparison T L W u hu ≫ R.map (L.map (f ≫ v)) := by
      rw [hSquare]
    _ = (totalRightDerivedResolutionComparison T L W u hu ≫ R.map (L.map f)) ≫
        R.map (L.map v) := by
      rw [L.map_comp, R.map_comp, Category.assoc]

/-- **An adapted representative computes the right-derived value.** Let
\(\Phi:C_1\to C\) be a right-derivability structure and suppose
\(T\circ\Phi\) inverts its source morphism property. For an actual
\(u:K\to\Phi(X)\) in \(W_2\), the canonical comparison
\(T(\Phi(X))\to R T(L(K))\) is an isomorphism. Native derivability
constructs the required total right-derived functor from these structures.

**Hypotheses.** \(\Phi:W_1\to W_2\) is a localizer morphism with its actual
right-derivability structure, \(L\) localizes \(W_2\), and \(\Phi\) derives \(T\).
These are structural localization/replacement and inversion data; invertibility
of a particular unit or comparison is not an input. All categories and the
original resolution map \(u\) are retained.

Source: derived here. -/
theorem isIso_totalRightDerivedResolutionComparison_of_rightDerivability
    {A : Type uA} [Category.{vA} A]
    {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor;
    letI : T.HasRightDerivedFunctor W₂ :=
      T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂;
    IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) := by
  letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor
  letI : T.HasRightDerivedFunctor W₂ :=
    T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂
  let η := T.totalRightDerivedUnit L W₂
  let R := T.totalRightDerived L W₂
  letI : IsIso (η.app (Φ.functor.obj X)) :=
    h.isIso_of_isRightDerivedFunctor η X
  letI : IsIso (L.map u) := Localization.inverts L W₂ u hu
  change IsIso (η.app (Φ.functor.obj X) ≫ R.map (inv (L.map u)))
  infer_instance

end CategoryTheory.Functor
