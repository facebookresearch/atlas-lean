/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientFiniteRetractCoverProfiles
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureFiniteRepresentatives
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegreeProperties

/-!
# Explicit bounds from finite coefficient generators

Let \(\alpha_n:F_n\Rightarrow G_n\) be natural transformations between
functors \(C\to D\), and let \(H:C'\to C\) be a finite product or coproduct
retract cover. Suppose \(C'\) has a finite list \(S\) of representatives up to
isomorphism. For each \(Y\in S\), choose a bound \(d(Y)\) after which the
components \(\alpha_{n,H(Y)}\) have a morphism property \(P\).

Preservation of the finite image diagrams and the corresponding stability
of \(P\) give the explicit global bound \(\max_{Y\in S}d(Y)\). The maximum
of the empty list is zero. This is an upper bound; exact degree additionally
requires an actual failure. An everywhere-good family has no exact degree.
Pointwise eventual bounds on the representatives suffice to construct a
uniform bound, without assuming one in advance.

The categories are arbitrary and their object and morphism universes are
independent. Arrow retract stability supplies invariance under isomorphisms.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC' vC' uC vC uD vD

namespace CategoryTheory.FunctorFamily

variable {C' : Type uC'} [Category.{vC'} C']
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- **Explicit bound from finite product generators.** If the components
at every representative \(H(Y)\), \(Y\in S\), have \(P\) in degrees
\(n>d(Y)\), then all components on \(C\) have \(P\) above
\(\max_{Y\in S}d(Y)\), with maximum zero for an empty list.

**Hypotheses.** \(H:C'\to C\) is a finite product retract cover, \(S\) is a
finite isomorphism cover of the objects of \(C'\), and \(P\) is stable under
finite products and arrow retracts. Each \(F_n,G_n:C\to D\) preserves the
finite image diagrams. The function \(d:C'\to\mathbb N\) bounds only the
listed representatives; no global bound is assumed.

Source: derived here. -/
theorem coefficientArrow_holdsAbove_foldr_max_of_finiteProductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteProductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (G n)]
    (xs : List C') (d : C' → ℕ)
    (hreps : ∀ Y : C', ∃ Z : C', Z ∈ xs ∧ Nonempty (Z ≅ Y))
    (hbound : ∀ Y : C', Y ∈ xs → ∀ n : ℕ, d Y < n → P ((α n).app (H.obj Y))) :
    ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram)
      (xs.foldr (fun Y n => max (d Y) n) 0) := by
  have himage : ArrowFailure.HoldsAbove P
      (fun n => H ⋙ (α n).coefficientArrowDiagram)
      (xs.foldr (fun Y n => max (d Y) n) 0) :=
    ArrowFailure.holdsAbove_foldr_max_of_representative_bounds P
      (fun n => H ⋙ (α n).coefficientArrowDiagram) xs d hreps (by
        intro Y hY n hn
        exact hbound Y hY n hn)
  exact (coefficientArrow_holdsAbove_precomposition_iff_of_finiteProductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover _).mp himage

/-- **Explicit bound from finite coproduct generators.** Local bounds on a
finite list of source representatives give their finite maximum as a bound
for every coefficient component on \(C\). The empty maximum is zero.

**Hypotheses.** \(H:C'\to C\) is a finite coproduct retract cover, the list
\(S\) covers \(C'\) up to isomorphism, and \(P\) is stable under finite
coproducts and arrow retracts. All \(F_n,G_n\) preserve the finite image
diagrams, and the components at \(H(Y)\) satisfy \(P\) for \(n>d(Y)\), \(Y\in S\).

Source: derived here. -/
theorem coefficientArrow_holdsAbove_foldr_max_of_finiteCoproductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteCoproductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (G n)]
    (xs : List C') (d : C' → ℕ)
    (hreps : ∀ Y : C', ∃ Z : C', Z ∈ xs ∧ Nonempty (Z ≅ Y))
    (hbound : ∀ Y : C', Y ∈ xs → ∀ n : ℕ, d Y < n → P ((α n).app (H.obj Y))) :
    ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram)
      (xs.foldr (fun Y n => max (d Y) n) 0) := by
  have himage : ArrowFailure.HoldsAbove P
      (fun n => H ⋙ (α n).coefficientArrowDiagram)
      (xs.foldr (fun Y n => max (d Y) n) 0) :=
    ArrowFailure.holdsAbove_foldr_max_of_representative_bounds P
      (fun n => H ⋙ (α n).coefficientArrowDiagram) xs d hreps (by
        intro Y hY n hn
        exact hbound Y hY n hn)
  exact (coefficientArrow_holdsAbove_precomposition_iff_of_finiteCoproductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover _).mp himage

/-- **Pointwise eventual bounds give a uniform bound through products.** If
every listed representative \(H(Y)\) has some eventual bound for \(P\), then
there exists one bound valid for all components on \(C\). Objects with no
failures may be given bound zero; this makes no exact-degree assertion.

**Hypotheses.** \(H:C'\to C\) is a finite product retract cover, the finite
list \(S\) covers \(C'\) up to isomorphism, \(P\) is stable under finite
products and arrow retracts, and the coefficient functors preserve the finite
image diagrams. Eventual bounds are assumed only for the listed objects.

Source: derived here. -/
theorem coefficientArrow_exists_holdsAbove_of_finiteProductRepresentative_eventual
    (P : MorphismProperty D) [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteProductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (G n)]
    (xs : List C') (hreps : ∀ Y : C', ∃ Z : C', Z ∈ xs ∧ Nonempty (Z ≅ Y))
    (heventual : ∀ Y : C', Y ∈ xs →
      ∃ d : ℕ, ∀ n : ℕ, d < n → P ((α n).app (H.obj Y))) :
    ∃ d : ℕ, ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram) d := by
  classical
  let d : C' → ℕ := fun Y =>
    if hY : Y ∈ xs then Classical.choose (heventual Y hY) else 0
  have hbound : ∀ Y : C', Y ∈ xs →
      ∀ n : ℕ, d Y < n → P ((α n).app (H.obj Y)) := by
    intro Y hY n hn
    apply Classical.choose_spec (heventual Y hY) n
    simpa only [d, dif_pos hY] using hn
  exact ⟨xs.foldr (fun Y n => max (d Y) n) 0,
    coefficientArrow_holdsAbove_foldr_max_of_finiteProductRetractCover
      (instF := instF) (instG := instG) P F G α H hcover xs d hreps hbound⟩

/-- **Pointwise eventual bounds give a uniform bound through coproducts.**
Eventual bounds on the finite representative list produce a single bound on
all coefficient components. No exact degree is assigned to failure-free objects.

**Hypotheses.** \(H:C'\to C\) is a finite coproduct retract cover, the finite
list \(S\) covers \(C'\) up to isomorphism, and \(P\) is stable under finite
coproducts and arrow retracts. All coefficient functors preserve the finite
image diagrams, and each listed \(H(Y)\) has some eventual bound for \(P\).

Source: derived here. -/
theorem coefficientArrow_exists_holdsAbove_of_finiteCoproductRepresentative_eventual
    (P : MorphismProperty D) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteCoproductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (G n)]
    (xs : List C') (hreps : ∀ Y : C', ∃ Z : C', Z ∈ xs ∧ Nonempty (Z ≅ Y))
    (heventual : ∀ Y : C', Y ∈ xs →
      ∃ d : ℕ, ∀ n : ℕ, d < n → P ((α n).app (H.obj Y))) :
    ∃ d : ℕ, ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram) d := by
  classical
  let d : C' → ℕ := fun Y =>
    if hY : Y ∈ xs then Classical.choose (heventual Y hY) else 0
  have hbound : ∀ Y : C', Y ∈ xs →
      ∀ n : ℕ, d Y < n → P ((α n).app (H.obj Y)) := by
    intro Y hY n hn
    apply Classical.choose_spec (heventual Y hY) n
    simpa only [d, dif_pos hY] using hn
  exact ⟨xs.foldr (fun Y n => max (d Y) n) 0,
    coefficientArrow_holdsAbove_foldr_max_of_finiteCoproductRetractCover
      (instF := instF) (instG := instG) P F G α H hcover xs d hreps hbound⟩

/-- **Exact degree exists precisely when a product generator detects failure.**
Under the local bounds, the coefficient family has some exact failure degree
if and only if \(\alpha_{n,H(Y)}\) fails \(P\) for some actual \(n,Y\). An
empty representative list or an everywhere-good family produces no exact degree.

**Hypotheses.** \(H:C'\to C\) is a finite product retract cover, the finite
list \(S\) covers \(C'\) up to isomorphism, \(P\) is stable under finite
products and arrow retracts, and every coefficient functor preserves the finite
image diagrams. The components at listed \(H(Y)\) satisfy \(P\) for \(n>d(Y)\).
Neither a global bound nor a boundary witness is assumed.

Source: derived here. -/
theorem coefficientArrow_exists_hasDimension_iff_of_finiteProductRepresentative_bounds
    (P : MorphismProperty D) [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteProductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (G n)]
    (xs : List C') (d : C' → ℕ)
    (hreps : ∀ Y : C', ∃ Z : C', Z ∈ xs ∧ Nonempty (Z ≅ Y))
    (hbound : ∀ Y : C', Y ∈ xs → ∀ n : ℕ, d Y < n → P ((α n).app (H.obj Y))) :
    (∃ e : ℕ, ArrowFailure.HasDimension P (fun n => (α n).coefficientArrowDiagram) e) ↔
      ∃ n : ℕ, ∃ Y : C', ¬ P ((α n).app (H.obj Y)) := by
  have hB := coefficientArrow_holdsAbove_foldr_max_of_finiteProductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover xs d hreps hbound
  have hs := coefficientArrow_failureSupport_precomposition_eq_of_finiteProductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover
  constructor
  · rintro ⟨e, he⟩
    have hmem : e ∈ arrowFailureSupport P (fun n => H ⋙ (α n).coefficientArrowDiagram) := by
      rw [hs]
      exact he.2
    change ∃ Y : C', ¬ P ((α e).app (H.obj Y)) at hmem
    exact ⟨e, hmem⟩
  · rintro ⟨n, Y, hY⟩
    apply (ArrowFailure.exists_hasDimension_iff P
      (fun n => (α n).coefficientArrowDiagram)).mpr
    refine ⟨⟨xs.foldr (fun Y n => max (d Y) n) 0, hB⟩, ?_⟩
    change ∃ n : ℕ, ∃ X : C, ¬ P ((α n).app X)
    exact ⟨n, H.obj Y, hY⟩

/-- **Exact degree exists precisely when a coproduct generator detects failure.**
The family has some exact failure degree exactly when a component at an actual
image object \(H(Y)\) fails \(P\). The failure-free case has no exact degree,
even when the constructed finite maximum equals zero.

**Hypotheses.** \(H:C'\to C\) is a finite coproduct retract cover, the finite
list \(S\) covers \(C'\) up to isomorphism, and \(P\) is stable under finite
coproducts and arrow retracts. The coefficient functors preserve the finite
image diagrams, and the listed components have local upper bounds \(d(Y)\).

Source: derived here. -/
theorem coefficientArrow_exists_hasDimension_iff_of_finiteCoproductRepresentative_bounds
    (P : MorphismProperty D) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteCoproductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (G n)]
    (xs : List C') (d : C' → ℕ)
    (hreps : ∀ Y : C', ∃ Z : C', Z ∈ xs ∧ Nonempty (Z ≅ Y))
    (hbound : ∀ Y : C', Y ∈ xs → ∀ n : ℕ, d Y < n → P ((α n).app (H.obj Y))) :
    (∃ e : ℕ, ArrowFailure.HasDimension P (fun n => (α n).coefficientArrowDiagram) e) ↔
      ∃ n : ℕ, ∃ Y : C', ¬ P ((α n).app (H.obj Y)) := by
  have hB := coefficientArrow_holdsAbove_foldr_max_of_finiteCoproductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover xs d hreps hbound
  have hs := coefficientArrow_failureSupport_precomposition_eq_of_finiteCoproductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover
  constructor
  · rintro ⟨e, he⟩
    have hmem : e ∈ arrowFailureSupport P (fun n => H ⋙ (α n).coefficientArrowDiagram) := by
      rw [hs]
      exact he.2
    change ∃ Y : C', ¬ P ((α e).app (H.obj Y)) at hmem
    exact ⟨e, hmem⟩
  · rintro ⟨n, Y, hY⟩
    apply (ArrowFailure.exists_hasDimension_iff P
      (fun n => (α n).coefficientArrowDiagram)).mpr
    refine ⟨⟨xs.foldr (fun Y n => max (d Y) n) 0, hB⟩, ?_⟩
    change ∃ n : ℕ, ∃ X : C, ¬ P ((α n).app X)
    exact ⟨n, H.obj Y, hY⟩

end CategoryTheory.FunctorFamily
