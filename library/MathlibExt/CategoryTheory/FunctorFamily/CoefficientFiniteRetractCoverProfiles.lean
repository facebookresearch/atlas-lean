/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientFiniteRetractCovers
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientArrowDiagram

/-!
# Failure profiles detected by finite coefficient retract covers

Let \(\alpha_i:F_i\Rightarrow G_i\) be a family of natural transformations
between functors \(C\to D\), and let \(H:C'\to C\) be a functor. For a
morphism property \(P\), its failure support consists of those indices \(i\)
for which some component \(\alpha_{i,X}\) fails \(P\).

A finite product retract cover detects this support when the coefficient
functors preserve the finite image diagrams and \(P\) is stable under finite
products and arrow retracts. The dual assertion uses finite coproducts.
The complete Arrow diagrams, including their natural coefficient squares,
are reindexed along \(H\); the support is unchanged.

For a family indexed by \(\mathbb N\), an upper bound \(d\) means that every
component has \(P\) in all degrees \(n>d\). Exact degree \(d\) additionally
requires an actual failure witness in degree \(d\). Both notions are detected
on \(C'\). A family with no failures has no exact degree, including degree zero.
The categories have independent object and morphism universes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uI uC' vC' uC vC uD vD

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {C' : Type uC'} [Category.{vC'} C']
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- **Failure detection through finite product retracts.** The indices at
which some component \(\alpha_{i,X}\) fails \(P\) are exactly those at which
some component \(\alpha_{i,H(Y)}\) fails \(P\). The source reindexing retains
the natural coefficient squares in the full Arrow diagrams.

**Hypotheses.** \(H:C'\to C\) is a finite product retract cover of arbitrary
categories. The property \(P\) is stable under finite products and arrow
retracts. Each \(F_i,G_i:C\to D\) preserves the finite image diagrams of \(H\).
The coefficient index set \(I\) has an independent universe.

Source: derived here. -/
theorem coefficientArrow_failureSupport_precomposition_eq_of_finiteProductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : I → C ⥤ D) (α : ∀ i, F i ⟶ G i)
    (H : C' ⥤ C) (hcover : H.IsFiniteProductRetractCover)
    [instF : ∀ (i : I) (m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (F i)]
    [instG : ∀ (i : I) (m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (G i)] :
    arrowFailureSupport P (fun i => H ⋙ (α i).coefficientArrowDiagram) =
      arrowFailureSupport P (fun i => (α i).coefficientArrowDiagram) := by
  classical
  apply Set.ext
  intro i
  change (∃ Y : C', ¬ P ((α i).app (H.obj Y))) ↔
    ∃ X : C, ¬ P ((α i).app X)
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨H.obj Y, hY⟩
  · rintro ⟨X, hX⟩
    by_contra h
    have hY : ∀ Y : C', P ((α i).app (H.obj Y)) := by
      intro Y
      by_contra hbad
      exact h ⟨Y, hbad⟩
    have hC : ∀ X : C, P ((α i).app X) :=
      (NatTrans.property_app_iff_of_finiteProductRetractCover
        (instF := instF i) (instG := instG i) P (α i) H hcover).mpr hY
    exact hX (hC X)

/-- **Failure detection through finite coproduct retracts.** Reindexing the
coefficient Arrow diagrams along \(H\) preserves the full failure support.
Thus a failure at an arbitrary object of \(C\) is detected at some \(H(Y)\).

**Hypotheses.** \(H:C'\to C\) is a finite coproduct retract cover, \(P\) is
stable under finite coproducts and arrow retracts, and all coefficient functors
\(F_i,G_i\) preserve the finite image diagrams. All categories are arbitrary;
the coefficient index universe is independent.

Source: derived here. -/
theorem coefficientArrow_failureSupport_precomposition_eq_of_finiteCoproductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : I → C ⥤ D) (α : ∀ i, F i ⟶ G i)
    (H : C' ⥤ C) (hcover : H.IsFiniteCoproductRetractCover)
    [instF : ∀ (i : I) (m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (F i)]
    [instG : ∀ (i : I) (m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (G i)] :
    arrowFailureSupport P (fun i => H ⋙ (α i).coefficientArrowDiagram) =
      arrowFailureSupport P (fun i => (α i).coefficientArrowDiagram) := by
  classical
  apply Set.ext
  intro i
  change (∃ Y : C', ¬ P ((α i).app (H.obj Y))) ↔
    ∃ X : C, ¬ P ((α i).app X)
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨H.obj Y, hY⟩
  · rintro ⟨X, hX⟩
    by_contra h
    have hY : ∀ Y : C', P ((α i).app (H.obj Y)) := by
      intro Y
      by_contra hbad
      exact h ⟨Y, hbad⟩
    have hC : ∀ X : C, P ((α i).app X) :=
      (NatTrans.property_app_iff_of_finiteCoproductRetractCover
        (instF := instF i) (instG := instG i) P (α i) H hcover).mpr hY
    exact hX (hC X)

/-- **Upper bounds detected by finite products.** Every component has \(P\)
in all degrees \(n>d\) on \(C\) if and only if this holds on the image of \(H\).
The degree \(d\) is unchanged, including \(d=0\).

**Hypotheses.** \(H:C'\to C\) is a finite product retract cover, \(P\) is stable
under finite products and arrow retracts, and each \(F_n,G_n:C\to D\) preserves
the finite image diagrams. The components are those of \(\alpha_n:F_n\Rightarrow G_n\).

Source: derived here. -/
theorem coefficientArrow_holdsAbove_precomposition_iff_of_finiteProductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteProductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (G n)] (d : ℕ) :
    ArrowFailure.HoldsAbove P (fun n => H ⋙ (α n).coefficientArrowDiagram) d ↔
      ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram) d := by
  change (∀ n, d < n → ∀ Y : C', P ((α n).app (H.obj Y))) ↔
    ∀ n, d < n → ∀ X : C, P ((α n).app X)
  constructor
  · intro h n hn
    exact (NatTrans.property_app_iff_of_finiteProductRetractCover
      (instF := instF n) (instG := instG n) P (α n) H hcover).mpr (h n hn)
  · intro h n hn Y
    exact h n hn (H.obj Y)

/-- **Upper bounds detected by finite coproducts.** The assertion that all
components satisfy \(P\) in every degree strictly greater than \(d\) is equivalent
on \(C\) and on the image of \(H:C'\to C\).

**Hypotheses.** \(H\) is a finite coproduct retract cover, \(P\) is stable under
finite coproducts and arrow retracts, and each coefficient functor \(F_n,G_n\)
preserves the finite image diagrams. No uniform upper bound is assumed.

Source: derived here. -/
theorem coefficientArrow_holdsAbove_precomposition_iff_of_finiteCoproductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteCoproductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (G n)] (d : ℕ) :
    ArrowFailure.HoldsAbove P (fun n => H ⋙ (α n).coefficientArrowDiagram) d ↔
      ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram) d := by
  change (∀ n, d < n → ∀ Y : C', P ((α n).app (H.obj Y))) ↔
    ∀ n, d < n → ∀ X : C, P ((α n).app X)
  constructor
  · intro h n hn
    exact (NatTrans.property_app_iff_of_finiteCoproductRetractCover
      (instF := instF n) (instG := instG n) P (α n) H hcover).mpr (h n hn)
  · intro h n hn Y
    exact h n hn (H.obj Y)

/-- **Exact degree detected by finite products.** The coefficient family has
exact failure degree \(d\) on \(C\) if and only if it has exact degree \(d\)
on the image of \(H\): all higher components have \(P\), and some component
in degree \(d\) fails \(P\). Empty failure support satisfies neither side.

**Hypotheses.** \(H:C'\to C\) is a finite product retract cover, \(P\) is stable
under finite products and arrow retracts, and every \(F_n,G_n\) preserves the
finite image diagrams. The same natural transformations \(\alpha_n\) are used.

Source: derived here. -/
theorem coefficientArrow_hasDimension_precomposition_iff_of_finiteProductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteProductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) (G n)] (d : ℕ) :
    ArrowFailure.HasDimension P (fun n => H ⋙ (α n).coefficientArrowDiagram) d ↔
      ArrowFailure.HasDimension P (fun n => (α n).coefficientArrowDiagram) d := by
  change (ArrowFailure.HoldsAbove P (fun n => H ⋙ (α n).coefficientArrowDiagram) d ∧
    d ∈ arrowFailureSupport P (fun n => H ⋙ (α n).coefficientArrowDiagram)) ↔
    (ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram) d ∧
      d ∈ arrowFailureSupport P (fun n => (α n).coefficientArrowDiagram))
  rw [coefficientArrow_holdsAbove_precomposition_iff_of_finiteProductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover d,
    coefficientArrow_failureSupport_precomposition_eq_of_finiteProductRetractCover
      (instF := instF) (instG := instG) P F G α H hcover]

/-- **Exact degree detected by finite coproducts.** The actual boundary failure
and the vanishing of all higher failures are detected on the image of \(H\).
The same degree \(d\) occurs on both sides; an everywhere-good family has no
exact degree.

**Hypotheses.** \(H:C'\to C\) is a finite coproduct retract cover, \(P\) is stable
under finite coproducts and arrow retracts, and the coefficient functors
\(F_n,G_n:C\to D\) preserve the finite image diagrams of \(H\).

Source: derived here. -/
theorem coefficientArrow_hasDimension_precomposition_iff_of_finiteCoproductRetractCover
    (P : MorphismProperty D) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)
    (H : C' ⥤ C) (hcover : H.IsFiniteCoproductRetractCover)
    [instF : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (F n)]
    [instG : ∀ (n m : ℕ) (B : Fin m → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) (G n)] (d : ℕ) :
    ArrowFailure.HasDimension P (fun n => H ⋙ (α n).coefficientArrowDiagram) d ↔
      ArrowFailure.HasDimension P (fun n => (α n).coefficientArrowDiagram) d := by
  change (ArrowFailure.HoldsAbove P (fun n => H ⋙ (α n).coefficientArrowDiagram) d ∧
    d ∈ arrowFailureSupport P (fun n => H ⋙ (α n).coefficientArrowDiagram)) ↔
    (ArrowFailure.HoldsAbove P (fun n => (α n).coefficientArrowDiagram) d ∧
      d ∈ arrowFailureSupport P (fun n => (α n).coefficientArrowDiagram))
  rw [coefficientArrow_holdsAbove_precomposition_iff_of_finiteCoproductRetractCover
    (instF := instF) (instG := instG) P F G α H hcover d,
    coefficientArrow_failureSupport_precomposition_eq_of_finiteCoproductRetractCover
      (instF := instF) (instG := instG) P F G α H hcover]

end CategoryTheory.FunctorFamily
