/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientRetract
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# HomComplex reflection through actual natural coefficient retracts

A natural retract of zero-preserving coefficient functors induces the original componentwise
retract of their mapped complexes, for every complex shape. Native arrow functoriality and
retract stability reflect quasi-isomorphisms, degreewise quasi-isomorphisms and any
retract-stable property read by a functor. Reader vanishing and zero objects also reflect.
Homology readers therefore give exactness and support reflection without an assumption
that the coefficient functor is exact or that homology preserves arbitrary kernels.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uE vE uI

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable {E : Type uE} [Category.{vE} E]
variable {I : Type uI} (c : ComplexShape I)
variable {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
variable (r : Retract F G)

/-- **The actual coefficient retract lifts to the original mapped complexes.**
For zero-preserving $F,G:C\to D$, a natural retract $F\triangleleft G$ and any
complex shape $c$, native mapping of the original coefficient transformations gives
$F_*\triangleleft G_*$. The identity is the native mapped original retraction equation.

Source: derived here.
-/
def coefficientRetract_mapHomologicalComplex :
    Retract (F.mapHomologicalComplex c) (G.mapHomologicalComplex c) where
  i := r.i.mapHomologicalComplex c
  r := r.r.mapHomologicalComplex c
  retract := by
    rw [← NatTrans.mapHomologicalComplex_comp, r.retract,
      NatTrans.mapHomologicalComplex_id]

/-- **Degreewise quasi-isomorphisms reflect through an actual coefficient retract.**
For zero-preserving $F,G:C\to D$, a natural retract $F\triangleleft G$ and an
original complex map $f:K\to L$ of any shape, assume the four indicated target homologies
exist in degree $i$. If $G_*(f)$ is a quasi-isomorphism there, so is $F_*(f)$.
The native mapped coefficient retract and native short-complex reflection earn the result.

Source: derived here.
-/
theorem coefficientRetract_quasiIsoAt {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I)
    [((F.mapHomologicalComplex c).obj K).HasHomology i]
    [((F.mapHomologicalComplex c).obj L).HasHomology i]
    [((G.mapHomologicalComplex c).obj K).HasHomology i]
    [((G.mapHomologicalComplex c).obj L).HasHomology i]
    [HomologicalComplex.QuasiIsoAt ((G.mapHomologicalComplex c).map f) i] :
    HomologicalComplex.QuasiIsoAt ((F.mapHomologicalComplex c).map f) i :=
  HomologicalComplex.quasiIsoAt_of_retract
    (((coefficientRetract_mapHomologicalComplex c r).map
      (Functor.mapArrowFunctor (HomologicalComplex C c) (HomologicalComplex D c))).app
      (Arrow.mk f)) i

/-- **Quasi-isomorphisms reflect through an actual coefficient retract in every degree.**
For zero-preserving $F,G:C\to D$, a natural retract $F\triangleleft G$ and an
original complex map $f$ of any shape, assume only the four actual target homologies.
If $G_*(f)$ is a quasi-isomorphism, then $F_*(f)$ is one, by the native mapped retract.
No exactness or homology preservation property of the coefficient functors is assumed.

Source: derived here.
-/
theorem coefficientRetract_quasiIso {K L : HomologicalComplex C c} (f : K ⟶ L)
    [∀ i, ((F.mapHomologicalComplex c).obj K).HasHomology i]
    [∀ i, ((F.mapHomologicalComplex c).obj L).HasHomology i]
    [∀ i, ((G.mapHomologicalComplex c).obj K).HasHomology i]
    [∀ i, ((G.mapHomologicalComplex c).obj L).HasHomology i]
    [HomologicalComplex.QuasiIso ((G.mapHomologicalComplex c).map f)] :
    HomologicalComplex.QuasiIso ((F.mapHomologicalComplex c).map f) where
  quasiIsoAt i := coefficientRetract_quasiIsoAt c r f i

/-- **Any native retract-stable reader property reflects along the mapped coefficient retract.**
For a reader $H:\operatorname{Complex}(D,c)\to E$ and a retract-stable morphism
property $P$ in $E$, if $H(G_*f)$ satisfies $P$, then $H(F_*f)$ satisfies $P$.
The reader maps the actual arrow retract; no kernel, exactness or homology preservation
assumption is imposed on $H$.

Source: derived here.
-/
theorem coefficientRetract_reader_reflects
    (H : HomologicalComplex D c ⥤ E) (P : MorphismProperty E) [P.IsStableUnderRetracts]
    {K L : HomologicalComplex C c} (f : K ⟶ L)
    (h : P (H.map ((G.mapHomologicalComplex c).map f))) :
    P (H.map ((F.mapHomologicalComplex c).map f)) :=
  MorphismProperty.of_retract
    ((((coefficientRetract_mapHomologicalComplex c r).map
      (Functor.mapArrowFunctor (HomologicalComplex C c) (HomologicalComplex D c))).app
      (Arrow.mk f)).map H) h

/-- **Vanishing of a read mapped arrow reflects through the actual coefficient retract.**
For a reader $H:\operatorname{Complex}(D,c)\to E$ with zero morphisms in $E$,
$H(G_*f)=0$ implies $H(F_*f)=0$. The actual reader-image arrow retract provides the
factorization through the known zero arrow. The reader need not preserve kernels or zero maps.

Source: derived here.
-/
theorem coefficientRetract_reader_zero [HasZeroMorphisms E]
    (H : HomologicalComplex D c ⥤ E) {K L : HomologicalComplex C c} (f : K ⟶ L)
    (h : H.map ((G.mapHomologicalComplex c).map f) = 0) :
    H.map ((F.mapHomologicalComplex c).map f) = 0 := by
  let a := (((coefficientRetract_mapHomologicalComplex c r).map
    (Functor.mapArrowFunctor (HomologicalComplex C c) (HomologicalComplex D c))).app
    (Arrow.mk f)).map H
  calc
    H.map ((F.mapHomologicalComplex c).map f) =
        H.map ((F.mapHomologicalComplex c).map f) ≫ (a.i.right ≫ a.r.right) := by
      rw [a.retract_right, Category.comp_id]
    _ = (H.map ((F.mapHomologicalComplex c).map f) ≫ a.i.right) ≫ a.r.right :=
      (Category.assoc _ _ _).symm
    _ = (a.i.left ≫ H.map ((G.mapHomologicalComplex c).map f)) ≫ a.r.right := by
      rw [← a.i_w]
    _ = 0 := by rw [h, comp_zero, zero_comp]

/-- **Zero reader objects reflect through the original coefficient retract.**
For a reader $H:\operatorname{Complex}(D,c)\to E$ with zero morphisms and an
original $K$, if $H(G_*K)$ is zero, then $H(F_*K)$ is zero. Mapping the original object
retract suffices; the reader is not assumed to preserve any limits.

Source: derived here.
-/
theorem coefficientRetract_reader_isZero [HasZeroMorphisms E]
    (H : HomologicalComplex D c ⥤ E) (K : HomologicalComplex C c)
    (h : IsZero (H.obj ((G.mapHomologicalComplex c).obj K))) :
    IsZero (H.obj ((F.mapHomologicalComplex c).obj K)) := by
  let a := ((coefficientRetract_mapHomologicalComplex c r).app K).map H
  rw [IsZero.iff_id_eq_zero]
  rw [← a.retract]
  rw [h.eq_of_tgt a.i 0, zero_comp]

/-- **Exactness at an original degree reflects through an actual coefficient retract.**
For zero-preserving $F,G:C\to D$, a natural retract $F\triangleleft G$, and a
category $D$ with native homology, exactness of $G_*K$ at $i$ implies exactness of $F_*K$
there. The actual homology reader maps the original retract; no kernel-preservation property
of homology is used.

Source: derived here.
-/
theorem coefficientRetract_exactAt [CategoryWithHomology D]
    (K : HomologicalComplex C c) (i : I)
    (h : ((G.mapHomologicalComplex c).obj K).ExactAt i) :
    ((F.mapHomologicalComplex c).obj K).ExactAt i := by
  simp only [HomologicalComplex.exactAt_iff,
    ShortComplex.exact_iff_isZero_homology] at h ⊢
  exact coefficientRetract_reader_isZero c r (HomologicalComplex.homologyFunctor D c i) K h

end CategoryTheory.Limits.WeightedKernel
