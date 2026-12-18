/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientKernelRetract
public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractArrowEndomorphisms
public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorNaturality

/-!
# Actual weighted projector comparisons through natural coefficient retracts

Let $F\triangleleft G$ be an original natural coefficient retract between preadditive
categories with kernels and finite biproducts. Assume only that $G$ is additive and preserves
the actual product and primary kernels of a weighted factorization. The smaller functor
earns both properties. The canonical current kernel maps then give a native arrow retract
between the actual weighted primary projectors. Their centralizer actions and any
retract-stable reader property reflect through this original comparison, without assuming
that the reader preserves kernels.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasKernels D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable {E : Type uE} [Category.{vE} E]
variable {F G : C ⥤ D} [G.Additive] (r : Retract F G)
variable {X : C} {n : ℕ} (P : End X) (A T W : Fin n → End X)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ d : End X, T j = d * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable [PreservesLimit (parallelPair P.asHom 0) G]
variable [∀ i, PreservesLimit (parallelPair (A i).asHom 0) G]

local instance smallerCoefficientAdditive : F.Additive := coefficientRetract_additive r

local instance smallerCoefficientProductKernel :
    PreservesLimit (parallelPair P.asHom 0) F := preservesKernel_coefficientRetract r P.asHom

local instance smallerCoefficientFactorKernel (i : Fin n) :
    PreservesLimit (parallelPair (A i).asHom 0) F :=
  preservesKernel_coefficientRetract r (A i).asHom

/-- **Canonical coefficient kernel maps compare the actual weighted primary projectors.**
For $F\triangleleft G$ and an original weighted factorization, if $G$ is additive and
preserves only the actual product and primary kernels, the canonical coefficient kernel
maps induce a native arrow retract from the $F$-primary projector to the $G$-primary projector.
The original coefficient naturality laws earn both squares; smaller preservation is derived.

Source: derived here.
-/
def coefficientProjectorRetractArrow (i : Fin n) :
    RetractArrow
      ((mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
        biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
        (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv)
      ((mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (G.map (A k).asHom)) i ≫
        biproduct.ι (fun k => kernel (G.map (A k).asHom)) i ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv) where
  i := Arrow.homMk (coefficientKernelRetract r P.asHom).i
    (coefficientKernelRetract r P.asHom).i
    (mapFamilyIso_projector_natTrans F G r.i P A T W hAT hTA hAW hdiv htotal i)
  r := Arrow.homMk (coefficientKernelRetract r P.asHom).r
    (coefficientKernelRetract r P.asHom).r
    (mapFamilyIso_projector_natTrans G F r.r P A T W hAT hTA hAW hdiv htotal i)
  retract := by
    apply Arrow.hom_ext
    · exact (coefficientKernelRetract r P.asHom).retract
    · exact (coefficientKernelRetract r P.asHom).retract

/-- **The larger actual weighted projector belongs to the original kernel-retract centralizer.**
For a natural coefficient retract $F\triangleleft G$, the actual $G$-primary projector
commutes with the object-retract projector on $\ker G(P)$. The two canonical coefficient
kernel maps and their earned naturality squares prove this membership, with no expected
commutation or compression premise.

Source: derived here.
-/
theorem coefficientProjector_mem_centralizer (i : Fin n) :
    End.of ((mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom ≫
      biproduct.π (fun k => kernel (G.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (G.map (A k).asHom)) i ≫
      (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv) ∈
    Subring.centralizer
      ({retractEndProjector
        (coefficientProjectorRetractArrow r P A T W hAT hTA hAW hdiv htotal i).left} :
        Set (End (kernel (G.map P.asHom)))) :=
  retractArrow_end_mem_centralizer
    (coefficientProjectorRetractArrow r P A T W hAT hTA hAW hdiv htotal i) rfl rfl

/-- **The actual larger weighted projector compresses to its canonical smaller projector.**
For $F\triangleleft G$, with additivity and actual kernel preservation earned for $F$
from $G$, the object-kernel retract compresses the $G$-primary projector to the $F$-primary
projector. The comparison uses the canonical current kernel maps, not a replacement factory.

Source: derived here.
-/
theorem coefficientProjector_compression (i : Fin n) :
    retractEndCompression
      (coefficientProjectorRetractArrow r P A T W hAT hTA hAW hdiv htotal i).left
      (End.of ((mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (G.map (A k).asHom)) i ≫
        biproduct.ι (fun k => kernel (G.map (A k).asHom)) i ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv)) =
    End.of ((mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
      biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv) :=
  retractArrow_end_compression
    (coefficientProjectorRetractArrow r P A T W hAT hTA hAW hdiv htotal i) rfl

/-- **Every native retract-stable reader property reflects on actual weighted projectors.**
For $F\triangleleft G$, with only the larger actual product and factor kernels preserved,
a reader $H:D\to E$ maps the canonical projector arrow retract. If a retract-stable
property holds for the read $G$-projector, it holds for the read $F$-projector. The reader
need not preserve kernels, zero morphisms or exact sequences.

Source: derived here.
-/
theorem coefficientProjector_reader_reflects (H : D ⥤ E)
    (Q : MorphismProperty E) [Q.IsStableUnderRetracts] (i : Fin n)
    (h : Q (H.map ((mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom ≫
      biproduct.π (fun k => kernel (G.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (G.map (A k).asHom)) i ≫
      (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv))) :
    Q (H.map ((mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
      biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv)) :=
  MorphismProperty.of_retract
    ((coefficientProjectorRetractArrow r P A T W hAT hTA hAW hdiv htotal i).map H) h

/-- **Vanishing under a reader reflects from the actual larger weighted projector.**
For a natural coefficient retract and a reader $H:D\to E$ with zero morphisms in $E$,
if the read $G$-primary projector is zero, then the read $F$-primary projector is zero.
The native arrow-retract factorization proves this without kernel preservation by the reader.

Source: derived here.
-/
theorem coefficientProjector_reader_zero [HasZeroMorphisms E] (H : D ⥤ E) (i : Fin n)
    (h : H.map ((mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom ≫
      biproduct.π (fun k => kernel (G.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (G.map (A k).asHom)) i ≫
      (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv) = 0) :
    H.map ((mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
      biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv) = 0 := by
  let a := (coefficientProjectorRetractArrow r P A T W hAT hTA hAW hdiv htotal i).map H
  rw [retractArrow_factor a, h, zero_comp, comp_zero]

end CategoryTheory.Limits.WeightedKernel
