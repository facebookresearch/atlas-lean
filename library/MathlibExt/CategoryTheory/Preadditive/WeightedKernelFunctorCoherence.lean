/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coherence of the actual kernel comparison under coefficient functors

For categories with zero morphisms, a functor preserving zero morphisms has the native
comparison $F(\ker f)\to\ker F(f)$. Its identity, composition and natural-transformation
laws follow from the original kernel inclusion. Kernel preservation is required only when
using the inverse of this comparison, and only for the particular arrow under discussion.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
variable {X Y : C} (f : X ⟶ Y) [HasKernel f]

/-- **The identity coefficient functor gives the identity kernel comparison.**
For an arrow $f:X\to Y$ with a kernel in a category with zero morphisms, the comparison
$\ker f\to\ker f$ induced by the identity functor retains the original inclusion.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem kernelComparison_identity :
    kernelComparison f (𝟭 C) = 𝟙 (kernel f) := by
  apply (cancel_mono (kernel.ι f)).mp
  simp only [kernelComparison_comp_ι, Functor.id_map, Category.id_comp]

/-- **Kernel comparison respects composition of coefficient functors.**
For zero-preserving functors $F:C\to D$ and $G:D\to E$, with the indicated kernels,
$\kappa_{GF,f}=G(\kappa_{F,f})\kappa_{G,Ff}$. No kernel-preservation assumption is
needed for this equality of the original comparison arrows.

Source: derived here.
-/
@[reassoc] theorem kernelComparison_compose
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [HasKernel (F.map f)] [HasKernel (G.map (F.map f))] :
    kernelComparison f (F ⋙ G) =
      G.map (kernelComparison f F) ≫ kernelComparison (F.map f) G := by
  apply (cancel_mono (kernel.ι (G.map (F.map f)))).mp
  simp only [Category.assoc, kernelComparison_comp_ι, ← G.map_comp, Functor.comp_map]

/-- **A natural transformation commutes with the actual kernel comparison.**
For zero-preserving $F,G:C\to D$ and $\tau:F\Rightarrow G$, the native map
$\ker Ff\to\ker Gf$ comes from the square $Ff\,\tau_Y=\tau_X\,Gf$.
Its composite with $\kappa_{F,f}$ equals $\tau_{\ker f}\,\kappa_{G,f}$.

Source: derived here.
-/
@[reassoc] theorem kernelComparison_natTrans
    (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [HasKernel (F.map f)] [HasKernel (G.map f)] (τ : F ⟶ G) :
    kernelComparison f F ≫
        kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) =
      τ.app (kernel f) ≫ kernelComparison f G := by
  apply (cancel_mono (kernel.ι (G.map f))).mp
  calc
    (kernelComparison f F ≫
        kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f)) ≫
        kernel.ι (G.map f) =
      kernelComparison f F ≫ (kernel.ι (F.map f) ≫ τ.app X) := by
        simp only [Category.assoc, kernel.map, kernel.lift_ι]
    _ = (kernelComparison f F ≫ kernel.ι (F.map f)) ≫ τ.app X :=
      (Category.assoc _ _ _).symm
    _ = F.map (kernel.ι f) ≫ τ.app X := by rw [kernelComparison_comp_ι]
    _ = τ.app (kernel f) ≫ G.map (kernel.ι f) := τ.naturality (kernel.ι f)
    _ = τ.app (kernel f) ≫ (kernelComparison f G ≫ kernel.ι (G.map f)) := by
      rw [kernelComparison_comp_ι]
    _ = (τ.app (kernel f) ≫ kernelComparison f G) ≫ kernel.ι (G.map f) :=
      (Category.assoc _ _ _).symm

/-- **The inverse comparison has the same natural-transformation law.**
For zero-preserving $F,G:C\to D$ preserving the kernel of the particular arrow $f$, and
$\tau:F\Rightarrow G$, the native kernel map followed by the inverse $G$-comparison is
$\kappa_{F,f}^{-1}\,\tau_{\ker f}$. Preservation at unrelated arrows is not required.

Source: derived here.
-/
@[reassoc] theorem preservesKernel_inv_natTrans
    (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair f 0) F] [PreservesLimit (parallelPair f 0) G]
    (τ : F ⟶ G) :
    kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        (PreservesKernel.iso G f).inv =
      (PreservesKernel.iso F f).inv ≫ τ.app (kernel f) := by
  apply (cancel_epi (PreservesKernel.iso F f).hom).mp
  simp only [← Category.assoc, PreservesKernel.iso_hom, kernelComparison_natTrans]
  simp only [Category.assoc, ← PreservesKernel.iso_hom, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc, Category.comp_id]

/-- **Kernel preservation composes at the original arrow and its actual image.**
For zero-preserving $F:C\to D$ and $G:D\to E$, preservation of $\ker f$ by $F$
and of $\ker Ff$ by $G$ implies preservation of $\ker f$ by $GF$. The proof uses the
actual comparison composition, whose two factors are native isomorphisms.

Source: derived here.
-/
theorem preservesKernel_compose
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair f 0) F]
    [PreservesLimit (parallelPair (F.map f) 0) G] :
    PreservesLimit (parallelPair f 0) (F ⋙ G) := by
  letI : IsIso (kernelComparison f (F ⋙ G)) := by
    rw [kernelComparison_compose f F G]
    infer_instance
  exact PreservesKernel.of_iso_comparison (F ⋙ G) f

end CategoryTheory.Limits.WeightedKernel
