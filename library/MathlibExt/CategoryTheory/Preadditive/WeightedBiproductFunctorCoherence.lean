/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Coefficient coherence of native finite-biproduct comparison arrows

For categories with zero morphisms and the indicated finite biproducts, the native
comparison $F(\bigoplus_iX_i)\to\bigoplus_iF(X_i)$ respects identity, composition
and natural transformations of coefficient functors. These are equations between the
original comparison arrows, and do not assume their invertibility. Additive functors,
including native homology functors, give invertible biproduct comparisons independently
of any assertion about preservation of arbitrary kernels.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uE vE uJ

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
variable {J : Type uJ} [Fintype J] (X : J → C) [HasBiproduct X]

/-- **The identity coefficient functor gives the original biproduct comparison.**
For a finite family $X_i$ in a category with zero morphisms and its indicated biproduct,
the comparison induced by the identity functor is the identity on the original biproduct.
This requires no preservation hypothesis at any kernel.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem biproductComparison_identity :
    (𝟭 C).biproductComparison X = 𝟙 (⨁ X) := by
  apply biproduct.hom_ext
  intro i
  simp only [Functor.biproductComparison_π, Functor.id_map, Category.id_comp]

/-- **Finite-biproduct comparison respects coefficient functor composition.**
For zero-preserving $F:C\to D$ and $G:D\to E$, with the indicated source and
image biproducts, the comparison for $GF$ is $G$ of the $F$-comparison followed by
the $G$-comparison. The original projection arrows prove this equation directly.

Source: derived here.
-/
@[reassoc] theorem biproductComparison_compose
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [HasBiproduct (F.obj ∘ X)] [HasBiproduct (G.obj ∘ F.obj ∘ X)] :
    (F ⋙ G).biproductComparison X =
      G.map (F.biproductComparison X) ≫ G.biproductComparison (F.obj ∘ X) := by
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, Functor.biproductComparison_π, ← G.map_comp,
    Functor.comp_map]

/-- **A natural coefficient transformation commutes with the native biproduct comparison.**
For zero-preserving $F,G:C\to D$ and $\tau:F\Rightarrow G$, with all indicated
finite biproducts, the $F$-comparison followed by the biproduct of $\tau_{X_i}$ is
$\tau_{\bigoplus X_i}$ followed by the $G$-comparison. This uses only the original
projection naturality of $\tau$, not a supplied comparison square.

Source: derived here.
-/
@[reassoc] theorem biproductComparison_natTrans
    (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [HasBiproduct (F.obj ∘ X)] [HasBiproduct (G.obj ∘ X)] (τ : F ⟶ G) :
    F.biproductComparison X ≫ biproduct.map (fun i => τ.app (X i)) =
      τ.app (⨁ X) ≫ G.biproductComparison X := by
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, biproduct.map_π, Functor.biproductComparison_π,
    Functor.biproductComparison_π_assoc]
  exact τ.naturality (biproduct.π X i)

/-- **Two coefficient transformations compose componentwise on the finite biproduct.**
For $F,G,H:C\to D$ preserving zero morphisms, with the indicated finite biproducts,
the biproduct of the components of $\tau\upsilon$ is the composite of their
biproduct maps. This fixes the actual coefficient order used by projector transport.

Source: derived here.
-/
@[reassoc] theorem biproduct_natTrans_compose
    (F G H : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms] [HasBiproduct (F.obj ∘ X)]
    [HasBiproduct (G.obj ∘ X)] [HasBiproduct (H.obj ∘ X)]
    (τ : F ⟶ G) (υ : G ⟶ H) :
    biproduct.map (fun i => τ.app (X i) ≫ υ.app (X i)) =
      biproduct.map (fun i => τ.app (X i)) ≫ biproduct.map (fun i => υ.app (X i)) := by
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, biproduct.map_π, biproduct.map_π_assoc]

end CategoryTheory.Limits.WeightedKernel
