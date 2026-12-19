/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativePeriodNormMaps
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Finite operator norms on actual chosen limits

A chosen limit in a preadditive category carries the norm of each actual
diagram endomorphism. Its equality with the limit map of the diagram norm
follows from the native projection equations. No exactness of limits,
vanishing of a derived limit, or comparison model is required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uJ vJ uC vC

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Preadditive C] [HasLimitsOfShape J C]

/-- **Finite norms descend to the actual chosen limit.**
For a diagram `A : J ⥤ C` in a preadditive category admitting `J`-limits,
an actual endomorphism `θ : A ⟶ A`, and `e,k : ℕ`,
\[
 \lim(N_{e,k}(\theta))=N_{e,k}(\lim(\theta)).
\]
Both sides act on the native chosen object `limit A`. Additivity follows
from its projection characteristics and requires no exact-limit hypothesis.

Source: native limit extensionality and the published additive norm law. -/
theorem limMap_normMap {A : J ⥤ C} (θ : A ⟶ A) (e k : ℕ) :
    limMap (normMap θ e k) = normMap (limMap θ) e k := by
  letI : (lim : (J ⥤ C) ⥤ C).Additive := {
    map_add := by
      intro A B f g
      change limMap (f + g) = limMap f + limMap g
      apply limit.hom_ext
      intro j
      rw [limMap_π, Preadditive.add_comp, limMap_π, limMap_π]
      change limit.π A j ≫ (f.app j + g.app j) =
        limit.π A j ≫ f.app j + limit.π A j ≫ g.app j
      exact Preadditive.comp_add _ _ _ }
  exact map_normMap (lim : (J ⥤ C) ⥤ C) θ e k

/-- **An actual operator intertwiner carries every limit norm.**
For diagrams `A,B : J ⥤ C`, operators `θ,ψ`, and a diagram map `f : A ⟶ B`
with `θ ≫ f = f ≫ ψ`, the native chosen limit maps satisfy
\[
 N_{e,k}(\lim\theta)\lim f=\lim f\,N_{e,k}(\lim\psi).
\]
The hypothesis is the original diagram square, rather than an assumed
square between norms or comparison isomorphisms.

Source: native functoriality of lim and operator norm naturality. -/
theorem limMap_normMap_naturality {A B : J ⥤ C}
    (θ : A ⟶ A) (ψ : B ⟶ B) (f : A ⟶ B)
    (h : θ ≫ f = f ≫ ψ) (e k : ℕ) :
    normMap (limMap θ) e k ≫ limMap f =
      limMap f ≫ normMap (limMap ψ) e k := by
  apply normMap_naturality
  change (lim : (J ⥤ C) ⥤ C).map θ ≫ lim.map f = lim.map f ≫ lim.map ψ
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- **Every native limit projection retains the actual diagram norm.**
For a diagram `A : J ⥤ C`, an operator `θ : A ⟶ A`, `e,k : ℕ`, and `j : J`,
\[
 N_{e,k}(\lim\theta)\pi_j=\pi_jN_{e,k}(\theta_j).
\]
The comparison uses the original native projection at `j` and actual
component of the diagram endomorphism.

Source: limMap_normMap, native limit projection naturality and evaluation. -/
@[reassoc] theorem limMap_normMap_π {A : J ⥤ C}
    (θ : A ⟶ A) (e k : ℕ) (j : J) :
    normMap (limMap θ) e k ≫ limit.π A j =
      limit.π A j ≫ normMap (θ.app j) e k := by
  rw [← limMap_normMap, limMap_π]
  have h := map_normMap ((evaluation J C).obj j) θ e k
  change (normMap θ e k).app j = normMap (θ.app j) e k at h
  rw [h]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
