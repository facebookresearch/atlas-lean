import MathlibExt.Algebra.Module.CoefficientOriginalNativeFamilyTriangleMaps

/-!
# Coefficient transport of unrestricted original family triangles

An arbitrary coefficient functor preserving zero morphisms acts on original class
complexes and their actual native family maps. Its functor laws preserve identity,
composition and homology triangles, without assuming exactness or flatness.

Actual coefficient transformations give native mapped-complex and homology squares.
These are earned naturality statements; mapped homology need not vanish.

Source: original family triangle laws, native `Functor.mapShortComplex`,
`ShortComplex.mapNatTrans`, and native homology-map composition.
-/

noncomputable section

namespace LinearMap

open CategoryTheory CategoryTheory.Limits

universe uI uR uA uA' uB uB' uC uC' uH

variable {I : Type uI} {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {A' : Type uA'} [AddCommGroup A'] [Module R A']
  {B : Type uB} [AddCommGroup B] [Module R B]
  {B' : Type uB'} [AddCommGroup B'] [Module R B']
  {C : Type uC} [AddCommGroup C] [Module R C]
  {C' : Type uC'} [AddCommGroup C'] [Module R C']
  (f₀ : I → A →ₗ[R] B) (f₁ : I → A →ₗ[R] C) (r : I → B →ₗ[R] C)
  (hr : ∀ i, (r i).comp (f₀ i) = f₁ i)
  (f₀' : I → A' →ₗ[R] B') (f₁' : I → A' →ₗ[R] C') (r' : I → B' →ₗ[R] C')
  (hr' : ∀ i, (r' i).comp (f₀' i) = f₁' i)
  (τ : I → A →ₗ[R] A') (β : I → B →ₗ[R] B') (γ : I → C →ₗ[R] C')
  (h₀ : ∀ i, (f₀' i).comp (τ i) = (β i).comp (f₀ i))
  (h₁ : ∀ i, (f₁' i).comp (τ i) = (γ i).comp (f₁ i))

universe uD vD

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (E : ModuleCat.{max uH (max uA uA')} R ⥤ D) [E.PreservesZeroMorphisms]

/-- Any actual coefficient functor preserving zero morphisms transports an original
family map to its mapped original short complexes. No exactness preservation,
homology isomorphism or coefficient flatness is supplied. -/
def coefficientOriginalNativeFamilyMapUnder {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    (coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i).map E ⟶
      (coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j).map E :=
  E.mapShortComplex.map
    (coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F)

/-- Coefficient transport retains original family identity maps.
Source: the earned original identity law and the native short-complex mapping functor identity. -/
theorem coefficientOriginalNativeFamilyMapUnder_id (i : I) :
    coefficientOriginalNativeFamilyMapUnder f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E
      (𝟙 (coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i)) =
        𝟙 ((coefficientOriginalNativeFamilyComplex
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i).map E) := by
  rw [coefficientOriginalNativeFamilyMapUnder, coefficientOriginalNativeFamilyMap_id,
    Functor.map_id]

/-- Coefficient transport retains actual original family composition.
Source: original triangle compatibility and native functor composition, not mapped exactness. -/
theorem coefficientOriginalNativeFamilyMapUnder_comp {i j k : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j)
    (G : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ k) :
    coefficientOriginalNativeFamilyMapUnder f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E (F ≫ G) =
      coefficientOriginalNativeFamilyMapUnder f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E F ≫
      coefficientOriginalNativeFamilyMapUnder f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E G := by
  rw [coefficientOriginalNativeFamilyMapUnder, coefficientOriginalNativeFamilyMap_comp,
    Functor.map_comp]
  rfl

/-- Mapped original homology maps obey the actual coefficient triangle law even
when the coefficient functor loses exactness. Source: mapped original complex-map
composition and native homology composition; no mapped-zero-homology premise is used. -/
theorem coefficientOriginalNativeFamilyMapUnder_homology_triangle {i j k : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j)
    (G : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ k) :
    ShortComplex.homologyMap (coefficientOriginalNativeFamilyMapUnder
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E (F ≫ G)) =
      ShortComplex.homologyMap (coefficientOriginalNativeFamilyMapUnder
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E F) ≫
      ShortComplex.homologyMap (coefficientOriginalNativeFamilyMapUnder
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E G) := by
  rw [coefficientOriginalNativeFamilyMapUnder_comp, ShortComplex.homologyMap_comp]

variable (G : ModuleCat.{max uH (max uA uA')} R ⥤ D) [G.PreservesZeroMorphisms] (α : E ⟶ G)

/-- An actual coefficient transformation commutes with the mapped original family
maps. Source: native coefficient naturality on the three original map components,
without a supplied homology or exactness comparison. -/
theorem coefficientOriginalNativeFamilyMapUnder_coefficient_square {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    coefficientOriginalNativeFamilyMapUnder f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E F ≫
        (coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j)
          .mapNatTrans α =
      (coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i)
        .mapNatTrans α ≫
      coefficientOriginalNativeFamilyMapUnder f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ G F := by
  apply ShortComplex.hom_ext
  · exact α.naturality (coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₁
  · exact α.naturality (coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₂
  · exact α.naturality (coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₃

/-- The actual coefficient square induces its native mapped-homology square.
Source: the proved original mapped-complex square and native homology functor composition. -/
theorem coefficientOriginalNativeFamilyMapUnder_coefficient_homology_square {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    ShortComplex.homologyMap (coefficientOriginalNativeFamilyMapUnder
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ E F) ≫
        ShortComplex.homologyMap ((coefficientOriginalNativeFamilyComplex
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j).mapNatTrans α) =
      ShortComplex.homologyMap ((coefficientOriginalNativeFamilyComplex
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i).mapNatTrans α) ≫
      ShortComplex.homologyMap (coefficientOriginalNativeFamilyMapUnder
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ G F) := by
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp,
    coefficientOriginalNativeFamilyMapUnder_coefficient_square]

end LinearMap
