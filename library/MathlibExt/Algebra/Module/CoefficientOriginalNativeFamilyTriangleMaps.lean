import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedComplexIso

/-!
# Actual original coefficient complex maps and triangles across changing models

Let the original observation and coefficient data vary over an arbitrary index type.
Keep one ring and six independent raw module universes, with a fixed common carrier
height for the entire family. Each original model constructs its actual native snake
input and unrestricted original kernel-class complex.

An actual native map between two of these inputs acts on their native connecting
pieces. The earned original complex isomorphisms transport that map to the original
complexes. Identity, composition and triangle compatibility are consequences of native
functor laws; no chart or model comparison isomorphism is supplied.

Source: actual original model data, native `SnakeInput.functorL₁'`, and the earned
unrestricted original complex isomorphisms.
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

local notation "q₁" => (fun i : I => coefficientObservationQuotientMap
  (f₁ i) (f₁' i) (τ i) (γ i) (h₁ i))
local notation "π₁" => (fun i : I => coefficientComparisonProjection
  (f₀' i) (f₁' i) (r' i) (hr' i))
local notation "k" => (fun i : I => coefficientComparisonKernelMap
  (f₀ i) (f₁ i) (r i) (hr i) (f₀' i) (f₁' i) (r' i) (hr' i)
  (τ i) (β i) (γ i) (h₀ i) (h₁ i))

/-- Each original model in the family constructs the same native coefficient input
at its actual data, in one fixed common carrier category. Source: the existing
original coefficient snake construction, with no new model-record assumptions. -/
def coefficientOriginalNativeFamilyInput.{uI, uR, uA, uA', uB, uB', uC, uC', uH} (i : I) :
    ShortComplex.SnakeInput (ModuleCat.{max uH (max uA uA')} R) :=
  coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    (f₀ i) (f₁ i) (r i) (hr i) (f₀' i) (f₁' i) (r' i) (hr' i)
    (τ i) (β i) (γ i) (h₀ i) (h₁ i)

/-- Each family model has its actual unrestricted original kernel-class complex.
Source: the existing native-exactness construction, without source projectivity
or section choice. -/
def coefficientOriginalNativeFamilyComplex.{uI, uR, uA, uA', uB, uB', uC, uC', uH} (i : I) :
    ShortComplex (ModuleCat.{max uH (max uA uA')} R) :=
  coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
    (f₀ i) (f₁ i) (r i) (hr i) (f₀' i) (f₁' i) (r' i) (hr' i)
    (τ i) (β i) (γ i) (h₀ i) (h₁ i)

/-- An actual native map between two original family inputs induces their original
complex map through the earned actual complex isomorphisms. Source: the native
connecting-piece functor and original unrestricted complex identification. -/
def coefficientOriginalNativeFamilyMap {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j :=
  (coefficientOriginalNativeKernelClassComplexIso.{uR, uA, uA', uB, uB', uC, uC', uH}
    (f₀ i) (f₁ i) (r i) (hr i) (f₀' i) (f₁' i) (r' i) (hr' i)
    (τ i) (β i) (γ i) (h₀ i) (h₁ i)).hom ≫
      ShortComplex.SnakeInput.functorL₁'.map F ≫
  (coefficientOriginalNativeKernelClassComplexIso.{uR, uA, uA', uB, uB', uC, uC', uH}
    (f₀ j) (f₁ j) (r j) (hr j) (f₀' j) (f₁' j) (r' j) (hr' j)
    (τ j) (β j) (γ j) (h₀ j) (h₁ j)).inv

/-- Native identity induces identity of every unrestricted original family complex.
Source: the native connecting-piece functor identity and earned actual inverse identities. -/
theorem coefficientOriginalNativeFamilyMap_id (i : I) :
    coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
      (𝟙 (coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i)) =
        𝟙 (coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i) := by
  simp [coefficientOriginalNativeFamilyMap]

/-- Composable actual native family maps compose their unrestricted original
complex maps. Source: native functor composition and the intermediate original
complex inverse identities; no desired triangle equation is assumed. -/
theorem coefficientOriginalNativeFamilyMap_comp {i j k : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j)
    (G : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ k) :
    coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (F ≫ G) =
      coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F ≫
      coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ G := by
  simp [coefficientOriginalNativeFamilyMap, Category.assoc]

/-- Every original family map satisfies its actual connecting square on the
unrestricted original complex. Source: its native short-complex morphism structure,
not an assumed raw connecting equality. -/
theorem coefficientOriginalNativeFamilyMap_connecting_square {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    (coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₂ ≫
        (coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j).g =
      (coefficientOriginalNativeFamilyComplex f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i).g ≫
        (coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₃ :=
  (coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).comm₂₃

/-- The original family homology maps satisfy the actual triangle composition law.
Source: the earned original complex-map composition and native homology functor composition. -/
theorem coefficientOriginalNativeFamilyMap_homology_triangle {i j k : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j)
    (G : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ k) :
    ShortComplex.homologyMap (coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (F ≫ G)) =
      ShortComplex.homologyMap (coefficientOriginalNativeFamilyMap
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F) ≫
      ShortComplex.homologyMap (coefficientOriginalNativeFamilyMap
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ G) := by
  rw [coefficientOriginalNativeFamilyMap_comp, ShortComplex.homologyMap_comp]

/-- An actual family map induces the original raw second-kernel class map
through canonical up/down coordinates. Source: its actual original complex component,
not an assumed raw naturality map or projective lifting structure. -/
def coefficientOriginalNativeFamilyKernelMap {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    (q₁ i).ker →ₗ[R] (q₁ j).ker :=
  (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (q₁ j).ker ≃ₗ[R] (q₁ j).ker).toLinearMap.comp
    ((coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₂.hom.comp
      (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (q₁ i).ker ≃ₗ[R] (q₁ i).ker)
        .symm.toLinearMap)

/-- The same actual family map induces the original raw connecting-quotient map.
Source: its actual third original complex component and canonical module down/up coordinates. -/
def coefficientOriginalNativeFamilyCokernelMap {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    ((π₁ i).ker ⧸ (k i).range) →ₗ[R] ((π₁ j).ker ⧸ (k j).range) :=
  (ULift.moduleEquiv : ULift.{max uH (max uA uA')} ((π₁ j).ker ⧸ (k j).range) ≃ₗ[R]
    ((π₁ j).ker ⧸ (k j).range)).toLinearMap.comp
    ((coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₃.hom.comp
      (ULift.moduleEquiv : ULift.{max uH (max uA uA')} ((π₁ i).ker ⧸ (k i).range) ≃ₗ[R]
        ((π₁ i).ker ⧸ (k i).range)).symm.toLinearMap)

/-- Original unrestricted connecting classes satisfy the actual changing-model
square \(C(F)D_i=D_jK(F)\). Source: the transported original short-complex square
and canonical down/up coordinates, without projectivity or an equality premise. -/
theorem coefficientOriginalNativeFamilyConnecting_naturality {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    (coefficientOriginalNativeFamilyCokernelMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).comp
      (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
        (f₀ i) (f₁ i) (r i) (hr i) (f₀' i) (f₁' i) (r' i) (hr' i)
        (τ i) (β i) (γ i) (h₀ i) (h₁ i)) =
      (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
        (f₀ j) (f₁ j) (r j) (hr j) (f₀' j) (f₁' j) (r' j) (hr' j)
        (τ j) (β j) (γ j) (h₀ j) (h₁ j)).comp
      (coefficientOriginalNativeFamilyKernelMap
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F) := by
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f => (f (ULift.up x)).down)
    (coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).comm₂₃
  exact h.symm

/-- Identity of a native family model induces identity of its original raw kernel
class module. Source: earned original complex-map identity and canonical coordinates. -/
theorem coefficientOriginalNativeFamilyKernelMap_id (i : I) :
    coefficientOriginalNativeFamilyKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
      (𝟙 (coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i)) =
        LinearMap.id := by
  apply LinearMap.ext
  intro x
  change ((coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (𝟙 (coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i)))
      .τ₂ (ULift.up x)).down = x
  rw [coefficientOriginalNativeFamilyMap_id]
  rfl

/-- Identity induces identity of the original raw connecting-quotient class module.
Source: earned original complex-map identity and canonical quotient coordinates. -/
theorem coefficientOriginalNativeFamilyCokernelMap_id (i : I) :
    coefficientOriginalNativeFamilyCokernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
      (𝟙 (coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i)) =
        LinearMap.id := by
  apply LinearMap.ext
  intro x
  change ((coefficientOriginalNativeFamilyMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (𝟙 (coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i)))
      .τ₃ (ULift.up x)).down = x
  rw [coefficientOriginalNativeFamilyMap_id]
  rfl

/-- Composable actual family maps compose the original raw kernel maps.
Source: earned original complex-map composition and literal common-carrier coordinates. -/
theorem coefficientOriginalNativeFamilyKernelMap_comp {i j k : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j)
    (G : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ k) :
    coefficientOriginalNativeFamilyKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (F ≫ G) =
      (coefficientOriginalNativeFamilyKernelMap
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ G).comp
      (coefficientOriginalNativeFamilyKernelMap
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F) := by
  apply LinearMap.ext
  intro x
  change ((coefficientOriginalNativeFamilyMap
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (F ≫ G)).τ₂ (ULift.up x)).down = _
  rw [coefficientOriginalNativeFamilyMap_comp]
  rfl

/-- Composable actual family maps compose the original raw quotient maps.
Source: earned original complex-map composition and actual quotient class coordinates. -/
theorem coefficientOriginalNativeFamilyCokernelMap_comp {i j k : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j)
    (G : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ k) :
    coefficientOriginalNativeFamilyCokernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (F ≫ G) =
      (coefficientOriginalNativeFamilyCokernelMap
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ G).comp
      (coefficientOriginalNativeFamilyCokernelMap
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F) := by
  apply LinearMap.ext
  intro x
  change ((coefficientOriginalNativeFamilyMap
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (F ≫ G)).τ₃ (ULift.up x)).down = _
  rw [coefficientOriginalNativeFamilyMap_comp]
  rfl

/-- Every actual original family map induces the zero homology map, because its
source exactness is an earned consequence of native exactness. No homology
vanishing is assumed. Source: actual original class exactness and native zero-source equality. -/
theorem coefficientOriginalNativeFamilyMap_homology_zero {i j : I}
    (F : coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ i ⟶
      coefficientOriginalNativeFamilyInput f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ j) :
    ShortComplex.homologyMap (coefficientOriginalNativeFamilyMap
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F) = 0 := by
  exact (coefficientOriginalNativeKernelClassComplex_homology_isZero
    (f₀ i) (f₁ i) (r i) (hr i) (f₀' i) (f₁' i) (r' i) (hr' i)
    (τ i) (β i) (γ i) (h₀ i) (h₁ i)).eq_of_src _ _

end LinearMap
