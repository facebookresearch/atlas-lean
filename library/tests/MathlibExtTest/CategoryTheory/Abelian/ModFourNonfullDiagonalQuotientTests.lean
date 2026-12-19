/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourMappedCohomologyQuotientTests
public import Mathlib.CategoryTheory.Products.Basic

/-!
# A genuine nonfull coefficient functor on nonflat mod-four quotient classes

The actual native diagonal functor into the product category is not full: the pair
$(\mathrm{id}_M,0)$ is not the image of one original module morphism. Nevertheless,
projection onto the first coordinate recovers the original cohomology class, so
the mapped positive classes remain nonzero. The actual first-coordinate coefficient
is noninvertible, while the earned quotient coefficient rectangle still applies.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonfullDiagonalQuotient

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourInjectiveModelExactFunctor
open MathlibExtTest.ModFourMappedCohomologyQuotient

local instance productPreadditive : Preadditive (C × C) where
  homGroup _ _ := inferInstance
  add_comp P Q R f g h := by
    apply Prod.ext
    · change (f.1 + g.1) ≫ h.1 = f.1 ≫ h.1 + g.1 ≫ h.1
      simp only [Preadditive.add_comp]
    · change (f.2 + g.2) ≫ h.2 = f.2 ≫ h.2 + g.2 ≫ h.2
      simp only [Preadditive.add_comp]
  comp_add P Q R f g h := by
    apply Prod.ext
    · change f.1 ≫ (g.1 + h.1) = f.1 ≫ g.1 + f.1 ≫ h.1
      simp only [Preadditive.comp_add]
    · change f.2 ≫ (g.2 + h.2) = f.2 ≫ g.2 + f.2 ≫ h.2
      simp only [Preadditive.comp_add]

local instance diagonalAdditive : (Functor.diag C).Additive where
  map_add := by intros; rfl

local instance firstProjectionAdditive : (CategoryTheory.Prod.fst C C).Additive where
  map_add := by intros; rfl

/-- **The actual native diagonal coefficient functor is not full.**
Fix $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$ with reduction action,
$C=\operatorname{ModuleCat}_R$ and the native diagonal $\Delta:C\to C\times C$.
The actual pair $(\mathrm{id}_M,0):(M,M)\to(M,M)$ cannot equal $\Delta(f)=(f,f)$,
since its two coordinates would force $\mathrm{id}_M=0$ and hence $1=0$ in $M$.
Thus $\neg\operatorname{Full}(\Delta)$.

Source: derived here. -/
lemma diagonal_not_full : ¬ (Functor.diag C).Full := by
  intro h
  letI := h
  let v : (Functor.diag C).obj M ⟶ (Functor.diag C).obj M :=
    CategoryTheory.Prod.mkHom (𝟙 M) (0 : M ⟶ M)
  have e := (Functor.diag C).map_preimage v
  have e₁ := congrArg (fun f : (M, M) ⟶ (M, M) => f.1) e
  have e₂ := congrArg (fun f : (M, M) ⟶ (M, M) => f.2) e
  have hz : (𝟙 M) = (0 : M ⟶ M) := e₁.symm.trans e₂
  have h₁ : (1 : M₀) = 0 := congrArg (fun f : M ⟶ M => f (1 : M₀)) hz
  exact (by decide : (1 : M₀) ≠ 0) h₁

/-- **First projection recovers the actual original cohomology quotient class.**
For $C=\operatorname{ModuleCat}_{\mathbb Z/4}$, native diagonal $\Delta$ and native
first projection $\pi_1:C\times C\to C$, fix integer complexes $K,L$,
$n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(K,L)$. Native component maps give
$H^n_{\pi_1}(H^n_\Delta x)=x$ as the original quotient class.
This equation is earned on cocycles and does not assume a cohomology inverse.

Source: derived here. -/
lemma firstProjection_diagonal {K L : CochainComplex C ℤ} {n : ℤ}
    (x : CohomologyClass K L n) :
    CohomologyClass.mapFunctorAddHom (CategoryTheory.Prod.fst C C)
        (CohomologyClass.mapFunctorAddHom (Functor.diag C) x) = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [CohomologyClass.mapFunctorAddHom_mk]
  apply congrArg CohomologyClass.mk
  apply Subtype.ext
  ext p q hpq
  rfl

/-- **The nonfull native diagonal is injective on the actual cohomology quotient.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z/4}$, integer complexes $K,L$ and
$n\in\mathbb Z$. The native diagonal $\Delta$ is not full, but the proved first
projection recovery gives injectivity of $H^n_\Delta$ on the original quotient.

Source: derived here. -/
lemma diagonal_quotient_injective {K L : CochainComplex C ℤ} {n : ℤ} :
    Function.Injective (CohomologyClass.mapFunctorAddHom (Functor.diag C) :
      CohomologyClass K L n → CohomologyClass _ _ n) := by
  intro x y h
  have e := congrArg (CohomologyClass.mapFunctorAddHom (CategoryTheory.Prod.fst C C)) h
  rwa [firstProjection_diagonal, firstProjection_diagonal] at e

/-- **The actual nonfull diagonal retains every original positive mod-four class.**
Let $R=\mathbb Z/4$, nonflat quotient $M=\mathbb Z/2$ with reduction action,
$I$ an actual injective resolution of $M$, and $n\in\mathbb N$.
Let $z_{I,n}$ represent $e_{n+1}$ with $e_1=[M\xrightarrow{1\mapsto2}R\to M]$
and $e_{r+2}=e_1;e_{r+1}$. For the native nonfull diagonal $\Delta$,
$x_{\Delta,I,n}=H^{n+1}_\Delta[z_{I,n}]\ne0$ by actual first projection recovery.

Source: derived here. -/
lemma diagonal_positiveMappedClass_ne_zero (I : InjectiveResolution M) (n : ℕ) :
    positiveMappedClass (Functor.diag C) I n ≠ 0 := by
  intro h
  apply positiveCocycle_class_ne_zero I n
  have e := congrArg (CohomologyClass.mapFunctorAddHom (CategoryTheory.Prod.fst C C)) h
  dsimp only [positiveMappedClass] at e
  rwa [firstProjection_diagonal, map_zero] at e

/-- **The actual first-coordinate operator is a natural diagonal coefficient.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z/4}$ and native diagonal $\Delta:C\to C\times C$.
The original coefficient $\varepsilon:\Delta\to\Delta$ has
$\varepsilon_X=(\mathrm{id}_X,0)$. Each coordinate satisfies the native naturality
equation, so this is an actual coefficient transformation.

Source: derived here. -/
def firstCoordinateCoefficient : Functor.diag C ⟶ Functor.diag C where
  app X := CategoryTheory.Prod.mkHom (𝟙 X) (0 : X ⟶ X)
  naturality X Y f := by
    apply Prod.ext
    · change f ≫ 𝟙 Y = 𝟙 X ≫ f
      simp only [Category.comp_id, Category.id_comp]
    · change f ≫ 0 = 0 ≫ f
      simp only [comp_zero, zero_comp]

/-- **The actual first-coordinate coefficient is noninvertible on the original quotient module.**
For $R=\mathbb Z/4$, nonzero quotient $M=\mathbb Z/2$ and native diagonal $\Delta$,
$\varepsilon_M=(\mathrm{id}_M,0)$ is not an isomorphism. Otherwise its image under
the native second projection would make the zero endomorphism of $M$ invertible,
forcing $\mathrm{id}_M=0$ and contradicting the value one.

Source: derived here. -/
lemma firstCoordinateCoefficient_not_isIso : ¬ IsIso (firstCoordinateCoefficient.app M) := by
  intro h
  letI := h
  haveI : IsIso (0 : M ⟶ M) :=
    inferInstanceAs (IsIso ((CategoryTheory.Prod.snd C C).map
      (firstCoordinateCoefficient.app M)))
  have hz : (𝟙 M) = (0 : M ⟶ M) :=
    (cancel_mono (0 : M ⟶ M)).1 (by simp only [comp_zero])
  have h₁ : (1 : M₀) = 0 := congrArg (fun f : M ⟶ M => f (1 : M₀)) hz
  exact (by decide : (1 : M₀) ≠ 0) h₁

/-- **The noninvertible actual coefficient obeys the mapped positive quotient rectangle.**
Fix the nonflat $\mathbb Z/4$ quotient $M=\mathbb Z/2$, an actual injective model
$I$, $n\in\mathbb N$, native nonfull diagonal $\Delta$ and noninvertible
coefficient $\varepsilon_X=(\mathrm{id}_X,0)$. Its actual induced complex maps give
$\varepsilon_{I*}(x_{\Delta,I,n})=\varepsilon_{M[0]}^*(x_{\Delta,I,n})$.
The class $x_{\Delta,I,n}$ is genuinely nonzero in every positive degree.

Source: derived here. -/
lemma firstCoordinate_positiveMappedClass_rectangle (I : InjectiveResolution M) (n : ℕ) :
    CohomologyClass.postcompAddHom
        ((firstCoordinateCoefficient.mapHomologicalComplex (.up ℤ)).app I.cochainComplex)
        (positiveMappedClass (Functor.diag C) I n) =
      CohomologyClass.precompAddHom
        ((firstCoordinateCoefficient.mapHomologicalComplex (.up ℤ)).app
          ((CochainComplex.singleFunctor C 0).obj M))
        (positiveMappedClass (Functor.diag C) I n) :=
  CohomologyClass.mapFunctorAddHom_natTrans (Functor.diag C) firstCoordinateCoefficient
    (.mk (positiveCocycle I n))

end MathlibExtTest.ModFourNonfullDiagonalQuotient
