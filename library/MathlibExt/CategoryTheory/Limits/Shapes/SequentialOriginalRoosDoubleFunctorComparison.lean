/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleComplex
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeDoubleAdditiveFunctor
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Actual additive-functor cochain comparison for the original Roos complex

The already public original product comparison and difference square give
an actual map of native double complexes. The native additive-functor
double Iso turns this into a comparison from the mapped original complex.
Coefficient and transformation naturality need no product preservation.
The optional Iso statement uses only preservation of the actual product diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD uE vE

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D] (F : C ⥤ D) [F.Additive]

/-- **Actual native double comparison of the mapped original difference.**
Here $C,D$ are preadditive with zero objects and countable products, $F:C\to D$
is additive and $A:\mathbb N^{\mathrm{op}}\to C$. The public comparison
$\Phi_A:F(P(A))\to P(AF)$ gives an actual native cochain map
$\operatorname{double}(F(D_A))\to\mathcal R(AF)$, using its proved difference square.

Source: derived here.
-/
def originalRoosMappedDifferenceComparison (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.double (F.map (sequentialDifference A))
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      originalRoosComplex (A ⋙ F) :=
  HomologicalComplex.mkHomFromDouble
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide : (0 : ℤ) ≠ 1)
    (SequentialRoos.productComparison F A ≫ (originalRoosTermZero (A ⋙ F)).inv)
    (SequentialRoos.productComparison F A ≫ (originalRoosTermOne (A ⋙ F)).inv)
    (by
      simpa only [originalRoosComplex_d, Category.assoc, Iso.inv_hom_id_assoc] using
        congrArg (fun q => q ≫ (originalRoosTermOne (A ⋙ F)).inv)
          (SequentialRoos.productComparison_difference F A).symm)
    (by
      intro k hk
      rw [originalRoosComplex_d_zero_source (A ⋙ F) 1 k (by decide), comp_zero])

/-- **Degree-zero mapped-difference comparison has the actual original product map.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding local data. Its degree-zero component is
$e_0^{F(D_A)};\Phi_A;(e_0^{AF})^{-1}$.

Source: derived here.
-/
@[simp]
theorem originalRoosMappedDifferenceComparison_zero (A : ℕᵒᵖ ⥤ C) :
    (originalRoosMappedDifferenceComparison F A).f 0 =
      (HomologicalComplex.doubleXIso₀ (F.map (sequentialDifference A))
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).hom ≫
      SequentialRoos.productComparison F A ≫ (originalRoosTermZero (A ⋙ F)).inv := by
  simp only [originalRoosMappedDifferenceComparison, HomologicalComplex.mkHomFromDouble_f₀]

/-- **Degree-one mapped-difference comparison has the actual original product map.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding local data. Its degree-one component is
$e_1^{F(D_A)};\Phi_A;(e_1^{AF})^{-1}$.

Source: derived here.
-/
@[simp]
theorem originalRoosMappedDifferenceComparison_one (A : ℕᵒᵖ ⥤ C) :
    (originalRoosMappedDifferenceComparison F A).f 1 =
      (HomologicalComplex.doubleXIso₁ (F.map (sequentialDifference A))
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom ≫
      SequentialRoos.productComparison F A ≫ (originalRoosTermOne (A ⋙ F)).inv := by
  simp only [originalRoosMappedDifferenceComparison, HomologicalComplex.mkHomFromDouble_f₁]

/-- **Actual additive-functor comparison from the mapped original native Roos complex.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding local data. The native double/functor Iso and
the actual product difference comparison give
$\mathfrak c_{F,A}:F_*\mathcal R(A)\to\mathcal R(AF)$.
No product or homology preservation is assumed.

Source: derived here.
-/
def originalRoosFunctorComparison (A : ℕᵒᵖ ⥤ C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A) ⟶
      originalRoosComplex (A ⋙ F) :=
  (HomologicalComplex.doubleAdditiveFunctorIso F (sequentialDifference A)).hom ≫
    originalRoosMappedDifferenceComparison F A

/-- **The actual degree-zero functor comparison retains the original native product comparison.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding data. Then
$\mathfrak c_{F,A}^{0}=F(e_0^A);\Phi_A;(e_0^{AF})^{-1}$.

Source: derived here.
-/
@[simp]
theorem originalRoosFunctorComparison_zero (A : ℕᵒᵖ ⥤ C) :
    (originalRoosFunctorComparison F A).f 0 =
      F.map (originalRoosTermZero A).hom ≫ SequentialRoos.productComparison F A ≫
        (originalRoosTermZero (A ⋙ F)).inv := by
  simp only [originalRoosFunctorComparison, HomologicalComplex.comp_f,
    HomologicalComplex.doubleAdditiveFunctorIso_hom_zero,
    HomologicalComplex.doubleAdditiveTermIso_zero, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, originalRoosMappedDifferenceComparison_zero, Category.assoc,
    Iso.inv_hom_id_assoc, originalRoosTermZero]

/-- **The actual degree-one functor comparison retains the original native product comparison.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding data. Then
$\mathfrak c_{F,A}^{1}=F(e_1^A);\Phi_A;(e_1^{AF})^{-1}$.

Source: derived here.
-/
@[simp]
theorem originalRoosFunctorComparison_one (A : ℕᵒᵖ ⥤ C) :
    (originalRoosFunctorComparison F A).f 1 =
      F.map (originalRoosTermOne A).hom ≫ SequentialRoos.productComparison F A ≫
        (originalRoosTermOne (A ⋙ F)).inv := by
  simp only [originalRoosFunctorComparison, HomologicalComplex.comp_f,
    HomologicalComplex.doubleAdditiveFunctorIso_hom_one,
    HomologicalComplex.doubleAdditiveTermIso_one, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, originalRoosMappedDifferenceComparison_one, Category.assoc,
    Iso.inv_hom_id_assoc, originalRoosTermOne]

private theorem functorInverseHom_post {X Y : C} (e : X ≅ Y) {T : D}
    (t : F.obj Y ⟶ T) : F.map e.inv ≫ F.map e.hom ≫ t = t := by
  have h := congrArg (fun q => q ≫ t) (F.mapIso e).inv_hom_id
  simpa only [Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc,
    Category.id_comp] using h

/-- **Actual original native cochain comparison is natural in arbitrary tower coefficients.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F$ have the preceding data and $f:A\to B$ is an actual inverse-sequence map.
Then $F_*(\mathcal R(f));\mathfrak c_{F,B}=
\mathfrak c_{F,A};\mathcal R(F_*f)$ on the actual native cochain objects.

Source: derived here.
-/
theorem originalRoosFunctorComparison_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (originalRoosComplexMap f) ≫
        originalRoosFunctorComparison F B =
      originalRoosFunctorComparison F A ≫
        originalRoosComplexMap (Functor.whiskerRight f F) := by
  apply HomologicalComplex.to_double_hom_ext
  · change F.map ((originalRoosComplexMap f).f 0) ≫
        (originalRoosFunctorComparison F B).f 0 =
      (originalRoosFunctorComparison F A).f 0 ≫
        (originalRoosComplexMap (Functor.whiskerRight f F)).f 0
    rw [originalRoosFunctorComparison_zero, originalRoosFunctorComparison_zero,
      originalRoosComplexMap_zero, originalRoosComplexMap_zero]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [functorInverseHom_post F (originalRoosTermZero B)]
    have h := congrArg (fun q => q ≫ (originalRoosTermZero (B ⋙ F)).inv)
      (SequentialRoos.productComparison_naturality F f)
    simpa only [Category.assoc] using
      congrArg (fun q => F.map (originalRoosTermZero A).hom ≫ q) h
  · change F.map ((originalRoosComplexMap f).f 1) ≫
        (originalRoosFunctorComparison F B).f 1 =
      (originalRoosFunctorComparison F A).f 1 ≫
        (originalRoosComplexMap (Functor.whiskerRight f F)).f 1
    rw [originalRoosFunctorComparison_one, originalRoosFunctorComparison_one,
      originalRoosComplexMap_one, originalRoosComplexMap_one]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [functorInverseHom_post F (originalRoosTermOne B)]
    have h := congrArg (fun q => q ≫ (originalRoosTermOne (B ⋙ F)).inv)
      (SequentialRoos.productComparison_naturality F f)
    simpa only [Category.assoc] using
      congrArg (fun q => F.map (originalRoosTermOne A).hom ≫ q) h

variable {F} {G : C ⥤ D} [G.Additive]

/-- **Actual native cochain comparison retains arbitrary functor transformations.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,G$ have the preceding data, $\theta:F\to G$ is arbitrary and $A$ is an
inverse sequence. Then $\theta_*\mathcal R(A);\mathfrak c_{G,A}=
\mathfrak c_{F,A};\mathcal R(A\theta)$, using native whiskering and the actual product square.

Source: derived here.
-/
theorem originalRoosFunctorComparison_transformation (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app (originalRoosComplex A)) ≫
        originalRoosFunctorComparison G A =
      originalRoosFunctorComparison F A ≫
        originalRoosComplexMap (Functor.whiskerLeft A θ) := by
  apply HomologicalComplex.to_double_hom_ext
  · change θ.app ((originalRoosComplex A).X 0) ≫
        (originalRoosFunctorComparison G A).f 0 =
      (originalRoosFunctorComparison F A).f 0 ≫
        (originalRoosComplexMap (Functor.whiskerLeft A θ)).f 0
    rw [originalRoosFunctorComparison_zero, originalRoosFunctorComparison_zero,
      originalRoosComplexMap_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hθ := congrArg (fun q => q ≫ SequentialRoos.productComparison G A ≫
        (originalRoosTermZero (A ⋙ G)).inv)
      (θ.naturality (originalRoosTermZero A).hom).symm
    have hΦ := congrArg (fun q => q ≫ (originalRoosTermZero (A ⋙ G)).inv)
      (SequentialRoos.productComparison_transformation θ A)
    calc
      _ = F.map (originalRoosTermZero A).hom ≫ θ.app (sequentialProduct A) ≫
          SequentialRoos.productComparison G A ≫ (originalRoosTermZero (A ⋙ G)).inv := by
        simpa only [Category.assoc] using hθ
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun q => F.map (originalRoosTermZero A).hom ≫ q) hΦ
  · change θ.app ((originalRoosComplex A).X 1) ≫
        (originalRoosFunctorComparison G A).f 1 =
      (originalRoosFunctorComparison F A).f 1 ≫
        (originalRoosComplexMap (Functor.whiskerLeft A θ)).f 1
    rw [originalRoosFunctorComparison_one, originalRoosFunctorComparison_one,
      originalRoosComplexMap_one]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hθ := congrArg (fun q => q ≫ SequentialRoos.productComparison G A ≫
        (originalRoosTermOne (A ⋙ G)).inv)
      (θ.naturality (originalRoosTermOne A).hom).symm
    have hΦ := congrArg (fun q => q ≫ (originalRoosTermOne (A ⋙ G)).inv)
      (SequentialRoos.productComparison_transformation θ A)
    calc
      _ = F.map (originalRoosTermOne A).hom ≫ θ.app (sequentialProduct A) ≫
          SequentialRoos.productComparison G A ≫ (originalRoosTermOne (A ⋙ G)).inv := by
        simpa only [Category.assoc] using hθ
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun q => F.map (originalRoosTermOne A).hom ≫ q) hΦ

/-- **The actual original comparison for the identity functor is the native identity-model Iso.**
Here $C$ is preadditive with a zero object and countable products, and $A$ is an inverse
sequence. The map $\mathfrak c_{1_C,A}$ equals the hom component of the native
isomorphism $(1_C)_*\mathcal R(A)\cong\mathcal R(A)$.

Source: derived here.
-/
theorem originalRoosFunctorComparison_id (A : ℕᵒᵖ ⥤ C) :
    originalRoosFunctorComparison (𝟭 C) A =
      ((Functor.mapHomologicalComplexIdIso (ComplexShape.up ℤ)).app
        (originalRoosComplex A)).hom := by
  apply HomologicalComplex.to_double_hom_ext
  · change (originalRoosFunctorComparison (𝟭 C) A).f 0 =
      𝟙 ((originalRoosComplex A).X 0)
    simp only [originalRoosFunctorComparison_zero, Functor.id_map,
      SequentialRoos.productComparison_id, Category.id_comp, Iso.hom_inv_id]
  · change (originalRoosFunctorComparison (𝟭 C) A).f 1 =
      𝟙 ((originalRoosComplex A).X 1)
    simp only [originalRoosFunctorComparison_one, Functor.id_map,
      SequentialRoos.productComparison_id, Category.id_comp, Iso.hom_inv_id]

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
  [HasZeroObject E] [HasCountableProducts E]

/-- **Actual original cochain comparisons compose through the native functor-composition Iso.**
Here $C,D,E$ are preadditive with zero objects and countable products,
$F:C\to D$, $G:D\to E$ are additive and $A$ is an inverse sequence. Let
$\kappa:F_*;G_*\cong(F;G)_*$ be the native composition Iso. Then
$\kappa_A^{-1};G_*(\mathfrak c_{F,A});\mathfrak c_{G,AF}=\mathfrak c_{FG,A}$.
Only the actual public product-comparison composition law is used.

Source: derived here.
-/
theorem originalRoosFunctorComparison_comp (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] (A : ℕᵒᵖ ⥤ C) :
    ((Functor.mapHomologicalComplexCompIso (F := F) (G := G) (Iso.refl (F ⋙ G))
        (ComplexShape.up ℤ)).inv.app (originalRoosComplex A)) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (originalRoosFunctorComparison F A) ≫
      originalRoosFunctorComparison G (A ⋙ F) = originalRoosFunctorComparison (F ⋙ G) A := by
  let κ := Functor.mapHomologicalComplexCompIso (F := F) (G := G)
    (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)
  have hκ (n : ℤ) : (κ.inv.app (originalRoosComplex A)).f n =
      𝟙 (G.obj (F.obj ((originalRoosComplex A).X n))) := rfl
  apply HomologicalComplex.to_double_hom_ext
  · change (κ.inv.app (originalRoosComplex A)).f 0 ≫
        G.map ((originalRoosFunctorComparison F A).f 0) ≫
        (originalRoosFunctorComparison G (A ⋙ F)).f 0 =
      (originalRoosFunctorComparison (F ⋙ G) A).f 0
    rw [hκ, Category.id_comp, originalRoosFunctorComparison_zero,
      originalRoosFunctorComparison_zero, originalRoosFunctorComparison_zero]
    have hcancel := functorInverseHom_post G (originalRoosTermZero (A ⋙ F))
      (SequentialRoos.productComparison G (A ⋙ F) ≫
        (originalRoosTermZero ((A ⋙ F) ⋙ G)).inv)
    have hΦ := congrArg (fun q => G.map (F.map (originalRoosTermZero A).hom) ≫ q ≫
        (originalRoosTermZero (A ⋙ (F ⋙ G))).inv)
      (SequentialRoos.productComparison_comp (H := F) G A).symm
    simpa only [G.map_comp, Functor.comp_map, Category.assoc, hcancel] using hΦ
  · change (κ.inv.app (originalRoosComplex A)).f 1 ≫
        G.map ((originalRoosFunctorComparison F A).f 1) ≫
        (originalRoosFunctorComparison G (A ⋙ F)).f 1 =
      (originalRoosFunctorComparison (F ⋙ G) A).f 1
    rw [hκ, Category.id_comp, originalRoosFunctorComparison_one,
      originalRoosFunctorComparison_one, originalRoosFunctorComparison_one]
    have hcancel := functorInverseHom_post G (originalRoosTermOne (A ⋙ F))
      (SequentialRoos.productComparison G (A ⋙ F) ≫
        (originalRoosTermOne ((A ⋙ F) ⋙ G)).inv)
    have hΦ := congrArg (fun q => G.map (F.map (originalRoosTermOne A).hom) ≫ q ≫
        (originalRoosTermOne (A ⋙ (F ⋙ G))).inv)
      (SequentialRoos.productComparison_comp (H := F) G A).symm
    simpa only [G.map_comp, Functor.comp_map, Category.assoc, hcancel] using hΦ

/-- **Actual functor comparison induces a natural square on every native cochain homology object.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F$ have the preceding data, $D$ has native homology, $f:A\to B$ is an actual
tower coefficient and $n\in\mathbb Z$. The actual native homology maps satisfy the square
obtained from $F_*(\mathcal R(f));\mathfrak c_{F,B}=\mathfrak c_{F,A};\mathcal R(F_*f)$.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_naturality [CategoryWithHomology D]
    (F : C ⥤ D) [F.Additive] {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (originalRoosComplexMap f)) n ≫
      HomologicalComplex.homologyMap (originalRoosFunctorComparison F B) n =
    HomologicalComplex.homologyMap (originalRoosFunctorComparison F A) n ≫
      HomologicalComplex.homologyMap
        (originalRoosComplexMap (Functor.whiskerRight f F)) n := by
  have h := congrArg (fun q => HomologicalComplex.homologyMap q n)
    (originalRoosFunctorComparison_naturality F f)
  simpa only [HomologicalComplex.homologyMap_comp] using h

/-- **Arbitrary functor transformations retain the actual native cochain homology square.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,G$ have the preceding data, $D$ has native homology, $\theta:F\to G$ is
arbitrary, $A$ is an inverse sequence and $n\in\mathbb Z$. Applying native homology to
the actual comparison square gives its ordinary coefficient-transformation square.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_transformation [CategoryWithHomology D]
    (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app (originalRoosComplex A)) n ≫
      HomologicalComplex.homologyMap (originalRoosFunctorComparison G A) n =
    HomologicalComplex.homologyMap (originalRoosFunctorComparison F A) n ≫
      HomologicalComplex.homologyMap (originalRoosComplexMap (Functor.whiskerLeft A θ)) n := by
  have h := congrArg (fun q => HomologicalComplex.homologyMap q n)
    (originalRoosFunctorComparison_transformation θ A)
  simpa only [HomologicalComplex.homologyMap_comp] using h

variable (F)

/-- **The actual native comparison is an Iso under the explicit product hypothesis.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding data. If $F$ preserves the actual native product diagram
$\operatorname{Discrete}(n\mapsto A_n)$, the public product comparison is an Iso and
the actual map $\mathfrak c_{F,A}:F_*\mathcal R(A)\to\mathcal R(AF)$ is an Iso.
No exactness of countable products or preservation of arbitrary homology is assumed.

Source: derived here.
-/
theorem originalRoosFunctorComparison_isIso (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    IsIso (originalRoosFunctorComparison F A) := by
  letI : IsIso (SequentialRoos.productComparison F A) :=
    SequentialRoos.productComparison_isIso (H := F) A
  letI : ∀ n : ℤ, IsIso ((originalRoosMappedDifferenceComparison F A).f n) := by
    intro n
    by_cases hn₀ : n = 0
    · subst n
      rw [originalRoosMappedDifferenceComparison_zero]
      infer_instance
    · by_cases hn₁ : n = 1
      · subst n
        rw [originalRoosMappedDifferenceComparison_one]
        infer_instance
      · have hs := HomologicalComplex.isZero_double_X (F.map (sequentialDifference A))
          (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) n hn₀ hn₁
        have ht := originalRoosComplex_isZero (A ⋙ F) n hn₀ hn₁
        have he : (originalRoosMappedDifferenceComparison F A).f n = (hs.iso ht).hom :=
          hs.eq_of_src _ _
        rw [he]
        infer_instance
  letI : IsIso (originalRoosMappedDifferenceComparison F A) :=
    HomologicalComplex.Hom.isIso_of_components _
  dsimp only [originalRoosFunctorComparison]
  infer_instance

/-- **The actual native cochain comparison Iso retains its proved forward map.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding data and $F$ preserves the actual native product diagram
of $A$. The resulting Iso $F_*\mathcal R(A)\cong\mathcal R(AF)$ has forward map
$\mathfrak c_{F,A}$; the Iso is earned from the term and product comparisons.

Source: derived here.
-/
def originalRoosFunctorComparisonIso (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A) ≅
      originalRoosComplex (A ⋙ F) := by
  letI := originalRoosFunctorComparison_isIso F A
  exact asIso (originalRoosFunctorComparison F A)

/-- **The actual native comparison is a quasi-isomorphism under the explicit product hypothesis.**
$C,D$ are preadditive with zero objects and countable products, and $F:C\to D$
is additive. The named inverse sequences take values in $C$.
Here $C,D,F,A$ have the preceding data, $D$ has native homology and $F$ preserves the
actual product diagram of $A$. The actual map $\mathfrak c_{F,A}$ is a native
quasi-isomorphism because its actual cochain Iso was constructed above.

Source: derived here.
-/
theorem originalRoosFunctorComparison_quasiIso [CategoryWithHomology D] (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun n : ℕ => A.obj (op n))) F] :
    HomologicalComplex.QuasiIso (originalRoosFunctorComparison F A) := by
  letI := originalRoosFunctorComparison_isIso F A
  infer_instance

end CategoryTheory.Limits
