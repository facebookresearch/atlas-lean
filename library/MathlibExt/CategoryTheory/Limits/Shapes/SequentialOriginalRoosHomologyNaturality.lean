/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleHomology
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleHomotopy

/-!
# Actual original cochain homology and cokernel coefficient naturality

The actual coefficient map on the original degree-one homology object
matches the native difference-cokernel coefficient. Native homology map
data supplies the cokernel leg, while native cochain and short-complex
isomorphisms supply the two term-chart legs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

private theorem actualHomologyIsoSc_naturality {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (i j k : ℤ) (hi : (ComplexShape.up ℤ).prev j = i)
    (hk : (ComplexShape.up ℤ).next j = k) :
    HomologicalComplex.homologyMap φ j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) i j k).map φ) := by
  simpa [HomologicalComplex.homologyFunctorIso', HomologicalComplex.homologyFunctorIso,
    HomologicalComplex.homologyIsoSc', HomologicalComplex.natIsoSc',
    HomologicalComplex.isoSc', Functor.isoWhiskerRight] using
    (HomologicalComplex.homologyFunctorIso' (C := C) (c := ComplexShape.up ℤ)
      (i := i) (j := j) (k := k) hi hk).hom.naturality φ

/-- **The actual original native degree-one chart is natural in arbitrary tower coefficients.**
Here $C$ is abelian with countable products, $A,B:\mathbb N^{\mathrm{op}}\to C$ and
$f:A\to B$ is an actual natural transformation. Let
$\chi_A:H^1(\mathcal R(A))\cong L^1(A)$ and $\chi_B$ be the native original charts.
Then $H^1(\mathcal R(f));\chi_B=\chi_A;L^1(f)$ on the original chosen objects.

Source: derived here.
-/
theorem originalRoosHomologyOne_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    HomologicalComplex.homologyMap (originalRoosComplexMap f) 1 ≫
        (originalRoosHomologyOneCokernel B).hom =
      (originalRoosHomologyOneCokernel A).hom ≫ sequentialLimOneMap f := by
  let SA := ShortComplex.mk (sequentialDifference A)
    (0 : sequentialProduct A ⟶ (0 : C)) (by simp)
  let SB := ShortComplex.mk (sequentialDifference B)
    (0 : sequentialProduct B ⟶ (0 : C)) (by simp)
  let φ : SA ⟶ SB := ShortComplex.homMk (sequentialProductMap f)
    (sequentialProductMap f) (𝟙 (0 : C)) (sequentialDifference_naturality f) (by simp)
  let hA := ShortComplex.LeftHomologyData.ofHasCokernel SA rfl
  let hB := ShortComplex.LeftHomologyData.ofHasCokernel SB rfl
  let γ : ShortComplex.LeftHomologyMapData φ hA hB :=
    { φK := sequentialProductMap f
      φH := sequentialLimOneMap f
      commi := by
        change sequentialProductMap f ≫ 𝟙 _ = 𝟙 _ ≫ sequentialProductMap f
        simp only [Category.comp_id, Category.id_comp]
      commf' := by
        change sequentialDifference A ≫ sequentialProductMap f =
          sequentialProductMap f ≫ sequentialDifference B
        exact (sequentialDifference_naturality f).symm
      commπ := by
        change sequentialLimOneπ A ≫ sequentialLimOneMap f =
          sequentialProductMap f ≫ sequentialLimOneπ B
        exact sequentialLimOneπ_comp_map f }
  let kφ := (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) 0 1 2).map
    (originalRoosComplexMap f)
  have he : kφ ≫ (originalRoosCokernelDiagramIso B).hom =
      (originalRoosCokernelDiagramIso A).hom ≫ φ := by
    apply ShortComplex.hom_ext
    · change (originalRoosComplexMap f).f 0 ≫ (originalRoosTermZero B).hom =
        (originalRoosTermZero A).hom ≫ sequentialProductMap f
      simp only [originalRoosComplexMap_zero, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    · change (originalRoosComplexMap f).f 1 ≫ (originalRoosTermOne B).hom =
        (originalRoosTermOne A).hom ≫ sequentialProductMap f
      simp only [originalRoosComplexMap_one, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    · exact (originalRoosComplex_isZero A 2 (by decide) (by decide)).eq_of_src _ _
  have hh := congrArg (fun q => ShortComplex.homologyMap q) he
  simp only [ShortComplex.homologyMap_comp] at hh
  have hi : (ComplexShape.up ℤ).prev (1 : ℤ) = 0 :=
    (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))
  have hk : (ComplexShape.up ℤ).next (1 : ℤ) = 2 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (1 : ℤ) 2 (by norm_num))
  let cA := (originalRoosComplex A).homologyIsoSc' 0 1 2 hi hk
  let cB := (originalRoosComplex B).homologyIsoSc' 0 1 2 hi hk
  let eA := ShortComplex.homologyMap (originalRoosCokernelDiagramIso A).hom
  let eB := ShortComplex.homologyMap (originalRoosCokernelDiagramIso B).hom
  have hc := actualHomologyIsoSc_naturality (originalRoosComplexMap f) 0 1 2 hi hk
  have hg : ShortComplex.homologyMap φ ≫ hB.homologyIso.hom =
      hA.homologyIso.hom ≫ sequentialLimOneMap f := γ.homologyMap_comm
  have result : HomologicalComplex.homologyMap (originalRoosComplexMap f) 1 ≫
      cB.hom ≫ eB ≫ hB.homologyIso.hom =
      cA.hom ≫ eA ≫ hA.homologyIso.hom ≫ sequentialLimOneMap f := by
    calc
      _ = cA.hom ≫ ShortComplex.homologyMap kφ ≫ eB ≫ hB.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => q ≫ eB ≫ hB.homologyIso.hom) hc
      _ = cA.hom ≫ eA ≫ ShortComplex.homologyMap φ ≫ hB.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => cA.hom ≫ q ≫ hB.homologyIso.hom) hh
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun q => cA.hom ≫ eA ≫ q) hg
  simpa only [originalRoosHomologyOneCokernel, Iso.trans_hom, Category.assoc] using result

/-- **The actual original native degree-one class commutes with coefficients.**
$C$ is abelian with countable products; every named inverse sequence is a functor
$\mathbb N^{\mathrm{op}}\to C$. The charts use the original kernels and cokernels.
Here $C,A,B,f,\chi_A,\chi_B$ have the preceding data, and
$q_A^{\mathrm{cochain}}=\pi_A;\chi_A^{-1}$. Then
$q_A^{\mathrm{cochain}};H^1(\mathcal R(f))=P(f);q_B^{\mathrm{cochain}}$.

Source: derived here.
-/
theorem originalRoosCochainClass_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalRoosCochainClass A ≫
        HomologicalComplex.homologyMap (originalRoosComplexMap f) 1 =
      sequentialProductMap f ≫ originalRoosCochainClass B := by
  apply (cancel_mono (originalRoosHomologyOneCokernel B).hom).1
  simp only [Category.assoc, originalRoosHomologyOne_naturality,
    originalRoosCochainClass_projection_assoc, originalRoosCochainClass_projection,
    sequentialLimOneπ_comp_map]

/-- **Every actual finite perturbation has the original native cokernel characteristic.**
Here $C$ is abelian with countable products, $f:A\to B$ is an actual coefficient and
$H:P(A)\to P(B)$ is an actual product homotopy. Then
$H^1(\mathcal R(f,H));\chi_B=\chi_A;L^1(f)$.

Source: derived here.
-/
theorem originalRoosPerturbedHomologyOne_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    HomologicalComplex.homologyMap (originalRoosPerturbedMap f H) 1 ≫
        (originalRoosHomologyOneCokernel B).hom =
      (originalRoosHomologyOneCokernel A).hom ≫ sequentialLimOneMap f := by
  rw [originalRoosPerturbedHomologyMap, originalRoosHomologyOne_naturality]

/-- **Actual native degree-one classes retain arbitrary original finite perturbations.**
$C$ is abelian with countable products; every named inverse sequence is a functor
$\mathbb N^{\mathrm{op}}\to C$. The charts use the original kernels and cokernels.
Here $C,A,B,f,H$ have the preceding data. Then
$q_A^{\mathrm{cochain}};H^1(\mathcal R(f,H))=P(f);q_B^{\mathrm{cochain}}$.

Source: derived here.
-/
theorem originalRoosPerturbedCochainClass_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalRoosCochainClass A ≫
        HomologicalComplex.homologyMap (originalRoosPerturbedMap f H) 1 =
      sequentialProductMap f ≫ originalRoosCochainClass B := by
  rw [originalRoosPerturbedHomologyMap, originalRoosCochainClass_naturality]

/-- **Every actual original identity perturbation induces identity on native homology.**
Here $C$ is abelian with countable products, $A$ is an inverse sequence and
$H:P(A)\to P(A)$. For every $n\in\mathbb Z$,
$H^n(\mathcal R(1_A,H))=1_{H^n(\mathcal R(A))}$.

Source: derived here.
-/
theorem originalRoosIdentity_homologyMap {A : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct A) (n : ℤ) :
    HomologicalComplex.homologyMap (originalRoosPerturbedMap (𝟙 A) H) n =
      𝟙 ((originalRoosComplex A).homology n) := by
  rw [originalRoosPerturbedHomologyMap, originalRoosComplexMap_id,
    HomologicalComplex.homologyMap_id]

end CategoryTheory.Limits
