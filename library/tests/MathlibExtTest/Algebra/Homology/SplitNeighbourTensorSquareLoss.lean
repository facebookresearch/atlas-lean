/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.SplitNeighbourNonadditiveTransport
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.Prod

/-!
# Tensor square loses the split exact interval's homotopy model

The actual interval is the integer inclusion and projection on a two-coordinate
module. Objectwise tensor square has four middle coordinates. Its two diagonal
coordinates are boundaries, while its two mixed coordinates form a nonzero native
split-neighbour model. The generalized-inverse complex splitting still maps through
the zero-preserving functor, and the original contracting homotopy does not survive.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace SplitNeighbourTensorSquareLoss

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.NeighbourSplitRows
open SplitNeighbourNonadditiveTransport
open scoped TensorProduct

/-- The actual tensor-square rank-one module. -/
abbrev T := ℤ ⊗[ℤ] ℤ

/-- The two actual mixed tensor coordinates. -/
abbrev Mixed := T × T

/-- The actual middle module before applying tensor square. -/
def originalMiddle : C := ModuleCat.of ℤ (ℤ × ℤ)

private def productSplitting (X Y : Type) [AddCommGroup X] [Module ℤ X]
    [AddCommGroup Y] [Module ℤ Y] :
    (ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl ℤ X Y))
      (ModuleCat.ofHom (LinearMap.snd ℤ X Y)) (by
        rw [← ModuleCat.ofHom_comp, LinearMap.snd_comp_inl, ModuleCat.ofHom_zero])).Splitting where
  r := ModuleCat.ofHom (LinearMap.fst ℤ X Y)
  s := ModuleCat.ofHom (LinearMap.inr ℤ X Y)
  f_r := by rw [← ModuleCat.ofHom_comp, LinearMap.fst_comp_inl, ModuleCat.ofHom_id]
  s_g := by rw [← ModuleCat.ofHom_comp, LinearMap.snd_comp_inr, ModuleCat.ofHom_id]
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change ((x, 0) + (0, y) : X × Y) = (x, y)
    simp

/-- The original interval terms are rank one, rank two and rank one. -/
def originalTerm : Fin 3 → C
  | 1 => originalMiddle
  | _ => unit

/-- The original interval includes the first coordinate and projects the second. -/
def originalDifferential : ∀ i j : Fin 3, originalTerm i ⟶ originalTerm j
  | 1, 0 => ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  | 2, 1 => ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  | _, _ => 0

/-- The actual split exact interval uses the original integer module maps. -/
def originalComplex : HomologicalComplex C FiniteInterval.shape where
  X := originalTerm
  d := originalDifferential
  shape i j h := by
    fin_cases i <;> fin_cases j <;>
      simp_all [FiniteInterval.shape, originalDifferential]
  d_comp_d' i j k hij hjk := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [FiniteInterval.shape, originalDifferential,
        ← ModuleCat.ofHom_comp, ModuleCat.ofHom_zero]

/-- The original incoming family is zero at the top endpoint. -/
def originalIncoming : Fin 3 → C
  | 2 => 0
  | _ => unit

/-- The original outgoing family is zero at the bottom endpoint. -/
def originalOutgoing : Fin 3 → C
  | 0 => 0
  | _ => unit

/-- The original cycle inclusion at the middle is the first-coordinate inclusion. -/
def originalCycleMap : ∀ i : Fin 3, originalIncoming i ⟶ originalTerm i
  | 0 => 𝟙 unit
  | 1 => ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  | _ => 0

/-- The original outgoing map at the middle is the second-coordinate projection. -/
def originalOutgoingMap : ∀ i : Fin 3, originalTerm i ⟶ originalOutgoing i
  | 0 => 0
  | 1 => ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  | _ => 𝟙 unit

private lemma originalTermZero (i : Fin 3) :
    originalCycleMap i ≫ originalOutgoingMap i = 0 := by
  fin_cases i <;>
    simp [originalCycleMap, originalOutgoingMap,
      ← ModuleCat.ofHom_comp, ModuleCat.ofHom_zero]

private def originalTermSplitting (i : Fin 3) :
    (ShortComplex.mk (originalCycleMap i) (originalOutgoingMap i) (originalTermZero i)).Splitting := by
  fin_cases i
  · exact ShortComplex.Splitting.ofIsIsoOfIsZero _ (by infer_instance) (isZero_zero C)
  · exact productSplitting ℤ ℤ
  · exact ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) (by infer_instance)

private def originalEdgeIso (i j : Fin 3) (h : FiniteInterval.shape.Rel i j) :
    originalOutgoing i ≅ originalIncoming j :=
  eqToIso (by fin_cases i <;> fin_cases j <;>
    simp_all [FiniteInterval.shape, originalIncoming, originalOutgoing])

/-- The original inclusion/projection interval has actual native split rows and zero homology. -/
def originalRows : NeighbourSplitRows originalComplex where
  B := originalIncoming
  Z := originalIncoming
  H _ := 0
  D := originalOutgoing
  b i := 𝟙 (originalIncoming i)
  p _ := 0
  z := originalCycleMap
  q := originalOutgoingMap
  bp _ := by simp
  zq := originalTermZero
  boundarySplitting _ := ShortComplex.Splitting.ofIsIsoOfIsZero _
    (by infer_instance) (isZero_zero C)
  termSplitting := originalTermSplitting
  edgeIso := originalEdgeIso
  differential i j h := by
    fin_cases i <;> fin_cases j <;>
      simp_all [FiniteInterval.shape, originalComplex, originalDifferential,
        originalEdgeIso, originalCycleMap, originalOutgoingMap,
        originalIncoming, originalOutgoing, Category.assoc]
  incomingZero i h := by
    fin_cases i
    · have hr : FiniteInterval.shape.Rel 1 0 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.prev_eq' hr] using hr))
    · have hr : FiniteInterval.shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.prev_eq' hr] using hr))
    · exact isZero_zero C
  outgoingZero i h := by
    fin_cases i
    · exact isZero_zero C
    · have hr : FiniteInterval.shape.Rel 1 0 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.next_eq' hr] using hr))
    · have hr : FiniteInterval.shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.next_eq' hr] using hr))

/-- The original actual interval has its native contracting homotopy. -/
def originalContraction : Homotopy (𝟙 originalComplex) 0 :=
  originalRows.contractibleOfZeroHomology (fun _ => isZero_zero C)

/-- The actual tensor-square interval is the native coefficient image. -/
def squareComplex : HomologicalComplex C FiniteInterval.shape :=
  (tensorSquare.mapHomologicalComplex FiniteInterval.shape).obj originalComplex

/-- The existing generalized-inverse complex splitting still maps through tensor square. -/
def squareSplitting : HomologicalComplex.Splitting squareComplex :=
  originalRows.toSplitting.map tensorSquare

private def regroup : ((T × T) × (T × T)) ≃ₗ[ℤ] ((T × Mixed) × T) where
  toFun x := ((x.1.1, (x.1.2, x.2.1)), x.2.2)
  invFun x := ((x.1.1, x.1.2.1), (x.1.2.2, x.2))
  left_inv := by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a, ⟨b, c⟩⟩, d⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Native tensor-product distributivity gives the original four-coordinate middle chart. -/
def tensorMiddleChart :
    (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ) ≃ₗ[ℤ] ((T × Mixed) × T) :=
  (TensorProduct.prodLeft ℤ ℤ ℤ ℤ (ℤ × ℤ)).trans
    (((TensorProduct.prodRight ℤ ℤ ℤ ℤ ℤ).prodCongr
      (TensorProduct.prodRight ℤ ℤ ℤ ℤ ℤ)).trans regroup)

/-- The middle chart retains the two diagonal and two mixed original pure tensors. -/
@[simp]
lemma tensorMiddleChart_tmul (a b c d : ℤ) :
    tensorMiddleChart ((a, b) ⊗ₜ[ℤ] (c, d)) =
      ((a ⊗ₜ[ℤ] c, (a ⊗ₜ[ℤ] d, b ⊗ₜ[ℤ] c)), b ⊗ₜ[ℤ] d) := rfl

/-- The actual middle target term has incoming, mixed-homology and outgoing coordinates. -/
def splitMiddle : C := ModuleCat.of ℤ ((T × Mixed) × T)

/-- The native linear chart is an actual isomorphism of the original middle module. -/
def squareMiddleIso : squareComplex.X 1 ≅ splitMiddle where
  hom := ModuleCat.ofHom tensorMiddleChart.toLinearMap
  inv := ModuleCat.ofHom tensorMiddleChart.symm.toLinearMap
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change tensorMiddleChart.symm (tensorMiddleChart x) = x
    exact tensorMiddleChart.symm_apply_apply x
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change tensorMiddleChart (tensorMiddleChart.symm x) = x
    exact tensorMiddleChart.apply_symm_apply x

/-- The mapped bottom differential is the actual outgoing diagonal tensor coordinate. -/
lemma square_bottom_character :
    squareComplex.d 1 0 = squareMiddleIso.hom ≫
      ModuleCat.ofHom (LinearMap.snd ℤ (T × Mixed) T) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  rintro ⟨a, b⟩ ⟨c, d⟩
  rfl

/-- The mapped top differential is the actual incoming diagonal tensor coordinate. -/
lemma square_top_character :
    squareComplex.d 2 1 ≫ squareMiddleIso.hom =
      ModuleCat.ofHom (LinearMap.inl ℤ T Mixed) ≫
        ModuleCat.ofHom (LinearMap.inl ℤ (T × Mixed) T) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a c
  change tensorMiddleChart ((a, 0) ⊗ₜ[ℤ] (c, 0)) =
    ((a ⊗ₜ[ℤ] c, (0, 0)), 0)
  rw [tensorMiddleChart_tmul]
  simp

/-- The original top differential retains its incoming coordinate through the inverse chart. -/
lemma square_top_inverse_character :
    squareComplex.d 2 1 =
      ModuleCat.ofHom (LinearMap.inl ℤ T Mixed) ≫
        ModuleCat.ofHom (LinearMap.inl ℤ (T × Mixed) T) ≫ squareMiddleIso.inv := by
  calc
    squareComplex.d 2 1 =
        (squareComplex.d 2 1 ≫ squareMiddleIso.hom) ≫ squareMiddleIso.inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [square_top_character]; simp only [Category.assoc]

private def chartSplitting {X : C} (M N : Type) [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (e : X ≅ ModuleCat.of ℤ (M × N)) :
    (ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.inl ℤ M N) ≫ e.inv)
      (e.hom ≫ ModuleCat.ofHom (LinearMap.snd ℤ M N)) (by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← ModuleCat.ofHom_comp, LinearMap.snd_comp_inl, ModuleCat.ofHom_zero])).Splitting where
  r := e.hom ≫ ModuleCat.ofHom (LinearMap.fst ℤ M N)
  s := ModuleCat.ofHom (LinearMap.inr ℤ M N) ≫ e.inv
  f_r := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← ModuleCat.ofHom_comp, LinearMap.fst_comp_inl, ModuleCat.ofHom_id]
  s_g := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← ModuleCat.ofHom_comp, LinearMap.snd_comp_inr, ModuleCat.ofHom_id]
  id := by
    change (e.hom ≫ ModuleCat.ofHom (LinearMap.fst ℤ M N)) ≫
        (ModuleCat.ofHom (LinearMap.inl ℤ M N) ≫ e.inv) +
      (e.hom ≫ ModuleCat.ofHom (LinearMap.snd ℤ M N)) ≫
        (ModuleCat.ofHom (LinearMap.inr ℤ M N) ≫ e.inv) = 𝟙 X
    calc
      _ = e.hom ≫
          (ModuleCat.ofHom (LinearMap.fst ℤ M N) ≫ ModuleCat.ofHom (LinearMap.inl ℤ M N) +
            ModuleCat.ofHom (LinearMap.snd ℤ M N) ≫ ModuleCat.ofHom (LinearMap.inr ℤ M N)) ≫
              e.inv := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = 𝟙 X := by
        rw [(productSplitting M N).id]
        simp only [Category.id_comp, Iso.hom_inv_id]

/-- The actual tensor-square boundary object. -/
def squareBoundary : C := tensorSquare.obj unit

/-- The two original mixed tensor coordinates form the structural homology object. -/
def squareHomology : C := ModuleCat.of ℤ Mixed

/-- The actual middle cycles object contains the incoming and two mixed tensor coordinates. -/
def squareCycleObject : C := ModuleCat.of ℤ (T × Mixed)

/-- The incoming tensor boundary is absent at the top endpoint. -/
def squareIncoming : Fin 3 → C
  | 2 => 0
  | _ => squareBoundary

/-- The actual tensor-square cycle family. -/
def squareCycles : Fin 3 → C
  | 0 => squareBoundary
  | 1 => squareCycleObject
  | _ => 0

/-- Only the middle degree has the two mixed tensor coordinates as structural homology. -/
def squareHomologyFamily : Fin 3 → C
  | 1 => squareHomology
  | _ => 0

/-- The outgoing tensor boundary is absent at the bottom endpoint. -/
def squareOutgoing : Fin 3 → C
  | 0 => 0
  | _ => squareBoundary

/-- The original diagonal tensor boundary inclusion. -/
def squareBoundaryMap : ∀ i : Fin 3, squareIncoming i ⟶ squareCycles i
  | 0 => 𝟙 squareBoundary
  | 1 => ModuleCat.ofHom (LinearMap.inl ℤ T Mixed)
  | _ => 0

/-- The original projection to the two mixed tensor coordinates. -/
def squareHomologyMap : ∀ i : Fin 3, squareCycles i ⟶ squareHomologyFamily i
  | 0 => 0
  | 1 => ModuleCat.ofHom (LinearMap.snd ℤ T Mixed)
  | _ => 0

/-- The actual cycle inclusion is transported through the original tensor chart. -/
def squareCycleMap : ∀ i : Fin 3, squareCycles i ⟶ squareComplex.X i
  | 0 => 𝟙 squareBoundary
  | 1 => ModuleCat.ofHom (LinearMap.inl ℤ (T × Mixed) T) ≫ squareMiddleIso.inv
  | _ => 0

/-- The actual outgoing map is the original last tensor coordinate. -/
def squareOutgoingMap : ∀ i : Fin 3, squareComplex.X i ⟶ squareOutgoing i
  | 0 => 0
  | 1 => squareMiddleIso.hom ≫ ModuleCat.ofHom (LinearMap.snd ℤ (T × Mixed) T)
  | _ => 𝟙 squareBoundary

private lemma squareBoundaryZero (i : Fin 3) :
    squareBoundaryMap i ≫ squareHomologyMap i = 0 := by
  fin_cases i <;> simp [squareBoundaryMap, squareHomologyMap,
    ← ModuleCat.ofHom_comp, ModuleCat.ofHom_zero]

private lemma squareTermZero (i : Fin 3) :
    squareCycleMap i ≫ squareOutgoingMap i = 0 := by
  fin_cases i <;> simp [squareCycleMap, squareOutgoingMap, Category.assoc,
    ← ModuleCat.ofHom_comp, ModuleCat.ofHom_zero]

private def squareBoundarySplitting (i : Fin 3) :
    (ShortComplex.mk (squareBoundaryMap i) (squareHomologyMap i) (squareBoundaryZero i)).Splitting := by
  fin_cases i
  · exact ShortComplex.Splitting.ofIsIsoOfIsZero _ (by infer_instance) (isZero_zero C)
  · exact productSplitting T Mixed
  · exact ShortComplex.Splitting.ofIsZero _ (isZero_zero C) (isZero_zero C) (isZero_zero C)

private def squareTermSplitting (i : Fin 3) :
    (ShortComplex.mk (squareCycleMap i) (squareOutgoingMap i) (squareTermZero i)).Splitting := by
  fin_cases i
  · exact ShortComplex.Splitting.ofIsIsoOfIsZero _ (by infer_instance) (isZero_zero C)
  · exact chartSplitting (T × Mixed) T squareMiddleIso
  · exact ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) (by infer_instance)

private def squareEdgeIso (i j : Fin 3) (h : FiniteInterval.shape.Rel i j) :
    squareOutgoing i ≅ squareIncoming j :=
  eqToIso (by fin_cases i <;> fin_cases j <;>
    simp_all [FiniteInterval.shape, squareIncoming, squareOutgoing])

/-- The actual tensor-square complex has native split rows with two mixed homology coordinates. -/
def squareRows : NeighbourSplitRows squareComplex where
  B := squareIncoming
  Z := squareCycles
  H := squareHomologyFamily
  D := squareOutgoing
  b := squareBoundaryMap
  p := squareHomologyMap
  z := squareCycleMap
  q := squareOutgoingMap
  bp := squareBoundaryZero
  zq := squareTermZero
  boundarySplitting := squareBoundarySplitting
  termSplitting := squareTermSplitting
  edgeIso := squareEdgeIso
  differential i j h := by
    fin_cases i <;> fin_cases j <;>
      simp_all [FiniteInterval.shape, squareEdgeIso, squareBoundaryMap,
        squareCycleMap, squareOutgoingMap, squareIncoming, squareOutgoing,
        square_bottom_character, square_top_inverse_character, Category.assoc]
  incomingZero i h := by
    fin_cases i
    · have hr : FiniteInterval.shape.Rel 1 0 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.prev_eq' hr] using hr))
    · have hr : FiniteInterval.shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.prev_eq' hr] using hr))
    · exact isZero_zero C
  outgoingZero i h := by
    fin_cases i
    · exact isZero_zero C
    · have hr : FiniteInterval.shape.Rel 1 0 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.next_eq' hr] using hr))
    · have hr : FiniteInterval.shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.next_eq' hr] using hr))

/-- The original mixed-coordinate homology object has a nonzero identity. -/
lemma squareHomology_identity_ne_zero : (𝟙 squareHomology : squareHomology ⟶ squareHomology) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : squareHomology ⟶ squareHomology =>
    (f.hom (unitTensor, 0)).1) h
  change unitTensor = 0 at hh
  exact unitTensor_ne_zero hh

/-- The actual square complex has its earned native mixed-coordinate homotopy equivalence. -/
def squareModelEquiv :
    HomotopyEquiv squareComplex ((zeroDifferentialFunctor FiniteInterval.shape).obj squareRows.H) :=
  squareRows.homotopyEquiv

/-- The actual mixed-coordinate model prevents contraction of the mapped original complex. -/
lemma squareComplex_not_contractible : ¬ Nonempty (Homotopy (𝟙 squareComplex) 0) := by
  rintro ⟨h⟩
  have hm := squareRows.modelMap_eq_of_homotopy squareRows h
  rw [squareRows.modelMap_id, squareRows.modelMap_zero squareRows] at hm
  have hi := congrArg (fun f => f.f 1) hm
  change (𝟙 squareHomology : squareHomology ⟶ squareHomology) = 0 at hi
  exact squareHomology_identity_ne_zero hi

/-- The actual middle binary biproduct is not preserved by tensor square. -/
lemma tensorSquare_not_preserves_middle : ¬ PreservesBinaryBiproduct unit unit tensorSquare := by
  intro h
  letI := h
  have ht := IsBilimit.binary_total
    (isBinaryBilimitOfPreserves tensorSquare (originalRows.termSplitting 1).binaryBiconeIsBilimit)
  change tensorSquare.map (ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)) ≫
        tensorSquare.map (ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)) +
      tensorSquare.map (ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)) ≫
        tensorSquare.map (ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)) =
      𝟙 (tensorSquare.obj originalMiddle) at ht
  have hl := congrArg (fun f : tensorSquare.obj originalMiddle ⟶ tensorSquare.obj originalMiddle =>
    f.hom) ht
  change (TensorProduct.map (LinearMap.inl ℤ ℤ ℤ) (LinearMap.inl ℤ ℤ ℤ)).comp
        (TensorProduct.map (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)) +
      (TensorProduct.map (LinearMap.inr ℤ ℤ ℤ) (LinearMap.inr ℤ ℤ ℤ)).comp
        (TensorProduct.map (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)) =
      LinearMap.id at hl
  have hv := congrArg (fun f : ((ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) →ₗ[ℤ]
      ((ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) =>
    (tensorMiddleChart (f ((1, 0) ⊗ₜ[ℤ] (0, 1)))).1.2.1) hl
  have hz : (0 : T) = unitTensor := by
    simpa [TensorProduct.map_tmul, LinearMap.fst, LinearMap.snd,
      LinearMap.inl_apply, LinearMap.inr_apply, unitTensor] using hv
  exact unitTensor_ne_zero hz.symm

/-- The same zero-preserving nonadditive functor retains generalized inverses and loses contraction. -/
lemma generalized_inverse_survives_model_loss :
    Nonempty (Homotopy (𝟙 originalComplex) 0) ∧
      Nonempty (HomologicalComplex.Splitting squareComplex) ∧
        ¬ Nonempty (Homotopy (𝟙 squareComplex) 0) :=
  ⟨⟨originalContraction⟩, ⟨squareSplitting⟩, squareComplex_not_contractible⟩

end SplitNeighbourTensorSquareLoss
