/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.PreservesBiproduct
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.BiproductModel
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.FiniteInterval
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Tactic

/-!
# A nonadditive coefficient functor on an actual identity disk

Objectwise tensor square preserves zero morphisms but fails additivity on the integer
rank-one object. The actual two row bicones of the identity disk are preserved because
one end object is zero. The mapped complex remains nonzero and has its constructed
contracting homotopy.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace SplitNeighbourNonadditiveTransport

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.NeighbourSplitRows
open scoped TensorProduct

/-- The native category of integer modules. -/
abbrev C := ModuleCat.{0} ℤ

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

/-- Objectwise tensor square is an actual native linear-map coefficient functor. -/
def tensorSquare : C ⥤ C where
  obj X := ModuleCat.of ℤ (TensorProduct ℤ X X)
  map f := ModuleCat.ofHom (TensorProduct.map f.hom f.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    change TensorProduct.map (LinearMap.id : X →ₗ[ℤ] X) LinearMap.id = LinearMap.id
    exact TensorProduct.map_id
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    change TensorProduct.map (g.hom.comp f.hom) (g.hom.comp f.hom) =
      (TensorProduct.map g.hom g.hom).comp (TensorProduct.map f.hom f.hom)
    exact TensorProduct.map_comp g.hom g.hom f.hom f.hom

/-- Tensor square preserves the actual zero linear map. -/
instance tensorSquare_preservesZeroMorphisms : tensorSquare.PreservesZeroMorphisms where
  map_zero X Y := by
    apply ModuleCat.hom_ext
    change TensorProduct.map (0 : X →ₗ[ℤ] Y) (0 : X →ₗ[ℤ] Y) = 0
    exact TensorProduct.map_zero_left _

/-- The originally chosen integer rank-one object. -/
def unit : C := ModuleCat.of ℤ ℤ

/-- The original pure unit tensor. -/
def unitTensor : ℤ ⊗[ℤ] ℤ := (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)

/-- Native multiplication readout detects the pure unit tensor. -/
lemma unitTensor_ne_zero : unitTensor ≠ 0 := by
  intro h
  have hh := congrArg (fun x : ℤ ⊗[ℤ] ℤ => TensorProduct.lid ℤ ℤ x) h
  have h1 : (1 : ℤ) = 0 := by simpa [unitTensor] using hh
  exact one_ne_zero h1

/-- The actual tensor-square rank-one identity remains nonzero. -/
lemma tensorUnit_identity_ne_zero :
    (𝟙 (tensorSquare.obj unit) : tensorSquare.obj unit ⟶ tensorSquare.obj unit) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : tensorSquare.obj unit ⟶ tensorSquare.obj unit =>
    f.hom unitTensor) h
  change unitTensor = 0 at hh
  exact unitTensor_ne_zero hh

/-- Tensor square sends the doubled identity to four times the unit tensor, so it is not additive. -/
lemma tensorSquare_not_additive : ¬ tensorSquare.Additive := by
  intro h
  letI := h
  have hh := tensorSquare.map_add (f := 𝟙 unit) (g := 𝟙 unit)
  have hl := congrArg (fun f : tensorSquare.obj unit ⟶ tensorSquare.obj unit => f.hom) hh
  change TensorProduct.map
      ((LinearMap.id : ℤ →ₗ[ℤ] ℤ) + LinearMap.id)
      ((LinearMap.id : ℤ →ₗ[ℤ] ℤ) + LinearMap.id) =
    TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ) LinearMap.id +
      TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ) LinearMap.id at hl
  have hv := congrArg (fun f : (ℤ ⊗[ℤ] ℤ) →ₗ[ℤ] (ℤ ⊗[ℤ] ℤ) =>
    TensorProduct.lid ℤ ℤ (f unitTensor)) hl
  norm_num [unitTensor, TensorProduct.map_tmul] at hv

private def mappedBinaryBilimitOfIsZeroRight {X Y : C}
    (F : C ⥤ C) [F.PreservesZeroMorphisms] (hY : IsZero Y)
    {b : BinaryBicone X Y} (hb : b.IsBilimit) :
    (F.mapBinaryBicone b).IsBilimit := by
  refine isBinaryBilimitOfTotal (F.mapBinaryBicone b) ?_
  have hg : b.snd = 0 := hY.eq_of_tgt _ _
  have ht := IsBilimit.binary_total hb
  rw [hg, zero_comp, add_zero] at ht
  change F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 (F.obj b.pt)
  rw [hg, F.map_zero, zero_comp, add_zero, ← F.map_comp, ht, F.map_id]

private def mappedBinaryBilimitOfIsZeroLeft {X Y : C}
    (F : C ⥤ C) [F.PreservesZeroMorphisms] (hX : IsZero X)
    {b : BinaryBicone X Y} (hb : b.IsBilimit) :
    (F.mapBinaryBicone b).IsBilimit := by
  refine isBinaryBilimitOfTotal (F.mapBinaryBicone b) ?_
  have hf : b.fst = 0 := hX.eq_of_tgt _ _
  have ht := IsBilimit.binary_total hb
  rw [hf, zero_comp, zero_add] at ht
  change F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 (F.obj b.pt)
  rw [hf, F.map_zero, zero_comp, zero_add, ← F.map_comp, ht, F.map_id]

/-- Only the middle degree has an incoming nonzero disk boundary. -/
def diskIncoming : Fin 3 → C
  | 1 => unit
  | _ => 0

/-- Only the top degree has an outgoing nonzero disk boundary. -/
def diskOutgoing : Fin 3 → C
  | 2 => unit
  | _ => 0

/-- Actual links and endpoint-zero objects describe the integer identity disk. -/
def diskData : NeighbourBiproductData C FiniteInterval.shape where
  B := diskIncoming
  H _ := 0
  D := diskOutgoing
  edgeIso i j h := eqToIso (by
    fin_cases i <;> fin_cases j <;>
      simp_all [FiniteInterval.shape, diskIncoming, diskOutgoing])
  incomingZero i h := by
    fin_cases i
    · exact isZero_zero C
    · have hr : FiniteInterval.shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.prev_eq' hr] using hr))
    · exact isZero_zero C
  outgoingZero i h := by
    fin_cases i
    · exact isZero_zero C
    · exact isZero_zero C
    · have hr : FiniteInterval.shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [FiniteInterval.shape.next_eq' hr] using hr))

/-- The identity disk has its actual canonical native row splittings. -/
def diskRows : NeighbourSplitRows diskData.complex := diskData.rows

/-- Every actual boundary-row bicone survives tensor square through its zero homology end. -/
def mappedBoundaryBilimit (i : Fin 3) :
    (tensorSquare.mapBinaryBicone (diskRows.boundarySplitting i).binaryBicone).IsBilimit :=
  mappedBinaryBilimitOfIsZeroRight tensorSquare (isZero_zero C)
    (diskRows.boundarySplitting i).binaryBiconeIsBilimit

private lemma diskCycles_top_zero : IsZero (diskRows.Z 2) := by
  apply IsZero.iff_id_eq_zero.mpr
  have hb : diskRows.b 2 = 0 := (isZero_zero C).eq_of_src _ _
  have hp : diskRows.p 2 = 0 := (isZero_zero C).eq_of_tgt _ _
  have hi := (diskRows.boundarySplitting 2).id
  rw [hb, hp, comp_zero, zero_comp, add_zero] at hi
  exact hi.symm

/-- Every actual term-row bicone survives tensor square through one zero end. -/
def mappedTermBilimit (i : Fin 3) :
    (tensorSquare.mapBinaryBicone (diskRows.termSplitting i).binaryBicone).IsBilimit := by
  fin_cases i
  · exact mappedBinaryBilimitOfIsZeroRight tensorSquare (isZero_zero C)
      (diskRows.termSplitting 0).binaryBiconeIsBilimit
  · exact mappedBinaryBilimitOfIsZeroRight tensorSquare (isZero_zero C)
      (diskRows.termSplitting 1).binaryBiconeIsBilimit
  · exact mappedBinaryBilimitOfIsZeroLeft tensorSquare diskCycles_top_zero
      (diskRows.termSplitting 2).binaryBiconeIsBilimit

/-- The actual tensor-square disk is formed by the native complex functor. -/
def mappedDisk : HomologicalComplex C FiniteInterval.shape :=
  (tensorSquare.mapHomologicalComplex FiniteInterval.shape).obj diskData.complex

/-- Actual preserved-bicone data supplies target native split-neighbour rows. -/
def mappedDiskRows : NeighbourSplitRows mappedDisk :=
  diskRows.mapOfIsBinaryBilimits tensorSquare mappedBoundaryBilimit mappedTermBilimit

/-- The actual target rows give the mapped disk's original contracting components. -/
def mappedDiskContraction : Homotopy (𝟙 mappedDisk) 0 :=
  mappedDiskRows.contractibleOfZeroHomology
    (fun _ => Functor.map_isZero tensorSquare (isZero_zero C))

/-- The mapped disk has a nonzero original term despite its constructed contraction. -/
lemma mappedDisk_top_nonzero : ¬ IsZero (mappedDisk.X 2) := by
  intro hz
  have hs : (mappedDiskRows.termSplitting 2).s = 0 := hz.eq_of_tgt _ _
  have hi := (mappedDiskRows.termSplitting 2).s_g
  rw [hs, zero_comp] at hi
  exact tensorUnit_identity_ne_zero hi.symm

/-- The same nonadditive coefficient functor preserves this nonzero split disk's contraction. -/
lemma nonadditive_and_contracted :
    ¬ tensorSquare.Additive ∧ ¬ IsZero (mappedDisk.X 2) ∧ Nonempty (Homotopy (𝟙 mappedDisk) 0) :=
  ⟨tensorSquare_not_additive, mappedDisk_top_nonzero, ⟨mappedDiskContraction⟩⟩

end SplitNeighbourNonadditiveTransport
