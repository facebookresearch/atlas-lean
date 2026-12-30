/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricCoefficients.Raw
public import MathlibExt.Algebra.Homology.Hochschild.Maps
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleUnit
public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The diagonal map of raw symmetric Hochschild chains

The coefficient diagonal multiplies the two ordered tails degreewise and acts on
the coefficient through the lifted regular action. It commutes with the faces
and induces a map from the alternating-face complex of the degreewise tensor.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct Simplicial MonoidalCategory BigOperators ModuleCat.UniverseTensor

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

variable (k : Type u) (A : Type v) (M : Type w) [CommRing k] [CommRing A]
  [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

/-- The regular coefficient action in the Hochschild diagonal.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, ULift A ⊗[k]
M maps to M by a₀ ⊗ m ↦ a₀.down • m. -/
def diagonalCoefficient : ULift.{w} A ⊗[k] M →ₗ[k] M :=
  (coefficientTensorAction k A M).comp
    (TensorProduct.map (ULift.moduleEquiv : ULift.{w} A ≃ₗ[k] A).toLinearMap LinearMap.id)

/-- The pure coefficient value of the Hochschild diagonal.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M,
diagonalCoefficient(a₀ ⊗ m) = a₀.down • m, retaining the lifted regular coefficient. -/
lemma diagonalCoefficient_tmul (a0 : ULift.{w} A) (m : M) :
    diagonalCoefficient k A M (a0 ⊗ₜ[k] m) = a0.down • m := by
  unfold diagonalCoefficient
  rw [LinearMap.comp_apply, TensorProduct.map_tmul]
  change TensorProduct.lift (Algebra.lsmul k k M : A →ₐ[k] Module.End k M).toLinearMap
      (a0.down ⊗ₜ[k] m) = _
  rw [TensorProduct.lift.tmul]
  exact Algebra.lsmul_apply k k M a0.down m

/-- Coordinatewise multiplication of two equal-length tensor tails.

For a commutative ring k and a commutative k-algebra A, this k-linear map A⊗n ⊗[k] A⊗n → A⊗n
multiplies corresponding entries of the two words. -/
def diagonalTail (n : ℕ) :
    TensorPower k n A ⊗[k] TensorPower k n A →ₗ[k] TensorPower k n A :=
  TensorProduct.lift (PiTensorProduct.map₂ (fun _ : Fin n => LinearMap.mul k A))

/-- The equal-degree diagonal tail formula.

For a commutative ring k, a commutative k-algebra A and a,b : Fin n → A, diagonalTail(tprod(a)
⊗ tprod(b)) = tprod(i ↦ aᵢbᵢ). -/
lemma diagonalTail_tprod (n : ℕ) (a b : Fin n → A) :
    diagonalTail k A n
      (PiTensorProduct.tprod k a ⊗ₜ[k] PiTensorProduct.tprod k b) =
      PiTensorProduct.tprod k (fun i => a i * b i) := by
  unfold diagonalTail
  rw [TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod]
  simp only [LinearMap.mul_apply']

/-- The raw coefficient-and-tail diagonal in degree n.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, combine a
regular-coefficient n-word and an M-coefficient n-word by multiplying corresponding A entries
and applying the regular head to M. -/
def diagonalRaw (n : ℕ) :
    (ULift.{w} A ⊗[k] TensorPower k n A) ⊗[k]
        (M ⊗[k] TensorPower k n A) →ₗ[k] M ⊗[k] TensorPower k n A :=
  (TensorProduct.map (diagonalCoefficient k A M)
    (diagonalTail k A n)).comp
    (TensorProduct.tensorTensorTensorComm k (ULift.{w} A) (TensorPower k n A)
      M (TensorPower k n A)).toLinearMap

/-- The complete pure-word formula for the raw Hochschild diagonal.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, (a₀ ⊗
tprod(a)) ⊗ (m ⊗ tprod(b)) maps to (a₀.down • m) ⊗ tprod(i ↦ aᵢbᵢ). -/
lemma diagonalRaw_tprod (n : ℕ) (a0 : ULift.{w} A) (m : M)
    (a b : Fin n → A) :
    diagonalRaw k A M n
        ((a0 ⊗ₜ[k] PiTensorProduct.tprod k a) ⊗ₜ[k]
          (m ⊗ₜ[k] PiTensorProduct.tprod k b)) =
      (a0.down • m) ⊗ₜ[k] PiTensorProduct.tprod k (fun i => a i * b i) := by
  unfold diagonalRaw
  change TensorProduct.map (diagonalCoefficient k A M)
      (diagonalTail k A n)
      ((TensorProduct.tensorTensorTensorComm k (ULift.{w} A) (TensorPower k n A)
        M (TensorPower k n A))
        ((a0 ⊗ₜ[k] PiTensorProduct.tprod k a) ⊗ₜ[k]
          (m ⊗ₜ[k] PiTensorProduct.tprod k b))) = _
  rw [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    diagonalCoefficient_tmul, diagonalTail_tprod]

/-- A symmetric Hochschild face in raw tensor coordinates.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, face i :
Cₙ₊₁(M) → Cₙ(M) acts on the first coefficient when i=0, multiplies adjacent entries for
0<i<n+1, and acts by the last coefficient when i=n+1. -/
def rawFace (n : ℕ) (i : Fin (n + 2)) :
    ModuleCat.of k (M ⊗[k] TensorPower k (n + 1) A) ⟶
      ModuleCat.of k (M ⊗[k] TensorPower k n A) :=
  (coefficientBarObjIso k A M (n + 1)).inv ≫
    (coefficientBar k A M).δ i ≫
      (coefficientBarObjIso k A M n).hom

/-- The three cases of a symmetric raw face on a tensor word.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, face zero
removes a₀ and acts by a₀ on m; face n+1 removes aₙ and acts by aₙ; face i=j+1 multiplies
aⱼaⱼ₊₁. This is an unsigned face formula. -/
lemma rawFace_tprod (n : ℕ) (i : Fin (n + 2)) (m : M)
    (a : Fin (n + 1) → A) :
    (rawFace k A M n i).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      Fin.cases
        ((a 0 • m) ⊗ₜ[k] PiTensorProduct.tprod k
          (ModuleCat.Algebra.Hochschild.hochschildDropFirst a))
        (Fin.lastCases
          ((a (Fin.last n) • m) ⊗ₜ[k] PiTensorProduct.tprod k
            (ModuleCat.Algebra.Hochschild.hochschildDropLast a))
          (fun j : Fin n => m ⊗ₜ[k] PiTensorProduct.tprod k
            (ModuleCat.Algebra.Hochschild.hochschildMulAdjacent j a))) i := by
  let := opModule A M
  let := actionsComm A M
  let := kOpComm k A M
  let := kOpTower k A M
  change (ModuleCat.Algebra.Hochschild.face k A M n i).hom
      (m ⊗ₜ[k] PiTensorProduct.tprod k a) = _
  rw [ModuleCat.Algebra.Hochschild.face_tprod]
  rfl

/-- The raw diagonal commutes with each equal-degree face.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, applying the
raw diagonal in degree n+1 and then face i equals applying face i to both source words and
then the degree-n diagonal. -/
lemma diagonalRaw_face (n : ℕ) (i : Fin (n + 2)) :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  ModuleCat.ofHom (diagonalRaw k A M (n + 1)) ≫
      rawFace k A M n i =
    (rawFace k A (ULift.{w} A) n i ⊗ₘ
      rawFace k A M n i) ≫
        ModuleCat.ofHom (diagonalRaw k A M n) := by
  let : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  let : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  let : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  let : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)
  apply ModuleCat.hom_ext
  apply TensorProduct.curry_injective
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro a0 a
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m b
  change (rawFace k A M n i).hom
      (diagonalRaw k A M (n + 1)
        ((a0 ⊗ₜ[k] PiTensorProduct.tprod k a) ⊗ₜ[k]
          (m ⊗ₜ[k] PiTensorProduct.tprod k b))) =
    diagonalRaw k A M n
      (((rawFace k A (ULift.{w} A) n i).hom
          (a0 ⊗ₜ[k] PiTensorProduct.tprod k a)) ⊗ₜ[k]
        ((rawFace k A M n i).hom
          (m ⊗ₜ[k] PiTensorProduct.tprod k b)))
  rw [diagonalRaw_tprod, rawFace_tprod,
    rawFace_tprod, rawFace_tprod]
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun l => ?_) j) i
  · simp only [Fin.cases_zero, diagonalRaw_tprod]
    change ((a 0 * b 0) • (a0.down • m)) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : Fin n => a j.succ * b j.succ) =
      ((a 0 * a0.down) • (b 0 • m)) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : Fin n => a j.succ * b j.succ)
    congr 1
    simp only [smul_smul]
    rw [mul_right_comm]
  · simp only [Fin.cases_succ, Fin.lastCases_last, diagonalRaw_tprod]
    change ((a (Fin.last n) * b (Fin.last n)) • (a0.down • m)) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : Fin n => a j.castSucc * b j.castSucc) =
      ((a (Fin.last n) * a0.down) • (b (Fin.last n) • m)) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : Fin n => a j.castSucc * b j.castSucc)
    congr 1
    simp only [smul_smul]
    rw [mul_right_comm]
  · simp only [Fin.cases_succ, Fin.lastCases_castSucc, diagonalRaw_tprod]
    congr 1
    apply congrArg (PiTensorProduct.tprod k)
    funext j
    by_cases hj : j = l
    · subst j
      simp only [ModuleCat.Algebra.Hochschild.hochschildMulAdjacent]
      exact mul_mul_mul_comm _ _ _ _
    · simp only [ModuleCat.Algebra.Hochschild.hochschildMulAdjacent, ite_eq_right hj]

/-- The coefficient-bar diagonal component in chain degree n.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, this map
takes degree n of the alternating-face complex of the levelwise tensor product of the two
coefficient bars to Cₙ(M). -/
def diagonalComponent (n : ℕ) :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj
    ((coefficientBar k A (ULift.{w} A)) ⊗ (coefficientBar k A M))).X n ⟶
      (chainComplex k A M).X n := by
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)
  exact ((coefficientBarObjIso k A (ULift.{w} A) n).hom ⊗ₘ
    (coefficientBarObjIso k A M n).hom) ≫
      ModuleCat.ofHom (diagonalRaw k A M n)

/-- The coefficient-bar diagonal component intertwines faces.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, its
degree-n+1 component followed by rawFace(i) equals the tensor product of the two simplicial
faces followed by its degree-n component. -/
lemma diagonalComponent_face (n : ℕ) (i : Fin (n + 2)) :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  diagonalComponent k A M (n + 1) ≫ rawFace k A M n i =
    ((coefficientBar k A (ULift.{w} A)).δ i ⊗ₘ (coefficientBar k A M).δ i) ≫
      diagonalComponent k A M n := by
  let : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  let : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  let : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  let : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)
  have hX :
      (coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ≫
        rawFace k A (ULift.{w} A) n i =
      (coefficientBar k A (ULift.{w} A)).δ i ≫ (coefficientBarObjIso k A (ULift.{w} A) n).hom := by
    simp only [rawFace, Iso.hom_inv_id_assoc]
  have hY :
      (coefficientBarObjIso k A M (n + 1)).hom ≫ rawFace k A M n i =
      (coefficientBar k A M).δ i ≫ (coefficientBarObjIso k A M n).hom := by
    simp only [rawFace, Iso.hom_inv_id_assoc]
  have hTensor :
      ((coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ⊗ₘ
        (coefficientBarObjIso k A M (n + 1)).hom) ≫
        (rawFace k A (ULift.{w} A) n i ⊗ₘ rawFace k A M n i) =
      ((coefficientBar k A (ULift.{w} A)).δ i ⊗ₘ
        (coefficientBar k A M).δ i) ≫
        ((coefficientBarObjIso k A (ULift.{w} A) n).hom ⊗ₘ
          (coefficientBarObjIso k A M n).hom) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hX, hY,
      MonoidalCategory.tensorHom_comp_tensorHom]
  have hTyped :
      (((coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ⊗ₘ
          (coefficientBarObjIso k A M (n + 1)).hom) ≫
        ModuleCat.ofHom (diagonalRaw k A M (n + 1))) ≫
        rawFace k A M n i =
      ((coefficientBar k A (ULift.{w} A)).δ i ⊗ₘ
        (coefficientBar k A M).δ i) ≫
        (((coefficientBarObjIso k A (ULift.{w} A) n).hom ⊗ₘ
          (coefficientBarObjIso k A M n).hom) ≫
          ModuleCat.ofHom (diagonalRaw k A M n)) := by
    calc
      _ = ((coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ⊗ₘ
          (coefficientBarObjIso k A M (n + 1)).hom) ≫
          (ModuleCat.ofHom (diagonalRaw k A M (n + 1)) ≫
            rawFace k A M n i) := Category.assoc _ _ _
      _ = ((coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ⊗ₘ
          (coefficientBarObjIso k A M (n + 1)).hom) ≫
          ((rawFace k A (ULift.{w} A) n i ⊗ₘ
            rawFace k A M n i) ≫
              ModuleCat.ofHom (diagonalRaw k A M n)) :=
        congrArg (fun f => ((coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ⊗ₘ
          (coefficientBarObjIso k A M (n + 1)).hom) ≫ f)
          (diagonalRaw_face k A M n i)
      _ = (((coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ⊗ₘ
          (coefficientBarObjIso k A M (n + 1)).hom) ≫
          (rawFace k A (ULift.{w} A) n i ⊗ₘ
            rawFace k A M n i)) ≫
            ModuleCat.ofHom (diagonalRaw k A M n) :=
        (Category.assoc _ _ _).symm
      _ = (((coefficientBar k A (ULift.{w} A)).δ i ⊗ₘ
          (coefficientBar k A M).δ i) ≫
          ((coefficientBarObjIso k A (ULift.{w} A) n).hom ⊗ₘ
            (coefficientBarObjIso k A M n).hom)) ≫
            ModuleCat.ofHom (diagonalRaw k A M n) :=
        congrArg (fun f => f ≫ ModuleCat.ofHom (diagonalRaw k A M n)) hTensor
      _ = _ := Category.assoc _ _ _
  exact hTyped

/-- The symmetric target differential is the alternating sum of raw faces.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, d : Cₙ₊₁ → Cₙ
is ∑ᵢ₌₀ⁿ⁺¹ (-1)ⁱ rawFace(n,i), with integer signs. -/
lemma targetDifferential (n : ℕ) :
    (chainComplex k A M).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • rawFace k A M n i := by
  let := opModule A M
  let := actionsComm A M
  let := kOpComm k A M
  let := kOpTower k A M
  change (ModuleCat.Algebra.Hochschild.chainComplex k A M).d (n + 1) n = _
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d,
    ModuleCat.Algebra.Hochschild.boundary_eq_sum]
  rfl

/-- The chain map induced by the coefficient simplicial diagonal.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, the
alternating-face complex of coefficientBar(ULift A) ⊗ coefficientBar(M) maps to
chainComplex(M) through diagonalComponent in every degree. -/
def diagonalChainMap :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj
      ((coefficientBar k A (ULift.{w} A)) ⊗ (coefficientBar k A M)) ⟶
    chainComplex k A M := by
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)
  exact ChainComplex.ofHom (diagonalComponent k A M) (by
    intro n
    have hSum :
        (((coefficientBarObjIso k A (ULift.{w} A) (n + 1)).hom ⊗ₘ
          (coefficientBarObjIso k A M (n + 1)).hom) ≫
          ModuleCat.ofHom (diagonalRaw k A M (n + 1))) ≫
          (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • rawFace k A M n i) =
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((coefficientBar k A (ULift.{w} A)).δ i ⊗ₘ
            (coefficientBar k A M).δ i)) ≫
          (((coefficientBarObjIso k A (ULift.{w} A) n).hom ⊗ₘ
            (coefficientBarObjIso k A M n).hom) ≫
            ModuleCat.ofHom (diagonalRaw k A M n)) := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp,
        Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      exact Finset.sum_congr rfl (fun i _ => congrArg
        (fun f => (-1 : ℤ) ^ (i : ℕ) • f)
        (diagonalComponent_face k A M n i))
    have hSource :
        ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj
          ((coefficientBar k A (ULift.{w} A)) ⊗
            (coefficientBar k A M))).d (n + 1) n =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((coefficientBar k A (ULift.{w} A)).δ i ⊗ₘ
            (coefficientBar k A M).δ i) := by
      rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
        AlgebraicTopology.AlternatingFaceMapComplex.objD]
      rfl
    have hTargetComp := congrArg
      (fun f : (chainComplex k A M).X (n + 1) ⟶
          (chainComplex k A M).X n =>
        diagonalComponent k A M (n + 1) ≫ f)
      (targetDifferential k A M n)
    have hSourceComp := congrArg
      (fun f : ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj
          ((coefficientBar k A (ULift.{w} A)) ⊗
            (coefficientBar k A M))).X (n + 1) ⟶
        ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj
          ((coefficientBar k A (ULift.{w} A)) ⊗
            (coefficientBar k A M))).X n =>
        f ≫ diagonalComponent k A M n) hSource
    exact hTargetComp.trans (hSum.trans hSourceComp.symm))

end ModuleCat.Algebra.Hochschild.Symmetric
