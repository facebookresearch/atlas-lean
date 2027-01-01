/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.Maps
public import MathlibExt.Algebra.Module.CommutingOpposite
public import MathlibExt.AlgebraicTopology.SimplicialObject.HomOfComponents
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import MathlibExt.AlgebraicTopology.DoldKan.HomotopyNaturality
public import MathlibExt.Algebra.Homology.Hochschild.Simplicial

/-!
# Algebra scalars and the Hochschild normalization projector

Let k be a commutative ring, A a commutative k-algebra and M a compatible symmetric coefficient
module. Multiplication by an algebra scalar on the coefficient slot commutes with every face and
degeneracy of the coefficient bar, so it defines a simplicial endomorphism.

The Dold–Kan normalization projector P∞ and its homotopy to the identity are natural under these
simplicial scalar maps. Transporting them to the raw tensor terms Cₙ = M ⊗_k A^{⊗n} therefore
gives an A-linear projector and A-linear homotopy components. The projector is a chain
endomorphism, and its transported homotopy compares it with the identity in all degree pairs n,m
: ℕ.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct Simplicial

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [groundComm : SMulCommClass k A M] [IsScalarTower k A M]

local instance (priority := 2000) scalarBarGroundComm : SMulCommClass k A M :=
  IsScalarTower.to_smulCommClass

local instance scalarBarOppositeModule : Module Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction A M

local instance scalarBarOppositeComm : SMulCommClass A Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_smulComm A M (R := A)

local instance scalarBarGroundOppositeComm : SMulCommClass k Aᵐᵒᵖ M :=
  @Module.oppositeOfCommutingAction_smulComm A _ M _ _ _ k _
    IsScalarTower.to_smulCommClass

local instance scalarBarGroundOppositeTower : IsScalarTower k Aᵐᵒᵖ M :=
  ⟨fun r a m => smul_assoc r (MulOpposite.unop a) m⟩

local notation "coefficientScalarBar" =>
  (@ModuleCat.Algebra.Hochschild.coefficientBar k A M _ _ _ _ _
    (scalarBarOppositeModule A M) _ (scalarBarOppositeComm A M)
    (scalarBarGroundComm k A M) (scalarBarGroundOppositeComm k A M) _
    (scalarBarGroundOppositeTower k A M))
local notation "coefficientScalarBarObjIso" =>
  (@ModuleCat.Algebra.Hochschild.coefficientBarObjIso k A M _ _ _ _ _
    (scalarBarOppositeModule A M) _ (scalarBarOppositeComm A M)
    (scalarBarGroundComm k A M) (scalarBarGroundOppositeComm k A M) _
    (scalarBarGroundOppositeTower k A M))
local notation "coefficientScalarChainComplex" =>
  (@ModuleCat.Algebra.Hochschild.chainComplex k A M _ _ _ _ _
    (scalarBarOppositeModule A M) _ (scalarBarOppositeComm A M)
    (scalarBarGroundComm k A M) (scalarBarGroundOppositeComm k A M) _
    (scalarBarGroundOppositeTower k A M))
local notation "coefficientScalarChainIso" =>
  (@ModuleCat.Algebra.Hochschild.chainComplexIso k A M _ _ _ _ _
    (scalarBarOppositeModule A M) _ (scalarBarOppositeComm A M)
    (scalarBarGroundComm k A M) (scalarBarGroundOppositeComm k A M) _
    (scalarBarGroundOppositeTower k A M))

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For a ∈ A and n : ℕ, scalarTensorMap is the k-linear
endomorphism (m ⊗ w) ↦ (a·m) ⊗ w of Cₙ. -/
def scalarTensorMap (a : A) (n : ℕ) : Module.End k (M ⊗[k] TensorPower k n A) :=
  TensorProduct.map (Algebra.lsmul k k M a) LinearMap.id

include groundComm in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For a ∈ A, n : ℕ and x ∈ Cₙ, scalarTensorMap k A M a n x
equals a·x. -/
theorem scalarTensorMap_apply (a : A) (n : ℕ) (x : M ⊗[k] TensorPower k n A) :
    scalarTensorMap k A M a n x = a • x := by
  exact (TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor a x).symm

omit [SMulCommClass k A M] in
private theorem scalarTensorMap_eq_linearMap (a : A) (n : ℕ) :
    scalarTensorMap k A M a n = ModuleCat.Algebra.Hochschild.linearMap
      (NonUnitalAlgHom.id k A) (Algebra.lsmul k k M a) n := by
  change TensorProduct.map (Algebra.lsmul k k M a) LinearMap.id =
    TensorProduct.map (Algebra.lsmul k k M a)
      (PiTensorProduct.map (fun _ : Fin n => (LinearMap.id : A →ₗ[k] A)))
  rw [PiTensorProduct.map_id]

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For a ∈ A and n : ℕ, transport scalarTensorMap through the
degree-n bar coordinate isomorphism. This gives scalarBarMapComponent, an endomorphism of the
simplicial degree Xₙ. -/
def scalarBarMapComponent (a : A) (n : ℕ) :
    (coefficientScalarBar).obj (Opposite.op ⦋n⦌) ⟶
      (coefficientScalarBar).obj (Opposite.op ⦋n⦌) :=
  (coefficientScalarBarObjIso n).hom ≫ ModuleCat.ofHom (scalarTensorMap k A M a n) ≫
    (coefficientScalarBarObjIso n).inv

private theorem conjScalarBarSquare
    {C : Type*} [Category* C] {B B' T T' : C} (e : B ≅ T) (e' : B' ≅ T')
    (f : B ⟶ B') (s : T ⟶ T) (t : T' ⟶ T')
    (h : s ≫ (e.inv ≫ f ≫ e'.hom) = (e.inv ≫ f ≫ e'.hom) ≫ t) :
    (e.hom ≫ s ≫ e.inv) ≫ f = f ≫ (e'.hom ≫ t ≫ e'.inv) := by
  apply (cancel_epi e.inv).mp
  apply (cancel_mono e'.hom).mp
  have hl : (e.inv ≫ ((e.hom ≫ s ≫ e.inv) ≫ f)) ≫ e'.hom =
      s ≫ (e.inv ≫ f ≫ e'.hom) := by
    simp only [Category.assoc, e.inv_hom_id_assoc]
  have hr : (e.inv ≫ (f ≫ (e'.hom ≫ t ≫ e'.inv))) ≫ e'.hom =
      (e.inv ≫ f ≫ e'.hom) ≫ t := by
    simp only [Category.assoc, e'.inv_hom_id, Category.comp_id]
  exact hl.trans (h.trans hr.symm)

include groundComm in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For a ∈ A, n : ℕ and i ∈ Fin(n+2), the scalar bar components
Sₙ satisfy Sₙ₊₁ ≫ δᵢ = δᵢ ≫ Sₙ, including the endpoint actions and internal adjacent products. -/
theorem scalarBarMapComponent_face (a : A) (n : ℕ) (i : Fin (n + 2)) :
    scalarBarMapComponent k A M a (n + 1) ≫ (coefficientScalarBar).δ i =
      (coefficientScalarBar).δ i ≫ scalarBarMapComponent k A M a n := by
  have h : ModuleCat.ofHom (scalarTensorMap k A M a (n + 1)) ≫
      ModuleCat.Algebra.Hochschild.face k A M n i =
    ModuleCat.Algebra.Hochschild.face k A M n i ≫
      ModuleCat.ofHom (scalarTensorMap k A M a n) := by
    apply ModuleCat.hom_ext
    simp only [scalarTensorMap_eq_linearMap]
    exact ModuleCat.Algebra.Hochschild.linearMap_face_comm
      (NonUnitalAlgHom.id k A) (Algebra.lsmul k k M a)
      (by intro b m; exact smul_comm a b m)
      (by intro b m; change a • (b • m) = b • (a • m); exact smul_comm a b m) n i
  let e := coefficientScalarBarObjIso (n + 1)
  let e' := coefficientScalarBarObjIso n
  let f := (coefficientScalarBar).δ i
  let s := ModuleCat.ofHom (scalarTensorMap k A M a (n + 1))
  let t := ModuleCat.ofHom (scalarTensorMap k A M a n)
  have hTransport : s ≫ (e.inv ≫ f ≫ e'.hom) = (e.inv ≫ f ≫ e'.hom) ≫ t := h
  exact conjScalarBarSquare e e' f s t hTransport

include groundComm in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For a ∈ A, n : ℕ and i ∈ Fin(n+1), the scalar bar components
satisfy Sₙ ≫ sᵢ = sᵢ ≫ Sₙ₊₁. Degeneracies insert a unit in the algebra tail and leave the
coefficient scalar action unchanged. -/
theorem scalarBarMapComponent_degeneracy (a : A) (n : ℕ) (i : Fin (n + 1)) :
    scalarBarMapComponent k A M a n ≫ (coefficientScalarBar).σ i =
      (coefficientScalarBar).σ i ≫ scalarBarMapComponent k A M a (n + 1) := by
  have h : ModuleCat.ofHom (scalarTensorMap k A M a n) ≫
      ModuleCat.Algebra.Hochschild.degeneracy k A M n i =
    ModuleCat.Algebra.Hochschild.degeneracy k A M n i ≫
      ModuleCat.ofHom (scalarTensorMap k A M a (n + 1)) := by
    apply ModuleCat.hom_ext
    apply ModuleCat.Algebra.Hochschild.tensorPower_ext
    intro m x
    let d : (M ⊗[k] TensorPower k n A) →ₗ[k] M ⊗[k] TensorPower k (n + 1) A :=
      (ModuleCat.Algebra.Hochschild.degeneracy k A M n i).hom
    change d (scalarTensorMap k A M a n (m ⊗ₜ[k] PiTensorProduct.tprod k x)) =
      scalarTensorMap k A M a (n + 1) (d (m ⊗ₜ[k] PiTensorProduct.tprod k x))
    rw [scalarTensorMap_apply]
    have h₁ := ModuleCat.Algebra.Hochschild.degeneracy_tprod k A M n i (a • m) x
    have h₀ := ModuleCat.Algebra.Hochschild.degeneracy_tprod k A M n i m x
    have h₁' : d ((a • m) ⊗ₜ[k] PiTensorProduct.tprod k x) =
        (a • m) ⊗ₜ[k] PiTensorProduct.tprod k (ModuleCat.Algebra.Hochschild.hochschildInsertOne i x)
            := h₁
    have h₀' : d (m ⊗ₜ[k] PiTensorProduct.tprod k x) =
        m ⊗ₜ[k] PiTensorProduct.tprod k (ModuleCat.Algebra.Hochschild.hochschildInsertOne i x) := h₀
    have hs : scalarTensorMap k A M a (n + 1)
        (m ⊗ₜ[k] PiTensorProduct.tprod k (ModuleCat.Algebra.Hochschild.hochschildInsertOne i x)) =
        (a • m) ⊗ₜ[k] PiTensorProduct.tprod k
          (ModuleCat.Algebra.Hochschild.hochschildInsertOne i x) := by
      rw [scalarTensorMap_apply]
      rfl
    exact h₁'.trans ((congrArg (scalarTensorMap k A M a (n + 1)) h₀').trans hs).symm
  let e := coefficientScalarBarObjIso n
  let e' := coefficientScalarBarObjIso (n + 1)
  let f := (coefficientScalarBar).σ i
  let s := ModuleCat.ofHom (scalarTensorMap k A M a n)
  let t := ModuleCat.ofHom (scalarTensorMap k A M a (n + 1))
  have hTransport : s ≫ (e.inv ≫ f ≫ e'.hom) = (e.inv ≫ f ≫ e'.hom) ≫ t := h
  exact conjScalarBarSquare e e' f s t hTransport

include groundComm in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. The degreewise coefficient scalar components and their face
and degeneracy identities define scalarBarMap k A M a : X → X for each a ∈ A. -/
def scalarBarMap (a : A) : coefficientScalarBar ⟶ coefficientScalarBar :=
  SimplicialObject.homOfComponents (scalarBarMapComponent k A M a)
    (fun {n} i => scalarBarMapComponent_face k A M a n i)
    (fun {n} i => scalarBarMapComponent_degeneracy k A M a n i)

include groundComm in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For a ∈ A and n : ℕ, the component of scalarBarMap k A M a at
[n] equals scalarBarMapComponent k A M a n, the coefficient-first scalar action in bar
coordinates. -/
theorem scalarBarMap_app (a : A) (n : ℕ) :
    (scalarBarMap k A M a).app (Opposite.op ⦋n⦌) = scalarBarMapComponent k A M a n :=
  SimplicialObject.homOfComponents_app_mk (scalarBarMapComponent k A M a)
    (fun {n} i => scalarBarMapComponent_face k A M a n i)
    (fun {n} i => scalarBarMapComponent_degeneracy k A M a n i) n

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. In degree n : ℕ, transport the component of the Dold–Kan
projector P∞ on the alternating-face complex of X through the bar coordinate isomorphism. The
resulting k-linear endomorphism of Cₙ is rawNativeNormalizationProjector k A M n. -/
def rawNativeNormalizationProjector (n : ℕ) : Module.End k (M ⊗[k] TensorPower k n A) :=
  (coefficientScalarBarObjIso n).hom.hom.comp
    (((AlgebraicTopology.DoldKan.PInfty (X := coefficientScalarBar)).f n).hom.comp
      (coefficientScalarBarObjIso n).inv.hom)

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For n,m : ℕ, transport the (n,m)-component of the Dold–Kan
homotopy P∞ ∼ id through the source and target bar coordinates. This gives
rawNativeNormalizationHomotopyComponent : Cₙ →ₗ[k] Cₘ. -/
def rawNativeNormalizationHomotopyComponent (n m : ℕ) :
    M ⊗[k] TensorPower k n A →ₗ[k] M ⊗[k] TensorPower k m A :=
  (coefficientScalarBarObjIso m).hom.hom.comp
    (((AlgebraicTopology.DoldKan.homotopyPInftyToId (coefficientScalarBar)).hom n m).hom.comp
      (coefficientScalarBarObjIso n).inv.hom)

include groundComm in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For n : ℕ, a ∈ A and x ∈ Cₙ, the tensor-coordinate
normalization projector Pₙ satisfies Pₙ(a·x) = a·Pₙ(x). Naturality of P∞ under the simplicial
scalar endomorphism supplies this A-linearity law. -/
theorem rawNativeNormalizationProjector_smul (n : ℕ) (a : A)
    (x : M ⊗[k] TensorPower k n A) :
    rawNativeNormalizationProjector k A M n (a • x) =
      a • rawNativeNormalizationProjector k A M n x
        := by
  have h := AlgebraicTopology.DoldKan.PInfty_f_naturality n (scalarBarMap k A M a)
  rw [scalarBarMap_app] at h
  have hc := congrArg (fun f => (coefficientScalarBarObjIso n).inv ≫ f ≫
    (coefficientScalarBarObjIso n).hom) h
  simp only [scalarBarMapComponent, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] at hc
  have hx := ConcreteCategory.congr_hom hc x
  change rawNativeNormalizationProjector k A M n (scalarTensorMap k A M a n x) =
    scalarTensorMap k A M a n (rawNativeNormalizationProjector k A M n x) at hx
  simpa only [scalarTensorMap_apply] using hx

include groundComm in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For n,m : ℕ, a ∈ A and x ∈ Cₙ, the tensor-coordinate homotopy
component hₙₘ satisfies hₙₘ(a·x) = a·hₙₘ(x). This follows from naturality of the Dold–Kan
homotopy under the simplicial coefficient scalar map. -/
theorem rawNativeNormalizationHomotopyComponent_smul (n m : ℕ) (a : A)
    (x : M ⊗[k] TensorPower k n A) :
    rawNativeNormalizationHomotopyComponent k A M n m (a • x) =
      a • rawNativeNormalizationHomotopyComponent k A M n m x := by
  have h := AlgebraicTopology.DoldKan.homotopyPInftyToId_hom_naturality n m (scalarBarMap k A M a)
  rw [scalarBarMap_app, scalarBarMap_app] at h
  have hc := congrArg (fun f => (coefficientScalarBarObjIso n).inv ≫ f ≫
    (coefficientScalarBarObjIso m).hom) h
  simp only [scalarBarMapComponent, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] at hc
  have hx := ConcreteCategory.congr_hom hc x
  change scalarTensorMap k A M a m (rawNativeNormalizationHomotopyComponent k A M n m x) =
    rawNativeNormalizationHomotopyComponent k A M n m (scalarTensorMap k A M a n x) at hx
  simpa only [scalarTensorMap_apply] using hx.symm

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. Conjugating P∞ by the raw-to-alternating-bar chain
isomorphism gives rawNativeNormalizationProjectorComplex : C(A,M) → C(A,M), a k-linear chain
endomorphism. -/
def rawNativeNormalizationProjectorComplex :
    coefficientScalarChainComplex ⟶ coefficientScalarChainComplex :=
  (coefficientScalarChainIso).hom ≫ AlgebraicTopology.DoldKan.PInfty
    (X := coefficientScalarBar) ≫ (coefficientScalarChainIso).inv

omit [SMulCommClass k A M] in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For n : ℕ, the underlying linear map of the nth component of
rawNativeNormalizationProjectorComplex equals rawNativeNormalizationProjector k A M n. -/
theorem rawNativeNormalizationProjectorComplex_f (n : ℕ) :
    ((rawNativeNormalizationProjectorComplex k A M).f n).hom =
      rawNativeNormalizationProjector k A M n := rfl

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. Transporting the Dold–Kan homotopy P∞ ∼ id through the
raw/bar chain isomorphism gives a homotopy from rawNativeNormalizationProjectorComplex k A M to
the identity of C(A,M). -/
def rawNativeNormalizationHomotopy :
    Homotopy (rawNativeNormalizationProjectorComplex k A M) (𝟙
      (coefficientScalarChainComplex)) := by
  let c := coefficientScalarChainIso
  let h := ((AlgebraicTopology.DoldKan.homotopyPInftyToId (coefficientScalarBar)).compRightId
      c.inv).compLeft c.hom
  exact h.trans (Homotopy.ofEq c.hom_inv_id)

omit [SMulCommClass k A M] in
/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with
symmetric right action. Put Cₙ = M ⊗_k A^{⊗n}, with A acting only on the coefficient, and let X
be the simplicial coefficient bar. For all n,m : ℕ, the underlying linear map of the
(n,m)-component of rawNativeNormalizationHomotopy equals rawNativeNormalizationHomotopyComponent
k A M n m. -/
theorem rawNativeNormalizationHomotopy_hom (n m : ℕ) :
    ((rawNativeNormalizationHomotopy k A M).hom n m).hom =
      rawNativeNormalizationHomotopyComponent k A M n m := by
  let K : ChainComplex (ModuleCat.{max u v w} k) ℕ := coefficientScalarChainComplex
  let B : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj coefficientScalarBar
  let c : K ≅ B := coefficientScalarChainIso
  let P : B ⟶ B := AlgebraicTopology.DoldKan.PInfty (X := coefficientScalarBar)
  let H : Homotopy P (𝟙 B) :=
    AlgebraicTopology.DoldKan.homotopyPInftyToId coefficientScalarBar
  let H' := (H.compRightId c.inv).compLeft c.hom
  have ofEq_hom_zero {f g : K ⟶ K} (e : f = g) (i j : ℕ) :
      (Homotopy.ofEq e).hom i j = (0 : K.X i ⟶ K.X j) := rfl
  have hRight : (H.compRightId c.inv).hom n m = H.hom n m ≫ c.inv.f m := by
    let a : B.X n ⟶ K.X m := H.hom n m ≫ c.inv.f m
    let b : B.X n ⟶ K.X m := (Homotopy.ofEq (Category.id_comp c.inv)).hom n m
    have hb : b = (0 : B.X n ⟶ K.X m) := rfl
    change a + b = a
    exact (congrArg (fun z : B.X n ⟶ K.X m => a + z) hb).trans (add_zero a)
  have hTransport : H'.hom n m = c.hom.f n ≫ H.hom n m ≫ c.inv.f m := by
    change c.hom.f n ≫ (H.compRightId c.inv).hom n m = _
    exact congrArg (fun g => c.hom.f n ≫ g) hRight
  have hComp : (rawNativeNormalizationHomotopy k A M).hom n m = H'.hom n m := by
    change H'.hom n m + (Homotopy.ofEq c.hom_inv_id).hom n m = _
    rw [ofEq_hom_zero c.hom_inv_id n m, add_zero]
  rw [hComp]
  exact (congrArg ModuleCat.Hom.hom hTransport).trans (by rfl)

end ModuleCat.Algebra.Hochschild.Symmetric
