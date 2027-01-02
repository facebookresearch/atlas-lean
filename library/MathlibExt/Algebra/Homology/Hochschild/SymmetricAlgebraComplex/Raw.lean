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
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Algebra-linear Hochschild chains with symmetric coefficients

For a commutative `k`-algebra `A`, an `A`-module `M` supplies symmetric coefficients.
Multiplication on the coefficient makes the Hochschild boundary `A`-linear. Its
successive differentials compose to zero, giving a complex of `A`-modules.

See Loday, *Cyclic Homology*, 2nd edition, Chapter 1.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct MonoidalCategory BigOperators

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) (A : Type v) (M : Type w) [CommRing k] [CommRing A]
  [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local instance : Module Aᵐᵒᵖ M := Module.oppositeOfCommutingAction A M

local instance : SMulCommClass A Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_smulComm A M (R := A)

local instance : SMulCommClass k Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_smulComm A M (R := k)

local instance : IsScalarTower k Aᵐᵒᵖ M :=
  ⟨fun c a m => smul_assoc c (MulOpposite.unop a) m⟩

local notation "symmetricRawComplex" => ModuleCat.Algebra.Hochschild.chainComplex k A M

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with its
symmetric right action. Put Cₙ = M ⊗[k] A^{⊗n}, with A acting only on the coefficient. The
coefficient action defines a ring homomorphism A → End(C(A,M)) in the category of k-module chain
complexes. A scalar a acts in degree n by a·(m ⊗ w) = (a·m) ⊗ w. -/
def scalarChainEndRingHom : A →+* End (symmetricRawComplex) := by
  exact ModuleCat.Algebra.Hochschild.coefficientEndRingHom
    (Algebra.lsmul k k M).toRingHom
    (fun a b m => by
      change a • (b • m) = b • (a • m)
      exact smul_comm a b m)
    (fun a b m => by
      change a • (b • m) = b • (a • m)
      exact smul_comm a b m)

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with its
symmetric right action. Put Cₙ = M ⊗[k] A^{⊗n}, with A acting only on the coefficient. For a ∈
A, scalarChainMap is the Hochschild chain endomorphism given in every degree by multiplication
by a on M and the identity on the algebra tail. -/
def scalarChainMap (a : A) : symmetricRawComplex ⟶ symmetricRawComplex :=
  (scalarChainEndRingHom k A M a).asHom

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with its
symmetric right action. Put Cₙ = M ⊗[k] A^{⊗n}, with A acting only on the coefficient. For a ∈
A, n : ℕ, m ∈ M and t : Fin n → A, the nth scalar chain map component sends m ⊗ ⊗ⱼtⱼ to (a·m) ⊗
⊗ⱼtⱼ. -/
theorem scalarChainMap_f_tprod (a : A) (n : ℕ) (m : M) (t : Fin n → A) :
    ((scalarChainMap k A M a).f n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k t) =
      (a • m) ⊗ₜ[k] PiTensorProduct.tprod k t := by
  exact ModuleCat.Algebra.Hochschild.coefficientEndRingHom_f_tprod
    (Algebra.lsmul k k M).toRingHom
    (fun c b m => by
      change c • (b • m) = b • (c • m)
      exact smul_comm c b m)
    (fun c b m => by
      change c • (b • m) = b • (c • m)
      exact smul_comm c b m) a n m t

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with its
symmetric right action. Put Cₙ = M ⊗[k] A^{⊗n}, with A acting only on the coefficient. For a ∈
A, n : ℕ and x ∈ Cₙ, the underlying degree-n map of scalarChainMap k A M a sends x to a·x under
the coefficient A-action. -/
theorem scalarChainMap_f_apply (a : A) (n : ℕ) (x : M ⊗[k] TensorPower k n A) :
    ((scalarChainMap k A M a).f n).hom x = a • x := by
  let s : (M ⊗[k] TensorPower k n A) →ₗ[k] M ⊗[k] TensorPower k n A :=
    ((scalarChainMap k A M a).f n).hom
  have h : s =
      TensorProduct.map (Algebra.lsmul k k M a) LinearMap.id := by
    apply ModuleCat.Algebra.Hochschild.tensorPower_ext
    intro m t
    have ht : TensorProduct.map (Algebra.lsmul k k M a) LinearMap.id
        (m ⊗ₜ[k] PiTensorProduct.tprod k t) = (a • m) ⊗ₜ[k] PiTensorProduct.tprod k t := by
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    exact (scalarChainMap_f_tprod k A M a n m t).trans ht.symm
  change s x = a • x
  rw [h]
  exact (TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor a x).symm

/-- Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module with its
symmetric right action. Put Cₙ = M ⊗[k] A^{⊗n}, with A acting only on the coefficient. The
Hochschild differential Cₙ₊₁ → Cₙ is A-linear for the coefficient action. algebraBoundary is
this A-linear map, with underlying function equal to the full Hochschild boundary. -/
def algebraBoundary (n : ℕ) :
    M ⊗[k] TensorPower k (n + 1) A →ₗ[A] M ⊗[k] TensorPower k n A where
  toFun := ((symmetricRawComplex).d (n + 1) n).hom
  map_add' x y := ((symmetricRawComplex).d (n + 1) n).hom.map_add x y
  map_smul' a x := by
    let d : (M ⊗[k] TensorPower k (n + 1) A) →ₗ[k] M ⊗[k] TensorPower k n A :=
      ((symmetricRawComplex).d (n + 1) n).hom
    have h := ConcreteCategory.congr_hom ((scalarChainMap k A M a).comm (n + 1) n) x
    change d
        (((scalarChainMap k A M a).f (n + 1)).hom x) =
      ((scalarChainMap k A M a).f n).hom (d x) at h
    have hs : ((scalarChainMap k A M a).f (n + 1)).hom x = a • x :=
      scalarChainMap_f_apply k A M a (n + 1) x
    have ht : ((scalarChainMap k A M a).f n).hom (d x) = a • d x :=
      scalarChainMap_f_apply k A M a n (d x)
    change d (a • x) = a • d x
    exact (congrArg d hs).symm.trans (h.trans ht)

/-- The A-linear Hochschild differential on coefficient tensor chains.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, this is b : M
⊗[k] A⊗(n+1) → M ⊗[k] A⊗n, viewed as A-linear through multiplication on M. -/
def algebraRawDifferential (n : ℕ) :
    ModuleCat.of A (M ⊗[k] TensorPower k (n + 1) A) ⟶
      ModuleCat.of A (M ⊗[k] TensorPower k n A) :=
  ModuleCat.ofHom (algebraBoundary k A M n)

/-- Two successive algebra-linear Hochschild differentials compose to zero.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, bₙ₊₁ ≫ bₙ = 0
on the A-linear coefficient tensor complex. -/
theorem algebraRawDifferential_comp (n : ℕ) :
    algebraRawDifferential k A M (n + 1) ≫ algebraRawDifferential k A M n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom ((symmetricRawComplex).d_comp_d (n + 2) (n + 1) n) x

/-- The algebra-linear symmetric Hochschild chain complex.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, its nth term
is M ⊗[k] A⊗n with the Hochschild differential and the A-action on the coefficient. -/
def algebraRawComplex : ChainComplex (ModuleCat.{max u v w} A) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of A (M ⊗[k] TensorPower k n A))
    (algebraRawDifferential k A M) (algebraRawDifferential_comp k A M)

end ModuleCat.Algebra.Hochschild.Symmetric
