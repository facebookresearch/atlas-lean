/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricAlgebraComplex.Raw

/-!
# Algebra-linear maps of symmetric Hochschild coefficients

An `A`-linear coefficient map acts by `f ⊗ id` on raw Hochschild chains. The
resulting chain map restricts in each degree to the ground-linear coefficient map.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct MonoidalCategory

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [SMulCommClass k A M] [SMulCommClass k A N]
  [IsScalarTower k A M] [IsScalarTower k A N]

/-- The A-linear coefficient map in one Hochschild degree.

For a commutative ring k, a commutative k-algebra A and a compatible A-linear map f : M → N,
this map is f ⊗ id on M ⊗[k] A⊗n → N ⊗[k] A⊗n. -/
def algebraCoefficientLevelMap (f : M →ₗ[A] N) (n : ℕ) :
    M ⊗[k] TensorPower k n A →ₗ[A] N ⊗[k] TensorPower k n A :=
  TensorProduct.AlgebraTensorModule.map f LinearMap.id

/-- The pure-word value of an A-linear coefficient map.

For a commutative ring k, a commutative k-algebra A and a compatible A-linear f : M → N, m ⊗ x
maps to f(m) ⊗ x in degree n. -/
theorem algebraCoefficientLevelMap_tmul (f : M →ₗ[A] N) (n : ℕ) (m : M) (x : TensorPower k n A) :
    algebraCoefficientLevelMap k A f n (m ⊗ₜ[k] x) = f m ⊗ₜ[k] x := rfl

/-- The identity coefficient map acts identically on every A-linear Hochschild level.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M,
algebraCoefficientLevelMap(id_M,n)=id on M ⊗[k] A⊗n. -/
theorem algebraCoefficientLevelMap_id (n : ℕ) :
    algebraCoefficientLevelMap k A (LinearMap.id : M →ₗ[A] M) n = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.map_id

/-- Ground restriction of the algebra-linear coefficient map.

For a commutative ring k, a commutative k-algebra A and a compatible A-linear f : M → N,
restriction from A to k agrees with the ground coefficient map having algebra arrow id_A and
coefficient arrow f. -/
theorem algebraCoefficientLevelMap_restrictScalars (f : M →ₗ[A] N) (n : ℕ) :
    (algebraCoefficientLevelMap k A f n).restrictScalars k =
      ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A) (f.restrictScalars k) n := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  rw [LinearMap.restrictScalars_apply, algebraCoefficientLevelMap_tmul,
    ModuleCat.Algebra.Hochschild.linearMap_tprod]
  rfl

/-- The algebra-linear coefficient arrow commutes with the raw boundary.

For a commutative ring k, a commutative k-algebra A and a compatible A-linear f : M → N, bₙ,N
∘ fₙ₊₁ = fₙ ∘ bₙ,M on the raw coefficient tensor levels. -/
theorem algebraCoefficientLevelMap_boundary (f : M →ₗ[A] N) (n : ℕ) :
    (algebraBoundary k A N n).comp (algebraCoefficientLevelMap k A f (n + 1)) =
      (algebraCoefficientLevelMap k A f n).comp (algebraBoundary k A M n) := by
  letI := Module.oppositeOfCommutingAction A M
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := A)
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  letI : IsScalarTower k Aᵐᵒᵖ M :=
    ⟨fun c a m => smul_assoc c (MulOpposite.unop a) m⟩
  letI := Module.oppositeOfCommutingAction A N
  letI := Module.oppositeOfCommutingAction_smulComm A N (R := A)
  letI := Module.oppositeOfCommutingAction_smulComm A N (R := k)
  letI : IsScalarTower k Aᵐᵒᵖ N :=
    ⟨fun c a m => smul_assoc c (MulOpposite.unop a) m⟩
  apply LinearMap.restrictScalars_injective k
  rw [LinearMap.restrictScalars_comp, LinearMap.restrictScalars_comp,
    algebraCoefficientLevelMap_restrictScalars, algebraCoefficientLevelMap_restrictScalars]
  apply LinearMap.ext
  intro x
  change ((ModuleCat.Algebra.Hochschild.chainComplex k A N).d (n + 1) n).hom
      (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (f.restrictScalars k) (n + 1) x) =
    ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A) (f.restrictScalars k) n
      (((ModuleCat.Algebra.Hochschild.chainComplex k A M).d (n + 1) n).hom x)
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d, ModuleCat.Algebra.Hochschild.chainComplex_d]
  have hId (a : A) : (NonUnitalAlgHom.id k A) a = a := rfl
  have hLeft (a : A) (m : M) :
      (f.restrictScalars k) (a • m) = (NonUnitalAlgHom.id k A) a • (f.restrictScalars k) m := by
    rw [hId]
    exact f.map_smul a m
  have hRight (a : A) (m : M) :
      (f.restrictScalars k) (MulOpposite.op a • m) =
        MulOpposite.op ((NonUnitalAlgHom.id k A) a) • (f.restrictScalars k) m := by
    rw [hId]
    change f (a • m) = a • f m
    exact f.map_smul a m
  have h := ModuleCat.Algebra.Hochschild.linearMap_boundary_comm
    (NonUnitalAlgHom.id k A) (f.restrictScalars k) hLeft hRight n
  exact DFunLike.congr_fun h x

/-- The raw A-linear Hochschild chain map induced by a coefficient arrow.

For a commutative ring k, a commutative k-algebra A and a compatible A-linear f : M → N,
assemble its maps f ⊗ id in all degrees of algebraRawComplex. -/
def algebraRawCoefficientMap (f : M →ₗ[A] N) : algebraRawComplex k A M ⟶ algebraRawComplex k A N :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (algebraCoefficientLevelMap k A f n)) (by
    intro n
    apply ModuleCat.hom_ext
    dsimp only [algebraRawComplex]
    rw [ChainComplex.of_d, ChainComplex.of_d]
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    change
      (algebraBoundary k A N n).comp (algebraCoefficientLevelMap k A f (n + 1)) =
        (algebraCoefficientLevelMap k A f n).comp (algebraBoundary k A M n)
    exact algebraCoefficientLevelMap_boundary k A f n)

/-- The component formula of the raw algebra-linear coefficient chain map.

For a commutative ring k, a commutative k-algebra A and a compatible A-linear f : M → N, its
nth component is algebraCoefficientLevelMap(f,n). -/
theorem algebraRawCoefficientMap_f (f : M →ₗ[A] N) (n : ℕ) :
    ((algebraRawCoefficientMap k A f).f n).hom = algebraCoefficientLevelMap k A f n := rfl

end ModuleCat.Algebra.Hochschild.Symmetric
