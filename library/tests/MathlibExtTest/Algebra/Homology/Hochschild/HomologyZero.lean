/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.HomologyZero

/-!
# Public coefficient consumers of Hochschild degree zero

These consumers retain an arbitrary associative algebra, a genuine bimodule
which is only an additive group, and independent scalar/algebra/coefficient
universes. They use the literal boundary and native homology class map.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w z

namespace MathlibExtTest.Algebra.Homology.Hochschild.HomologyZero

section QuotientOnly

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

-- The span and quotient need no commutation or scalar-tower data.
example : ModuleCat.Algebra.Hochschild.commutatorSubmodule k A M =
    Submodule.span k (Set.range (fun p : A × M =>
      p.1 • p.2 - MulOpposite.op p.1 • p.2)) := rfl

example : ModuleCat.Algebra.Hochschild.coinvariants k A M =
    (M ⧸ Submodule.span k (Set.range (fun p : A × M =>
      p.1 • p.2 - MulOpposite.op p.1 • p.2))) := rfl

example (a : A) (m : M) :
    a • m - MulOpposite.op a • m ∈
      ModuleCat.Algebra.Hochschild.commutatorSubmodule k A M :=
  Submodule.subset_span ⟨(a, m), rfl⟩

end QuotientOnly

section ArbitraryBimodule

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

open ModuleCat.Algebra.Hochschild

-- The source sign is tested on the actual boundary, not on a replacement differential.
example (m : M) (a : A) :
    boundaryLinearMap k A M (m ⊗ₜ[k] a) = MulOpposite.op a • m - a • m :=
  boundaryLinearMap_tmul k A M m a

-- The quotient uses a ground-ring submodule even when A is noncommutative.
example : LinearMap.range (boundaryLinearMap k A M) =
    Submodule.span k (Set.range (fun p : A × M =>
      p.1 • p.2 - MulOpposite.op p.1 • p.2)) :=
  range_boundaryLinearMap k A M

example : (homology k A M 0).carrier ≃ₗ[k]
    M ⧸ Submodule.span k (Set.range (fun p : A × M =>
      p.1 • p.2 - MulOpposite.op p.1 • p.2)) :=
  homologyZeroLinearEquiv k A M

-- The class is formed using the actual native opcycles and homology maps.
example (x : (chainComplex k A M).X 0) :
    homologyZeroLinearEquiv k A M
        ((chainComplex k A M).isoHomologyι₀.inv.hom
          (((chainComplex k A M).pOpcycles 0).hom x)) =
      (commutatorSubmodule k A M).mkQ (zeroEquiv k A M x) :=
  homologyZeroLinearEquiv_class k A M x

example (a : A) (m : M) :
    zeroClassMap k A M (a • m) = zeroClassMap k A M (MulOpposite.op a • m) :=
  zeroClassMap_left_eq_right k A M a m

example (m : M) : zeroClassMap k A M m = 0 ↔
    m ∈ Submodule.span k (Set.range (fun p : A × M =>
      p.1 • p.2 - MulOpposite.op p.1 • p.2)) :=
  zeroClassMap_eq_zero_iff k A M m

example : Function.Surjective (zeroClassMap k A M) :=
  zeroClassMap_surjective k A M

example : Function.Exact (boundaryLinearMap k A M) (zeroClassMap k A M) :=
  boundary_exact_zeroClassMap k A M

-- The target module may live in a fourth universe and need not be an A-module.
example (N : Type z) [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (hf : ∀ (a : A) (m : M), f (a • m - MulOpposite.op a • m) = 0)
    (m : M) : descZero k A M f hf (zeroClassMap k A M m) = f m :=
  descZero_zeroClassMap k A M f hf m

example (N : Type z) [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (hf : ∀ (a : A) (m : M), f (a • m - MulOpposite.op a • m) = 0)
    (g : (homology k A M 0).carrier →ₗ[k] N)
    (hg : ∀ m : M, g (zeroClassMap k A M m) = f m) :
    g = descZero k A M f hf :=
  descZero_unique k A M f hf g hg

-- Symmetric actions are an explicit special case; A is still only a Ring.
example (h : ∀ (a : A) (m : M), a • m = MulOpposite.op a • m) :
    (homology k A M 0).carrier ≃ₗ[k] M :=
  homologyZeroSymmetricEquiv k A M h

example (h : ∀ (a : A) (m : M), a • m = MulOpposite.op a • m) (m : M) :
    homologyZeroSymmetricEquiv k A M h (zeroClassMap k A M m) = m :=
  homologyZeroSymmetricEquiv_zeroClassMap k A M h m

-- The categorical endpoint uses an actual common-universe lift of the raw quotient.
example : homology k A M 0 ≅
    ModuleCat.of k (ULift.{max u v w} (coinvariants k A M)) :=
  homologyZeroIso k A M

end ArbitraryBimodule

section SymmetricActions

-- The quotient-only computation needs neither scalar towers nor commuting actions.
variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

example (h : ∀ (a : A) (m : M), a • m = MulOpposite.op a • m) :
    ModuleCat.Algebra.Hochschild.commutatorSubmodule k A M = ⊥ :=
  ModuleCat.Algebra.Hochschild.commutatorSubmodule_eq_bot k A M h

end SymmetricActions

end MathlibExtTest.Algebra.Homology.Hochschild.HomologyZero
