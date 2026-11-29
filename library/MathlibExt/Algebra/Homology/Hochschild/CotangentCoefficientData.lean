/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Coefficient cotangent modules of augmented algebras

An augmented algebra `P → B` acts on a `B`-module through the augmentation. The induced action
retains its ground scalar tower and is compatible with maps over `B`. The coefficient cotangent
target is the ground-module lift of the tensor product with the Kähler differentials of `P`.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] [SMulCommClass k A M]

/-- Let k be a commutative ring, A a commutative k-algebra and M an A-module with compatible
k-action. coefficientCotangentModule is the k-module given by the canonical universe lift of
M ⊗[A] Ω¹_{A/k}. -/
abbrev coefficientCotangentModule : ModuleCat.{max u v w} k :=
  ModuleCat.of k (ULift.{u} (M ⊗[A] KaehlerDifferential k A))

end ModuleCat.Algebra.Hochschild.Symmetric

namespace ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra

variable (k : Type u) [CommRing k] (B : CommAlgCat.{max u v} k)
  (M : Type w) [AddCommGroup M] [Module k M] [Module B M]
  [SMulCommClass k B M] [IsScalarTower k B M]

/-- Let k be commutative, B a commutative k-algebra and M a B-module. An augmented algebra ε_P : A_P
→ B gives M the A_P-module action a·m=ε_P(a)·m, by restriction along the augmentation. -/
local instance coefficientModule (P : Over B) : Module P.left M :=
  Module.compHom M P.hom.hom.toRingHom

/-- Let k be commutative, B a commutative k-algebra and M both a k-module and a B-module whose
actions commute. For ε_P : A_P → B, the pulled-back A_P-action also commutes with k:
r·(a·m)=a·(r·m), since a acts as ε_P(a). -/
local instance coefficientCommutes (P : Over B) : SMulCommClass k P.left M where
  smul_comm r p m := by
    change r • (P.hom.hom p • m) = P.hom.hom p • (r • m)
    exact smul_comm r (P.hom.hom p) m

/-- Let k be commutative, B a commutative k-algebra and M a k/B-module with the scalar-tower
identity. Pulling the B-action back through ε_P : A_P → B gives (r·a)·m=r·(a·m), so k,A_P,M form
a scalar tower. -/
local instance coefficientTower (P : Over B) : IsScalarTower k P.left M where
  smul_assoc r p m := by
    change P.hom.hom (r • p) • m = r • (P.hom.hom p • m)
    exact (congrArg (fun b : B => b • m) (P.hom.hom.toLinearMap.map_smul r p)).trans
      (smul_assoc r (P.hom.hom p) m)

omit [SMulCommClass k B M] [IsScalarTower k B M] in
/-- Let k be commutative, B a commutative k-algebra and M both a k-module and a B-module. For f : P
→ Q in Over(B), the identity of M intertwines the pulled-back actions: id_M(a·m)=f(a)·id_M(m),
because ε_Q∘f=ε_P. -/
theorem coefficientCompatibility {P Q : Over B} (f : P ⟶ Q) :
    ∀ p : P.left, ∀ m : M, (LinearMap.id : M →ₗ[k] M) (p • m) =
      f.left.hom p • (LinearMap.id : M →ₗ[k] M) m := by
  intro p m
  change P.hom.hom p • m = Q.hom.hom (f.left.hom p) • m
  exact congrArg (fun b : B => b • m) (ConcreteCategory.congr_hom f.w p).symm

/-- Let k be commutative, B a commutative k-algebra and M a B-module with its induced k-action. For
an augmented algebra P=(A_P,ε_P : A_P → B) in Over(B), cotangentModule(P) is M⊗_{A_P}Ω_{A_P/k},
as a ground-ring module via the universe lift. -/
def cotangentModule (P : Over B) : (ModuleCat.{max u v w} k) := coefficientCotangentModule k P.left
    M

end ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra
