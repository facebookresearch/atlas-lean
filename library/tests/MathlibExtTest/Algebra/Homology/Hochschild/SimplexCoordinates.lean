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

import MathlibExt.Algebra.Homology.Hochschild.SimplexCoordinates
import MathlibExt.Algebra.Homology.Hochschild.SymmetricCoefficients.Raw
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Arbitrary-surjection coordinates and a genuine torsion coefficient

The generic client retains a possibly noncommutative algebra and independent
worlds. The concrete source degree is one and the target tensor degree is
three: the actual composite degeneracy inserts units around the original
polynomial X, preserving the nonzero coefficient 3 in ULift (ZMod 4).
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct Simplicial

namespace MathlibExtTest.HochschildSimplexCoordinates

universe u v w

section ArbitraryBimodule

variable (k : Type u) (A : Type v) (M : Type w)
  [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [Module k M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M]
  [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

example {X Y : SimplexCategory} (f : X ⟶ Y)
    (hf : Function.Surjective f.toOrderHom) (m : M) (a : Fin Y.len → A) :
    (ModuleCat.Algebra.Hochschild.simplexMap k A M f).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      m ⊗ₜ[k] PiTensorProduct.tprod k (SimplexCategory.pullbackEdges f a) :=
  ModuleCat.Algebra.Hochschild.simplexMap_of_surjective_tprod k A M f hf m a

end ArbitraryBimodule

private abbrev A := Polynomial ℤ
private abbrev M := ULift.{1} (ZMod 4)

local instance : Module A M :=
  Module.compHom M (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 0)
local instance : Module Aᵐᵒᵖ M :=
  ModuleCat.Algebra.Hochschild.Symmetric.opModule A M
local instance : SMulCommClass A Aᵐᵒᵖ M :=
  ModuleCat.Algebra.Hochschild.Symmetric.actionsComm A M
local instance : SMulCommClass ℤ Aᵐᵒᵖ M :=
  ModuleCat.Algebra.Hochschild.Symmetric.kOpComm ℤ A M
local instance : IsScalarTower ℤ Aᵐᵒᵖ M :=
  ModuleCat.Algebra.Hochschild.Symmetric.kOpTower ℤ A M

private def unitsAround : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)

private instance : Epi unitsAround := by
  dsimp [unitsAround]
  infer_instance

example : (ULift.up (3 : ZMod 4) : M) ≠ 0 := by decide

example :
    (ModuleCat.Algebra.Hochschild.simplexMap ℤ A M unitsAround).hom
        (ULift.up (3 : ZMod 4) ⊗ₜ[ℤ]
          PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X)) =
      ULift.up (3 : ZMod 4) ⊗ₜ[ℤ]
        PiTensorProduct.tprod ℤ
          (fun i : Fin 3 => if i.val = 1 then Polynomial.X else 1) := by
  rw [ModuleCat.Algebra.Hochschild.simplexMap_of_epi_tprod]
  have h : SimplexCategory.pullbackEdges unitsAround
      (fun _ : Fin 1 => (Polynomial.X : A)) =
        (fun i : Fin 3 => if i.val = 1 then Polynomial.X else 1) := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j : Fin 0 => Fin.elim0 j) i) i) i
    all_goals rfl
  rw [h]

end MathlibExtTest.HochschildSimplexCoordinates
