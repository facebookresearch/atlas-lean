/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import MathlibExt.GroupTheory.SchurWeyl
public import MathlibExt.RepresentationTheory.KroneckerCoefficient
public import MathlibExt.TheoryOfComputation.KroneckerCoefficients

@[expose] public noncomputable section

namespace CharacterTheory.KroneckerCoefficientsWanted

open Representation TabloidSpecht
open MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory
open scoped TensorProduct BigOperators Nat

local instance (V : Type*) [AddCommGroup V] [Module ℂ V]
    {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) : AddCommGroup (SchurSpace V eα) :=
  Module.addCommMonoidToAddCommGroup ℂ

end CharacterTheory.KroneckerCoefficientsWanted

end
