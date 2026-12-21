/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.PersistenceNatDecomposition

open CategoryTheory Limits MathlibExt.Topology.PersistenceModuleWanted MathlibExt.Topology.TDA

/-- The constant persistence module with fibre `ℚ` is a finite direct sum of interval modules. -/
example :
    ∃ (ι : Type) (_ : Finite ι) (I : ι → Set ℕ)
      (hI : ∀ i, (I i).Nonempty ∧ (I i).OrdConnected),
      Nonempty ((Functor.const ℕ).obj (ModuleCat.of ℚ ℚ) ≅
        ∐ fun i => intervalModule ℚ (I i) (hI i).2) :=
  exists_iso_sigma_intervalModule_nat_of_tame ℚ _
    (fun _ => inferInstanceAs (FiniteDimensional ℚ ℚ))
    ⟨0, fun _ _ => by dsimp; infer_instance⟩
