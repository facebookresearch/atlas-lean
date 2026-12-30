/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.SymmetricGroupIrreducible

open MathlibExt.Combinatorics.YoungTableaux.HookLength
open MathlibExt.RepresentationTheory.SymmetricGroupIrreducible

private def shape : Fin 3 → YoungDiagram :=
  ![.ofRowLens [3] (by decide), .ofRowLens [2, 1] (by decide), .ofRowLens [1, 1, 1] (by decide)]

-- The three diagrams with three cells give three pairwise inequivalent irreducible representations
-- of the symmetric group on three letters.
example : ∃ (V : Fin 3 → Type) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
    (ρ : ∀ i, Representation ℂ (Equiv.Perm (Fin 3)) (V i)),
    (∀ i, (ρ i).IsIrreducible) ∧ ∀ i j, i ≠ j → IsEmpty ((ρ i).Equiv (ρ j)) := by
  obtain ⟨V, _, _, ρ, hirr, hne, -⟩ := exists_isIrreducible_finrank_eq_sytCount 3
  have hcard : ∀ i, (shape i).card = 3 := by decide
  have hshape : ∀ i j, i ≠ j → (shape i).cells ≠ (shape j).cells := by decide
  exact ⟨fun i => V ⟨shape i, hcard i⟩, inferInstance, inferInstance, fun i => ρ ⟨shape i, hcard i⟩,
    fun i => hirr _, fun i j hij =>
      ⟨fun φ => hshape i j hij (congrArg (fun μ => μ.1.cells) (hne _ _ ⟨φ⟩))⟩⟩

-- An irreducible representation is not zero, so every diagram has a standard Young tableau.
example (μ : YoungDiagram) : 0 < sytCount μ := by
  obtain ⟨V, _, _, ρ, hirr, -, hdim⟩ := exists_isIrreducible_finrank_eq_sytCount μ.card
  have hsimple := (Representation.irreducible_iff_isSimpleModule_asModule _).mp (hirr ⟨μ, rfl⟩)
  have hfin : FiniteDimensional ℂ (V ⟨μ, rfl⟩) := (ρ ⟨μ, rfl⟩).asModuleEquiv.finiteDimensional
  have hne : Nontrivial (V ⟨μ, rfl⟩) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Equiv.Perm (Fin μ.card))) (ρ ⟨μ, rfl⟩).asModule
  exact hdim ⟨μ, rfl⟩ ▸ Module.finrank_pos
