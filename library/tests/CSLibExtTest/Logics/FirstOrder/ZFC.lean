/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ZFC

/-! # Regression tests for ZFC as a first-order theory

`ZFCTheory` is `ZFTheory` with the axiom of choice adjoined: it contains choice and every axiom of
ZF, so every model of ZFC is a model of ZF. A two-element structure with the empty membership
relation, which is not a model of ZF, is therefore not a model of ZFC either.
-/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

-- The law, in the form stated.
example : ZFCTheory.1 = insert ZFCAxiom.choice ZFTheory := ZFCTheory.2

-- ZFC contains the axiom of choice.
example : ZFCAxiom.choice ∈ ZFCTheory.1 := by
  rw [ZFCTheory.2]
  exact Set.mem_insert _ _

-- ZFC contains every axiom of ZF, for example extensionality.
private theorem zfTheory_subset_zfcTheory : ZFTheory ⊆ ZFCTheory.1 := by
  rw [ZFCTheory.2]
  exact Set.subset_insert _ _

example : ZFAxiom.extensionality ∈ ZFCTheory.1 :=
  zfTheory_subset_zfcTheory ZFAxiom.extensionality_mem

-- Every model of ZFC is a model of ZF.
example (M : Type) [Language.graph.Structure M] (h : M ⊨ ZFCTheory.1) : M ⊨ ZFTheory :=
  h.mono zfTheory_subset_zfcTheory

section EmptyRelation

local instance : Language.graph.Structure Bool where
  RelMap | .adj => fun _ ↦ False

-- Two elements with no members break extensionality, so they form no model of ZF, nor of ZFC.
example : ¬ (Bool ⊨ ZFCTheory.1) := by
  intro h
  have hext := (model_zfTheory_iff.mp (h.mono zfTheory_subset_zfcTheory)).1
  cases hext false true (fun _ ↦ Iff.rfl)

end EmptyRelation

end Cslib.Logic.FOL
