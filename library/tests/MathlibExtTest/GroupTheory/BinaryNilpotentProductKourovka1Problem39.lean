/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryNilpotentProductKourovka1Problem39
import MathlibExt.GroupTheory.BinaryNilpotentProduct.AlgebraUnits

open MathlibExt.GroupTheory.BinaryNilpotentProduct
open MathlibExt.GroupTheory.BinaryNilpotentProductKourovka1Problem39Wanted

-- A repeated quadratic word acts nilpotently without making the quotient finite-dimensional.
example : ∃ I : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (FreeMonoid Bool)),
    ¬ Module.Finite (ZMod 2) (_ ⧸ I) ∧ ∃ n : ℕ, ∀ x, (letter false * letter true) ^ n * x ∈ I := by
  obtain ⟨I, _, hi, h⟩ := exists_sparse_relations
  let f := fun s : Bool => if s then letter false * letter true else letter false
  obtain ⟨n, hn⟩ := h f (letter_mem false) (mul_mem_level (letter_mem false) (letter_mem true))
  refine ⟨I, hi, n, fun x => ?_⟩
  simpa [f] using hn (List.replicate n true) (by simp) x

-- Extract a counterexample with the pair quantifiers inside each subgroup, not the ambient group.
example : ∃ (G : Type) (_ : Group G) (A B : Subgroup G), A.Normal ∧ B.Normal ∧ A ⊔ B = ⊤ ∧
    (∀ x y : A, Group.IsNilpotent (Subgroup.closure ({x, y} : Set A))) ∧
    (∀ x y : B, Group.IsNilpotent (Subgroup.closure ({x, y} : Set B))) ∧
    ∃ x y : G, ¬ Group.IsNilpotent (Subgroup.closure ({x, y} : Set G)) := by
  by_contra h
  apply productOfNormalBinaryNilpotentIsBinaryNilpotent_refuted
  intro G inst A B ha hb hA hB hab x y
  by_contra hn
  exact h ⟨G, inst, A, B, ha, hb, hab, hA, hB, x, y, hn⟩
