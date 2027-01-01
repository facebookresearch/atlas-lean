/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Subgroup.ConjugationStable

variable {G : Type*} [Group G]

example : (Subgroup.closure (∅ : Set G)).Normal :=
  Subgroup.normal_closure_of_conj_mem fun _ _ hx => hx.elim

example (x : G) : (Subgroup.closure (Set.range fun a : G => a * x * a⁻¹)).Normal := by
  apply Subgroup.normal_closure_of_conj_mem
  rintro g _ ⟨a, rfl⟩
  exact ⟨g * a, by simp [mul_inv_rev, mul_assoc]⟩
