/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.SubgroupMembership

/-! # Tests for the decidability of membership in subgroups of free groups -/

open FreeGroup

-- For fixed generators the subgroup is a computable set of words.
example (n : ℕ) (A : List (List (Fin n × Bool))) :
    ComputablePred fun g : List (Fin n × Bool) =>
      mk g ∈ Subgroup.closure {x | ∃ a ∈ A, mk a = x} := by
  obtain ⟨f, hf, h⟩ := MetaMathlibExt.FreeGroupMembership.exists_primrec_mem n
  exact ComputablePred.computable_iff.2 ⟨fun g => f A g,
    (hf.comp (Primrec.const A) Primrec.id).to_comp, funext fun g => propext (h A g).symm⟩

-- With no generators the subgroup is trivial, so membership is the word problem.
example (n : ℕ) :
    ComputablePred fun g : List (Fin n × Bool) => (mk g : FreeGroup (Fin n)) = 1 := by
  obtain ⟨f, hf, h⟩ := ComputablePred.computable_iff.1
    (MetaMathlibExt.FreeGroupMembership.computablePred_mem n)
  refine ComputablePred.computable_iff.2 ⟨fun g => f ([], g),
    hf.comp ((Computable.const []).pair Computable.id), funext fun g => ?_⟩
  simpa using congrFun h ([], g)

-- An automorphism that maps a finitely generated subgroup into itself maps it onto itself.
example {n : ℕ} {A : Subgroup (FreeGroup (Fin n))} (hA : A.FG)
    (ψ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (h : A.map (ψ : _ →* _) ≤ A) :
    A.map (ψ : _ →* _) = A := by
  refine le_antisymm h fun x hx => ?_
  refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
  exact MetaMathlibExt.FreeGroupMembership.mem_of_map_mem hA ψ (fun a ha => h ⟨a, ha, rfl⟩)
    (by simpa using hx)
