/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AbelianSylowIntersection
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Simproc.Factors

/-! # Tests for Brodkey's theorem -/

open MathlibExt.GroupTheory.BaerSuzukiWanted.GroupTheory.Defs (pCore)

-- The ambient group need not be abelian: the Sylow 2-subgroups of S₃ have order two.
example : ∃ P Q : Sylow 2 (Equiv.Perm (Fin 3)),
    (P : Subgroup (Equiv.Perm (Fin 3))) ⊓ Q = pCore 2 (Equiv.Perm (Fin 3)) := by
  apply Sylow.exists_inf_eq_pCore_of_isMulCommutative
  intro P
  have hP : Nat.card (P : Subgroup (Equiv.Perm (Fin 3))) = 2 := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num [Nat.factorial, Nat.factorization]
  have := isCyclic_of_prime_card hP
  infer_instance

-- When there is a unique Sylow subgroup, both witnesses must be that subgroup.
example (P : Sylow 2 (Multiplicative (Fin 4))) :
    (P : Subgroup (Multiplicative (Fin 4))) = pCore 2 (Multiplicative (Fin 4)) := by
  let _ := P.unique_of_normal inferInstance
  obtain ⟨Q, R, h⟩ := Sylow.exists_inf_eq_pCore_of_isMulCommutative
    (p := 2) (G := Multiplicative (Fin 4)) (fun _ ↦ inferInstance)
  rwa [Subsingleton.elim Q P, Subsingleton.elim R P, inf_idem] at h
