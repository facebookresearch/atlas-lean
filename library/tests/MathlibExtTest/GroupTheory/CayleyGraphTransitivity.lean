/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CayleyGraphTransitivity
import Mathlib.GroupTheory.Perm.Fin

/-! Regression tests for the orientation and regularity of Cayley graph translations. -/

open SimpleGraph

private abbrev G := Equiv.Perm (Fin 3)

-- A left translation and a right translation differ on these noncommuting permutations.
example : (mulCayleyLeftTranslation (∅ : Set G)
    (Equiv.swap 0 1) (Equiv.swap 1 2)) (0 : Fin 3) = 1 := by
  rw [mulCayleyLeftTranslation_apply]
  decide

-- The empty connection set does not prevent the translation action from being regular.
example (u v : G) : ∃! g : G, mulCayleyLeftTranslation (∅ : Set G) g u = v :=
  (mulCayley_leftTranslation_regular (∅ : Set G) (by simp) (by simp)).2.2.1 u v

example : (mulCayley (∅ : Set G)).IsRegularOfDegree 0 := by
  simpa using (mulCayley_leftTranslation_regular (∅ : Set G) (by simp) (by simp)).2.2.2.2

private abbrev swap01 : G := Equiv.swap 0 1

private theorem swap01_inv_mem :
    ∀ ⦃s : G⦄, s ∈ ({swap01} : Set G) → s⁻¹ ∈ ({swap01} : Set G) := by
  intro s hs
  rw [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff]
  exact Equiv.symm_swap _ _

private theorem one_notMem_swap01 : (1 : G) ∉ ({swap01} : Set G) := by
  intro h
  have he := congrArg (fun e : G ↦ e (0 : Fin 3)) (Set.mem_singleton_iff.mp h)
  simp [swap01] at he

-- With the canonical instances, the degree conclusion applies as it stands.
example : (mulCayley ({swap01} : Set G)).IsRegularOfDegree (Nat.card ({swap01} : Set G)) :=
  (mulCayley_leftTranslation_regular ({swap01} : Set G) swap01_inv_mem
    one_notMem_swap01).2.2.2.2

-- A single transposition gives degree one on all six vertices, without generating the group.
example : (mulCayley ({swap01} : Set G)).IsRegularOfDegree 1 := by
  simpa using (mulCayley_leftTranslation_regular ({swap01} : Set G) swap01_inv_mem
    one_notMem_swap01).2.2.2.2

-- Any `LocallyFinite` instance can be used, such as the one that finiteness gives.
example {H : Type*} [Group H] [Finite H] (S : Set H) (hS : ∀ ⦃s⦄, s ∈ S → s⁻¹ ∈ S)
    (hOne : (1 : H) ∉ S) :
    @IsRegularOfDegree H (mulCayley S) (fun _ ↦ Fintype.ofFinite _) (Nat.card S) := by
  let : (mulCayley S).LocallyFinite := fun _ ↦ Fintype.ofFinite _
  exact (mulCayley_leftTranslation_regular S hS hOne).2.2.2.2
