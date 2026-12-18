/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.PermutationAssignmentTable
import CSLibExt.Crypto.Framework.PermutationExtension
import Mathlib.Tactic.NormNum

/-!
# Tests for permutation extensions

Count the satisfying permutations directly before using the general theorem in a table client.
-/

namespace Cslib.Crypto.FrameworkTests.PermutationExtension

open Cslib.Crypto.Framework Cslib.Crypto.Framework.LazySampling Cslib.Probability.PMF Finset

private def oneImage (π : Equiv.Perm (Fin 3)) : Bool := decide (π 0 = 2)
private def distinctImages (π : Equiv.Perm (Fin 3)) : Bool := decide (π 0 = 2 ∧ π 1 = 0)
private def repeatedImage (π : Equiv.Perm (Fin 3)) : Bool := decide (π 0 = 2 ∧ π 1 = 2)

-- Prescribing `0 ↦ 2` leaves two choices for `π 1`; `π 2` then follows.
private theorem oneImage_count : (univ.filter fun π => oneImage π = true).card = 2 := by decide

example : winProb ((uniformOfFintype (Equiv.Perm (Fin 3))).map oneImage) = 1 / 3 := by
  rw [winProb_map_uniform, oneImage_count, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

-- `0 ↦ 2` and `1 ↦ 0` force `2 ↦ 1`.
private theorem distinctImages_count : (univ.filter fun π => distinctImages π = true).card = 1 := by
  decide

example : winProb ((uniformOfFintype (Equiv.Perm (Fin 3))).map distinctImages) = 1 / 6 := by
  rw [winProb_map_uniform, distinctImages_count, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

-- Two distinct inputs cannot both map to `2`.
private theorem repeatedImage_count : (univ.filter fun π => repeatedImage π = true).card = 0 := by
  decide

example : winProb ((uniformOfFintype (Equiv.Perm (Fin 3))).map repeatedImage) = 0 := by
  rw [winProb_map_uniform, repeatedImage_count, Nat.cast_zero, zero_div]

-- An empty table accepts all six permutations of `Fin 3` and the sole permutation of `Fin 0`.
example : (consistentSet (permEv (D := Fin 3)) Table.empty).card = 6 := by
  rw [consistentSet_empty, card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

example : (consistentSet (permEv (D := Fin 0)) Table.empty).card = 1 := by
  rw [consistentSet_empty, card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

open scoped Classical in
example : winProb ((uniformOfFintype (Equiv.Perm (Fin 0))).map
    fun π => decide (π ∈ consistentSet permEv Table.empty)) = 1 := by
  rw [winProb_map_uniform, consistentSet_empty]
  simp only [mem_univ, decide_true, filter_true, card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_zero, Nat.cast_one, div_one]

-- The table API gives the same two-image event as direct enumeration.
private def twoInputs : Finset (Fin 3) := {0, 1}

private def twoOutputs (y : Fin 3) (a : twoInputs) : Fin 3 := if a.val = 0 then 2 else y

private theorem twoRows_extensions (y : Fin 3) :
    consistentSet (fun π : Equiv.Perm (Fin 3) => ⇑π) (Table.ofFinset twoInputs (twoOutputs y)) =
      univ.filter (fun π => π 0 = 2 ∧ π 1 = y) := by
  rw [consistentSet_ofFinset]
  ext π
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨by simpa [twoOutputs] using h ⟨0, by decide⟩,
      by simpa [twoOutputs] using h ⟨1, by decide⟩⟩
  · rintro ⟨h₀, h₁⟩ ⟨a, ha⟩
    simp only [twoInputs, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · simpa [twoOutputs] using h₀
    · simpa [twoOutputs] using h₁

example : (consistentSet (fun π : Equiv.Perm (Fin 3) => ⇑π)
    (Table.ofFinset twoInputs (twoOutputs 0))).card = 1 := by
  rw [twoRows_extensions]
  decide

example : (consistentSet (fun π : Equiv.Perm (Fin 3) => ⇑π)
    (Table.ofFinset twoInputs (twoOutputs 2))).card = 0 := by
  rw [twoRows_extensions]
  decide

-- Client: the theorem rules out all extensions of a table recording `0 ↦ 2` and `1 ↦ 2`.
example : (consistentSet permEv (Table.ofFinset twoInputs (twoOutputs 2))).card = 0 := by
  have h : ¬ Function.Injective (twoOutputs 2) := by
    intro hinj
    let a : twoInputs := ⟨0, by decide⟩
    let b : twoInputs := ⟨1, by decide⟩
    exact (by decide : a ≠ b) (hinj (by decide : twoOutputs 2 a = twoOutputs 2 b))
  exact ((permutation_extension_count_and_probability (Table.ofFinset twoInputs (twoOutputs 2))).2.2.2
    ((Table.injOn_ofFinset_iff _ _).not.mpr h)).1

end Cslib.Crypto.FrameworkTests.PermutationExtension
