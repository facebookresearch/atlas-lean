/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.ConjugationCreationDichotomy
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! # The conjugation bound for the natural actions of the symmetric and alternating groups -/

open Equiv MulAction
open scoped Pointwise

-- Take both subgroups and the generating set to be the entire group. On the full orbit
-- the pointwise fixer is trivial, so the bound must hold even for a nonsingleton set B.
private theorem fullOrbitBound {n : ℕ} (hn : 3 ≤ n) (G : Subgroup (Perm (Fin n)))
    (hG : G = ⊤ ∨ G = alternatingGroup (Fin n)) (ht : IsMultiplyPretransitive G (Fin n) 2)
    (B : Set G) : (B.ncard : ℝ) ^ (1 / (Nat.card G : ℝ)) ≤
      ((B⁻¹ * Set.univ * B).ncard : ℝ) := by
  have htrans : IsPretransitive G (Fin n) := isPretransitive_of_is_two_pretransitive
  have ho : Set.univ = orbit (⊤ : Subgroup G) (⟨0, by omega⟩ : Fin n) := by
    refine (Set.eq_univ_of_forall ?_).symm
    intro x
    obtain ⟨g, hg⟩ := exists_smul_eq G (⟨0, by omega⟩ : Fin n) x
    exact ⟨⟨g, Subgroup.mem_top _⟩, hg⟩
  have h := Perm.conjugation_creation_dichotomy hn hG (H := ⊤) (K := ⊤)
    (by rw [Subgroup.normalizer_eq_top]) ⟨_, ho, ho⟩ (by simpa using hn)
    (Y := Set.univ) (by simp) (r := Nat.card G) (Set.ncard_univ G) Nat.card_pos
    (by
      intro x _ y _ hxy u _ v _ huv
      obtain ⟨g, hg⟩ := is_two_pretransitive_iff.mp ht hxy huv
      exact ⟨g, Subgroup.subset_closure (Set.mem_univ _), hg⟩)
    (B := B) (by simp)
  rcases h with ⟨b, _, c, _, hne, hfix⟩ | hbound
  · exact (hne (mul_inv_eq_one.mp (Subtype.ext (Perm.ext fun x =>
      (mem_fixingSubgroup_iff G).mp hfix x (Set.mem_univ _))))).elim
  · simpa only [Subgroup.coe_top, Set.inter_univ] using hbound

example (B : Set (⊤ : Subgroup (Perm (Fin 3)))) :
    (B.ncard : ℝ) ^ (1 / (Nat.card (⊤ : Subgroup (Perm (Fin 3))) : ℝ)) ≤
      ((B⁻¹ * Set.univ * B).ncard : ℝ) := by
  apply fullOrbitBound (by decide) _ (Or.inl rfl) _ B
  rw [is_two_pretransitive_iff]
  intro x y u v hxy huv
  obtain ⟨g, hg⟩ := is_two_pretransitive_iff.mp (Perm.isMultiplyPretransitive (Fin 3) 2) hxy huv
  exact ⟨⟨g, Subgroup.mem_top _⟩, hg⟩

example (B : Set (alternatingGroup (Fin 4))) :
    (B.ncard : ℝ) ^ (1 / (Nat.card (alternatingGroup (Fin 4)) : ℝ)) ≤
      ((B⁻¹ * Set.univ * B).ncard : ℝ) := by
  apply fullOrbitBound (by decide) _ (Or.inr rfl) _ B
  simpa using alternatingGroup.isMultiplyPretransitive (Fin 4)
