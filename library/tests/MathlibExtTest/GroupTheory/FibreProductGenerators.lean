/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FibreProductGenerators
import Mathlib.GroupTheory.Finiteness

/-!
# Finite generating sets, no relators, and the square of an infinite cyclic group

The Mihailova generators for a finite list of words are indexed by the letters and the words. For
the trivial quotient of an infinite cyclic group with no diagonal generators, a kernel generator is
needed in both factors.
-/

example {k m : ℕ} (r : Fin m → List (Fin k × Bool)) :
    let π := PresentedGroup.mk (Set.range fun j => FreeGroup.mk (r j))
    Subgroup.closure (Set.range (fun i => (FreeGroup.of i, FreeGroup.of i)) ∪
      Set.range fun j => (FreeGroup.mk (r j), 1)) =
        (π.comp (MonoidHom.fst _ _)).eqLocus (π.comp (MonoidHom.snd _ _)) := by
  intro π
  rw [← PresentedGroup.closure_eq_eqLocus_comp_fst_comp_snd, ← Set.range_comp]
  rfl

example {Γ Q : Type*} [Group Γ] [Group Q] (η : Γ →* Q) {A X : Finset Γ}
    (hA : Subgroup.closure (A : Set Γ) = η.ker) (hX : Subgroup.closure (X ∪ A : Set Γ) = ⊤) :
    ((η.comp (MonoidHom.fst Γ Γ)).eqLocus (η.comp (MonoidHom.snd Γ Γ))).FG := by
  rw [← η.closure_eq_eqLocus_comp_fst_comp_snd hA hX]
  exact (Subgroup.fg_iff _).mpr ⟨_, rfl, ((A.finite_toSet.image _).union
    (A.finite_toSet.image _)).union (X.finite_toSet.image _)⟩

example {α : Type*} {u v : FreeGroup α} : (u, v) ∈ Subgroup.closure
    (Set.range (fun a : α => (FreeGroup.of a, FreeGroup.of a))) ↔ u = v := by
  have h := PresentedGroup.closure_eq_eqLocus_comp_fst_comp_snd (∅ : Set (FreeGroup α))
  rw [Set.image_empty, Set.union_empty] at h
  rw [h]
  change PresentedGroup.mk ∅ u = PresentedGroup.mk ∅ v ↔ u = v
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, PresentedGroup.mk_eq_one_iff,
    Subgroup.normalClosure_empty, Subgroup.mem_bot, inv_mul_eq_one]

example : let g := Multiplicative.ofAdd (1 : ℤ)
    Subgroup.closure {(g, 1), (1, g)} = ⊤ ∧ (1, g) ∉ Subgroup.closure {(g, (1 : Multiplicative ℤ))} := by
  intro g
  have hg : Subgroup.closure {g} = ⊤ := by
    rw [← Subgroup.zpowers_eq_closure]
    exact (Subgroup.eq_top_iff' _).mpr fun x => ⟨x.toAdd, by ext; simp [g]⟩
  constructor
  · have h := (1 : Multiplicative ℤ →* Unit).closure_eq_eqLocus_comp_fst_comp_snd (A := {g})
      (X := ∅) (by simpa using hg) (by simpa using hg)
    rw [Set.image_singleton, Set.image_singleton, Set.image_empty, Set.union_empty,
      Set.singleton_union] at h
    rw [h, eq_top_iff]
    exact fun _ _ => rfl
  · intro h
    have h' : Subgroup.closure {(g, (1 : Multiplicative ℤ))} ≤ (MonoidHom.snd _ _).ker := by
      simp [Subgroup.closure_le, Subgroup.mem_prod]
    exact absurd (MonoidHom.mem_ker.mp (h' h)) (by simp [g])
