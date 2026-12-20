/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NonabelianOrderPQ

import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for nonabelian groups of order `p * q`

The examples compare permutations of three elements with `DihedralGroup 3`, extract a
nontrivial involution from the cyclic semidirect decomposition at order six, and compare the
presentations with exponents two and four at order twenty-one.

These test `MathlibExt.GroupTheory.NonabelianOrderPQWanted.nonabelian_order_pq_classification`.

## References

J. S. Milne, Group Theory, version 4.01 (2025), Example 5.14, p. 82 (using
Summary 3.5, p. 45, and Lemma 3.19, p. 50); p. 13 for the notation `C_n`,
https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.NonabelianOrderPQ

open MathlibExt.GroupTheory.NonabelianOrderPQWanted

example : Nonempty (Equiv.Perm (Fin 3) ≃* DihedralGroup 3) := by
  apply (nonabelian_order_pq_classification.{0, 0, 0, 0, 0, 0, 0}
    (p := 2) (q := 3) (by decide) (by decide) (by decide) (by decide)).2.1
  · simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · simp [Nat.card_eq_fintype_card, DihedralGroup.card]
  · simpa only [Equiv.Perm.isMulCommutative_iff_card_le_two, Nat.card_fin] using
      (by decide : ¬ (3 : ℕ) ≤ 2)
  · exact DihedralGroup.not_commutative (by decide) (by decide)

example : ∃ (C : Type) (_ : Group C) (_ : Fintype C) (_ : IsCyclic C),
    Nat.card C = 3 ∧ ∃ f : MulAut C, f ≠ 1 ∧ f ^ 2 = 1 := by
  obtain ⟨C, P, _, _, _, _, _, _, hC, hP, θ, hθ, _⟩ :=
    (nonabelian_order_pq_classification.{0, 0, 0, 0, 0, 0, 0}
      (p := 2) (q := 3) (by decide) (by decide) (by decide) (by decide)).2.2.1
      (Equiv.Perm (Fin 3))
      (by simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial])
      (by simpa only [Equiv.Perm.isMulCommutative_iff_card_le_two, Nat.card_fin] using
        (by decide : ¬ (3 : ℕ) ≤ 2))
  have he : ∃ x : P, θ x ≠ 1 := by
    by_contra! h
    exact hθ (MonoidHom.ext h)
  obtain ⟨x, hx⟩ := he
  refine ⟨C, inferInstance, inferInstance, inferInstance, hC, θ x, hx, ?_⟩
  rw [← map_pow]
  have hxpow : x ^ 2 = 1 := (orderOf_dvd_iff_pow_eq_one).mp (hP ▸ orderOf_dvd_natCard x)
  rw [hxpow, map_one]

example : ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    Nat.card G = 21 ∧ ¬ IsMulCommutative G := by
  simpa only [Nat.reduceMul] using
    (nonabelian_order_pq_classification.{0, 0, 0, 0, 0, 0, 0}
      (p := 3) (q := 7) (by decide) (by decide) (by decide) (by decide)).1

example : Nonempty
    (PresentedGroup ({FreeGroup.of (0 : Fin 2) ^ 3, FreeGroup.of (1 : Fin 2) ^ 7,
      FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
        (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2) ^ 2)⁻¹} :
        Set (FreeGroup (Fin 2))) ≃*
    PresentedGroup ({FreeGroup.of (0 : Fin 2) ^ 3, FreeGroup.of (1 : Fin 2) ^ 7,
      FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
        (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2) ^ 4)⁻¹} :
        Set (FreeGroup (Fin 2)))) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let i₂ : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
  let i₄ : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩
  have h₂ : orderOf i₂ = 3 := orderOf_eq_prime (by decide) (by decide)
  have h₄ : orderOf i₄ = 3 := orderOf_eq_prime (by decide) (by decide)
  have hv₂ : (i₂ : ZMod 7).val = 2 := by decide
  have hv₄ : (i₄ : ZMod 7).val = 4 := by decide
  have h := nonabelian_order_pq_classification.{0, 0, 0, 0, 0, 0, 0}
    (p := 3) (q := 7) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨G, _, _, hcard, hna⟩ := h.1
  obtain ⟨e₂⟩ := h.2.2.2 G hcard hna i₂ h₂
  obtain ⟨e₄⟩ := h.2.2.2 G hcard hna i₄ h₄
  simpa only [hv₂, hv₄] using ⟨e₂.symm.trans e₄⟩

end MathlibExtTest.GroupTheory.NonabelianOrderPQ
