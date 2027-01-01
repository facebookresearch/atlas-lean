/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoMoreGeneratorsSQUniversalKourovka4Problem39
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Encodable
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.FinCases

open MathlibExt.GroupTheory.SQUniversalShared
open MathlibExt.GroupTheory.TwoMoreGeneratorsSQUniversalKourovka4Problem39Wanted
open scoped commutatorElement

/-- The relator `⁅x₀, x₁⁆` in the free group of rank `r + 2`. -/
private def commRelator (r : ℕ) : Fin 1 → FreeGroup (Fin (r + 2)) :=
  fun _ => ⁅(FreeGroup.of 0 : FreeGroup (Fin (r + 2))), FreeGroup.of 1⁆

-- No relators: the free group of rank two is SQ-universal.
example : IsSQUniversal (FreeGroup (Fin 2)) := by
  intro C _ _
  obtain ⟨Q, _, q, hq, hC⟩ :=
    twoMoreGeneratorsThanRelatorsSQUniversal_holds 2 0 Fin.elim0 le_rfl C
  exact ⟨Q, inferInstance, q.comp (QuotientGroup.mk' _),
    hq.comp (QuotientGroup.mk'_surjective _), hC⟩

-- Three generators, one relator: some quotient of `⟨x₀, x₁, x₂ | ⁅x₀, x₁⁆⟩` contains a copy of the
-- additive group of the rational numbers, which is not finitely generated.
example : ∃ (Q : Type) (_ : Group Q)
    (q : FreeGroup (Fin 3) ⧸ Subgroup.normalClosure (Set.range (commRelator 1)) →* Q),
      Function.Surjective q ∧ ∃ f : Multiplicative ℚ →* Q, Function.Injective f := by
  have : Countable (Multiplicative ℚ) := .of_equiv ℚ Multiplicative.ofAdd
  exact twoMoreGeneratorsThanRelatorsSQUniversal_holds 3 1 _ (by decide) (Multiplicative ℚ)

-- Two generators, one relator: the free abelian group `⟨x₀, x₁ | ⁅x₀, x₁⁆⟩` is not SQ-universal, so
-- the bound `m + 2 ≤ r` cannot be weakened to `m + 1 ≤ r`.
example : ¬ IsSQUniversal
    (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure (Set.range (commRelator 0))) := by
  intro h
  obtain ⟨Q, _, q, hq, f, hf⟩ := h (Equiv.Perm (Fin 3))
  let p : FreeGroup (Fin 2) →* Q := q.comp (QuotientGroup.mk' _)
  have hp : Function.Surjective p := hq.comp (QuotientGroup.mk'_surjective _)
  have hrel : p (commRelator 0 0) = 1 :=
    (congrArg q ((QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨0, rfl⟩))).trans
      (map_one q)
  have h01 : p (.of 0) * p (.of 1) = p (.of 1) * p (.of 0) := by
    rwa [commRelator, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hrel
  have hcomm : IsMulCommutative (Subgroup.closure (Set.range (p ∘ FreeGroup.of))) := by
    refine Subgroup.isMulCommutative_closure ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    fin_cases i <;> fin_cases j <;> first | rfl | exact h01 | exact h01.symm
  have htop : Subgroup.closure (Set.range (p ∘ FreeGroup.of)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
      Subgroup.map_top_of_surjective p hp]
  have hQ : ∀ a b : Q, a * b = b * a := fun a b =>
    congrArg Subtype.val (hcomm.is_comm.comm ⟨a, htop ▸ Subgroup.mem_top a⟩
      ⟨b, htop ▸ Subgroup.mem_top b⟩)
  have := hf ((map_mul f _ _).trans ((hQ _ _).trans (map_mul f _ _).symm) :
    f (Equiv.swap 0 1 * Equiv.swap 1 2) = f (Equiv.swap 1 2 * Equiv.swap 0 1))
  exact absurd this (by decide)
