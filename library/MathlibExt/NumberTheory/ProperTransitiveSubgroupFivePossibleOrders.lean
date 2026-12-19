/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Orders of proper transitive subgroups on five letters -/

namespace MetaMathlibExt
open Equiv Equiv.Perm MulAction

/-- **A proper transitive permutation group on five letters has one of four orders.**
For a proper subgroup of $S_5$ whose action on the five letters is transitive, the only
possible orders are 5, 10, 20 and 60.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
§9.1, p. 100, discussion of quintic normal closures. -/
public theorem proper_transitive_subgroup_five_possible_orders (H : Subgroup (Perm (Fin 5)))
    (hH : H ≠ ⊤) [IsPretransitive H (Fin 5)] : Nat.card H ∈ ({5, 10, 20, 60} : Finset ℕ) := by
  have full : Nat.card (Perm (Fin 5))=120 := by rw [Nat.card_perm,Nat.card_fin]; decide
  have alt : Nat.card (alternatingGroup (Fin 5))=60 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  have factor := H.index_mul_card; rw [full] at factor
  have trans := (stabilizer H (0:Fin 5)).index_dvd_card
  rw [index_stabilizer_of_transitive,Nat.card_fin] at trans
  have dh : Nat.card H ∣ 120 := ⟨H.index,by rw [mul_comm]; exact factor.symm⟩
  have proper : Nat.card H ≠ 120 := by
    intro E; rw [E] at factor
    exact hH (Subgroup.index_eq_one.mp (by omega))
  have ht (h : alternatingGroup (Fin 5) ≤ H) : 60 ∣ Nat.card H := alt ▸ Subgroup.card_dvd_of_le h
  have not15 : Nat.card H ≠ 15 := by
    intro h
    obtain ⟨g,E⟩ := exists_prime_orderOf_dvd_card' (G:=H) 3 (h ▸ (by decide : 3 ∣ 15))
    have E' : orderOf (g.val) = 3 := by rw [Subgroup.orderOf_coe,E]
    have cyc := isCycle_of_prime_order (E' ▸ Nat.prime_three) (show g.val.support.card <
        2*orderOf g.val by rw [E']; have := Finset.card_le_univ g.val.support; simp at this; omega)
    have T : IsThreeCycle g.val := by rw [IsThreeCycle,cyc.cycleType,← cyc.orderOf,E']
    have D := ht (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
      (IsPreprimitive.of_prime_card (G:=H) (by rw [Nat.card_fin]; decide)) T g.property)
    rw [h] at D; omega
  have small (h : H.index ≤ 4) : 60 ∣ Nat.card H := by
    have N : H.normalCore ≠ ⊥ := by
      intro hN; have F := H.index_normalCore_le_factorial_index
      rw [hN,Subgroup.index_bot,full] at F
      have U := Nat.factorial_le h; rw [show Nat.factorial 4=24 by decide] at U; omega
    exact ht ((alternatingGroup_le_of_normal (by simp : 5 ≤ Nat.card (Fin 5))
      (H.normalCore.nontrivial_iff_ne_bot.mpr N)).trans H.normalCore_le)
  have cases' : Nat.card H ∈ ({5,10,15,20,30,40,60,120} : Finset ℕ) := by
    have B := Nat.le_of_dvd (by decide : 0<120) dh
    exact (show ∀ t : Fin 121, 5 ∣ t.val → t.val ∣ 120 →
      t.val ∈ ({5,10,15,20,30,40,60,120} : Finset ℕ) by decide +kernel)
        ⟨Nat.card H,Nat.lt_succ_of_le B⟩ trans dh
  simp only [Finset.mem_insert,Finset.mem_singleton] at cases' ⊢
  rcases cases' with h|h|h|h|h|h|h|h <;>
    first | tauto | (have D := small (by rw [h] at factor; omega); omega)

end MetaMathlibExt
