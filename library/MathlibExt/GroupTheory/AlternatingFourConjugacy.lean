/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Group.ConjFinite

/-!
# Conjugacy classes in the alternating group on four letters

Conjugation by even permutations splits the $3$-cycles into two classes but leaves the
three double transpositions in a single class.
-/

namespace alternatingGroup

open Equiv.Perm ConjClasses

local notation "A₄" => alternatingGroup (Fin 4)

/-- **Conjugacy classes of the alternating group on four letters.** On the letters
$0,1,2,3$, the classes of $1$, $(0\,1)(2\,3)$, $(0\,1\,2)$ and $(0\,2\,1)$ are distinct
and exhaust $A_4$. Their sizes in that order give the class equation $12=1+3+4+4$.
The second class consists of the three double transpositions; the last two classes
partition the eight $3$-cycles.

Source: [K. Conrad, *Conjugation in a Group* (§2, Example 2.5; §5, class table on p. 6;
§6, Example 6.4)][conradConjugation].

Source: [P. J. Cameron, *Notes on finite group theory* (§2.2.1, p. 49, before
Proposition 2.2.4)][cameron2013finite], for the class sizes. -/
public theorem conjugacyClasses_fin_four :
    let d : A₄ := ⟨c[0, 1] * c[2, 3], by apply mem_alternatingGroup.mpr; decide⟩
    let c₁ : A₄ := ⟨c[0, 1, 2], by apply mem_alternatingGroup.mpr; decide⟩
    let c₂ : A₄ := ⟨c[0, 2, 1], by apply mem_alternatingGroup.mpr; decide⟩
    let classes := [ConjClasses.mk (1 : A₄), .mk d, .mk c₁, .mk c₂]
    classes.Nodup ∧ (∀ K : ConjClasses A₄, K ∈ classes) ∧ Nat.card (ConjClasses A₄) = 4 ∧
      classes.map (fun K ↦ Nat.card K.carrier) = [1, 3, 4, 4] ∧
      (ConjClasses.mk d).carrier =
        {g : A₄ | g.val ∈ ({d.val, c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} : Set _)} ∧
      (ConjClasses.mk c₁).carrier ∪ (ConjClasses.mk c₂).carrier =
        {g : A₄ | g.val.IsThreeCycle} ∧
      Nat.card {g : A₄ // g.val.IsThreeCycle} = 8 ∧ Nat.card A₄ = 1 + 3 + 4 + 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · let decEqClass : DecidableEq (ConjClasses A₄) := inferInstance
    rw [forall_isConj]
    exact of_decide_eq_true rfl
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · simp only [List.map_cons, List.map_nil, Nat.card_eq_fintype_card]
    decide +kernel
  · apply Set.ext_iff.mpr
    simp only [mem_carrier_iff_mk_eq, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    decide +kernel
  · apply Set.ext_iff.mpr
    simp only [Set.mem_union, mem_carrier_iff_mk_eq, Set.mem_ofPred_eq, ← card_support_eq_three_iff]
    decide +kernel
  · simp only [← card_support_eq_three_iff, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel

end alternatingGroup
