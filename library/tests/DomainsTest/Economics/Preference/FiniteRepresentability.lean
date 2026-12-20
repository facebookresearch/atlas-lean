/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.FiniteRepresentability
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Finite weak orders: cycles, ties, and infeasible alternatives -/

namespace DomainsTest.Economics.Preference.FiniteRepresentability

open MathlibExt.Economics

/-- Every option is weakly preferred to itself; in addition `0 ≻ 1 ≻ 2 ≻ 0`. -/
@[expose] public def cycle (x y : Fin 3) : Prop := x = y ∨ y = x + 1

instance (x y : Fin 3) : Decidable (cycle x y) := by unfold cycle; infer_instance

public theorem cycle_complete : ∀ x y, cycle x y ∨ cycle y x := by decide

public theorem cycle_strict : PreferenceRelation.StrictPref cycle 0 1 ∧
    PreferenceRelation.StrictPref cycle 1 2 ∧ PreferenceRelation.StrictPref cycle 2 0 := by
  unfold PreferenceRelation.StrictPref
  decide

/-- Completeness alone does not guarantee a numerical representation. -/
public theorem cycle_not_representable : ¬ ∃ u : Fin 3 → ℝ, ∀ x y, cycle x y ↔ u y ≤ u x := by
  intro h
  have htrans := ((PreferenceRelation.exists_utility_iff cycle).1 h).2
  exact (by decide : ¬ cycle 0 2) (htrans 0 1 2 (by decide) (by decide))

@[expose] public def score : Fin 3 → ℕ := ![2, 2, 5]
@[expose] public def pref : Preference (Fin 3) :=
  ⟨fun x y => score y ≤ score x, fun _ _ => le_total _ _, fun h g => g.trans h⟩

private theorem rep : pref.Represents (fun x => (score x : ℝ)) := fun _ _ => Nat.cast_le.symm

/-- The most valuable prize is infeasible; the remaining, distinct prizes tie. -/
public theorem two_equal_feasible_maxima : pref.choice {0, 1} = ({0, 1} : Set (Fin 3)) := by
  ext x
  change (x ∈ ({0, 1} : Set (Fin 3)) ∧ ∀ y ∈ ({0, 1} : Set (Fin 3)), score y ≤ score x) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

example : (0 : Fin 3) ≠ 1 ∧ pref.Indiff 0 1 ∧ pref.StrictPref 2 1 := by
  exact ⟨by decide, (rep.indiff_iff_eq _ _).2 rfl,
    (rep.strictPref_iff_lt _ _).2 (by norm_num [score])⟩

example : pref.choice ∅ = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h.1)

end DomainsTest.Economics.Preference.FiniteRepresentability
