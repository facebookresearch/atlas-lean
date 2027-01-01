/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ObliviousChase

/-! Examples for the oblivious chase: `D_Σ` is an instance whose element is a well of positivity,
the empty program terminates, and the rule `R(x) ⇒ ∃ z R(z)` does not. -/

open Cslib.Databases.ConjunctiveQueries.WithConstants (Schema Term)
open Cslib.Databases.TgdEgdChase (TGD ChaseDB)
open Cslib.LogicProgramming (leastModel)

namespace Cslib.Databases.ObliviousChaseTest

open Cslib.Databases.ObliviousChase

private abbrev C := chaseTermination.1

-- `D_Σ` is a database instance over `Σ`.
example (S : Schema) : C.isInstance S (C.criticalInstance S) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hinst, -, -, -, hcrit⟩ := chaseTermination.2
  rw [hinst]
  intro r row hrow
  rw [hcrit] at hrow
  split_ifs at hrow with hr
  · rw [Finset.mem_singleton.1 hrow]
    exact ⟨hr, List.length_replicate⟩
  · simp at hrow

/-- One binary relation, with relation name `0`. -/
private def S₂ : Schema := ⟨{0}, fun _ => 2⟩

-- For one binary relation, the element of `D_Σ` is a well of positivity.
example : C.isWellOfPositivity S₂ (C.criticalInstance S₂) (.const 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hwell, hcrit⟩ := chaseTermination.2
  rw [hwell]
  refine ⟨⟨0, [.const 0, .const 0], by rw [hcrit]; decide, by simp⟩, fun r hr => ?_⟩
  rw [hcrit]
  simp [hr]

/-- The database with the single fact `R(1)`, `R` being the relation `0`. -/
private def D₁ : ChaseDB := fun r => if r = 0 then {[.const 1]} else ∅

/-- The rule `R(x) ⇒ ∃ z R(z)`. -/
private def T₁ : TGD := ⟨[(0, [.var 0])], [(0, [.var 1])]⟩

-- The empty program terminates on `D₁`: its chase is the fact `R(1)`.
example : C.obliviousTerminates ∅ D₁ := by
  obtain ⟨-, -, -, -, -, hprog, hobl, -, hterm, -⟩ := chaseTermination.2
  rw [hterm, hobl]
  refine (Set.finite_singleton ((0, [SkolemTerm.elem (.const 1)]) : ℕ × List SkolemTerm)).subset
    (Set.sInter_subset_of_mem ?_)
  intro c hc _
  rw [hprog] at hc
  rcases hc with ⟨r, row, hrow, rfl⟩ | ⟨T, hT, _⟩
  · by_cases hr : r = 0
    · subst hr
      simp [D₁] at hrow
      simp [hrow]
    · simp [D₁, hr] at hrow
  · exact absurd hT (Set.notMem_empty T)

/-- The `n`-th Skolem term `f(f(… f(1)))` of the rule `T₁` on `D₁`. -/
private def tower : ℕ → SkolemTerm
  | 0 => .elem (.const 1)
  | n + 1 => .skolem T₁ 1 [tower n]

private theorem tower_injective : Function.Injective tower := by
  intro m n h
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => simp [tower] at h
  | succ m ih => cases n with
    | zero => simp [tower] at h
    | succ n =>
      simp only [tower, SkolemTerm.skolem.injEq, List.cons.injEq, and_true, true_and] at h
      rw [ih h]

-- The rule `R(x) ⇒ ∃ z R(z)` does not terminate on `D₁`: its chase holds `R(tower n)` for all `n`.
example : ¬ C.obliviousTerminates {T₁} D₁ := by
  obtain ⟨-, hgv, -, hsv, -, hprog, hobl, -, hterm, -⟩ := chaseTermination.2
  rw [hterm, hobl]
  refine Set.infinite_of_injective_forall_mem (f := fun n => ((0, [tower n]) : ℕ × List SkolemTerm))
    (fun m n h => tower_injective (by simpa using h)) fun n => ?_
  refine Set.mem_sInter.2 fun I hI => ?_
  induction n with
  | zero =>
    refine hI ⟨(0, [SkolemTerm.elem (.const 1)]), []⟩ ?_ (by simp)
    rw [hprog]
    exact Or.inl ⟨0, [.const 1], by simp [D₁], rfl⟩
  | succ n ih =>
    refine hI ⟨(0, [tower (n + 1)]), [(0, [tower n])]⟩ ?_ (by simpa using ih)
    rw [hprog]
    refine Or.inr ⟨T₁, rfl, fun _ => tower n, (0, [.var 1]), by simp [T₁], ?_⟩
    simp only [T₁, List.map_cons, List.map_nil, hsv, hgv]
    simp [T₁, tower, TGD.exVars, TGD.univVars, Cslib.Databases.TgdEgdChase.atomVars,
      Term.vars]

end Cslib.Databases.ObliviousChaseTest
