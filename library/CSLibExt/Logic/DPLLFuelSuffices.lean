/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.SAT.DPLL.Solver

/-!
# Fuel suffices for deterministic DPLL search

This module shows that the fuel budget of `Cslib.Algorithms.SAT.DPLL.dpll`
never runs out: every recursive call of
`Cslib.Algorithms.SAT.DPLL.decideWithFuel` reached from the root has fuel equal
to the number of distinct input variables minus the call depth, and acts on a
formula with at most that many distinct variables. The two supporting
definitions describe the restriction chosen by a call
(`Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted.RecursiveChoice`) and the calls
reached at each depth
(`Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted.CallAtDepth`).

## Main results

* `Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted.RecursiveChoice`: the
  restriction selected by a call with positive fuel.
* `Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted.CallAtDepth`: the calls reached
  from the root, indexed by depth, fuel and formula.
* `Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted.fuel_suffices`: fuel suffices
  for deterministic DPLL search.

Source: ATLAS, "Fuel suffices for deterministic DPLL search"; M. Fredrikson,
[Satisfiability & DPLL](https://www.cs.cmu.edu/~15414/s21/s20/lectures/13-dpll.pdf),
Lecture 13, §3 (termination) and §5 (DPLL), together with `decideWithFuel`, `dpll`, and
`CNF.card_vars_restrict_lt`.
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted

open Cslib.Logic.LegacyPL

/-- A restriction selected by a call with fuel `fuel + 1`, after its terminal tests.
The false split is evaluated only when the true split returns false. -/
def RecursiveChoice (fuel : Nat) (formula : CNF) (literal : Nat × Bool) : Prop :=
  formula.isEmpty = false ∧ formula.any List.isEmpty = false ∧
    (firstUnit formula = some literal ∨
      (firstUnit formula = none ∧ firstVariable formula = some literal.1 ∧
        (literal.2 = true ∨
          (literal.2 = false ∧
            decideWithFuel fuel (CNF.restrict (literal.1, true) formula) = false))))

/-- Calls reached from `dpll input`, indexed by the number of recursive edges from the root,
the remaining fuel, and the current formula. -/
def CallAtDepth (input : CNF) : Nat → Nat → CNF → Prop
  | 0, fuel, formula => fuel = input.vars.card ∧ formula = input
  | depth + 1, fuel, formula =>
      ∃ (parent : CNF) (literal : Nat × Bool),
        CallAtDepth input depth (fuel + 1) parent ∧
          RecursiveChoice fuel parent literal ∧ formula = CNF.restrict literal parent

/-- Every variable of a clause of a formula occurs in the formula. -/
private theorem clause_vars_subset_of_mem {clause : CNFClause} {formula : CNF}
    (hmem : clause ∈ formula) : clause.vars ⊆ formula.vars := by
  intro x hx
  obtain ⟨polarity, hlit⟩ := CNFClause.mem_vars.mp hx
  exact CNF.mem_vars.mpr ⟨clause, hmem, polarity, hlit⟩

/-- A clause with no variables is the empty clause. -/
private theorem eq_nil_of_vars_eq_empty {clause : CNFClause}
    (hempty : clause.vars = ∅) : clause = [] := by
  cases clause with
  | nil => rfl
  | cons head tail =>
      exfalso
      have hmem : head ∈ head :: tail := List.mem_cons_self
      have hvar : head.1 ∈ CNFClause.vars (head :: tail) :=
        CNFClause.mem_vars.mpr ⟨head.2, hmem⟩
      rw [hempty] at hvar
      exact Finset.notMem_empty head.1 hvar

/-- A formula with no distinct variables consists only of empty clauses. -/
private theorem forall_clause_eq_nil_of_card_eq_zero {formula : CNF}
    (hcard : formula.vars.card = 0) : ∀ clause ∈ formula, clause = [] := by
  have hvars : formula.vars = ∅ := Finset.card_eq_zero.mp hcard
  intro clause hmem
  have hsub : clause.vars ⊆ ∅ := hvars ▸ clause_vars_subset_of_mem hmem
  have hle := Finset.card_le_card hsub
  rw [Finset.card_empty] at hle
  have hcard0 : clause.vars.card = 0 := by omega
  exact eq_nil_of_vars_eq_empty (Finset.card_eq_zero.mp hcard0)

/-- The fuel-`0` answer is true exactly for the empty formula. -/
private theorem decideWithFuel_zero_eq_true_iff {formula : CNF} :
    decideWithFuel 0 formula = true ↔ formula = [] := by
  simp only [decideWithFuel, List.isEmpty_iff]

/-- On a formula of only empty clauses, the fuel-`0` answer is false exactly when
an empty clause occurs. -/
private theorem decideWithFuel_zero_eq_false_iff {formula : CNF}
    (hall : ∀ clause ∈ formula, clause = []) :
    decideWithFuel 0 formula = false ↔ ([] : CNFClause) ∈ formula := by
  have hzero : decideWithFuel 0 formula = formula.isEmpty := by simp only [decideWithFuel]
  rw [hzero, List.isEmpty_eq_false_iff]
  constructor
  · intro hne
    obtain ⟨clause, hmem⟩ := List.exists_mem_of_ne_nil formula hne
    have hc := hall clause hmem
    simpa [hc] using hmem
  · intro hmem
    exact List.ne_nil_of_mem hmem

/-- On a formula of only empty clauses, the fuel-`0` answer agrees with every
positive-fuel answer. -/
private theorem decideWithFuel_zero_eq_succ_of_forall_empty {formula : CNF}
    (hall : ∀ clause ∈ formula, clause = []) (extraFuel : Nat) :
    decideWithFuel 0 formula = decideWithFuel (extraFuel + 1) formula := by
  cases formula with
  | nil => simp [decideWithFuel]
  | cons clause rest =>
      have hc : clause = [] := hall clause List.mem_cons_self
      have hmem : ([] : CNFClause) ∈ clause :: rest := by
        rw [hc]
        exact List.mem_cons_self
      have hany : (clause :: rest).any List.isEmpty = true :=
        List.any_eq_true.mpr ⟨[], hmem, List.isEmpty_nil⟩
      simp [decideWithFuel, hany, List.isEmpty_cons]

/-- A formula with no distinct variables has only empty clauses, and its fuel-`0`
answer agrees with the terminal tests. -/
private theorem zero_fuel_facts {formula : CNF} (hcard : formula.vars.card = 0) :
    (∀ clause ∈ formula, clause = []) ∧
    (decideWithFuel 0 formula = true ↔ formula = []) ∧
    (decideWithFuel 0 formula = false ↔ ([] : CNFClause) ∈ formula) ∧
    ∀ extraFuel : Nat,
      decideWithFuel 0 formula = decideWithFuel (extraFuel + 1) formula := by
  have hall : ∀ clause ∈ formula, clause = [] := forall_clause_eq_nil_of_card_eq_zero hcard
  exact ⟨hall, decideWithFuel_zero_eq_true_iff, decideWithFuel_zero_eq_false_iff hall,
    decideWithFuel_zero_eq_succ_of_forall_empty hall⟩

/-- The first unit literal, when it exists, comes from a unit clause of the formula. -/
private theorem mem_of_firstUnit_eq_some {formula : CNF} {literal : Nat × Bool}
    (h : firstUnit formula = some literal) : [literal] ∈ formula := by
  induction formula with
  | nil => simp [firstUnit] at h
  | cons clause rest ih =>
      cases clause with
      | nil =>
          have h' : firstUnit rest = some literal := by simpa only [firstUnit] using h
          exact List.mem_cons.mpr (Or.inr (ih h'))
      | cons head tail =>
          cases tail with
          | nil =>
              have heq : head = literal := by
                simpa only [firstUnit, Option.some.injEq] using h
              subst heq
              exact List.mem_cons_self
          | cons head₂ tail₂ =>
              have h' : firstUnit rest = some literal := by simpa only [firstUnit] using h
              exact List.mem_cons.mpr (Or.inr (ih h'))

/-- The first occurring variable, when it exists, occurs in the formula. -/
private theorem mem_vars_of_firstVariable_eq_some {formula : CNF} {x : Nat}
    (h : firstVariable formula = some x) : x ∈ formula.vars := by
  induction formula with
  | nil => simp [firstVariable] at h
  | cons clause rest ih =>
      cases clause with
      | nil =>
          have h' : firstVariable rest = some x := by simpa only [firstVariable] using h
          have hmem := ih h'
          simp only [CNF.vars_cons, Finset.mem_union]
          exact Or.inr hmem
      | cons head tail =>
          have heq : head.1 = x := by
            simpa only [firstVariable, Option.some.injEq] using h
          subst heq
          exact CNF.mem_vars.mpr ⟨head :: tail, List.mem_cons_self, head.2,
            List.mem_cons_self⟩

/-- The variable of a selected restriction occurs in the formula. -/
private theorem mem_vars_of_recursiveChoice {fuel : Nat} {formula : CNF}
    {literal : Nat × Bool} (hchoice : RecursiveChoice fuel formula literal) :
    literal.1 ∈ formula.vars := by
  obtain ⟨-, -, hor⟩ := hchoice
  rcases hor with hunit | ⟨-, hvar, -⟩
  · have hmem := mem_of_firstUnit_eq_some hunit
    exact CNF.mem_vars.mpr ⟨[literal], hmem, literal.2, List.mem_cons_self⟩
  · exact mem_vars_of_firstVariable_eq_some hvar

/-- A selected restriction leaves at most `fuel` distinct variables when the
formula has at most `fuel + 1`. -/
private theorem card_restrict_le_of_recursiveChoice {fuel : Nat} {formula : CNF}
    {literal : Nat × Bool} (hcard : formula.vars.card ≤ fuel + 1)
    (hchoice : RecursiveChoice fuel formula literal) :
    (CNF.restrict literal formula).vars.card ≤ fuel := by
  have hmem := mem_vars_of_recursiveChoice hchoice
  have hlt := CNF.card_vars_restrict_lt hmem
  omega

/-- A call at depth `0` is the root call, with full fuel on the input formula. -/
private theorem callAtDepth_zero {input : CNF} {fuel : Nat} {formula : CNF}
    (hcall : CallAtDepth input 0 fuel formula) :
    fuel = input.vars.card ∧ formula = input := hcall

/-- A call at positive depth is a selected restriction of a call one level up. -/
private theorem callAtDepth_succ {input : CNF} {depth fuel : Nat} {formula : CNF}
    (hcall : CallAtDepth input (depth + 1) fuel formula) :
    ∃ (parent : CNF) (literal : Nat × Bool),
      CallAtDepth input depth (fuel + 1) parent ∧
        RecursiveChoice fuel parent literal ∧ formula = CNF.restrict literal parent :=
  hcall

/-- Every call at every depth has fuel equal to the input variable count minus
the depth, acts on a formula with at most that many variables, and keeps fuel
positive while a variable remains; at zero fuel all clauses are empty and the
fuel-`0` answer agrees with the terminal tests. -/
private theorem callAtDepth_props (input : CNF) (depth fuel : Nat) (formula : CNF)
    (hcall : CallAtDepth input depth fuel formula) :
    depth ≤ input.vars.card ∧
    fuel = input.vars.card - depth ∧
    formula.vars.card ≤ input.vars.card - depth ∧
    (0 < formula.vars.card → 0 < fuel) ∧
    (fuel = 0 →
      (∀ clause ∈ formula, clause = []) ∧
      (decideWithFuel 0 formula = true ↔ formula = []) ∧
      (decideWithFuel 0 formula = false ↔ ([] : CNFClause) ∈ formula) ∧
      (∀ extraFuel : Nat,
        decideWithFuel 0 formula = decideWithFuel (extraFuel + 1) formula)) := by
  induction depth generalizing fuel formula with
  | zero =>
      obtain ⟨rfl, hformula⟩ := callAtDepth_zero hcall
      rw [hformula]
      refine ⟨by omega, by omega, by omega, fun h => h, ?_⟩
      intro hfuel
      exact zero_fuel_facts hfuel
  | succ depth ih =>
      obtain ⟨parent, literal, hparent, hchoice, rfl⟩ := callAtDepth_succ hcall
      obtain ⟨-, hfuel, hcard, -, -⟩ := ih _ _ hparent
      have hcardR : (CNF.restrict literal parent).vars.card ≤ fuel :=
        card_restrict_le_of_recursiveChoice (by omega) hchoice
      refine ⟨by omega, by omega, by omega, fun hpos => by omega, ?_⟩
      intro hfuel0
      have hcard0 : (CNF.restrict literal parent).vars.card = 0 := by omega
      exact zero_fuel_facts hcard0

/-- A selected restriction of a call with positive fuel restricts an occurring
variable, strictly decreases the variable count, consumes one fuel, and reaches
a call one level down. -/
private theorem recursiveChoice_step (input : CNF) (depth fuel : Nat) (formula : CNF)
    (literal : Nat × Bool) (hcall : CallAtDepth input depth (fuel + 1) formula)
    (hchoice : RecursiveChoice fuel formula literal) :
    literal.1 ∈ formula.vars ∧
    (CNF.restrict literal formula).vars.card < formula.vars.card ∧
    (CNF.restrict literal formula).vars.card ≤ fuel ∧
    CallAtDepth input (depth + 1) fuel (CNF.restrict literal formula) := by
  obtain ⟨-, hfuel, hcard, -, -⟩ := callAtDepth_props input depth (fuel + 1) formula hcall
  have hmem := mem_vars_of_recursiveChoice hchoice
  have hlt := CNF.card_vars_restrict_lt hmem
  have hle := card_restrict_le_of_recursiveChoice (by omega) hchoice
  exact ⟨hmem, hlt, hle, formula, literal, hcall, hchoice, rfl⟩

/-- Fuel suffices for deterministic DPLL search. For the finite list representation of CNF,
the root has fuel equal to the number of distinct input variables. At depth `depth`, the fuel
is that number minus `depth`, bounds the remaining variables, and is positive whenever a
variable remains. Every branch has at most that many recursive edges. Each evaluated edge
restricts an occurring variable, strictly decreases the variable count, and consumes one fuel.
At zero fuel all clauses are empty: the answer is true exactly for no clauses and false exactly
when an empty clause occurs, agreeing with the positive-fuel terminal tests.

Source: ATLAS, "Fuel suffices for deterministic DPLL search"; M. Fredrikson,
[Satisfiability & DPLL](https://www.cs.cmu.edu/~15414/s21/s20/lectures/13-dpll.pdf),
Lecture 13, §3 (termination) and §5 (DPLL), together with `decideWithFuel`, `dpll`, and
`CNF.card_vars_restrict_lt`. -/
public theorem fuel_suffices (input : CNF) :
    dpll input = decideWithFuel input.vars.card input ∧
    CallAtDepth input 0 input.vars.card input ∧
    (∀ (depth fuel : Nat) (formula : CNF), CallAtDepth input depth fuel formula →
      depth ≤ input.vars.card ∧
      fuel = input.vars.card - depth ∧
      formula.vars.card ≤ input.vars.card - depth ∧
      (0 < formula.vars.card → 0 < fuel) ∧
      (fuel = 0 →
        (∀ clause ∈ formula, clause = []) ∧
        (decideWithFuel 0 formula = true ↔ formula = []) ∧
        (decideWithFuel 0 formula = false ↔ ([] : CNFClause) ∈ formula) ∧
        (∀ extraFuel : Nat,
          decideWithFuel 0 formula = decideWithFuel (extraFuel + 1) formula))) ∧
    (∀ (depth fuel : Nat) (formula : CNF) (literal : Nat × Bool),
      CallAtDepth input depth (fuel + 1) formula → RecursiveChoice fuel formula literal →
        literal.1 ∈ formula.vars ∧
        (CNF.restrict literal formula).vars.card < formula.vars.card ∧
        (CNF.restrict literal formula).vars.card ≤ fuel ∧
        CallAtDepth input (depth + 1) fuel (CNF.restrict literal formula))
    := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro depth fuel formula hcall
    exact callAtDepth_props input depth fuel formula hcall
  · intro depth fuel formula literal hcall hchoice
    exact recursiveChoice_step input depth fuel formula literal hcall hchoice

end Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted
