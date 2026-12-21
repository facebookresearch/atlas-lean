/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TableauChase
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the tableau chase

Variables are in `ℕ`. The tableau `q₀` over three input attributes has two rows agreeing on
attribute `0` only and outputs two indices, the variables `0` and `1`. Existing cases check the
fd rule for `0 → 1`, the jd rule for `⋈[{0, 1}, {0, 2}]`, terminality, termination and
soundness. New cases: an unsafe head is not a tableau query; `ans(x, y) ← R(x), R(y)` over a
unary relation answers `R × R`; an fd step replacing a summary variable maps the summary
`(1, 3, 3)` to `(1, 1, 1)` over two input attributes; Boolean and empty-row controls.
-/

namespace Cslib.Databases.TableauChase.Tests

open Cslib.Databases Cslib.Databases.TableauChase

/-- The functional dependency `0 → 1` over three attributes. -/
def fd01 : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩}

/-- The join dependency `⋈[{0, 1}, {0, 2}]` over three attributes. -/
def jd01 : Finset (JD (Fin 3)) := {⟨[{0, 1}, {0, 2}]⟩}

/-- Two free tuples agreeing on attribute `0` only; two outputs, the variables `0` and `1`. -/
def q₀ : TableauQuery (Fin 3) ℕ (Fin 2) :=
  ⟨{![0, 1, 2], ![0, 3, 4]}, ![0, 1], by decide⟩

/-- `q₀` after identifying `3` with `1`. -/
def q₀' : TableauQuery (Fin 3) ℕ (Fin 2) :=
  ⟨{![0, 1, 2], ![0, 1, 4]}, ![0, 1], by decide⟩

theorem q₀_map : q₀.map (TableauQuery.subst 3 1) = q₀' := by
  simp only [TableauQuery.map, q₀, q₀', TableauQuery.mk.injEq]
  refine ⟨by decide, ?_⟩
  funext o
  fin_cases o <;> rfl

/-- The fd rule for `0 → 1` identifies the variables `1` and `3`, keeping the smaller one. -/
example : ChaseStep fd01 ∅ q₀ q₀' := by
  rw [← q₀_map]
  exact ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
    (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide)

/-- The jd rule for `⋈[{0, 1}, {0, 2}]` adds the free tuple `(0, 1, 4)`. -/
example : ChaseStep ∅ jd01 q₀ (q₀.addRow ![0, 1, 4]) ∧
    (q₀.addRow ![0, 1, 4]).rows = {![0, 1, 4], ![0, 1, 2], ![0, 3, 4]} := by
  refine ⟨ChaseStep.jd (j := ⟨[{0, 1}, {0, 2}]⟩) (u := ![0, 1, 4]) (by decide) ?_ ?_, rfl⟩
  · simp only [q₀, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h
    · exact absurd (congrFun h 2) (by decide)
    · exact absurd (congrFun h 1) (by decide)
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · refine ⟨![0, 1, 2], by simp [q₀], ?_⟩
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> rfl
    · refine ⟨![0, 3, 4], by simp [q₀], ?_⟩
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> rfl

/-- A one-tuple tableau satisfies both dependencies, so it is terminal. -/
example : IsTerminal fd01 jd01
    (⟨{![0, 1, 2]}, ![0, 1], by decide⟩ : TableauQuery (Fin 3) ℕ (Fin 2)) := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  refine (isTerminal_iff_satisfies hJ _).mpr ⟨?_, ?_⟩
  · intro f hf
    simp only [fd01, Finset.mem_singleton] at hf
    subst hf
    simp only [FD.HoldsIn, Finset.mem_coe]
    decide
  · intro j hj
    simp only [jd01, Finset.mem_singleton] at hj
    subst hj
    decide

/-- The tableau `q₀` is not terminal for `0 → 1`. -/
example : ¬ IsTerminal fd01 ∅ q₀ := by
  intro h
  exact h _ (ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
      (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide))

/-- The `fd01` chase step on `q₀` preserves answers on a concrete satisfying relation. -/
example : q₀'.answers ({![some 0, some 1, some 2]} : Finset (Tuple (Fin 3) ℕ)) =
    q₀.answers {![some 0, some 1, some 2]} := by
  have hstep : ChaseStep fd01 jd01 q₀ q₀' := by
    rw [← q₀_map]
    exact ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
      (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide)
  refine hstep.answers_eq ?_ ?_ ?_
  · simp only [IsOver, Tuple.IsOver]
    decide
  · decide
  · decide

/-- The chase for `fd01` and `jd01` terminates. -/
example : WellFounded
    (fun q' q : TableauQuery (Fin 3) ℕ (Fin 2) => ChaseStep fd01 jd01 q q') := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  exact chaseStep_wellFounded hJ

/-- No infinite `fd01`/`jd01` chasing sequence starts at `q₀`. -/
example : ¬ ∃ s : ℕ → TableauQuery (Fin 3) ℕ (Fin 2),
    s 0 = q₀ ∧ ∀ n, ChaseStep fd01 jd01 (s n) (s (n + 1)) := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  exact not_exists_infinite_chasingSequence hJ q₀

/-- Chasing `q₀` reaches a terminal query; the `fd01` step already reaches one. -/
example : (∃ q', Relation.ReflTransGen (ChaseStep fd01 jd01) q₀ q' ∧
    IsTerminal fd01 jd01 q') ∧ IsTerminal fd01 jd01 q₀' := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  obtain ⟨q₁, hrt, hterm⟩ := exists_terminal hJ q₀
  refine ⟨⟨q₁, hrt, hterm⟩, ?_⟩
  refine (isTerminal_iff_satisfies hJ _).mpr ⟨?_, ?_⟩
  · intro f hf
    simp only [fd01, Finset.mem_singleton] at hf
    subst hf
    simp only [FD.HoldsIn, Finset.mem_coe]
    decide
  · intro j hj
    simp only [jd01, Finset.mem_singleton] at hj
    subst hj
    decide

/-- A distinguished variable of `q₀` stays distinguished under the `fd01` substitution. -/
example : (q₀.map (TableauQuery.subst 3 1)).IsDistinguished (TableauQuery.subst 3 1 0) := by
  exact TableauQuery.IsDistinguished.map (TableauQuery.subst 3 1) ⟨0, rfl⟩

/-! ### Occurrence: an unsafe head is not a tableau query -/

/-- Rows mentioning only `0` with a summary `1` violate the occurrence condition. -/
example : ¬ ∃ q : TableauQuery (Fin 1) ℕ (Fin 1), q.rows = {![0]} ∧ q.summary = ![1] := by
  rintro ⟨q, hr, hs⟩
  obtain ⟨u, hu, a, ha⟩ := q.summary_mem 0
  rw [hr, Finset.mem_singleton] at hu
  subst hu
  rw [hs] at ha
  fin_cases a
  simp at ha

/-! ### Output arity independent of the input: `ans(x, y) ← R(x), R(y)` -/

/-- Two rows over one input attribute, two outputs. -/
def qProd : TableauQuery (Fin 1) ℕ (Fin 2) := ⟨{![0], ![1]}, ![0, 1], by decide⟩

/-- On every unary relation `r`, the answers of `qProd` are the pairs of `r × r`. -/
example (r : Finset (Tuple (Fin 1) ℕ)) (s : Tuple (Fin 2) ℕ) :
    s ∈ qProd.answers r ↔ ∃ x y, ![some x] ∈ r ∧ ![some y] ∈ r ∧ s = ![some x, some y] := by
  constructor
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν 0, ν 1, ?_, ?_, ?_⟩
    · convert hν ![0] (by simp [qProd]) using 1
      funext i
      fin_cases i
      rfl
    · convert hν ![1] (by simp [qProd]) using 1
      funext i
      fin_cases i
      rfl
    · funext i
      fin_cases i <;> rfl
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨fun n => if n = 0 then x else y, ?_, ?_⟩
    · intro u hu
      simp only [qProd, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · convert hx using 1
        funext i
        fin_cases i
        rfl
      · convert hy using 1
        funext i
        fin_cases i
        rfl
    · funext i
      fin_cases i <;> rfl

/-- On `{5, 7}`, the mixed pair `(5, 7)` is an answer. -/
example : ![some 5, some 7] ∈
    qProd.answers ({![some 5], ![some 7]} : Finset (Tuple (Fin 1) ℕ)) := by
  refine ⟨fun n => if n = 0 then 5 else 7, ?_, ?_⟩
  · intro u hu
    simp only [qProd, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> decide
  · funext i
    fin_cases i <;> rfl

/-! ### A summary-variable substitution: `(1, 3, 3) ↦ (1, 1, 1)` -/

/-- The functional dependency `0 → 1` over two attributes. -/
def fd2 : Finset (FD (Fin 2)) := {⟨{0}, {1}⟩}

/-- Rows `(0, 1)` and `(0, 3)`; three outputs `(1, 3, 3)`, repeating `3`. -/
def q₁ : TableauQuery (Fin 2) ℕ (Fin 3) := ⟨{![0, 1], ![0, 3]}, ![1, 3, 3], by decide⟩

/-- The fd step for `0 → 1` on `q₁`. -/
theorem q₁_step : ChaseStep fd2 ∅ q₁ (q₁.map (TableauQuery.subst 3 1)) := by
  exact ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1]) (v := ![0, 3])
    (by decide) (by decide) (by simp [q₁]) (by simp [q₁]) (by decide) (by decide)

/-- The step changes the summary to `(1, 1, 1)` and the rows to `{(0, 1)}`. -/
example : (q₁.map (TableauQuery.subst 3 1)).summary = ![1, 1, 1] ∧
    (q₁.map (TableauQuery.subst 3 1)).rows = {![0, 1]} ∧ q₁.summary ≠ ![1, 1, 1] := by
  refine ⟨?_, by decide, by decide⟩
  funext o
  fin_cases o <;> rfl

/-- Answers agree on a satisfying relation with two key values. -/
example : (q₁.map (TableauQuery.subst 3 1)).answers
    ({![some 5, some 7], ![some 6, some 8]} : Finset (Tuple (Fin 2) ℕ)) =
    q₁.answers {![some 5, some 7], ![some 6, some 8]} := by
  refine q₁_step.answers_eq ?_ ?_ ?_
  · simp only [IsOver, Tuple.IsOver]
    decide
  · decide
  · decide

/-- Control: on a relation violating `0 → 1`, `(7, 8, 8)` answers `q₁` but not the step. -/
example : ![some 7, some 8, some 8] ∈
      q₁.answers ({![some 5, some 7], ![some 5, some 8]} : Finset (Tuple (Fin 2) ℕ)) ∧
    ![some 7, some 8, some 8] ∉ (q₁.map (TableauQuery.subst 3 1)).answers
      ({![some 5, some 7], ![some 5, some 8]} : Finset (Tuple (Fin 2) ℕ)) := by
  refine ⟨⟨fun n => if n = 1 then 7 else if n = 3 then 8 else 5, ?_, ?_⟩, ?_⟩
  · intro u hu
    simp only [q₁, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> decide
  · funext o
    fin_cases o <;> rfl
  · rintro ⟨ν, -, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [TableauQuery.valuate, TableauQuery.map, TableauQuery.subst, q₁] at h0 h1
    omega

/-! ### Boolean and empty-row controls -/

/-- A Boolean query (no outputs) with one row: answers on a nonempty relation are the empty
output tuple, and on the empty relation there are none. -/
example : (⟨{![0]}, Fin.elim0, fun o => o.elim0⟩ : TableauQuery (Fin 1) ℕ (Fin 0)).answers
      ({![some 5]} : Finset (Tuple (Fin 1) ℕ)) = {fun o => o.elim0} ∧
    (⟨{![0]}, Fin.elim0, fun o => o.elim0⟩ : TableauQuery (Fin 1) ℕ (Fin 0)).answers
      (∅ : Finset (Tuple (Fin 1) ℕ)) = ∅ := by
  refine ⟨?_, ?_⟩
  · ext s
    simp only [Set.mem_singleton_iff]
    refine ⟨fun _ => funext fun o => o.elim0, fun _ => ⟨fun _ => 5, ?_, funext fun o => o.elim0⟩⟩
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    decide
  · refine Set.eq_empty_iff_forall_notMem.mpr fun s ⟨ν, hν, _⟩ => ?_
    simpa using hν ![0] (by simp)

/-- Empty rows force the output index type to be empty. -/
example {O : Type} [Finite O] (q : TableauQuery (Fin 1) ℕ O) (h : q.rows = ∅) :
    IsEmpty O := by
  refine ⟨fun o => ?_⟩
  obtain ⟨u, hu, -⟩ := q.summary_mem o
  simp [h] at hu

end Cslib.Databases.TableauChase.Tests
