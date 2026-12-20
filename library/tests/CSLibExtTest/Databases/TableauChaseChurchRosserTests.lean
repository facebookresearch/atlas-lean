/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TableauChaseChurchRosser
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the Church-Rosser property of the tableau chase

Variables are in `ℕ` with the usual order. The tableau `q₀` over three input attributes has
two rows agreeing on attribute `0` only. For the fd `0 → 1` and the jd `⋈[{0, 1}, {0, 2}]`,
an fd-first branch and a jd-first branch pass through different intermediates and reach the
same terminal query `q₀'`, which is the chase. Further cases: the fd rule keeps the smaller
variable, so the chase result is fixed by the order and not only up to renaming; two
overlapping fd steps on the chain `1 < 2 < 3` are joined; local confluence also holds for a
join dependency that is not over the input schema.
-/

namespace Cslib.Databases.TableauChase.ChurchRosserTests

open Cslib.Databases Cslib.Databases.TableauChase

/-- The functional dependency `0 → 1` over three attributes. -/
def fd01 : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩}

/-- The join dependency `⋈[{0, 1}, {0, 2}]` over three attributes. -/
def jd01 : Finset (JD (Fin 3)) := {⟨[{0, 1}, {0, 2}]⟩}

/-- The join dependency of `jd01` is over the input schema. -/
theorem jd01_isOver : ∀ j ∈ jd01, j.IsOver Finset.univ := by
  simp only [JD.IsOver]
  decide

/-- Two free tuples agreeing on attribute `0` only; two outputs, the variables `0` and `1`. -/
def q₀ : TableauQuery (Fin 3) ℕ (Fin 2) :=
  ⟨{![0, 1, 2], ![0, 3, 4]}, ![0, 1], by decide⟩

/-- `q₀` after identifying `3` with `1`: the chase result. -/
def q₀' : TableauQuery (Fin 3) ℕ (Fin 2) :=
  ⟨{![0, 1, 2], ![0, 1, 4]}, ![0, 1], by decide⟩

/-- The fd-first branch: one fd step for `0 → 1` takes `q₀` to `q₀'`. -/
theorem q₀_step_fd : ChaseStep fd01 jd01 q₀ q₀' := by
  have hmap : q₀.map (TableauQuery.subst 3 1) = q₀' := by
    simp only [TableauQuery.map, q₀, q₀', TableauQuery.mk.injEq]
    refine ⟨by decide, ?_⟩
    funext o
    fin_cases o <;> rfl
  rw [← hmap]
  exact ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
    (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide)

/-- `q₀'` is terminal for `fd01` and `jd01`. -/
theorem q₀'_isTerminal : IsTerminal fd01 jd01 q₀' := by
  refine (isTerminal_iff_satisfies jd01_isOver _).mpr ⟨?_, ?_⟩
  · intro f hf
    simp only [fd01, Finset.mem_singleton] at hf
    subst hf
    simp only [FD.HoldsIn, Finset.mem_coe]
    decide
  · intro j hj
    simp only [jd01, Finset.mem_singleton] at hj
    subst hj
    decide

/-- The jd-first branch: the jd rule adds the free tuple `(0, 1, 4)` to `q₀`. -/
theorem q₀_step_jd : ChaseStep fd01 jd01 q₀ (q₀.addRow ![0, 1, 4]) := by
  refine ChaseStep.jd (j := ⟨[{0, 1}, {0, 2}]⟩) (u := ![0, 1, 4]) (by decide) ?_ ?_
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

/-- The jd-first intermediate is not terminal: the fd rule still applies to it. -/
theorem addRow_not_isTerminal : ¬ IsTerminal fd01 jd01 (q₀.addRow ![0, 1, 4]) := by
  intro h
  exact h _ (ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
    (by decide) (by decide) (by simp [q₀, TableauQuery.addRow])
    (by simp [q₀, TableauQuery.addRow]) (by decide) (by decide))

/-- The two branches have a common descendant. -/
theorem branches_join :
    Relation.Join (Relation.ReflTransGen (ChaseStep fd01 jd01)) q₀' (q₀.addRow ![0, 1, 4]) := by
  exact chaseStep_locallyConfluent q₀_step_fd q₀_step_jd

/-- Every terminal query reached from the jd-first intermediate is `q₀'`. -/
theorem jd_branch_result (q' : TableauQuery (Fin 3) ℕ (Fin 2))
    (h : Relation.ReflTransGen (ChaseStep fd01 jd01) (q₀.addRow ![0, 1, 4]) q')
    (ht : IsTerminal fd01 jd01 q') : q' = q₀' := by
  have h₁ : Relation.ReflTransGen (ChaseStep fd01 jd01) q₀ q₀' :=
    Relation.ReflTransGen.single q₀_step_fd
  have h₂ : Relation.ReflTransGen (ChaseStep fd01 jd01) q₀ q' :=
    Relation.ReflTransGen.head q₀_step_jd h
  exact terminal_unique jd01_isOver h₂ ht h₁ q₀'_isTerminal

/-- The chase of `q₀` by `fd01` and `jd01` is `q₀'`. -/
theorem chase_q₀ : chase fd01 jd01 jd01_isOver q₀ = q₀' := by
  exact chase_eq_of_isTerminal jd01_isOver (Relation.ReflTransGen.single q₀_step_fd)
    q₀'_isTerminal

/-- The chase of `q₀` keeps the summary `(0, 1)`. -/
theorem chase_q₀_summary : (chase fd01 jd01 jd01_isOver q₀).summary = ![0, 1] := by
  rw [chase_q₀]
  rfl

/-- The chase of `q₀` has the answers of `q₀` on a one-tuple relation, which satisfies both
dependencies. -/
theorem answers_chase_q₀ :
    (chase fd01 jd01 jd01_isOver q₀).answers
        ({![some 0, some 1, some 2]} : Finset (Tuple (Fin 3) ℕ)) =
      q₀.answers {![some 0, some 1, some 2]} := by
  refine answers_chase jd01_isOver q₀ ?_ ?_ ?_
  · simp only [IsOver, Tuple.IsOver]
    decide
  · decide
  · decide

/-! ### The order fixes the result: the smaller variable survives -/

/-- The functional dependency `0 → 1` over two attributes. -/
def fd2 : Finset (FD (Fin 2)) := {⟨{0}, {1}⟩}

/-- The empty set of join dependencies over two attributes is over the input schema. -/
theorem noJD_isOver : ∀ j ∈ (∅ : Finset (JD (Fin 2))), j.IsOver Finset.univ := by
  simp only [JD.IsOver]
  decide

/-- Rows `(0, 5)` and `(0, 3)`; one output, the variable `5`. -/
def qOrd : TableauQuery (Fin 2) ℕ (Fin 1) := ⟨{![0, 5], ![0, 3]}, ![5], by decide⟩

/-- The chase of `qOrd` by `0 → 1` replaces `5` by the smaller `3`, in the rows and in the
summary. -/
theorem chase_qOrd : chase fd2 ∅ noJD_isOver qOrd = ⟨{![0, 3]}, ![3], by decide⟩ := by
  have hmap : qOrd.map (TableauQuery.subst 5 3) = ⟨{![0, 3]}, ![3], by decide⟩ := by
    simp only [TableauQuery.map, qOrd, TableauQuery.mk.injEq]
    refine ⟨by decide, ?_⟩
    funext o
    fin_cases o
    rfl
  have hstep : ChaseStep fd2 ∅ qOrd (qOrd.map (TableauQuery.subst 5 3)) :=
    ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 5]) (v := ![0, 3])
      (by decide) (by decide) (by simp [qOrd]) (by simp [qOrd]) (by decide) (by decide)
  rw [hmap] at hstep
  have hterm : IsTerminal fd2 ∅ ⟨{![0, 3]}, ![3], by decide⟩ := by
    refine (isTerminal_iff_satisfies noJD_isOver _).mpr ⟨?_, ?_⟩
    · intro f hf
      simp only [fd2, Finset.mem_singleton] at hf
      subst hf
      simp only [FD.HoldsIn, Finset.mem_coe]
      decide
    · intro j hj
      simp at hj
  exact chase_eq_of_isTerminal noJD_isOver (Relation.ReflTransGen.single hstep) hterm

/-! ### Overlapping fd steps on the chain `1 < 2 < 3` -/

/-- Rows `(0, 1)`, `(0, 2)` and `(0, 3)`; one output, the variable `3`. -/
def qChain : TableauQuery (Fin 2) ℕ (Fin 1) :=
  ⟨{![0, 1], ![0, 2], ![0, 3]}, ![3], by decide⟩

/-- The fd step on the rows `(0, 2)` and `(0, 3)` identifies `3` with `2`. -/
theorem qChain_step₁ : ChaseStep fd2 ∅ qChain (qChain.map (TableauQuery.subst 3 2)) := by
  exact ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 2]) (v := ![0, 3])
    (by decide) (by decide) (by simp [qChain]) (by simp [qChain]) (by decide) (by decide)

/-- The fd step on the rows `(0, 1)` and `(0, 2)` identifies `2` with `1`. -/
theorem qChain_step₂ : ChaseStep fd2 ∅ qChain (qChain.map (TableauQuery.subst 2 1)) := by
  exact ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1]) (v := ![0, 2])
    (by decide) (by decide) (by simp [qChain]) (by simp [qChain]) (by decide) (by decide)

/-- The two overlapping fd steps have a common descendant. -/
theorem qChain_join : Relation.Join (Relation.ReflTransGen (ChaseStep fd2 ∅))
    (qChain.map (TableauQuery.subst 3 2)) (qChain.map (TableauQuery.subst 2 1)) := by
  exact chaseStep_locallyConfluent qChain_step₁ qChain_step₂

/-- The chase of `qChain` by `0 → 1` is the single row `(0, 1)` with summary `1`. -/
theorem chase_qChain : chase fd2 ∅ noJD_isOver qChain = ⟨{![0, 1]}, ![1], by decide⟩ := by
  have hmap : (qChain.map (TableauQuery.subst 2 1)).map (TableauQuery.subst 3 1) =
      ⟨{![0, 1]}, ![1], by decide⟩ :=
    TableauQuery.ext (by decide) (by funext o; fin_cases o; rfl)
  have hstep : ChaseStep fd2 ∅ (qChain.map (TableauQuery.subst 2 1))
      ((qChain.map (TableauQuery.subst 2 1)).map (TableauQuery.subst 3 1)) :=
    ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1)
      (u := (TableauQuery.subst 2 1) ∘ ![0, 1]) (v := (TableauQuery.subst 2 1) ∘ ![0, 3])
      (by decide) (by decide) (Finset.mem_image_of_mem _ (by simp [qChain]))
      (Finset.mem_image_of_mem _ (by simp [qChain])) (by decide) (by decide)
  rw [hmap] at hstep
  have hterm : IsTerminal fd2 ∅ ⟨{![0, 1]}, ![1], by decide⟩ := by
    refine (isTerminal_iff_satisfies noJD_isOver _).mpr ⟨?_, ?_⟩
    · intro f hf
      simp only [fd2, Finset.mem_singleton] at hf
      subst hf
      simp only [FD.HoldsIn, Finset.mem_coe]
      decide
    · intro j hj
      simp at hj
  exact chase_eq_of_isTerminal noJD_isOver
    (Relation.ReflTransGen.head qChain_step₂ (Relation.ReflTransGen.single hstep)) hterm

/-! ### Local confluence without the schema hypothesis -/

/-- The join dependency `⋈[{0}]` over two attributes; it does not cover attribute `1`. -/
def jdPart : Finset (JD (Fin 2)) := {⟨[{0}]⟩}

/-- `jdPart` is not over the input schema. -/
theorem jdPart_not_isOver : ¬ ∀ j ∈ jdPart, j.IsOver Finset.univ := by
  simp only [JD.IsOver]
  decide

/-- One row `(0, 0)`; one output, the variable `0`. -/
def qPart : TableauQuery (Fin 2) ℕ (Fin 1) := ⟨{![0, 0]}, ![0], by decide⟩

/-- Adding `(0, 1)` and adding `(0, 2)` by the jd rule of `jdPart` have a common descendant. -/
theorem qPart_join : Relation.Join (Relation.ReflTransGen (ChaseStep ∅ jdPart))
    (qPart.addRow ![0, 1]) (qPart.addRow ![0, 2]) := by
  have h1 : ChaseStep (∅ : Finset (FD (Fin 2))) jdPart qPart (qPart.addRow ![0, 1]) := by
    refine ChaseStep.jd (j := ⟨[{0}]⟩) (u := ![0, 1]) (by decide) (by decide) ?_
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    subst hX
    refine ⟨![0, 0], by simp [qPart], ?_⟩
    intro b hb
    simp only [Finset.mem_singleton] at hb
    subst hb
    rfl
  have h2 : ChaseStep (∅ : Finset (FD (Fin 2))) jdPart qPart (qPart.addRow ![0, 2]) := by
    refine ChaseStep.jd (j := ⟨[{0}]⟩) (u := ![0, 2]) (by decide) (by decide) ?_
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    subst hX
    refine ⟨![0, 0], by simp [qPart], ?_⟩
    intro b hb
    simp only [Finset.mem_singleton] at hb
    subst hb
    rfl
  exact chaseStep_locallyConfluent h1 h2

end Cslib.Databases.TableauChase.ChurchRosserTests
