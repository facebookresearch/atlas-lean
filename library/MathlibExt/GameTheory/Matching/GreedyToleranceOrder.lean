/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Greedy tolerances of a proposed compatibility matching -/

@[expose] public section
namespace MathlibExt.GameTheory.GreedyToleranceOrder

open Finset

/-- **Tolerant greedy realization of a fixed matching.** Relabel the right participants
so the proposed matching pairs row $i$ with column $i$. Both endpoints value a pair by
the same compatibility score $w_{ij}$. At each step an incumbent pair $(i,i)$ may be chosen
if its score is within $e$ of the largest entry on the remaining square submatrix; its row
and column then disappear. A run records the ordered list of pairs actually chosen.
The tolerance applies to each step, not to an accumulated shortfall.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.5, p. 189, asks about choosing
highest-score pairs. This approximate greedy run is defined here. -/
inductive Run {I : Type*} [DecidableEq I] (w : I → I → ℝ) (e : ℝ) : Finset I → List I → Prop where
  | nil : Run w e ∅ []
  | cons {T order i} : i ∉ T → Run w e T order →
      (∀ a ∈ insert i T, ∀ b ∈ insert i T, w a b ≤ w i i + e) → Run w e (insert i T) (i::order)

private theorem trace {I : Type*} [DecidableEq I] {w : I → I → ℝ} {e : ℝ} {S : Finset I} {l}
    (run : Run w e S l) : l.Nodup ∧ l.toFinset=S := by
  induction run with
  | nil => simp
  | @cons T l i no _ _ ih =>
    have ni : i ∉ l := fun mem => no (ih.2 ▸ List.mem_toFinset.mpr mem)
    exact ⟨List.nodup_cons.mpr ⟨ni, ih.1⟩, by simp [ih.2]⟩

/-- **Greedy realizability is equivalent to approximate stability.** For $e≥0$, the
proposed pairs on any finite subset admit a complete greedy run at tolerance $e$ precisely
when $w_{ab}≤\max(w_{aa},w_{bb})+e$ for every two indices in the subset. This means that
no cross-pair improves both partners' scores by more than $e$. A run realizing it exists
in weakly decreasing incumbent-score order, even at ties. At zero, every weakly stable
matching can therefore be produced by a suitable resolution of greedy ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.5, p. 189, asks about the greedy
rule with strict compatibility rankings. The tolerance equivalence is proved here. -/
theorem criterion {I : Type*} [DecidableEq I] (w : I → I → ℝ) (e : ℝ) (S : Finset I) :
    let ok := fun T : Finset I => ∀ a ∈ T, ∀ b ∈ T, w a b ≤ max (w a a) (w b b) + e
    ((∃ l, Run w e S l) ↔ ok S) ∧ (ok S → ∃ l, Run w e S l ∧ l.Nodup ∧ l.toFinset=S ∧
      l.Pairwise (fun a b => w b b ≤ w a a)) := by
  classical
  intro ok
  have nec {T l} (h : Run w e T l) : ok T := by
    induction h with
    | nil => simp [ok]
    | @cons T l i no _ step ih =>
      intro a ha b hb; have le := step a ha b hb
      rcases mem_insert.mp ha with rfl|aa
      · exact le.trans (add_le_add_left (le_max_left ..) _)
      rcases mem_insert.mp hb with rfl|bb
      · exact le.trans (add_le_add_left (le_max_right ..) _)
      · exact ih a aa b bb
  have make (T : Finset I) (good : ok T) :
      ∃ l, Run w e T l ∧ l.Pairwise (fun a b => w b b ≤ w a a) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with rfl|ne
      · exact ⟨[],.nil,.nil⟩
      obtain ⟨i, mem, top⟩ := exists_max_image T (fun i => w i i) ne
      let U := T.erase i; have small : U ⊂ T := erase_ssubset mem
      obtain ⟨l, run, sorted⟩ := ih U small (fun a ha b hb =>
        good a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      have join : insert i U=T := insert_erase mem
      have choice : ∀ a ∈ insert i U, ∀ b ∈ insert i U, w a b ≤ w i i + e := by
        rw [join]; intro a ha b hb
        exact (good a ha b hb).trans (add_le_add_left (max_le (top a ha) (top b hb)) _)
      have absent : i ∉ U := notMem_erase i T
      refine ⟨i::l, join ▸ Run.cons absent run choice, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
      intro j hj; have u : j ∈ U := (trace run).2 ▸ List.mem_toFinset.mpr hj
      exact top j (mem_of_mem_erase u)
  refine ⟨⟨fun ⟨l, h⟩ => nec h, fun h => (make S h).imp (fun _ v => v.1)⟩, ?_⟩
  intro h; obtain ⟨l, run, sorted⟩ := make S h; exact ⟨l, run, (trace run).1, (trace run).2, sorted⟩

/-- **Exact least greedy error.** For a nonempty market, the minimum tolerance allowing
the proposed perfect matching is the largest of $w_{ab}-\max(w_{aa},w_{bb})$ over all
ordered row/column pairs. Diagonal comparisons have value zero, so the maximum is already
nonnegative. This optimum concerns reproducing the proposed assignment, not maximizing
aggregate compatibility over all assignments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.5, p. 189, considers compatibility
matching. The least greedy error is proved here. -/
theorem least_error {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (w : I → I → ℝ) :
    let gap := fun z : I × I => w z.1 z.2 - max (w z.1 z.1) (w z.2 z.2)
    let E := univ.sup' univ_nonempty gap
    0 ≤ E ∧ IsLeast {e : ℝ | ∃ l, Run w e univ l} E := by
  intro gap E; let i : I := Classical.choice inferInstance
  have zero := le_sup' gap (mem_univ (i, i)); change w i i - max (w i i) (w i i) ≤ E at zero
  refine ⟨by simpa using zero,⟨(criterion w E univ).1.2 ?_, ?_⟩⟩
  · intro a _ b _; have le := le_sup' gap (mem_univ (a, b)); exact sub_le_iff_le_add'.mp le
  · rintro e h; have v := (criterion w e univ).1.1 h; apply sup'_le; rintro ⟨a, b⟩ _
    exact sub_le_iff_le_add'.mpr (v a (mem_univ _) b (mem_univ _))

end MathlibExt.GameTheory.GreedyToleranceOrder
