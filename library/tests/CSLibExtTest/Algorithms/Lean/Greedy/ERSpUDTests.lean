/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.ERSpUD
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Cslib.Algorithms.Lean.TimeM

open Module Submodule

-- The dense row d is lexicographically first but has the largest support.
-- The zero row is skipped, b = 2a is rejected, and the tie puts a before c.
open Classical in
example :
    let a : Fin 2 → ℝ := ![0, 1]
    let b : Fin 2 → ℝ := ![0, 2]
    let c : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := ![-1, -1]
    let S : Finset (Fin 2 → ℝ) := {d, c, b, a, 0}
    let _ : LinearOrder S := LinearOrder.lift' (fun x : S => toLex (x.val 0, x.val 1)) (by
      intro x y h
      have he := Prod.mk.inj (toLex.injective h)
      apply Subtype.ext
      funext i
      fin_cases i
      · exact he.1
      · exact he.2)
    let rows := (erSpudRowOrder (fun x : S => x.val)).map Subtype.val
    let oracle := fun t : Finset (Fin 2 → ℝ) =>
      decide (t.card ≤ 2 ∧ LinearIndepOn ℝ id (t : Set (Fin 2 → ℝ)))
    erSpudGreedyRows S 1 = [a] ∧ erSpudGreedyRows S 2 = [a, c] ∧
      LinearIndepOn ℝ id ((erSpudGreedyRows S 2).toFinset : Set (Fin 2 → ℝ)) ∧
      rows.filter (fun x => x ∈ (matroidGreedyScan oracle ∅ rows).ret) = [a, c] := by
  intro a b c d S tie rows oracle
  let q : List S := [⟨0, by simp [S]⟩, ⟨a, by simp [S]⟩, ⟨b, by simp [S]⟩,
    ⟨c, by simp [S]⟩, ⟨d, by simp [S]⟩]
  have hord : erSpudRowOrder (fun x : S => x.val) = q := by
    rw [erSpudRowOrder_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · norm_num [q, a, b, c, d, funext_iff, Fin.forall_fin_two, Subtype.ext_iff]
    · rintro ⟨x, hx⟩
      simp [S] at hx
      simpa [q, Subtype.ext_iff, or_comm, or_left_comm, or_assoc] using hx
    · have hle (x y : S) : tie.le x y ↔
          toLex (x.val 0, x.val 1) ≤ toLex (y.val 0, y.val 1) := Iff.rfl
      norm_num [q, hammingNorm, Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton,
        Prod.Lex.toLex_le_toLex, hle, a, b, c, d]
  have ha : a ≠ 0 := by
    intro h
    simpa [a] using congrFun h 1
  have hac : ∀ t : ℝ, t • a ≠ c := by
    intro t h
    simpa [a, c] using congrFun h 0
  have hb : b ∈ span ℝ ({a} : Set (Fin 2 → ℝ)) := by
    refine mem_span_singleton.mpr ⟨2, ?_⟩
    funext i
    fin_cases i <;> norm_num [a, b]
  have hc : c ∉ span ℝ ({a} : Set (Fin 2 → ℝ)) := by
    simpa [mem_span_singleton] using hac
  have hdim : 2 ≤ finrank ℝ (span ℝ (S : Set (Fin 2 → ℝ))) := by
    have hspan := finrank_span_set_eq_card (linearIndepOn_id_pair ha hac)
    have hne : a ≠ c := by simpa using hac 1
    have sub : {a, c} ⊆ (S : Set (Fin 2 → ℝ)) := by simp [Set.insert_subset_iff, S]
    refine le_trans ?_ (finrank_mono (span_mono sub))
    simpa [hne] using hspan.ge
  have htwo : erSpudGreedyRows S 2 = [a, c] := by
    simp [erSpudGreedyRows, hord, q, ha, hb, hc]
  refine ⟨?_, htwo, (erSpudGreedyRows_spec S 2 (by decide) (by decide) (by decide) hdim).2.2,
    (erSpudGreedyRows_eq_filter_matroidGreedyScan S 2).symm.trans htwo⟩
  simp [erSpudGreedyRows, hord, q, ha]

end Cslib.Algorithms.Lean.TimeM
