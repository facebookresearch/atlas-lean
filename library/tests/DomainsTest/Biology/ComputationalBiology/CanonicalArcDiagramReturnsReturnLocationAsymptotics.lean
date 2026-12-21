/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CanonicalArcDiagramReturnsReturnLocationAsymptotics

/-!
# Tests for return locations

Concrete arc endpoints, gaps, and cuts crossed by a later arc.
-/

open WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
open MetaMathlibExt (PartialChordDiagram)

private def singleArc : PartialChordDiagram 5 :=
  ⟨Equiv.swap 0 4, Equiv.swap_mul_self 0 4⟩

-- An arc of length four meets the canonical minimum; its endpoint is a return.
example : IsCanonical singleArc 2 1 := by
  constructor
  · rintro ⟨l, r, hl, _, hlr, hp⟩
    have left_zero (t : Fin 2) : l t = 0 := by
      have hlt := hlr t t
      rw [← hp t] at hlt
      generalize he : l t = v at hlt ⊢
      fin_cases v <;> simp [singleArc, Equiv.swap_apply_def] at hlt ⊢
    have hlt := hl (show (0 : Fin 2) < 1 by decide)
    rw [left_zero 0, left_zero 1] at hlt
    exact (lt_irrefl _ hlt)
  · decide +kernel

example : HasReturn singleArc 5 := by
  unfold HasReturn
  decide +kernel

-- Interior gaps and a left endpoint are excluded.
example : ¬ HasReturn singleArc 3 := by
  unfold HasReturn
  decide +kernel

example : ¬ HasReturn singleArc 1 := by
  unfold HasReturn
  decide +kernel

private def crossedCut : PartialChordDiagram 8 :=
  ⟨Equiv.swap 0 4 * Equiv.swap 2 7, by
    apply Equiv.ext
    intro x
    fin_cases x <;> decide⟩

-- Both arcs are long enough and there is no three-crossing.
example : IsCanonical crossedCut 3 1 := by
  constructor
  · rintro ⟨l, r, hl, _, hlr, hp⟩
    have left_endpoints (t : Fin 3) : l t = 0 ∨ l t = 2 := by
      have hlt := hlr t t
      rw [← hp t] at hlt
      generalize he : l t = v at hlt ⊢
      fin_cases v <;> simp [crossedCut, Equiv.swap_apply_def] at hlt ⊢
    have h01 := hl (show (0 : Fin 3) < 1 by decide)
    have h12 := hl (show (1 : Fin 3) < 2 by decide)
    rcases left_endpoints 0 with h0 | h0 <;>
      rcases left_endpoints 1 with h1 | h1 <;>
      rcases left_endpoints 2 with h2 | h2 <;> simp_all
  · decide +kernel

-- The right endpoint at five is crossed by the later arc.
example : ¬ HasReturn crossedCut 5 := by
  unfold HasReturn
  decide +kernel

example : HasReturn crossedCut 8 := by
  unfold HasReturn
  decide +kernel

example : exponent 2 = 3 / 2 := by
  norm_num [exponent]

example : exponent 3 = 5 := by
  norm_num [exponent]

open Filter
open scoped Asymptotics

-- At the midpoint, both distances from the ends grow together.
example (c α : ℝ) (hc : 0 < c) (hα : 0 < α) (hα1 : α < 1)
    (hT : (fun n : ℕ => (diagramCount 2 1 n : ℝ)) ~[atTop]
      fun n => c * (n : ℝ) ^ (-exponent 2) * α ^ (-(n : ℝ))) :
    (fun i : ℕ => returnProbability 2 1 (i + i) i) ~[atTop]
      fun i => c * (1 - (i : ℝ) / ((i + i : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) *
        ((i : ℝ) ^ (-(3 / 2 : ℝ)) - ((i - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * α) := by
  have h := returnLocationAsymptotics 2 1 c α (by norm_num) (by norm_num) hc hα hα1 hT
  have he : exponent 2 = (3 / 2 : ℝ) := by norm_num [exponent]
  simpa only [Function.comp_def, he] using h.1.comp_tendsto tendsto_atTop_diagonal

-- The adjacent-position ratio is checked along the same midpoint sequence.
example (c α : ℝ) (hc : 0 < c) (hα : 0 < α) (hα1 : α < 1)
    (hT : (fun n : ℕ => (diagramCount 2 1 n : ℝ)) ~[atTop]
      fun n => c * (n : ℝ) ^ (-exponent 2) * α ^ (-(n : ℝ))) :
    (fun i : ℕ => returnProbability 2 1 (i + i) (i + 1) /
      returnProbability 2 1 (i + i) i) ~[atTop]
      fun i => ((i : ℝ) / ((i - 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
  have h := returnLocationAsymptotics 2 1 c α (by norm_num) (by norm_num) hc hα hα1 hT
  have he : exponent 2 = (3 / 2 : ℝ) := by norm_num [exponent]
  simpa only [Function.comp_def, he] using h.2.comp_tendsto tendsto_atTop_diagonal
