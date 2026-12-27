/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GraphMergeLoadAmbiguity
import Mathlib.Tactic

/-! # Load ambiguity from restricted bucket merges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses dictionary addresses and asks about second frequency moments. The inverse problem using allowed bucket merges is proved here. -/

open MathlibExt.Combinatorics.GraphMergeLoadAmbiguity
namespace GraphMergeLoadAmbiguityTest
-- Loads 2 and 6 have the same merger gain as 3 and 4.
example : gain (fun b : Bool ↦ if b then 2 else 6) true false=
    gain (fun b : Bool ↦ if b then 3 else 4) true false := by norm_num [gain]

/-- The cyclic relation on `Fin 3`: each vertex points to the next. -/
def cyc (i j : Fin 3) : Prop := j = i + 1

-- An odd closed route 0 → 1 → 2 → 0 on the three-cycle.
lemma cyc_odd : Route cyc 0 0 true := by
  have h1 : Route cyc 0 1 true := Route.step (Route.nil (E := cyc)) (show cyc 0 1 from rfl)
  have h2 : Route cyc 0 2 false := Route.step h1 (show cyc 1 2 from rfl)
  exact Route.step h2 (show cyc 2 0 from rfl)

lemma cyc_reach : ∀ j, ∃ b, Route cyc 0 j b := by
  have h1 : Route cyc 0 1 true := Route.step (Route.nil (E := cyc)) (show cyc 0 1 from rfl)
  have h2 : Route cyc 0 2 false := Route.step h1 (show cyc 1 2 from rfl)
  intro j; fin_cases j
  · exact ⟨false, Route.nil⟩
  · exact ⟨true, h1⟩
  · exact ⟨false, h2⟩

-- On the three-cycle, equal merger gains identify the positive loads.
example (x y : Fin 3 → ℝ) (px : ∀ j, 0 < x j) (py : ∀ j, 0 < y j)
    (eq : ∀ i j, cyc i j → gain x i j = gain y i j) : x = y :=
  ((identify cyc 0 cyc_reach x y px py).2.1 cyc_odd).mp eq

/-- Both orientations between the two vertices of `Bool`. -/
def flip (i j : Bool) : Prop := j = !i

-- On the two-colored relation, rescaling one side by `s` and the other by `s⁻¹` leaves every
-- merger gain unchanged.
example (x : Bool → ℝ) (px : ∀ j, 0 < x j) :
    ∀ i j, flip i j → gain x i j = gain (fun j => x j * (if j then 2⁻¹ else 2)) i j := by
  have reach : ∀ j, ∃ b, Route flip false j b := by
    intro j; cases j
    · exact ⟨false, Route.nil⟩
    · exact ⟨true, Route.step (Route.nil (E := flip)) (show flip false true from rfl)⟩
  have h := (identify flip false reach x (fun j => x j * (if j then 2⁻¹ else 2)) px
    (fun j => by cases j <;> simp [px] ) ).2.2 id rfl (fun i j e => e)
  exact h.mpr ⟨2, by norm_num, fun j => rfl⟩
end GraphMergeLoadAmbiguityTest
