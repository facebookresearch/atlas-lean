/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.ElementaryBounds

namespace Cslib.Automata.Register.ElementaryBoundsTests

-- The positive floor is needed even when all residuals have empty support.
example : detRegisterBound 0 0 = 1 := rfl
example : detRegisterBound 1 1 = 3 := rfl
example : detRegisterBound (pairOrbitBound 1 1 1 1) 1 = 36 := rfl
example : registerExponent 1 = 10 := rfl
example : configExponent 1 = 36 := rfl

private def machine (b : Bool) : RegisterAutomaton (eqStructure ℕ) Unit Unit 1 where
  init := {()}
  accept := {q | q = () ∧ b = true}
  rules := {⟨(), (), .top, none, ()⟩}
  rules_finite := Set.finite_singleton _

private theorem runs (b : Bool) (w : List (Unit × ℕ)) :
    (machine b).Run (Config.init ()) w (Config.init ()) := by
  induction w with
  | nil => exact .nil _
  | cons p w ih =>
    exact .cons ⟨⟨(), (), .top, none, ()⟩, rfl, rfl, rfl, rfl,
      ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩, rfl⟩ ih

private theorem mem_iff (b : Bool) (w : List (Unit × ℕ)) :
    w ∈ (machine b).language ↔ b = true :=
  ⟨fun ⟨_, _, ha⟩ => ha.2, fun hb => ⟨Config.init (), ⟨(), rfl, runs b w⟩, rfl, hb⟩⟩

-- Instantiate the quantitative conclusion on actual complementary machines, not on a
-- supplied bound for the result's registers. The state budget and language refer to the same DRA.
example : ∃ q ≤ 2 ^ 148 * 36 ^ 36, ∃ D : RegisterAutomaton (eqStructure ℕ) Unit (Fin q) 36,
    D.IsDeterministic ∧ ∀ w, w ∈ D.language := by
  have h : (machine false).language = (machine true).languageᶜ := by
    ext w
    change (w ∈ (machine false).language) ↔ ¬ w ∈ (machine true).language
    simp [mem_iff]
  have result := exists_dra_of_complementary_nras (machine true) (machine false) rfl h
  have hunit : Nat.card Unit = 1 := by simp
  dsimp only at result
  rw [hunit] at result
  obtain ⟨q, hq, D, hd, he⟩ := result
  exact ⟨q, hq, D, hd, fun w => he ▸ (mem_iff true w).mpr rfl⟩

end Cslib.Automata.Register.ElementaryBoundsTests
