/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PartnersWithUnknownLabels
import Mathlib.Tactic.NormNum

/-!
# Tests for partners with unknown labels

* The trivial action: meeting a stranger is meeting a partner.
* One lever and one special lever: nothing is lost.
* Three levers and a special lever of payoff `9/10`: the special lever gives `9/10` with a
  stranger, a convention on the other levers `1/3`.
* Two levers and a special lever of payoff `1/4 < 1/2`: the convention gives `1/2`, the special
  lever `1/4`.
-/

open Matrix Convexity
open MathlibExt.GameTheory.PartnersWithUnknownLabels

namespace MathlibExtTest.GameTheory.PartnersWithUnknownLabels

/-! ### The trivial action -/

-- When no relabelling moves an action, the payoff with a stranger is the ordinary payoff.
example {I J G : Type*} [Fintype I] [Fintype J] [Group G] [Fintype G] (A : Matrix I J ℝ)
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    strangerPayoff A (1 : G →* Equiv.Perm I) 1 x y = x.weights ⬝ᵥ (A *ᵥ y.weights) :=
  (strangerPayoff_eq_orbitAverage A 1 1 x y).2.2.2.1 (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-! ### Levers -/

-- One lever and the special lever: the convention keeps its value `1` with a stranger, and no
-- pair does better.
example (r : ℝ) :
    let A : Matrix (Option (Fin 1)) (Option (Fin 1)) ℝ :=
      fun a b ↦ if a = b then (if a = none then r else 1) else 0
    strangerPayoff A (leverRelabel 1) (leverRelabel 1) (.single (some 0)) (.single (some 0)) = 1 ∧
      ∀ x y, strangerPayoff A (leverRelabel 1) (leverRelabel 1) x y ≤ max r 1 := by
  intro A
  obtain ⟨-, -, -, h1, -, hmax⟩ := best_stranger_value_levers (n := 1) one_pos r
  exact ⟨by simpa using h1, fun x y ↦ by simpa using hmax x y⟩

-- Three levers and a special lever of payoff `9/10`.
example :
    let A : Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ :=
      fun a b ↦ if a = b then (if a = none then 9 / 10 else 1) else 0
    strangerPayoff A (leverRelabel 3) (leverRelabel 3) (.single none) (.single none) = 9 / 10 ∧
      strangerPayoff A (leverRelabel 3) (leverRelabel 3) (.single (some 0)) (.single (some 0)) =
        1 / 3 ∧
      (StdSimplex.single (some 0) : StdSimplex ℝ (Option (Fin 3))).weights ⬝ᵥ
        (A *ᵥ (StdSimplex.single (some 0) : StdSimplex ℝ (Option (Fin 3))).weights) = 1 ∧
      ∀ x y, strangerPayoff A (leverRelabel 3) (leverRelabel 3) x y ≤ 9 / 10 := by
  intro A
  obtain ⟨-, htog, -, hlev, hspec, hmax⟩ :=
    best_stranger_value_levers (n := 3) (by norm_num) (9 / 10)
  refine ⟨hspec, hlev.trans (by norm_num), htog, fun x y ↦ ?_⟩
  have := hmax x y
  rwa [max_eq_left (by norm_num)] at this

-- Two levers and a special lever of payoff `1/4`, below `1/2`: the convention is better.
example :
    let A : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ :=
      fun a b ↦ if a = b then (if a = none then 1 / 4 else 1) else 0
    strangerPayoff A (leverRelabel 2) (leverRelabel 2) (.single none) (.single none) = 1 / 4 ∧
      strangerPayoff A (leverRelabel 2) (leverRelabel 2) (.single (some 0)) (.single (some 0)) =
        1 / 2 ∧
      ∀ x y, strangerPayoff A (leverRelabel 2) (leverRelabel 2) x y ≤ 1 / 2 := by
  intro A
  obtain ⟨-, -, -, hlev, hspec, hmax⟩ := best_stranger_value_levers (n := 2) (by norm_num) (1 / 4)
  refine ⟨hspec, hlev.trans (by norm_num), fun x y ↦ ?_⟩
  have := hmax x y
  rwa [max_eq_right (by norm_num)] at this

end MathlibExtTest.GameTheory.PartnersWithUnknownLabels
