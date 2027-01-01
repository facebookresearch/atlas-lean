/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.PathsToStability
import Mathlib.Tactic

/-! # Tests for paths to stability in marriage markets

* In the cyclic market with three men and three women, every matching, for instance the matching
  that marries man $2$ and woman $0$ only, reaches a stable matching in at most $54$ steps, and
  four steps lead from that matching back to it.
* Satisfying the pair of man $1$ and woman $0$ in that matching leaves man $2$ single.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace MathlibExtTest.GameTheory.Matching.PathsToStability

open _root_.MathlibExt.GameTheory.Matching.PathsToStability
open _root_.MathlibExt.GameTheory.Matching.RuralHospitals
open _root_.MathlibExt.GameTheory.Matching.PartialAssignment

-- Every agent of the cyclic market prefers every partner to staying single.
private theorem complete_men (i : Fin 3) : IsCompleteList (cyclicMen i) :=
  isCompleteList_withSingleLast _

private theorem complete_women (j : Fin 3) : IsCompleteList (cyclicWomen j) :=
  isCompleteList_withSingleLast _

-- From the matching of man `2` and woman `0`, at most `(3 + 3) · 3 · 3 = 54` steps reach a stable
-- matching.
example : ∃ n ≤ 54, ∃ f : ℕ → Fin 3 ≃. Fin 3, f 0 = PEquiv.single 2 0 ∧
    (∀ s < n, Step cyclicMen cyclicWomen (f s) (f (s + 1))) ∧
      IsStableSingle cyclicMen cyclicWomen (f n) := by
  simpa using exists_path_to_stable cyclicMen cyclicWomen (PEquiv.single 2 0)
    (isIR_of_isCompleteList complete_men complete_women _)

-- Four steps lead from that matching back to it.
example : ∃ f : ℕ → Fin 3 ≃. Fin 3, f 0 = PEquiv.single 2 0 ∧ f 4 = PEquiv.single 2 0 ∧
    ∀ s < 4, Step cyclicMen cyclicWomen (f s) (f (s + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := step_cycle
  refine ⟨![PEquiv.single 2 0, PEquiv.single 1 0, PEquiv.single 1 1, PEquiv.single 2 1,
    PEquiv.single 2 0] ∘ (fun s => (⟨min s 4, by omega⟩ : Fin 5)), rfl, rfl, fun s hs => ?_⟩
  interval_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

-- Satisfying the pair of man `1` and woman `0` leaves man `2` single.
example : satisfy (PEquiv.single (2 : Fin 3) (0 : Fin 3)) 1 0 2 = none := by
  decide

end MathlibExtTest.GameTheory.Matching.PathsToStability
