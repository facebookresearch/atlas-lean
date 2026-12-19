/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CrownColoringInefficiency

open MathlibExt.GameTheory.CrownColoring Finset
open MathlibExt.GameTheory.GraphColoring (game)

namespace MathlibExtTest.GameTheory.CrownColoringInefficiency

-- On six vertices the three index colors give a strict equilibrium, although two suffice.
example : ((crown 3).map (crownEquiv 3)).chromaticNumber = 2 ∧
    (game ((crown 3).map (crownEquiv 3))).IsNash (crownEquiv 3 ∘ paired 3 ∘ (crownEquiv 3).symm) ∧
    (univ.image (crownEquiv 3 ∘ paired 3 ∘ (crownEquiv 3).symm)).card = 3 := by
  obtain ⟨hc, _, h⟩ := crown_color_counts (k := 3) (by decide)
  exact ⟨hc, h⟩

-- Directly enumerate the used colors of the two actual profiles, not just the Nash theorem.
example : (univ.image (paired 3)).card = 3 ∧ (univ.image (sides (0 : Fin 3))).card = 2 := by
  decide

-- Moving to the color of another pair hits a neighbor, even on the other side of the graph.
-- Moving to an unused color is collision-free but leaves only the mover in that color.
private abbrev v : Bool × Fin 3 := (true, 0)
example : let e := crownEquiv 3
    let s := e ∘ paired 3 ∘ e.symm
    (game ((crown 3).map e)).payoff (e v) s = 2 ∧
    (game ((crown 3).map e)).payoff (e v) (Function.update s (e v) (e (false, 2))) = 0 ∧
    (game ((crown 3).map e)).payoff (e v) (Function.update s (e v) (e (true, 0))) = 1 := by
  obtain ⟨h, blocked⟩ := paired_deviation v (false, 2) (by decide)
  exact ⟨h, blocked, (paired_deviation v (true, 0) (by decide)).2⟩

-- The missing diagonal really is absent; unequal indices alone do not imply adjacency.
example : ¬ (crown 3).Adj (true, 0) (false, 0) ∧ (crown 3).Adj (true, 0) (false, 2) ∧
    ¬ (crown 3).Adj (true, 0) (true, 2) := by
  change ¬ (_ ≠ _ ∧ _ ≠ _) ∧ (_ ≠ _ ∧ _ ≠ _) ∧ ¬ (_ ≠ _ ∧ _ ≠ _)
  decide

end MathlibExtTest.GameTheory.CrownColoringInefficiency
