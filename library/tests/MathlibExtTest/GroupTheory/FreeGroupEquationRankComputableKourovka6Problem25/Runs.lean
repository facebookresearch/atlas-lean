/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Runs

namespace MathlibExt.GroupTheory.WordCompression

private def lengths : Fin 3 → ℕ := fun i => if i = 0 then 1 else i.val + 2

-- A constant adjoins a positive end. The same end reappears with the opposite sign.
private def stretch : List (Piece ℕ (Fin 3)) :=
  [((7, true), 0), ((7, true), 1), ((7, false), 1), ((8, false), 2)]

example : packRuns lengths stretch = [((7, 4), true), ((7, 3), false), ((8, 4), false)] := by
  decide

example : packRuns lengths [] = ([] : List ((ℕ × ℕ) × Bool)) := rfl

-- A replacement with an inverse pair and an atom absent from the explicit alphabet.
private def replacement (_ : Unit) : List ((ℕ × ℕ) × Bool) :=
  [((9, 75), false), ((9, 75), true), ((7, 4), false)]

example (s : List (List (Piece ℕ (Fin 3)) ⊕ (Unit × Bool)))
    (hs : ∀ w, Sum.inl w ∈ s → w = stretch) :
    ∃ (y : Fin 3 → ℕ) (f : ℕ → ℕ), y 0 = 1 ∧ (∀ i, y i < runBound 4) ∧
      (interpret (packRuns lengths) replacement s).flatMap (decodeRun f) =
        interpret (fun w => w.flatMap (expand y))
          (fun v => (replacement v).flatMap (decodeRun f)) s := by
  obtain ⟨y, f, h₀, hy, _, _, _, _, _, h⟩ :=
    backwardRuns lengths rfl [stretch] (n := 4) (by decide)
  exact ⟨y, f, h₀, hy, h replacement s fun w hw => List.mem_singleton.mpr (hs w hw)⟩

example : (replacement ()).flatMap (decodeRun (· % 2)) = [(9, false), (9, true)] := by
  decide

end MathlibExt.GroupTheory.WordCompression
