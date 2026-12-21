/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PositiveFO

open Cslib.Logic.PositiveFO FirstOrder FirstOrder.Language

namespace PositiveFOTest

-- Raising the second letter keeps the length, so `[1, 2] ≤ [1, 3]` letter by letter.
example : wordLe [1, 2] [(1 : ℕ), 3] := ⟨rfl, by decide⟩

-- Words of different lengths are incomparable.
example : ¬ wordLe [(1 : ℕ)] [1, 2] := fun ⟨h, _⟩ => by simp at h

example : (3 : ℕ) ∈ upLetter 2 := show (2 : ℕ) ≤ 3 by decide

-- `∃ x. ↑2(x)` holds in `[1, 3]`, witnessed by the second position.
example : (FOPlus.ex (FOPlus.up (2 : ℕ) 0)).Realize [1, 3] Fin.elim0 :=
  ⟨1, show (2 : ℕ) ≤ 3 by decide⟩

-- The full language is monotone.
example : IsMonotone (Set.univ : Language ℕ) := fun _ _ _ _ => trivial

-- The order atoms compare positions: `x ≤ x` holds, and `∃ x y. x < y` holds in a two-letter word.
example : (FOPlus.le (0 : Fin 1) 0 : FOPlus ℕ 1).Realize [5] (fun _ => 0) := le_refl _

example : (FOPlus.ex (FOPlus.ex (FOPlus.lt (1 : Fin 2) 0)) : FOPlus ℕ 0).Realize [1, 2] Fin.elim0 :=
  ⟨0, 1, show (0 : Fin 2) < 1 by decide⟩

-- Disjunction and conjunction of letter tests at the single position of `[3]`.
example : (FOPlus.or (FOPlus.up (9 : ℕ) (0 : Fin 1)) (FOPlus.up 1 0)).Realize [3] (fun _ => 0) :=
  Or.inr (show (1 : ℕ) ≤ 3 by decide)

example : (FOPlus.and (FOPlus.up (1 : ℕ) (0 : Fin 1)) (FOPlus.up 2 0)).Realize [3] (fun _ => 0) :=
  ⟨show (1 : ℕ) ≤ 3 by decide, show (2 : ℕ) ≤ 3 by decide⟩

-- `∀ x. ↑1(x)` holds in `[2, 3]`.
example : (FOPlus.all (FOPlus.up (1 : ℕ) 0)).Realize [2, 3] Fin.elim0
  | ⟨0, _⟩ => show (1 : ℕ) ≤ 2 by decide
  | ⟨1, _⟩ => show (1 : ℕ) ≤ 3 by decide
  | ⟨k + 2, h⟩ => absurd h (by simp)

-- The language of `∃ x. ↑2(x)` contains `[1, 3]`, and it is FO⁺-definable.
example : [1, 3] ∈ (FOPlus.ex (FOPlus.up (2 : ℕ) 0)).languageOf :=
  ⟨1, show (2 : ℕ) ≤ 3 by decide⟩

example : IsFOPlusDefinable (FOPlus.ex (FOPlus.up (2 : ℕ) 0)).languageOf := ⟨_, rfl⟩

-- In the word structure on `[5, 7]`, the letter symbol `P 7` holds at the second position and
-- the order symbol relates the first position to the second.
example : (finWordStructure [(5 : ℕ), 7]).RelMap (Cslib.Logic.FOL.OrderWordRel.letter 7) ![1] :=
  rfl

example : (finWordStructure [(5 : ℕ), 7]).RelMap Cslib.Logic.FOL.OrderWordRel.lt ![0, 1] :=
  show (0 : Fin 2) < 1 by decide

-- The full language is first-order definable, by the true sentence.
example : IsFODefinable (Set.univ : Language ℕ) := ⟨⊤, by ext u; simp [Sentence.Realize]⟩

end PositiveFOTest
