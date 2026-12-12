/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.ControlStateBound

namespace Cslib.Automata.Register.ControlBoundTests

-- Equal input letters give the separating test already at k = 2, regardless of register count.
example {r : ℕ} (A : RegisterAutomaton (eqStructure ℕ) Unit (Fin 2) r) (hd : A.IsDeterministic) :
    A.language ≠ kthLastEqLast 2 := by
  intro h
  have hn := succ_le_card_dra_kthLastEqLast ((), 37) (by decide : 2 ≤ 2) A hd h
  simp only [Nat.card_fin] at hn
  omega

-- At k = 5, the bound distinguishes *control states* even if one gives the machine 50 registers.
example (A : RegisterAutomaton (orderStructure ℚ) Bool (Fin 5) 50) (hd : A.IsDeterministic) :
    A.language ≠ kthLastEqLast 5 := by
  intro h
  have hn := succ_le_card_dra_kthLastEqLast (true, 0) (by decide : 2 ≤ 5) A hd h
  simp only [Nat.card_fin] at hn
  omega

-- Positive witness: the actual four-times-k-state construction satisfies the lower bound and
-- accepts the first constant word long enough. No shorter power of that letter is accepted.
private abbrev distanceDRA := kthLastDRA (eqStructure ℕ) Unit 3 (by decide)

example : 4 ≤ Nat.card (Fin 3 × Bool × Bool) :=
  succ_le_card_dra_kthLastEqLast ((), 11) (by decide) distanceDRA
    (kthLastDRA_isDeterministic (by decide)) (kthLastDRA_language (by decide))

example : List.replicate 3 ((), 11) ∈ distanceDRA.language ∧
    List.replicate 2 ((), 11) ∉ distanceDRA.language := by
  rw [kthLastDRA_language (by decide)]
  simp [kthLastEqLast, mem_kthLastRel_iff_getElem (by decide : 2 ≤ 3)]

end Cslib.Automata.Register.ControlBoundTests
