/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourSquareShellsAtTwentyNineAndSixtyOne
meta import MathlibExt.NumberTheory.FourSquareShellsAtTwentyNineAndSixtyOne

open MetaMathlibExt.LeidenShells

example : p false = 29 ∧ p true = 61 := by decide
example : total false = 240 ∧ total true = 496 := by decide
example : normSq ![1, 2, 3, 4] = 30 := by decide

#guard List.ofFn (vector false ⟨0, by decide⟩) == [-5, -2, 0, 0]
#guard normSq (vector false ⟨0, by decide⟩) == 29
#guard normSq (vector true ⟨495, by decide⟩) == 61
#guard (params false).card == 28
#guard (params true).card == 60

#print axioms MetaMathlibExt.shortest_shells_of_the_four_square_lattices_at_twenty_nine_and_sixty_one
