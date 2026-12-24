/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.AffineToeplitzFibers
import Mathlib.Tactic

/-!
# A nonsquare binary Toeplitz hash with a nonzero offset

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.3(2), p. 74, asks for pairwise independence.
The following three-input diagnostic and numerical fiber counts are computed here.
-/

open Finset MathlibExt.InformationTheory.AffineToeplitzFibers

namespace MathlibExtTest.AffineToeplitzFibers

/-- **Four pair seeds, two compatible triple seeds, and one impossible triple.** Hash three
input bits to two output bits, using six fair bits for the seed. Prescribe $(1,0)$ at zero
and $(0,1)$ at the first unit word. The second unit may produce $(1,1)$, but cannot produce
$(0,0)$. The prescribed nonzero output at zero is the shared offset in both checks.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.3, p. 74, treats two input words. The unequal
triple counts and the explicit witness using a shared offset are verified here. -/
public theorem shifted_bits :
    let F := ZMod 2
    let a : Fin 2 → F := ![1, 0]
    let b : Fin 2 → F := ![0, 1]
    let c : Fin 2 → F := ![1, 1]
    let B (s : Seed F 3 2) := hash s 0 = a ∧ hash s (Pi.single 0 1) = b
    let w : Seed F 3 2 := (![0, 0, 1, 1], a)
    Fintype.card (Seed F 3 2) = 64 ∧ (univ.filter B).card = 4 ∧
    (univ.filter fun s ↦ B s ∧ hash s (Pi.single 1 1) = c).card = 2 ∧
    (univ.filter fun s ↦ B s ∧ hash s (Pi.single 1 1) = 0).card = 0 ∧
      B w ∧ hash w (Pi.single 1 1) = c := by decide +kernel

-- Empty output has one seed, whereas empty input keeps the offset and nothing else.
example : Fintype.card (Seed (ZMod 2) 3 0) = 1 ∧ Fintype.card (Seed (ZMod 2) 0 3) = 8 := by
  constructor <;> decide +kernel

end MathlibExtTest.AffineToeplitzFibers
