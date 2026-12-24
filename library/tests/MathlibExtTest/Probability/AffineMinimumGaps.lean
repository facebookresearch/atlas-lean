/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AffineMinimumGaps
import Mathlib.Tactic

/-!
# An affine minhash with non-Jaccard agreement probability

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Construction 3.23 and Proposition 3.24, p. 65, use all slopes
and prescribe two fixed values. The affine-minimum calculation over five residues is ours.
-/

open Finset MathlibExt.Probability.AffineMinimumGaps

namespace MathlibExtTest.AffineMinimumGaps

/-- **Six agreements instead of one third.** In the field of order five take $A=\{0,1\}$
and $B=\{1,2\}$. Enumerating actual affine winners on their three-key union gives counts
$(7,6,7)$ for $0,1,2$. The gap at the middle key is one for slope one and two for slope two.
The two minima agree for six of the twenty seeds, not with Jaccard probability one third.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Proposition 3.24, p. 65, treats fixed-coordinate values.
This explicit ordering statistic is a counterexample to minwise uniformity, not to that result. -/
public theorem three_keys :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let A : Finset (ZMod 5) := {0, 1}
    let B : Finset (ZMod 5) := {1, 2}
    let U := A ∪ B
    let c (x : ZMod 5) := (univ.filter fun s : (ZMod 5)ˣ × ZMod 5 ↦
      winner s.1 s.2 U (by decide) = x).card
    let C := (univ.filter fun s : (ZMod 5)ˣ × ZMod 5 ↦
      winner s.1 s.2 A (by decide) = winner s.1 s.2 B (by decide)).card
    c 0 = 7 ∧ c 1 = 6 ∧ c 2 = 7 ∧ gap 1 U 1 = 1 ∧ gap (Units.mk0 2 (by decide)) U 1 = 2 ∧
      C = 6 ∧ (C : ℚ) / Fintype.card ((ZMod 5)ˣ × ZMod 5) = 3 / 10 ∧
      ((A ∩ B).card : ℚ) / U.card = 1 / 3 ∧ (3 / 10 : ℚ) ≠ 1 / 3 := by
  decide +kernel

end MathlibExtTest.AffineMinimumGaps
