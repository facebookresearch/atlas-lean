/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.Combinatorics.WythoffGrundyOneNearZero
public import MathlibExt.Combinatorics.WythoffPass
public import MathlibExt.Combinatorics.WythoffPassGrundyOne
public import MathlibExt.Combinatorics.WythoffPassPPositionsCorner
public import MathlibExt.Combinatorics.WythoffPassPPositionEquivalence

/-!
# Remaining wanted results on Wythoff positions

The statements below concern the classical zero positions and proximity with the pass available.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Wythoff's theorem.** Let $\mathcal{G}_1(x, y, 0)$ be the Grundy number of the position
$(x, y, 0)$ of Wythoff's game with a pass, in which the pass has been used; this is the Grundy
number of $(x, y)$ in classical Wythoff's game. Then $\mathcal{G}_1(x, y, 0) = 0$ (that is,
$(x, y)$ is a P-position) if and only if there is $n \in \mathbb{N}$ with
$(x, y) = (\lfloor n\varphi \rfloor, \lfloor n\varphi \rfloor + n)$ or
$(x, y) = (\lfloor n\varphi \rfloor + n, \lfloor n\varphi \rfloor)$, where
$\varphi = (1 + \sqrt{5})/2$ is the golden ratio.

Source: Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
INTEGERS 25 (2025), Article G4, Theorem 2 (`integers-2025-G4-thm-2`), quoting Wythoff. -/
public theorem_wanted wythoffGrundy_eq_zero_iff (x y : ℕ) :
    wythoffPassGrundy x y false = 0 ↔
      ∃ n : ℕ, (x = ⌊(n : ℝ) * Real.goldenRatio⌋₊ ∧ y = ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n) ∨
        (x = ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n ∧ y = ⌊(n : ℝ) * Real.goldenRatio⌋₊)

end

end MetaMathlibExt
