/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Percolation.RSWBoxCrossingLower

/-!
# Two-sided box-crossing bounds for critical bond percolation on `ℤ²`

The lower bound is `rsw_box_crossing_lower`. The two-sided bound is sought only when `1 ≤ α * n`:
if the width is zero, the two vertical sides coincide and the crossing event is certain.
-/

@[expose] public section

namespace MathlibExt.Probability.Percolation.RSWCriticalBondWanted

open StatMech.RSW.Box

/-- **Russo–Seymour–Welsh theorem** (two-sided form) for critical bond percolation on `ℤ²`: for
every `α > 0` there is `c > 0` with
`c ≤ ℙ_{1/2}(open left–right crossing of [0, ⌊αn⌋] × [0, n]) ≤ 1 - c` for every `n` with
`αn ≥ 1`. The upper bound follows from the lower bound for the dual crossing.

Source: L. Russo, *A note on percolation*, Z. Wahrsch. Verw. Gebiete 43 (1978); P. D. Seymour and
D. J. A. Welsh, *Percolation probabilities on the square lattice*, Ann. Discrete Math. 3 (1978);
G. Grimmett, *Percolation*, 2nd ed. (1999), §11.7. -/
public theorem_wanted rsw_box_crossing_two_sided :
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ α * n →
      c ≤ criticalBondMeasure.real (boxCrossingEvent α n) ∧
        criticalBondMeasure.real (boxCrossingEvent α n) ≤ 1 - c

end MathlibExt.Probability.Percolation.RSWCriticalBondWanted
