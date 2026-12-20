/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.StorageDeficitWalk
public import Mathlib.Basic.NNReal.Basic

/-!
# Two-cycle active storage for a reservoir

## i. Overview

The peak deficit may span the end of a regulation period. Run the sequent-peak
calculation on two consecutive copies of the record to include such deficits.
The result is the peak deficit over exactly two cycles. In the loss-free model, indefinite
repetition requires total demand per cycle to be at most total inflow per cycle.
For example, an inflow of 1 and a demand of 2 in each one-step cycle give a peak of 2
after two cycles and 3 after three.

## ii. Key results

* `EarthScience.twoCycleActiveStorage` uses `EarthScience.worstRequiredStorage` once
  over the full doubled record.

## iii. Table of contents

* A. Peak deficit over two cycles

## iv. References

* [P. C. Yannopoulos and A. C. Demetracopoulos, *A Novel Methodology for Multiple-Year
  Regulation of Reservoir Active Storage Capacity* (§2)][yannopoulos2018storage].
-/

@[expose] public section

open scoped NNReal

namespace EarthScience

/-! ## A. Peak deficit over two cycles -/

/-- **Two-cycle active storage capacity.** Over a period of $n>0$ intervals, `Q` and `D`
give nonnegative inflow and demand volumes in the same units. Repeat both records once.
Starting at zero deficit, add demand minus inflow at each step and replace any negative
deficit by zero. Carry the deficit at the end of the first copy into the second.
The result is the largest deficit over exactly these $2n$ steps.

The two-cycle peak is defined for any balance of inflow and demand. In a loss-free
reservoir, this capacity suffices for indefinite repetition when total demand per period
does not exceed total inflow. Otherwise the required capacity grows with each repetition.

Source: [P. C. Yannopoulos and A. C. Demetracopoulos, *A Novel Methodology for
Multiple-Year Regulation of Reservoir Active Storage Capacity* (§2, zero-height dam
procedure (a)–(e), equation (5) and its surrounding text, Tables 1–3 and the discussion
after Table 3)][yannopoulos2018storage]. -/
noncomputable def twoCycleActiveStorage {n : ℕ} [NeZero n] (Q D : Fin n → ℝ≥0) : ℝ :=
  let twice (vol : Fin n → ℝ≥0) (i : Fin (2 * n)) : ℝ :=
    vol ⟨i.val % n, Nat.mod_lt _ (NeZero.pos n)⟩
  worstRequiredStorage (twice D) (twice Q)

end EarthScience
