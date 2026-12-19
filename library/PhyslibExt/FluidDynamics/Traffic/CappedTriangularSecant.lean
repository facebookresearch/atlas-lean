/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Capped-triangular front speed bounds

## i. Overview

For the capped triangular flux
`q(k) = min (v * k) (min (w * (kj - k)) Qmax)` with `v, w, kj > 0`
and `Qmax ≥ 0`, every secant slope between distinct densities in
`[0, kj]` lies between `-w` and `v`. The rising branch has slope
`v`, the falling branch slope `-w`, and the capacity plateau
slope `0`; pointwise minima cannot produce a steeper secant,
including secants crossing a corner or the plateau.

## ii. Key results

- `capped_triangular_secant_bounds`: the two-sided secant bound.

## iii. Table of contents

- A. Secant bounds

## iv. References

- Standard traffic-flow theory (triangular fundamental diagram
  with capacity cap).
-/

@[expose] public section

/-! ## A. Secant bounds -/

namespace FluidDynamics.Traffic

/-- For a three-way minimum with a shared last argument `c`, the difference
`min a (min b c) - min a' (min b' c)` is at most `max (a - a') (max (b - b') 0)`. -/
private lemma min_min_sub_min_min_le (a b a' b' c : ℝ) :
    min a (min b c) - min a' (min b' c) ≤ max (a - a') (max (b - b') 0) := by
  simpa only [max_neg_neg, neg_sub_neg, sub_self] using
    (max_sub_max_le_max (-a') (max (-b') (-c)) (-a) (max (-b) (-c))).trans
      (max_le_max le_rfl (max_sub_max_le_max (-b') (-c) (-b) (-c)))

/-- Capped-triangular front speed bounds. For the flux
`q(k) = min (v * k) (min (w * (kj - k)) Qmax)` with `v, w, kj > 0`
and `Qmax ≥ 0`, every secant slope between distinct densities in
`[0, kj]` lies between `-w` and `v`: the rising branch has slope
`v`, the falling branch slope `-w`, and the capacity plateau slope
`0`, and taking pointwise minima cannot produce a steeper secant,
including secants that cross a corner or the plateau. -/
theorem capped_triangular_secant_bounds {v w kj Qmax kL kR : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hkj : 0 < kj) (hQ : 0 ≤ Qmax)
    (hkL : kL ∈ Set.Icc 0 kj) (hkR : kR ∈ Set.Icc 0 kj)
    (hdist : kL ≠ kR) :
    -w ≤ (min (v * kR) (min (w * (kj - kR)) Qmax)
        - min (v * kL) (min (w * (kj - kL)) Qmax)) / (kR - kL)
      ∧ (min (v * kR) (min (w * (kj - kR)) Qmax)
        - min (v * kL) (min (w * (kj - kL)) Qmax)) / (kR - kL) ≤ v := by
  have hne : kR - kL ≠ 0 := sub_ne_zero.mpr (Ne.symm hdist)
  have _ : 0 < kj ∧ 0 ≤ Qmax ∧ kL ∈ Set.Icc 0 kj ∧ kR ∈ Set.Icc 0 kj :=
    ⟨hkj, hQ, hkL, hkR⟩
  have hRL := min_min_sub_min_min_le (v * kR) (w * (kj - kR)) (v * kL) (w * (kj - kL)) Qmax
  have hLR := min_min_sub_min_min_le (v * kL) (w * (kj - kL)) (v * kR) (w * (kj - kR)) Qmax
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- Case kR - kL < 0.
    have hvd : v * (kR - kL) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le hneg.le
    have hwd : w * (kR - kL) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le hneg.le
    constructor
    · rw [le_div_iff_of_neg hneg]
      refine hRL.trans (max_le ?_ (max_le ?_ ?_)) <;> grind
    · rw [div_le_iff_of_neg hneg]
      have hReverseBound :
          min (v * kL) (min (w * (kj - kL)) Qmax) - min (v * kR) (min (w * (kj - kR)) Qmax) ≤
            -(v * (kR - kL)) :=
        hLR.trans (max_le (by grind) (max_le (by grind) (by grind)))
      grind
  · -- Case 0 < kR - kL.
    have hvd : 0 ≤ v * (kR - kL) := mul_nonneg hv.le hpos.le
    have hwd : 0 ≤ w * (kR - kL) := mul_nonneg hw.le hpos.le
    constructor
    · rw [le_div_iff₀ hpos]
      have hReverseBound :
          min (v * kL) (min (w * (kj - kL)) Qmax) - min (v * kR) (min (w * (kj - kR)) Qmax) ≤
            w * (kR - kL) :=
        hLR.trans (max_le (by grind) (max_le (by grind) (by grind)))
      grind
    · rw [div_le_iff₀ hpos]
      refine hRL.trans (max_le ?_ (max_le ?_ ?_)) <;> grind

end FluidDynamics.Traffic
