/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Rail-limited feedback amplifier

## i. Overview

A memoryless finite-gain negative-feedback amplifier whose output is
limited to a closed rail interval `[vmin, vmax]`: the output `vo`
satisfies `vo = railClamp vmin vmax (A * (vi - beta * vo))` with
gain `A > 0` and feedback factor `beta > 0`. This is a fixed-point
problem, not a dynamic stability claim: the clamp makes the
right-hand side piecewise (lower rail, linear region, upper rail),
and existence and uniqueness come from the clamp geometry. When the
unclamped linear candidate `A * vi / (1 + A * beta)` lands inside
the rails, it is the fixed point; below the lower rail the fixed
point is `vmin`, and above the upper rail it is `vmax`.

## ii. Key results

- `railClamp_mem_Icc`: the clamp always lands in the closed rail
  interval, with closed endpoint conventions at both rails.
- `existsUnique_fixedPoint`: for `vmin < vmax` there is exactly one
  fixed point of the rail-limited map.
- `fixedPoint_eq_linearCandidate_iff`: a fixed point equals the
  linear candidate if and only if that candidate lies in the rails.
- `fixedPoint_eq_vmin_of_candidate_lt` and
  `fixedPoint_eq_vmax_of_vmax_lt_candidate`: in the two saturated
  regimes the fixed point is the corresponding rail.

## iii. Table of contents

- A. The rail clamp and the fixed point

## iv. References

- A. S. Sedra and K. C. Smith, *Microelectronic Circuits*, eighth
  edition, Oxford University Press, 2020: the finite-gain feedback
  amplifier equation `vo = A * (vi - beta * vo)` and its closed-form
  solution, here composed with an ideal output limiter.

## A. The rail clamp and the fixed point
-/

@[expose] public section

namespace PhyslibExt.Electronics.RailLimitedFeedback

/-- The memoryless rail clamp with the closed endpoint convention:
`max vmin (min vmax x)`. For `vmin ≤ vmax`, values at or below `vmin` give `vmin`,
values in the closed interval `[vmin, vmax]` are unchanged
(endpoints included), values at or above `vmax` give `vmax`; for
`vmin > vmax` every value gives `vmin`. -/
noncomputable def railClamp (vmin vmax x : ℝ) : ℝ :=
  max vmin (min vmax x)

/-- The rail-limited feedback map at input `vi`:
`F(vo) = clamp(vmin, vmax, A * (vi - beta * vo))`. A fixed point
`vo = F(vo)` is the amplifier's operating point; no dynamics are modeled. -/
noncomputable def railLimitedMap (A beta vmin vmax vi vo : ℝ) : ℝ :=
  railClamp vmin vmax (A * (vi - beta * vo))

/-- The linear (unclamped) candidate `A * vi / (1 + A * beta)`: under
`0 < A` and `0 < beta` it is the unique solution of the unclamped
equation `vo = A * (vi - beta * vo)` (it solves it by `linearCandidate_satisfies`, and the
equation is linear with coefficient `1 + A * beta ≠ 0`). As a bare definition it carries no such
claim for nonpositive gain or feedback; with `x / 0 = 0` it is `0` when `1 + A * beta = 0`. -/
noncomputable def linearCandidate (A beta vi : ℝ) : ℝ :=
  A * vi / (1 + A * beta)

/-- The loop denominator `1 + A * beta` is strictly positive for
finite positive gain and feedback. -/
lemma one_add_mul_pos (A beta : ℝ) (hA : 0 < A) (hbeta : 0 < beta) :
    0 < 1 + A * beta := by
  have h : 0 < A * beta := mul_pos hA hbeta
  linarith

/-- For `vmin ≤ vmax`, the clamp always lands in the closed rail interval. -/
lemma railClamp_mem_Icc (vmin vmax x : ℝ) (h : vmin ≤ vmax) :
    railClamp vmin vmax x ∈ Set.Icc vmin vmax := by
  refine Set.mem_Icc.mpr ⟨le_max_left _ _, ?_⟩
  exact max_le h (min_le_left _ _)

/-- Clamp, lower branch with closed endpoint: at or below the lower
rail the value is exactly `vmin`; in particular `x = vmin` is a
fixed value of the clamp, which the exactly-on-rail case needs. -/
lemma railClamp_eq_vmin_of_le (vmin vmax x : ℝ) (h : x ≤ vmin) :
    railClamp vmin vmax x = vmin := by
  unfold railClamp
  apply max_eq_left
  exact le_trans (min_le_right _ _) h

/-- Clamp, linear branch with closed endpoints: a value already in
`[vmin, vmax]`, endpoints included, is returned unchanged. -/
lemma railClamp_eq_self_of_mem (vmin vmax x : ℝ)
    (h : x ∈ Set.Icc vmin vmax) : railClamp vmin vmax x = x := by
  rw [Set.mem_Icc] at h
  unfold railClamp
  rw [min_eq_right h.2, max_eq_right h.1]

/-- Clamp, upper branch with closed endpoint: for `vmin ≤ vmax`, at or
above the upper rail the value is exactly `vmax`. -/
lemma railClamp_eq_vmax_of_le (vmin vmax x : ℝ) (h : vmin ≤ vmax)
    (hx : vmax ≤ x) : railClamp vmin vmax x = vmax := by
  unfold railClamp
  rw [min_eq_left hx, max_eq_right h]

/-- For `vmin ≤ vmax`, any fixed point of the rail-limited map lies in the closed rail
interval, because the clamp's range is that interval. -/
lemma fixedPoint_mem_Icc (A beta vmin vmax vi vo : ℝ)
    (hrail : vmin ≤ vmax)
    (hfix : vo = railLimitedMap A beta vmin vmax vi vo) :
    vo ∈ Set.Icc vmin vmax := by
  rw [hfix]
  unfold railLimitedMap
  exact railClamp_mem_Icc _ _ _ hrail

/-- For `0 < A` and `0 < beta`, the linear candidate `c` indeed solves the unclamped
equation `c = A * (vi - beta * c)`. -/
lemma linearCandidate_satisfies (A beta vi : ℝ) (hA : 0 < A)
    (hbeta : 0 < beta) :
    linearCandidate A beta vi
      = A * (vi - beta * linearCandidate A beta vi) := by
  unfold linearCandidate
  have hD : (1 + A * beta) ≠ 0 := ne_of_gt (one_add_mul_pos A beta hA hbeta)
  field_simp
  ring

-- Feedback identity: the amplified error at `vo` equals the candidate
-- plus the loop gain times the distance back to the candidate.
private lemma feedback_key (A beta vi vo : ℝ) (hA : 0 < A)
    (hbeta : 0 < beta) :
    A * (vi - beta * vo) = linearCandidate A beta vi
      + A * beta * (linearCandidate A beta vi - vo) := by
  unfold linearCandidate
  have hD : (1 + A * beta) ≠ 0 := ne_of_gt (one_add_mul_pos A beta hA hbeta)
  field_simp
  ring

-- The clamp is monotone in its input.
private lemma railClamp_mono (vmin vmax x y : ℝ) (h : x ≤ y) :
    railClamp vmin vmax x ≤ railClamp vmin vmax y := by
  unfold railClamp
  exact max_le_max le_rfl (min_le_min le_rfl h)

/-- For `0 < A`, `0 < beta` and `vmin ≤ vmax`, the linear candidate clamped to the rails is a
fixed point of the rail-limited map. The proof is a case analysis on whether the candidate lies
below, inside or above the closed rail interval. -/
private lemma railClamp_linearCandidate_fixed (A beta vmin vmax vi : ℝ) (hA : 0 < A)
    (hbeta : 0 < beta) (hrail : vmin ≤ vmax) :
    railClamp vmin vmax (linearCandidate A beta vi)
      = railLimitedMap A beta vmin vmax vi (railClamp vmin vmax (linearCandidate A beta vi)) := by
  have hk : 0 < A * beta := mul_pos hA hbeta
  unfold railLimitedMap
  rw [feedback_key A beta vi _ hA hbeta]
  by_cases hlow : linearCandidate A beta vi < vmin
  · rw [railClamp_eq_vmin_of_le vmin vmax _ hlow.le]
    have hneg : A * beta * (linearCandidate A beta vi - vmin) < 0 :=
      mul_neg_of_pos_of_neg hk (by linarith)
    exact (railClamp_eq_vmin_of_le vmin vmax _ (by linarith)).symm
  · by_cases hhigh : vmax < linearCandidate A beta vi
    · rw [railClamp_eq_vmax_of_le vmin vmax _ hrail hhigh.le]
      have hpos : 0 < A * beta * (linearCandidate A beta vi - vmax) :=
        mul_pos hk (by linarith)
      exact (railClamp_eq_vmax_of_le vmin vmax _ hrail (by linarith)).symm
    · have hmem : linearCandidate A beta vi ∈ Set.Icc vmin vmax :=
        Set.mem_Icc.mpr ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩
      rw [railClamp_eq_self_of_mem vmin vmax _ hmem, sub_self, mul_zero, add_zero]
      exact (railClamp_eq_self_of_mem vmin vmax _ hmem).symm

/-- Existence: for `0 < A`, `0 < beta` and `vmin < vmax`, the rail-limited map has at least one
fixed point, which lies in the rails. The proof is an explicit three-regime case analysis on
the position of the linear candidate relative to the rails, not a contraction argument. -/
lemma exists_fixedPoint (A beta vmin vmax vi : ℝ) (hA : 0 < A)
    (hbeta : 0 < beta) (hrail : vmin < vmax) :
    ∃ vo : ℝ, vo = railLimitedMap A beta vmin vmax vi vo :=
  ⟨railClamp vmin vmax (linearCandidate A beta vi),
    railClamp_linearCandidate_fixed A beta vmin vmax vi hA hbeta hrail.le⟩

/-- Uniqueness: for `0 < A`, `0 < beta`, and any real rails `vmin, vmax` (no `vmin < vmax`
premise is needed since `railClamp` is always monotone), the rail-limited map has at most
one fixed point, because `vo ↦ F(vo) - vo` is strictly decreasing (the clamped
amplified error is nonincreasing in `vo` while `-vo` is strictly
decreasing). The sign of the feedback matters: for `beta < 0` there can be several fixed
points (`A = 2`, `beta = -1`, `vi = 0` and rails `[-1, 1]` have both `0` and `1`). -/
lemma fixedPoint_unique (A beta vmin vmax vi : ℝ) (hA : 0 < A)
    (hbeta : 0 < beta) (vo vo' : ℝ)
    (h : vo = railLimitedMap A beta vmin vmax vi vo)
    (h' : vo' = railLimitedMap A beta vmin vmax vi vo') :
    vo = vo' := by
  have hF : Antitone (railLimitedMap A beta vmin vmax vi) := fun a b hab =>
    railClamp_mono vmin vmax _ _ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hab hbeta.le) vi) hA.le)
  have hsub : StrictAnti (fun x : ℝ => railLimitedMap A beta vmin vmax vi x - x) := by
    simp only [sub_eq_add_neg]
    exact hF.add_strictAnti (fun _ _ hab => neg_lt_neg hab)
  apply hsub.injective
  simp only [← h, ← h', sub_self]

/-- Headline existence-and-uniqueness: for `A, beta > 0` and
`vmin < vmax`, the map `vo = clamp(vmin, vmax, A * (vi - beta * vo))`
has exactly one fixed point. -/
lemma existsUnique_fixedPoint (A beta vmin vmax vi : ℝ) (hA : 0 < A)
    (hbeta : 0 < beta) (hrail : vmin < vmax) :
    ∃! vo : ℝ, vo = railLimitedMap A beta vmin vmax vi vo := by
  obtain ⟨vo, h⟩ := exists_fixedPoint A beta vmin vmax vi hA hbeta hrail
  exact ⟨vo, h, fun y hy => fixedPoint_unique A beta vmin vmax vi hA hbeta y vo hy h⟩

/-- Linear-region characterization, forward direction: for `0 < A`, `0 < beta` and
`vmin < vmax`, if the linear candidate lies in the closed rail interval (endpoints included,
the exactly-on-rail case), then it is a fixed point, hence by uniqueness
it is the fixed point. -/
lemma eq_linearCandidate_of_mem (A beta vmin vmax vi vo : ℝ)
    (hA : 0 < A) (hbeta : 0 < beta) (hrail : vmin < vmax)
    (hfix : vo = railLimitedMap A beta vmin vmax vi vo)
    (hmem : linearCandidate A beta vi ∈ Set.Icc vmin vmax) :
    vo = linearCandidate A beta vi := by
  rw [fixedPoint_unique A beta vmin vmax vi hA hbeta vo _ hfix
    (railClamp_linearCandidate_fixed A beta vmin vmax vi hA hbeta hrail.le)]
  exact railClamp_eq_self_of_mem vmin vmax _ hmem

/-- Linear-region characterization, reverse direction: for `vmin ≤ vmax`, if a fixed
point equals the linear candidate, then that candidate lies in the
closed rail interval (every fixed point lies in the rails). -/
lemma linearCandidate_mem_of_eq (A beta vmin vmax vi vo : ℝ)
    (hrail : vmin ≤ vmax)
    (hfix : vo = railLimitedMap A beta vmin vmax vi vo)
    (heq : vo = linearCandidate A beta vi) :
    linearCandidate A beta vi ∈ Set.Icc vmin vmax := by
  rw [← heq]
  exact fixedPoint_mem_Icc A beta vmin vmax vi vo hrail hfix

/-- The "equals the linear candidate iff" clause, packaged for
an arbitrary fixed point `vo`, for `0 < A`, `0 < beta` and `vmin < vmax`: `vo` is the linear
candidate exactly when the candidate lies in the closed rail interval. -/
lemma fixedPoint_eq_linearCandidate_iff (A beta vmin vmax vi vo : ℝ)
    (hA : 0 < A) (hbeta : 0 < beta) (hrail : vmin < vmax)
    (hfix : vo = railLimitedMap A beta vmin vmax vi vo) :
    vo = linearCandidate A beta vi
      ↔ linearCandidate A beta vi ∈ Set.Icc vmin vmax := by
  constructor
  · intro heq
    exact linearCandidate_mem_of_eq A beta vmin vmax vi vo (le_of_lt hrail) hfix heq
  · intro hmem
    exact eq_linearCandidate_of_mem A beta vmin vmax vi vo hA hbeta hrail hfix hmem

/-- Lower saturation: for `0 < A`, `0 < beta` and `vmin < vmax`, if the linear candidate is
strictly below the lower rail, the unique fixed point sits exactly on the lower rail. -/
lemma fixedPoint_eq_vmin_of_candidate_lt (A beta vmin vmax vi vo : ℝ)
    (hA : 0 < A) (hbeta : 0 < beta) (hrail : vmin < vmax)
    (hfix : vo = railLimitedMap A beta vmin vmax vi vo)
    (hlt : linearCandidate A beta vi < vmin) : vo = vmin := by
  rw [fixedPoint_unique A beta vmin vmax vi hA hbeta vo _ hfix
    (railClamp_linearCandidate_fixed A beta vmin vmax vi hA hbeta hrail.le)]
  exact railClamp_eq_vmin_of_le vmin vmax _ hlt.le

/-- Upper saturation: for `0 < A`, `0 < beta` and `vmin < vmax`, if the linear candidate is
strictly above the upper rail, the unique fixed point sits exactly on the upper rail. -/
lemma fixedPoint_eq_vmax_of_vmax_lt_candidate
    (A beta vmin vmax vi vo : ℝ) (hA : 0 < A) (hbeta : 0 < beta)
    (hrail : vmin < vmax)
    (hfix : vo = railLimitedMap A beta vmin vmax vi vo)
    (hlt : vmax < linearCandidate A beta vi) : vo = vmax := by
  rw [fixedPoint_unique A beta vmin vmax vi hA hbeta vo _ hfix
    (railClamp_linearCandidate_fixed A beta vmin vmax vi hA hbeta hrail.le)]
  exact railClamp_eq_vmax_of_le vmin vmax _ hrail.le hlt.le

end PhyslibExt.Electronics.RailLimitedFeedback
