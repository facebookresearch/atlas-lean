/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.TwoReactionDynamicACR
import Mathlib.Tactic.NormNum

/-! Exact regressions for two-reaction concentration robustness and tangency. -/

namespace DomainsTest.Biology.Dynamics.TwoReactionACR

open Domains.Biology.Dynamics.TwoReactionACR

private noncomputable def first : Reaction := ⟨(1 / 2, 1), (5 / 2, 0), by norm_num, by norm_num⟩
private noncomputable def second : Reaction :=
  ⟨(3 / 2, 1), (1 / 2, 3 / 2), by norm_num, by norm_num⟩

-- The exponents need not be natural numbers. The nonunit vector multiplier
-- and a negative exponent difference give X*=4, not 1/4 and not 2.
private theorem static_four : StaticAt first second 2 1 .X 4 := by
  apply (staticAt_iff (by norm_num) (by norm_num) (by norm_num [vector, second]) .X 4).mpr
  refine ⟨by norm_num [coordinate, difference, first, second],
    by norm_num [coordinate, other, difference, first, second], 2, by norm_num, ?_, ?_⟩
  · norm_num [OppositeAt, vector, first, second]
  · norm_num [coordinate, difference, first, second, Real.rpow_neg_one]

example : StrongStaticAt first second 2 1 .X 4 ∧ ∀ a, ¬ StaticAt first second 2 1 .Y a := by
  exact ⟨(strongStaticAt_iff (by norm_num) (by norm_num) (by norm_num [vector, second]) .X 4).mpr
    static_four, fun _ => not_staticAt_other (by norm_num) (by norm_num) static_four⟩

private def swap (r : Reaction) : Reaction :=
  ⟨r.src.swap, r.dst.swap, ⟨r.src_nonneg.2, r.src_nonneg.1⟩,
    ⟨r.dst_nonneg.2, r.dst_nonneg.1⟩⟩

-- The robust species changes under the coordinate swap, not the value.
example : StaticAt (swap first) (swap second) 2 1 .Y 4 := by
  apply (staticAt_iff (by norm_num) (by norm_num) (by norm_num [vector, swap, second]) .Y 4).mpr
  refine ⟨by norm_num [coordinate, difference, swap, first, second],
    by norm_num [coordinate, other, difference, swap, first, second], 2, by norm_num, ?_, ?_⟩
  · norm_num [OppositeAt, vector, swap, first, second]
  · norm_num [coordinate, difference, swap, first, second, Real.rpow_neg_one]

private def inc : Reaction := ⟨(1, 0), (2, 0), by norm_num, by norm_num⟩
private def decXY : Reaction := ⟨(2, 1), (1, 1), by norm_num, by norm_num⟩

-- A genuine two-coordinate binomial gives a hyperbola, not a coordinate line.
example : Steady inc decXY 1 1 (1 / 2, 2) ∧ Steady inc decXY 1 1 (2, 1 / 2) ∧
    ∀ i a, ¬ StaticAt inc decXY 1 1 i a := by
  have hv : vector decXY ≠ (0, 0) := by norm_num [vector, decXY]
  have hop : OppositeAt inc decXY 1 := by norm_num [OppositeAt, vector, inc, decXY]
  refine ⟨(steady_iff_binomial one_pos one_pos hv hop (by constructor <;> norm_num)).mpr ?_,
    (steady_iff_binomial one_pos one_pos hv hop (by constructor <;> norm_num)).mpr ?_, ?_⟩
  · norm_num [monomial, difference, inc, decXY, Real.rpow_neg_one]
  · norm_num [monomial, difference, inc, decXY, Real.rpow_neg_one]
  · intro i a h
    have ho := ((staticAt_iff one_pos one_pos hv i a).mp h).2.1
    cases i <;> norm_num [coordinate, other, difference, inc, decXY] at ho

private def same1 : Reaction := ⟨(1, 1), (2, 1), by norm_num, by norm_num⟩
private def same2 : Reaction := ⟨(1, 1), (0, 1), by norm_num, by norm_num⟩

-- Coincident sources with matched rates give every positive equilibrium;
-- an unmatched rate does not give a vacuous robustness result.
example : (∀ x, Steady same1 same2 3 3 x ↔ Positive x) ∧
    (∀ x, ¬ Steady same1 same2 3 2 x) ∧ ∀ i a, ¬ StaticAt same1 same2 3 3 i a := by
  have hv : vector same2 ≠ (0, 0) := by norm_num [vector, same2]
  have hop : OppositeAt same1 same2 1 := by norm_num [OppositeAt, vector, same1, same2]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨And.left, fun hx => (steady_iff_binomial (by norm_num) one_pos hv hop hx).mpr (by
      norm_num [monomial, difference, same1, same2])⟩
  · intro x h
    have he := (steady_iff_binomial (by norm_num) one_pos hv hop h.1).mp h
    norm_num [monomial, difference, same1, same2] at he
  · intro i a h
    have hi := ((staticAt_iff (by norm_num) (by norm_num) hv i a).mp h).1
    cases i <;> norm_num [coordinate, difference, same1, same2] at hi

private def stopped : Reaction := ⟨(1, 1), (1, 1), by norm_num, by norm_num⟩

example : (∀ x, ¬ Steady stopped inc 1 1 x) ∧ Steady stopped stopped 1 3 (2, 3) ∧
    ∀ i a, ¬ StaticAt stopped stopped 1 3 i a := by
  have hz : vector stopped = (0, 0) := by norm_num [vector, stopped]
  exact ⟨not_steady_of_one_zero one_pos one_pos hz (by norm_num [vector, inc]),
    (steady_iff_of_zero_vectors hz hz 1 3 (2, 3)).mpr (by constructor <;> norm_num),
    not_staticAt_of_zero_vectors hz hz 1 3⟩

private def incAgain : Reaction := ⟨(2, 0), (3, 0), by norm_num, by norm_num⟩

-- Parallel is not antiparallel. Axis-parallel sources alone do not give an
-- invariant line (the missing premise of the printed summary Theorem 5.1).
example : RankOne inc incAgain ∧ (∀ x, ¬ Steady inc incAgain 1 1 x) ∧
    ¬ (∃! a, TangentLine inc incAgain 1 1 .X a) := by
  have hi : vector incAgain ≠ (0, 0) := by norm_num [vector, incAgain]
  refine ⟨⟨by norm_num [vector, inc], hi, by norm_num [determinant, vector, inc, incAgain]⟩, ?_, ?_⟩
  · intro x h
    obtain ⟨m, hm, h, _⟩ := ((exists_steady_iff one_pos one_pos hi).mp ⟨x, h⟩)
    have he := h.1
    norm_num [vector, inc, incAgain] at he
    linarith
  · intro h
    have hs := ((unique_tangentLine_iff one_pos one_pos .X).mp h).2.2
    norm_num [coordinate, vector, inc, incAgain] at hs

private def toX : Reaction := ⟨(0, 1), (1, 0), by norm_num, by norm_num⟩
private def toY : Reaction := ⟨(1, 1), (0, 3), by norm_num, by norm_num⟩

private theorem tangent_three : TangentLine toX toY 6 2 .X 3 := by
  refine ⟨by norm_num, ?_⟩
  intro x _ hx
  change x.1 = 3 at hx
  norm_num [coordinate, field, monomial, vector, toX, toY, hx]
  ring

-- Independent vectors: the line X=3 is invariant, but its point (3,2) has
-- positive Y drift. The corrected slope sum is +1; reversing it fails.
example : (∀ x, ¬ Steady toX toY 6 2 x) ∧ TangentLine toX toY 6 2 .X 3 ∧
    field toX toY 6 2 (3, 2) = (0, 12) ∧
    slopeTerm .X toX toY + slopeTerm .X toY toX = 1 := by
  refine ⟨not_steady_of_independent (by norm_num) (by norm_num)
    (by norm_num [determinant, vector, toX, toY]), tangent_three, ?_, ?_⟩
  · norm_num [field, monomial, vector, toX, toY]
  · norm_num [slopeTerm, slope, coordinate, other, difference, vector, toX, toY]

-- Apply the invariant-line criterion in the existence direction. Its
-- uniqueness identifies the resulting witness with the explicit line X=3.
example (a : ℝ) : TangentLine toX toY 6 2 .X a ↔ a = 3 := by
  obtain ⟨b, _, hb⟩ := (unique_tangentLine_iff (r := toX) (s := toY)
    (k := 6) (l := 2) (by norm_num) (by norm_num) .X).mpr (by
      norm_num [coordinate, other, difference, vector, toX, toY])
  exact ⟨fun ha => (hb a ha).trans (hb 3 tangent_three).symm,
    fun ha => ha.symm ▸ tangent_three⟩

-- At the tangent line, the rescaled transverse drift is +6, not −6 as
-- given by the sign printed in Eq. (4.3).
example :
    (6 * coordinate .Y (vector toX) + 6 * coordinate .Y (vector toY)) -
      slope .X toY * (6 * coordinate .X (vector toX) + 6 * coordinate .X (vector toY)) = 6 := by
  have h := transverse_drift (r := toX) (s := toY) .X 6 6
    (by norm_num [coordinate, vector, toX]) (by norm_num [coordinate, vector, toY])
  refine h.trans ?_
  norm_num [slope, coordinate, other, vector, toX, toY]

end DomainsTest.Biology.Dynamics.TwoReactionACR
