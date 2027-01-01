/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting exceptional outcomes

Uniform counts suffice for Markov's inequality and for bounding the number of indices violating
one of several requirements. No independence between the requirements is necessary.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- If each index in `I` is bad on at most `p * S.card` outcomes, the sum over all outcomes of
the number of bad indices is at most `S.card * (p * I.card)`. -/
public theorem sum_flag_count_le {Ω ι : Type*} (S : Finset Ω) (I : Finset ι) (bad : Ω → ι → Prop)
    [DecidableRel bad] {p : ℝ} (h : ∀ i ∈ I, ((S.filter (bad · i)).card : ℝ) ≤ S.card * p) :
    (∑ x ∈ S, ((I.filter (bad x)).card : ℝ)) ≤ S.card * (p * I.card) := by
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow bad (s := S) (t := I)
  calc
    _ = ∑ i ∈ I, ((S.filter (bad · i)).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _i ∈ I, (S.card : ℝ) * p := sum_le_sum h
    _ = _ := by simp; ring

/-- Finite Markov bound on an unnormalized nonnegative real statistic. -/
public theorem count_large_mul_le {Ω : Type*} (S : Finset Ω) (a : Ω → ℝ)
    (ha : ∀ x ∈ S, 0 ≤ a x) (r : ℝ) :
    ((S.filter fun x => r < a x).card : ℝ) * r ≤ ∑ x ∈ S, a x := by
  let B := S.filter fun x => r < a x
  calc
    _ = ∑ _x ∈ B, r := by simp [B]
    _ ≤ ∑ x ∈ B, a x := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ha x hx

/-- If every index is bad with fraction at most `p ≥ 0`, the number of outcomes with more than
`h * I.card` indices bad, multiplied by `h`, is at most `S.card * p`. -/
public theorem count_many_flags {Ω ι : Type*} (S : Finset Ω) (I : Finset ι) (bad : Ω → ι → Prop)
    [DecidableRel bad] {p h : ℝ} (hp : 0 ≤ p)
    (hbad : ∀ i ∈ I, ((S.filter (bad · i)).card : ℝ) ≤ S.card * p) :
    ((S.filter fun x => h * I.card < ((I.filter (bad x)).card : ℝ)).card : ℝ) * h ≤ S.card * p := by
  obtain rfl | hi := I.eq_empty_or_nonempty
  · simp [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) hp]
  have hI : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have hsum := sum_flag_count_le S I bad hbad
  have hc := count_large_mul_le S (fun x => ((I.filter (bad x)).card : ℝ))
    (fun x _ => Nat.cast_nonneg _) (h * I.card)
  apply le_of_mul_le_mul_right (a := (I.card : ℝ)) _ hI
  linarith only [hc, hsum]

end MathlibExt.GraphTheory.RamseyInducedSizes
