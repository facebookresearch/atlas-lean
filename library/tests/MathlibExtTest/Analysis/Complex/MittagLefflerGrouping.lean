/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.MittagLefflerGrouping

/-!
# Tests for simple principal parts that no grouping can sum

The normalization of the principal parts, the page's case (an enumeration of disjoint nonempty
blocks and a positive real point that is not an integer), the blocks `{j + 1}` at `x = 1/2`, and
the complex form.
-/

open Filter Function Topology
open MathlibExt.Analysis.Complex.MittagLefflerWanted
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

-- The principal part at `2` with coefficient `-2` is `z ↦ -2 / (z - 2)`; at `3` it is `-2`.
example (z : ℂ) :
    principalPart ((2 : ℕ) : ℂ) (Finsupp.single 0 (-((2 : ℕ) : ℂ))) z = -2 / (z - 2) := by
  rw [principalPart_single_zero_neg]
  norm_num

example : principalPart ((2 : ℕ) : ℂ) (Finsupp.single 0 (-((2 : ℕ) : ℂ))) 3 = -2 := by
  rw [principalPart_single_zero_neg]
  norm_num

-- The page's case: disjoint nonempty blocks covering the positive integers, enumerated once, and
-- a positive real `x` that is not an integer.
example {B : ℕ → Finset ℕ+} (hdisj : Pairwise (Disjoint on B)) (hne : ∀ j, (B j).Nonempty)
    (hcover : ∀ p : ℕ+, ∃ j, p ∈ B j) {x : ℝ} (_hx : 0 < x) (hxn : ∀ n : ℤ, x ≠ n) (a : ℝ) :
    ¬ OrderedHasSum (fun j => (∑ p ∈ B j,
      principalPart ((p : ℕ) : ℂ) (Finsupp.single 0 (-((p : ℕ) : ℂ))) x).re) a := by
  refine not_orderedHasSum_re_sum_principalPart ?_ (fun p => by simpa using hxn (p : ℕ)) a
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · exact Pairwise.range_pairwise fun i j hij => Finset.disjoint_coe.2 (hdisj hij)
  · intro p
    obtain ⟨j, hj⟩ := hcover p
    exact ⟨_, ⟨j, rfl⟩, hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨p, hp⟩ := hne j
    exact (Set.eq_empty_iff_forall_notMem.1 hj p) hp

-- Without grouping: the blocks `{j + 1}` at `x = 1/2`.
example (a : ℝ) : ¬ OrderedHasSum (fun j => (∑ p ∈ ({Nat.succPNat j} : Finset ℕ+),
    principalPart ((p : ℕ) : ℂ) (Finsupp.single 0 (-((p : ℕ) : ℂ))) ((1 / 2 : ℝ) : ℂ)).re) a := by
  refine not_orderedHasSum_re_sum_principalPart ?_ (fun p hp => ?_) a
  · refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
    · refine Pairwise.range_pairwise fun i j hij => ?_
      simpa [Function.onFun] using Nat.succPNat_injective.ne hij
    · exact fun p => ⟨_, ⟨p.natPred, rfl⟩, by simp⟩
    · rintro ⟨j, hj⟩
      simp at hj
  · have : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.one_le_cast.2 p.pos
    linarith

-- The complex partial sums converge to no complex number either.
example {B : ℕ → Finset ℕ+} (hB : Setoid.IsPartition (Set.range fun j => (B j : Set ℕ+)))
    {x : ℝ} (hx : ∀ p : ℕ+, x ≠ (p : ℕ)) (c : ℂ) :
    ¬ Tendsto (fun N => ∑ j ∈ Finset.range N, ∑ p ∈ B j,
      principalPart ((p : ℕ) : ℂ) (Finsupp.single 0 (-((p : ℕ) : ℂ))) x) atTop (𝓝 c) :=
  not_tendsto_sum_sum_principalPart hB hx c
