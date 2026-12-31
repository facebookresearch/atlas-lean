/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import MathlibExt.Probability.RandomWalkTailMeasurability
public import MathlibExt.Probability.TimeSeries.ReflectedWalk
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Running and all-time maxima of a walk

The finite computation uses the prefix maximum of a list in its original order.
The all-time supremum uses the partial sums of the same increments. The link between
the two is pathwise, so it needs no assumption on the law of the increments.
-/

open Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.ReflectedWalk

open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

variable {Ω : Type*}

/-- **Running maximum of a real walk.** Fix an outcome `ω` and real increments `X i ω`,
with index zero denoting the first increment. The maximum through time `n` includes the
initial sum zero and the sums of the first `k` increments for `1 ≤ k ≤ n`.
A deterministic walk can use `Ω = Unit`.

Source: [O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions
via Lindley-type recursions* (§1, p. 318, before (2))][boxma2023lindley]. -/
@[expose] public noncomputable def runningMax (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  prefixMax ((List.range n).map fun i => X i ω)

/-- **All-time supremum of a real walk.** For a fixed outcome `ω`, take the supremum
of the partial sums of `X i ω` over all natural times, including the empty sum at time zero.
The first increment is `X 0 ω`. Since zero is included, replacing negative sums by zero
preserves the supremum. The value may be infinite or finite and unattained.

Source: [O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions
via Lindley-type recursions* (§3, p. 322, Remark 4, before (22))][boxma2023lindley].
Here the supremum includes time zero explicitly, following the finite maxima. -/
@[expose] public noncomputable def allTimeSup (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (randomWalkPartialSum X k ω)

/-- **Attainment of the running maximum.** Fix a path of real increments `X i ω`
starting at index zero. Among the sums of the first `k` increments for `0 ≤ k ≤ n`,
the greatest is the prefix maximum computed from the list of the first `n` increments.

Source: [O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions
via Lindley-type recursions* (§1, p. 318, before (2))][boxma2023lindley] gives the
finite maximum. The identification with the list computation is proved here. -/
public theorem isGreatest_runningMax (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    IsGreatest ((fun k => randomWalkPartialSum X k ω) '' Set.Iic n) (runningMax X n ω) := by
  let xs := (List.range n).map fun i => X i ω
  have hsum (k : ℕ) (hk : k ≤ n) : (xs.take k).sum = randomWalkPartialSum X k ω := by
    dsimp only [xs, randomWalkPartialSum]
    rw [← List.map_take, List.take_range, min_eq_left hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  constructor
  · obtain ⟨s, hs, hmax⟩ := exists_prefix_sum_eq_prefixMax xs
    have hk : s.length ≤ n := by
      simpa only [xs, List.length_map, List.length_range] using hs.length_le
    refine ⟨s.length, hk, (hsum s.length hk).symm.trans ?_⟩
    rw [← List.prefix_iff_eq_take.mp hs]
    exact hmax
  · rintro _ ⟨k, hk, rfl⟩
    exact (hsum k hk).symm.le.trans (sum_le_prefixMax_of_prefix (List.take_prefix k xs))

/-- **Pathwise limit of running maxima.** For any real increments `X i ω` indexed from
zero and any fixed outcome `ω`, the maxima through time `n`, including the empty sum,
converge in the extended nonnegative reals to the supremum over all times. This includes
walks unbounded above.

Source: [O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions
via Lindley-type recursions* (§3, p. 322, Remark 4, before (22))][boxma2023lindley]
uses the increasing maxima in a distributional argument. The pathwise limit is proved here. -/
public theorem tendsto_runningMax (X : ℕ → Ω → ℝ) (ω : Ω) :
    Tendsto (fun n => ENNReal.ofReal (runningMax X n ω)) atTop (𝓝 (allTimeSup X ω)) := by
  have hmax (n : ℕ) := isGreatest_runningMax X n ω
  have hm : Monotone fun n => runningMax X n ω := by
    intro m n hmn
    obtain ⟨k, hk, heq⟩ := (hmax m).1
    exact (hmax n).2 ⟨k, (show k ≤ m from hk).trans hmn, heq⟩
  have hs : (⨆ n, ENNReal.ofReal (runningMax X n ω)) = allTimeSup X ω := by
    unfold allTimeSup
    apply le_antisymm
    · refine iSup_le fun n => ?_
      obtain ⟨k, _, heq⟩ := (hmax n).1
      rw [← heq]
      exact le_iSup (fun i => ENNReal.ofReal (randomWalkPartialSum X i ω)) k
    · refine iSup_mono fun n => ?_
      exact ENNReal.ofReal_le_ofReal ((hmax n).2 ⟨n, Set.self_mem_Iic, rfl⟩)
  rw [← hs]
  exact tendsto_atTop_iSup (ENNReal.ofReal_mono.comp hm)

end ProbabilityTheory.ReflectedWalk
