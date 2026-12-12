/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum

/-!
# Consecutive square-weighted zero sums modulo even powers of two

Corollary 14 reduces the bound to unit-square weights modulo four. There the ordinary consecutive
zero-sum theorem supplies a block, and the weight one is a unit square at every index.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Theorem 15.
-/

namespace MetaMathlibExt

/-- **Consecutive square-weighted constant of an even power of two is at most four.** For every
even natural number $r \ne 0$, the consecutive $S(2^r)$-weighted zero-sum constant satisfies
$C_{S(2^r)} \le 4$, where $S(2^r)$ is the set of nonzero squares of $\mathbb{Z}/2^r\mathbb{Z}$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 15. -/
public theorem weightedConsecutiveConstant_squareSet_twoPower_le_four (r : ℕ)
    (hr0 : r ≠ 0) (hrEven : Even r) :
    weightedConsecutiveConstant (2 ^ r) (squareSet (2 ^ r)) ≤ 4 := by
  apply (squareSet_constants_le_unitSquares_modSquare 2 r (by decide) hr0 hrEven).2.trans
  change sInf (weightedConsecutiveDefiningSet 4 (unitSquareSet 4)) ≤ 4
  apply Nat.sInf_le
  refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, ?_⟩
  intro S
  have h := (consecutive_constant_eq_card (ZMod 4)).1
  rw [ZMod.card] at h
  obtain ⟨s, t, hst, a, ha, hz⟩ := h.2 S
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨s, t, hst, fun _ => 1, ?_, ?_⟩
  · intro _ _
    exact mem_unitSquareSet_iff.mpr ⟨1, isUnit_one, by simp⟩
  · calc
      ∑ i ∈ Finset.Icc s t, (1 : ZMod 4) * S i = ∑ i ∈ Finset.Icc s t, a i • S i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hai : a i = 1 := Set.mem_singleton_iff.mp (ha i hi)
        simp [hai]
      _ = 0 := hz

end MetaMathlibExt
