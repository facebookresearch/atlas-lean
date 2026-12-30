/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PetalCollision
public import MathlibExt.GraphTheory.RamseyInducedSizes.ExceptionalCounts
import MathlibExt.GraphTheory.RamseyInducedSizes.SignedSampling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Concentration of the degrees of petals in a sampled reservoir

The expected degree of a petal into a sample is the sampling fraction times its population
degree. Bounds on both tails are uniform over the petals, even when their neighborhoods overlap.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem degree_sum_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x D : Finset V) : (∑ v ∈ D, ((x.filter (G.Adj v)).card : ℝ)) = entries G.Adj x D := by
  rw [← Nat.cast_sum, entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) x D, entries_eq_sum]

/-- For `0 < m < U.card`, the fraction of `m`-samples whose degree from a fixed petal of size
at most `k > 0` differs from its mean by more than `64 k √m` is at most `1/64`. -/
public theorem petal_degree_tail {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U x : Finset V) {m k : ℕ} (hm : 0 < m) (hmn : m < U.card) (hk : 0 < k) (hx : x.card ≤ k) :
    let μ := (m : ℝ) / U.card * entries G.Adj x U
    (((U.powersetCard m).filter fun D =>
      64 * k * Real.sqrt m < |(entries G.Adj x D : ℝ) - μ|).card : ℝ) ≤
      (U.powersetCard m).card * (1 / 64) := by
  let w (v : V) : ℝ := (x.filter (G.Adj v)).card
  have hw (v : V) (_ : v ∈ U) : |w v| ≤ k := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((card_filter_le ..).trans hx)
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let j := min m (U.card - m)
  have hj : 0 < (j : ℝ) := Nat.cast_pos.mpr (lt_min hm (Nat.sub_pos_of_lt hmn))
  have htail := sample_abs_tail U w hm hmn hk0 (t := 64 * k * Real.sqrt m) (by positivity) hw
  dsimp only [w] at htail
  simp only [degree_sum_real] at htail
  dsimp only
  apply le_trans _ (htail.trans ?_)
  · apply Nat.cast_le.mpr (card_le_card ?_)
    exact fun D hD => mem_filter.mpr ⟨(mem_filter.mp hD).1, (mem_filter.mp hD).2.le⟩
  · have hden : 0 < 16 * (j : ℝ) * (k : ℝ)^2 := by positivity
    have hex : -(64 * k * Real.sqrt m) ^ 2 / (16 * (j : ℝ) * (k : ℝ)^2) ≤ -128 := by
      apply (div_le_iff₀ hden).mpr
      rw [mul_pow, Real.sq_sqrt hm0.le]
      have hle : (j : ℝ) ≤ m := Nat.cast_le.mpr (min_le_left ..)
      nlinarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (k : ℝ)),
        mul_nonneg hm0.le (sq_nonneg (k : ℝ))]
    have hbase : Real.exp (-128) ≤ 1 / 128 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      linarith only [Real.add_one_le_exp 128]
    have hprob := (Real.exp_le_exp.mpr hex).trans hbase
    nlinarith only [mul_le_mul_of_nonneg_left hprob
      (Nat.cast_nonneg (α := ℝ) (U.powersetCard m).card)]

/-- If all petals of `P` have the same population degree `d` and size at most `k > 0`, at most
`1/32` of the `m`-samples from `U` leave more than half the petals outside the window of radius
`64 k √m` about `(m/U.card)d`, for `0 < m < U.card`. -/
public theorem many_typical_petals {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (P : Finset (Finset V)) {d k m : ℕ} (hm : 0 < m) (hn : m < U.card)
    (hk : 0 < k) (hp : ∀ x ∈ P, x.card ≤ k ∧ entries G.Adj x U = d) :
    let μ := (m : ℝ) / U.card * d
    let bad (D : Finset V) (x : Finset V) := 64 * k * Real.sqrt m < |(entries G.Adj x D : ℝ) - μ|
    32 * (((U.powersetCard m).filter fun D => P.card / (2 : ℝ) < (P.filter (bad D)).card).card :
      ℝ) ≤ (U.powersetCard m).card := by
  intro μ bad
  have hb (x : Finset V) (hx : x ∈ P) :
      (((U.powersetCard m).filter (bad · x)).card : ℝ) ≤ (U.powersetCard m).card * (1 / 64) := by
    simpa only [bad, μ, (hp x hx).2] using petal_degree_tail G U x hm hn hk (hp x hx).1
  have h := count_many_flags (U.powersetCard m) P bad (h := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1/64) hb
  simp only [one_div_mul_eq_div] at h
  linarith only [h]

end MathlibExt.GraphTheory.RamseyInducedSizes
