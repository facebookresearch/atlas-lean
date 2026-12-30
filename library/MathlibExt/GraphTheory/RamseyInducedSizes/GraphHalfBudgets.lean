/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.InnerEvents
import Mathlib.Tactic.Linarith

/-!
# Moment and support budgets for a graph half exposure

The first exposure bounds centred degrees of individual petals. Summing these bounds on a
switching union costs a factor of its number of petals, but this is at most the square root of
the deletion size. The deterministic offsets cost only square-root scale in the separation test.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem scaled_square {m : ℕ} {s k A b B x : ℝ} (hbound : k ^ 2 + A ^ 2 ≤ b * B ^ 2)
    (hx : |x| ≤ s * (A * Real.sqrt m)) :
    m * (s * k) ^ 2 + x ^ 2 ≤ b * (B * (s * Real.sqrt m)) ^ 2 := by
  have hz := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs, mul_pow, mul_pow, hz] at h
  rw [mul_pow, mul_pow, mul_pow, hz]
  nlinarith only [h, mul_le_mul_of_nonneg_right hbound
    (mul_nonneg (sq_nonneg s) (Nat.cast_nonneg m))]

variable {n k d e m : ℕ} {F : InnerFrame n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {δ g μ w : ℝ} {c : InnerConstants k δ g}
  (hp : WalkProfile F G k d e μ w (Real.sqrt m) c.u c.A)

include hp

/-- The balance second-moment budget for every switching family and every final candidate.
It suffices that the number of switches be at most `√m`. -/
public theorem graph_balance_budgets (hs : (F.s : ℝ) ≤ Real.sqrt m) :
    (∀ i ≤ F.s, m * ((F.s : ℝ) * k) ^ 2 + (-(F.s * μ) +
      (∑ v ∈ F.R, multiDegree G (F.V i) v) / 2) ^ 2 ≤ c.h / 32 * (c.B₁ * m) ^ 2) ∧
    (∀ x ∈ F.Y, m * (k : ℝ) ^ 2 + (-μ + (∑ v ∈ F.R, multiDegree G x v) / 2) ^ 2 ≤
      (1 / 2) / 32 * (c.B₂ * Real.sqrt m) ^ 2) := by
  obtain ⟨_,hA,_,hh,_,_,hB,_,_⟩ := c.positive
  constructor
  · intro i hi
    have h := scaled_square c.balance.1 (hp.union_mean hi).1
    rw [sum_multiDegree, add_comm (-(F.s * μ)), ← sub_eq_add_neg]
    apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hB.le
    simpa only [← sq, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)] using
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (m : ℝ))
  · intro x hx
    have h := (hp.petal x (mem_union_right _ hx)).2.2.2.2
    rw [sum_multiDegree, add_comm (-μ), ← sub_eq_add_neg]
    simpa only [one_mul] using scaled_square (s := (1 : ℝ)) (by linarith only [c.balance.2] :
      (k : ℝ)^2 + c.A^2 ≤ (1/2)/32*c.B₂^2) (by simpa only [one_mul] using h)

/-- Linear separation on the sampled reservoir covers the offsets in the candidate collision
bound whenever `8u √m ≤ v m`. -/
public theorem graph_collision_budget (hlarge : 8 * c.u * Real.sqrt m ≤ c.v * m)
    (hsep : (F.Y : Set (Finset (Fin n))).Pairwise
      (fun x y => δ * m ≤ (disagreements G F.R x y).card)) {i : ℕ} (hi : i ≤ F.s)
    {x y : Finset (Fin n)} (hx : x ∈ F.Y) (hy : y ∈ F.Y) (hxy : x ≠ y) :
    let a := petalOffset G F.W F.U (F.V i)
    c.v * m + 2 * (|a x - a y| : ℤ) ≤ (min m (disagreements G F.R x y).card : ℕ) := by
  intro a
  have hC := F.state_card_le hi (fun p h => (hp.petal p h).1)
  have hxw := abs_le.mp (hp.offset_window (mem_union_right _ hx) hC)
  have hyw := abs_le.mp (hp.offset_window (mem_union_right _ hy) hC)
  have hdiff : |(a x : ℝ) - a y| ≤ 4 * c.u * Real.sqrt m := by
    apply abs_le.mpr
    constructor <;> dsimp only [a] <;> linarith only [hxw.1,hxw.2,hyw.1,hyw.2]
  rw [Int.cast_abs, Int.cast_sub, Nat.cast_min]
  apply le_min
  · linarith only [hdiff,hlarge,mul_le_mul_of_nonneg_right c.support.1 (Nat.cast_nonneg (α := ℝ) m)]
  · linarith only [hdiff,hlarge,mul_le_mul_of_nonneg_right c.support.2 (Nat.cast_nonneg (α := ℝ) m),
      hsep hx hy hxy]

end MathlibExt.GraphTheory.RamseyInducedSizes
