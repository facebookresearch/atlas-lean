/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPoint

/-!
# Weissinger's fixed-point theorem

Summability gives a fixed point via the null-iterate theorem. Bounds on successive
steps of each orbit then control the distance to its limit.
-/

namespace MathlibExt.Analysis.ODE

open Filter Topology
open MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPointWanted

/-- **Weissinger's fixed-point theorem.** Let `X` be a vector space over a normed field,
complete for the metric induced by the normed-space core `core`. Let `K` map a nonempty
closed subset `C` of `X` into itself. Suppose that for each `n ≥ 1`, the iterate `K^[n]`
is Lipschitz with nonnegative constant `q n`, and that the real sequence `q` is summable.
The value of `q 0` is arbitrary.

There is a unique fixed point `p` in `C`. For every `x` in `C` and `n ≥ 1`, the distance
from `K^[n] x` to `p` is at most the sum of the constants from index `n` onward times
the distance from `K x` to `x`. -/
public theorem weissinger {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    (core : NormedSpace.Core 𝕜 X) :
    letI := NormedAddCommGroup.ofCore core
    ∀ [CompleteSpace X] (C : Set X), IsClosed C → C.Nonempty →
    ∀ (K : C → C) (q : ℕ → ℝ), (∀ n, 0 < n → 0 ≤ q n) → Summable q →
    (∀ n : ℕ, 0 < n → ∀ x y, ‖(K^[n] x : C).val - (K^[n] y : C).val‖ ≤ q n * ‖x.val - y.val‖) →
    ∃ p, K p = p ∧ (∀ z, K z = z → z = p) ∧
      ∀ x n, 0 < n →
        ‖(K^[n] x : C).val - p.val‖ ≤ (∑' k : ℕ, q (n + k)) * ‖(K x).val - x.val‖ := by
  let := NormedAddCommGroup.ofCore core
  intro _ C hC hne K q hq hsum hLip
  let : Nonempty C := hne.to_subtype
  -- The zeroth iterate is the identity. Give it bound one for the step estimate.
  let a := fun n => if n = 0 then 1 else q n
  have ha : Summable a := hsum.congr_atTop <|
    (eventually_gt_atTop 0).mono fun n hn => (ite_eq_right hn.ne').symm
  have hnonneg (n : ℕ) : 0 ≤ a n := by
    cases n with
    | zero => exact zero_le_one
    | succ n => exact hq _ (Nat.succ_pos n)
  have bound (n : ℕ) (x y : C) : dist (K^[n] x) (K^[n] y) ≤ a n * dist x y := by
    cases n with
    | zero => simp [a]
    | succ n =>
      simpa only [Subtype.dist_eq, dist_eq_norm, a, Nat.succ_ne_zero, ↓reduceIte]
        using hLip _ (Nat.succ_pos n) x y
  obtain ⟨p, hp⟩ := exists_fixedPoint_of_iterate_lipschitz_tendsto_zero C K a hnonneg
    (fun n => bound n) ha.tendsto_atTop_zero
  have orbit (x : C) : Tendsto (fun n => K^[n] x) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (g := fun n => a n * dist x p) ?_ ?_
    · intro n
      simpa only [Function.iterate_fixed hp] using bound n x p
    · simpa using ha.tendsto_atTop_zero.mul_const (dist x p)
  refine ⟨p, hp, ?_, ?_⟩
  · intro z hz
    have hz' : Tendsto (fun _ : ℕ => z) atTop (𝓝 p) := by
      simpa only [Function.iterate_fixed hz] using orbit z
    exact tendsto_nhds_unique tendsto_const_nhds hz'
  · intro x n hn
    have step (j : ℕ) : dist (K^[j] x) (K^[j.succ] x) ≤ a j * dist (K x) x := by
      rw [Function.iterate_succ_apply, dist_comm]
      exact bound j (K x) x
    have ht := dist_le_tsum_of_dist_le_of_tendsto _ step (ha.mul_right _) (orbit x) n
    rw [tsum_mul_right] at ht
    have tail (j : ℕ) : a (n + j) = q (n + j) := ite_eq_right (by omega)
    simpa only [tail, Subtype.dist_eq, dist_eq_norm] using ht

end MathlibExt.Analysis.ODE
