/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Convolution bound for doubling radial kernels on finite sets

Let `F : ℝ → ℝ` be nonnegative and antitone on `[0, ∞)` with the doubling bound
`F (r / 2) ≤ C F r`, and let `s` be a finite set of points in a pseudometric space with uniformly
bounded mass `∑_{y ∈ s} F (d(x, y)) ≤ S`. Then
`∑_{y ∈ s} F (d(x, y)) F (d(y, z)) ≤ 2 C S F (d(x, z))`, since every `y` is at distance at least
`d(x, z) / 2` from `x` or from `z`.

## Main results

* `Finset.sum_mul_le_of_doubling_kernel`
-/

@[expose] public section

namespace Finset

/-- **Convolution bound for a doubling kernel.** Let `X` be a pseudometric space, `s` a finite
subset of `X` and `x, z ∈ X`. Let `F : ℝ → ℝ` be nonnegative and antitone on nonnegative radii,
and let `C, S` be real numbers (no sign assumption on `C`) such that `F (r / 2) ≤ C * F r` for
every `r ≥ 0` and `∑ y ∈ s, F (dist u y) ≤ S` for every `u ∈ X`. Then
`∑ y ∈ s, F (dist x y) * F (dist y z) ≤ 2 * C * S * F (dist x z)`. -/
theorem sum_mul_le_of_doubling_kernel
    {X : Type*} [PseudoMetricSpace X]
    (s : Finset X) (F : ℝ → ℝ) (C S : ℝ)
    (hF_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ F r)
    (hF_antitone :
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → F b ≤ F a)
    (hF_half : ∀ r : ℝ, 0 ≤ r → F (r / 2) ≤ C * F r)
    (h_mass : ∀ x : X, s.sum (fun y => F (dist x y)) ≤ S)
    (x z : X) :
    s.sum (fun y => F (dist x y) * F (dist y z))
      ≤ 2 * C * S * F (dist x z) := by
  have hhalf : 0 ≤ dist x z / 2 := div_nonneg dist_nonneg zero_le_two
  have hdbl := hF_half (dist x z) dist_nonneg
  have hcoeff : 0 ≤ C * F (dist x z) := (hF_nonneg _ hhalf).trans hdbl
  calc
    s.sum (fun y => F (dist x y) * F (dist y z))
        ≤ C * F (dist x z) * s.sum (fun y => F (dist x y) + F (dist z y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hfar := le_or_le_of_add_le_add
        ((add_halves (dist x z)).le.trans (dist_triangle_right x z y))
      have hmin : min (F (dist x y)) (F (dist z y)) ≤ F (dist x z / 2) :=
        min_le_iff.mpr (hfar.imp (hF_antitone hhalf) (hF_antitone hhalf))
      have hxy := hF_nonneg (dist x y) dist_nonneg
      have hzy := hF_nonneg (dist z y) dist_nonneg
      rw [dist_comm y z, ← min_mul_max]
      exact mul_le_mul (hmin.trans hdbl) (max_le_add_of_nonneg hxy hzy)
        (le_max_of_le_left hxy) hcoeff
    _ ≤ C * F (dist x z) * (S + S) := by
      rw [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (h_mass x) (h_mass z)) hcoeff
    _ = 2 * C * S * F (dist x z) := by ring

end Finset
