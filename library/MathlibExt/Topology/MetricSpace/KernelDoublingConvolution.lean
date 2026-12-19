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
`∑ y ∈ s, F (dist x y) * F (dist y z) ≤ 2 * C * S * F (dist x z)`. For `C < 0` the doubling
condition forces `F r = 0` for every `r ≥ 0`, and both sides vanish. -/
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
  classical
  have hpoint :
      ∀ y : X,
        F (dist x y) * F (dist y z)
          ≤ (C * F (dist x z)) *
              (F (dist x y) + F (dist y z)) := by
    intro y
    have hxy0 : 0 ≤ F (dist x y) :=
      hF_nonneg (dist x y) dist_nonneg
    have hyz0 : 0 ≤ F (dist y z) :=
      hF_nonneg (dist y z) dist_nonneg
    have hhalf0 : 0 ≤ F (dist x z / 2) :=
      hF_nonneg (dist x z / 2)
        (div_nonneg dist_nonneg (by norm_num))
    have hsplit :
        dist x z / 2 ≤ dist x y ∨
          dist x z / 2 ≤ dist y z := by
      by_cases h : dist x z / 2 ≤ dist x y
      · exact Or.inl h
      · right
        have htri := dist_triangle x y z
        linarith
    have hfirst :
        F (dist x y) * F (dist y z)
          ≤ F (dist x z / 2) *
              (F (dist x y) + F (dist y z)) := by
      rcases hsplit with h | h
      · have hxy_half :
            F (dist x y) ≤ F (dist x z / 2) :=
          hF_antitone
            (div_nonneg dist_nonneg (by norm_num)) h
        calc
          F (dist x y) * F (dist y z)
              ≤ F (dist x z / 2) * F (dist y z) :=
            mul_le_mul_of_nonneg_right hxy_half hyz0
          _ ≤ F (dist x z / 2) *
                (F (dist x y) + F (dist y z)) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left hxy0) hhalf0
      · have hyz_half :
            F (dist y z) ≤ F (dist x z / 2) :=
          hF_antitone
            (div_nonneg dist_nonneg (by norm_num)) h
        calc
          F (dist x y) * F (dist y z)
              ≤ F (dist x y) * F (dist x z / 2) :=
            mul_le_mul_of_nonneg_left hyz_half hxy0
          _ = F (dist x z / 2) * F (dist x y) := by
            ring
          _ ≤ F (dist x z / 2) *
                (F (dist x y) + F (dist y z)) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right hyz0) hhalf0
    calc
      F (dist x y) * F (dist y z)
          ≤ F (dist x z / 2) *
              (F (dist x y) + F (dist y z)) := hfirst
      _ ≤ (C * F (dist x z)) *
              (F (dist x y) + F (dist y z)) :=
        mul_le_mul_of_nonneg_right
          (hF_half (dist x z) dist_nonneg)
          (add_nonneg hxy0 hyz0)
  have hz : s.sum (fun y => F (dist y z)) ≤ S := by
    calc
      s.sum (fun y => F (dist y z))
          = s.sum (fun y => F (dist z y)) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            exact congrArg F (dist_comm y z)
      _ ≤ S := h_mass z
  calc
    s.sum (fun y => F (dist x y) * F (dist y z))
        ≤ s.sum (fun y =>
            (C * F (dist x z)) *
              (F (dist x y) + F (dist y z))) :=
      Finset.sum_le_sum (fun y hy => hpoint y)
    _ = (C * F (dist x z)) *
          s.sum (fun y => F (dist x y) + F (dist y z)) := by
      rw [Finset.mul_sum]
    _ = (C * F (dist x z)) *
          (s.sum (fun y => F (dist x y)) +
            s.sum (fun y => F (dist y z))) := by
      rw [Finset.sum_add_distrib]
    _ ≤ (C * F (dist x z)) * (S + S) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (h_mass x) hz)
        ((hF_nonneg (dist x z / 2) (div_nonneg dist_nonneg (by norm_num))).trans
          (hF_half (dist x z) dist_nonneg))
    _ = 2 * C * S * F (dist x z) := by
      ring

end Finset
