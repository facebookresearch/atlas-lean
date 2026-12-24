/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ReluLinearRegions
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Tests for the upper bound on linear regions of deep ReLU networks

The bottleneck dimension and the bound on concrete widths, and the network on `ℝ` with one ReLU
neuron: its two open half-lines are linear regions, a smaller open half-line is not (it is not
maximal), the activation pattern is not constant on the whole line, and the bound `2` of
`relu_linear_regions_le` is attained.
-/

namespace CSLibExtTest.MachineLearning.ReluLinearRegions

open Cslib.MachineLearning.Backpropagation
open Cslib.MachineLearning.DepthSeparationPieces

/-- Widths `3, 5, 2, 4`, then `0`. -/
def widths3524 : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 2
  | 3 => 4
  | _ => 0

/-- The bottleneck dimension of layer `ℓ` is the least of the widths `d 0, …, d (ℓ - 1)`. -/
example : bottleneckDim widths3524 1 = 3 ∧ bottleneckDim widths3524 2 = 3 ∧
    bottleneckDim widths3524 3 = 2 ∧ bottleneckDim widths3524 4 = 2 := by
  decide

/-- At layer `0` the minimum is over no width, which is `0` by convention. -/
example : bottleneckDim widths3524 0 = 0 := by
  decide

/-- The bound for widths `3, 5, 2, 4` and three hidden layers is `26 * 4 * 11`: the second
factor is `∑_{j ≤ 3} C(2, j) = 4`, with `C(2, 3) = 0`. -/
example : ∏ ℓ ∈ Finset.Icc 1 3,
    ∑ j ∈ Finset.range (bottleneckDim widths3524 ℓ + 1), Nat.choose (widths3524 ℓ) j = 1144 := by
  decide

/-- Width `1` at every layer. -/
abbrev widths1 : ℕ → ℕ := fun _ => 1

/-- The network on `ℝ` whose every layer is the ReLU `t ↦ max(t, 0)`. -/
noncomputable def reluNet : Net widths1 :=
  ⟨fun _ x => WithLp.toLp 2 fun j => (x j)⁺⟩

/-- Every layer of `reluNet` is a ReLU layer, with weight `1` and bias `0`. -/
theorem isReluNetUpTo_reluNet (L : ℕ) : IsReluNetUpTo widths1 reluNet L := by
  intro k _
  refine ⟨fun _ _ => 1, fun _ => 0, fun x j => ?_⟩
  change (x j)⁺ = (∑ i : Fin 1, 1 * x i + 0)⁺
  rw [Fin.sum_univ_one, one_mul, add_zero, Subsingleton.elim j 0]

/-- The neuron of the hidden layer is active at `x` iff the coordinate of `x` is positive. -/
theorem active_iff (x : EuclideanSpace ℝ (Fin 1)) : 0 < reluNet.forward 1 x 0 ↔ 0 < x 0 :=
  posPart_pos_iff

/-- The input with coordinate `t`. -/
noncomputable def pt (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => t

/-- The coordinate of `pt t` is `t`. -/
theorem pt_apply (t : ℝ) (i : Fin 1) : pt t i = t := rfl

/-- The input `1` lies on the positive half-line. -/
theorem pt_one_mem : pt 1 ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} := by
  norm_num [pt_apply]

/-- The input `-1` lies on the negative half-line. -/
theorem pt_neg_one_mem : pt (-1) ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} := by
  norm_num [pt_apply]

/-- The coordinate is continuous. -/
theorem continuous_coord : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
  PiLp.continuous_apply _ _ 0

/-- The coordinate is a linear map. -/
theorem isLinearMap_coord : IsLinearMap ℝ fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- On a set of inputs that all agree with `x₀` on the neuron, the pattern is constant. -/
theorem actPatternConstOn_of_iff (S : Set (EuclideanSpace ℝ (Fin 1)))
    (x₀ : EuclideanSpace ℝ (Fin 1))
    (h : ∀ x ∈ S, (0 < reluNet.forward 1 x 0 ↔ 0 < reluNet.forward 1 x₀ 0)) :
    ActPatternConstOn widths1 reluNet 1 S := by
  intro x hx y hy k hk j
  obtain rfl : k = 0 := by omega
  rw [Subsingleton.elim j 0]
  exact (h x hx).trans (h y hy).symm

/-- The positive half-line is a linear region: the neuron is active exactly there. -/
theorem isLinearRegion_pos : IsLinearRegion widths1 reluNet 1 {x | 0 < x 0} := by
  refine ⟨isOpen_lt continuous_const continuous_coord,
    (convex_halfSpace_gt isLinearMap_coord 0).isConnected ⟨pt 1, pt_one_mem⟩,
    actPatternConstOn_of_iff _ (pt 1) fun x hx => ?_, fun T _ _ hST hT y hy => ?_⟩
  · exact iff_of_true ((active_iff x).mpr hx) ((active_iff _).mpr one_pos)
  · have h := hT y hy (pt 1) (hST pt_one_mem) 0 one_pos 0
    exact (active_iff y).mp (h.mpr ((active_iff _).mpr one_pos))

/-- The negative half-line is a linear region: the neuron is inactive there, and an open set
on which it stays inactive has no input with coordinate `0`. -/
theorem isLinearRegion_neg : IsLinearRegion widths1 reluNet 1 {x | x 0 < 0} := by
  have hneg : ¬ 0 < reluNet.forward 1 (pt (-1)) 0 :=
    fun h => absurd ((active_iff _).mp h) (by norm_num [pt_apply])
  refine ⟨isOpen_lt continuous_coord continuous_const,
    (convex_halfSpace_lt isLinearMap_coord 0).isConnected ⟨pt (-1), pt_neg_one_mem⟩,
    actPatternConstOn_of_iff _ (pt (-1)) fun x hx => ?_, fun T hTo _ hST hT y hy => ?_⟩
  · exact iff_of_false (fun h => absurd ((active_iff x).mp h) (not_lt.mpr hx.le)) hneg
  · have hle : (fun x : EuclideanSpace ℝ (Fin 1) => x 0) '' T ⊆ Set.Iic 0 := by
      rintro _ ⟨z, hz, rfl⟩
      exact not_lt.mp fun h => hneg ((hT z hz (pt (-1)) (hST pt_neg_one_mem) 0 one_pos 0).mp
        ((active_iff z).mpr h))
    have hint := interior_maximal hle (PiLp.isOpenMap_apply _ _ 0 T hTo)
    rw [interior_Iic] at hint
    exact hint ⟨y, hy, rfl⟩

/-- A smaller open half-line is not a linear region: it is not maximal. -/
example : ¬ IsLinearRegion widths1 reluNet 1 {x | 1 < x 0} := by
  intro h
  have hsub := h.2.2.2 _ isLinearRegion_pos.1 isLinearRegion_pos.2.1
    (fun x (hx : 1 < x 0) => one_pos.trans hx) isLinearRegion_pos.2.2.1
  exact lt_irrefl (1 : ℝ) (hsub pt_one_mem)

/-- The activation pattern is not constant on the whole line: the neuron is active at `1` and
inactive at `0`. -/
example : ¬ ActPatternConstOn widths1 reluNet 1 Set.univ := by
  intro h
  have h₁ := h (pt 1) trivial (pt 0) trivial 0 one_pos 0
  rw [active_iff, active_iff] at h₁
  exact lt_irrefl (0 : ℝ) (h₁.mp one_pos)

/-- `relu_linear_regions_le` bounds the regions of `reluNet` with one hidden layer by
`∑_{j ≤ 1} C(1, j) = 2`, and the two half-lines attain the bound. -/
example : {S | IsLinearRegion widths1 reluNet 1 S}.ncard = 2 := by
  obtain ⟨⟨hfin, hle⟩, -, -⟩ := relu_linear_regions_le widths1 reluNet 1 le_rfl le_rfl
    (fun _ _ => le_rfl) (isReluNetUpTo_reluNet 1)
  have hbound : ∏ ℓ ∈ Finset.Icc 1 1,
      ∑ j ∈ Finset.range (bottleneckDim widths1 ℓ + 1), Nat.choose (widths1 ℓ) j = 2 := by
    decide
  have hne : ({x | 0 < x 0} : Set (EuclideanSpace ℝ (Fin 1))) ≠ {x | x 0 < 0} := by
    intro h
    have h1 := pt_one_mem
    rw [h] at h1
    norm_num [pt_apply] at h1
  have htwo : ({{x | 0 < x 0}, {x | x 0 < 0}} : Set (Set (EuclideanSpace ℝ (Fin 1)))).ncard = 2 :=
    Set.ncard_pair hne
  have hsub : ({{x | 0 < x 0}, {x | x 0 < 0}} : Set (Set (EuclideanSpace ℝ (Fin 1)))) ⊆
      {S | IsLinearRegion widths1 reluNet 1 S} := by
    rintro S (rfl | rfl)
    · exact isLinearRegion_pos
    · exact isLinearRegion_neg
  exact le_antisymm (hbound ▸ hle) (htwo ▸ Set.ncard_le_ncard hsub hfin)

end CSLibExtTest.MachineLearning.ReluLinearRegions
