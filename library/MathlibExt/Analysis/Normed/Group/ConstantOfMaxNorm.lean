/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# A maximum principle forcing constant functions

Let `S` be a set of functions `I → E` into a normed group that contains the constants and is closed under
subtraction. If every `f ∈ S` attains its maximal norm at a fixed point `c`, then every `f ∈ S` is
constant.

## Main declarations

* `eq_apply_of_forall_norm_le_norm_apply`
-/

@[expose] public section

/-- In a normed additive commutative group, if `S` contains the constant functions, is closed under
subtraction, and every `f ∈ S` has `‖f t‖ ≤ ‖f c‖`, then every `f ∈ S` is constant:
`f t = f c`. -/
theorem eq_apply_of_forall_norm_le_norm_apply {I : Type*} {E : Type*} [NormedAddCommGroup E]
    (c : I) (S : Set (I → E))
    (hR : ∀ f ∈ S, ∀ t : I, ‖f t‖ ≤ ‖f c‖)
    (hK : ∀ u : E, (fun _ : I => u) ∈ S)
    (hSub : ∀ f ∈ S, ∀ g ∈ S, (f - g) ∈ S) :
    ∀ f ∈ S, ∀ t : I, f t = f c := by
  intro f hf t
  have hdiff : (f - fun _ : I => f c) ∈ S := hSub f hf _ (hK (f c))
  have hbound := hR _ hdiff t
  simp only [Pi.sub_apply] at hbound
  have hzero : ‖f c - f c‖ = (0 : ℝ) := by simp
  rw [hzero] at hbound
  have hle := norm_nonneg (f t - f c)
  have heq : ‖f t - f c‖ = 0 := le_antisymm hbound hle
  exact sub_eq_zero.mp (norm_eq_zero.mp heq)
