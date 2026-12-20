/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Group

/-!
# Fixed-point counts of conjugation-invariant sets along orbits

If a finite set `S` of group elements is closed under conjugation, then the number of elements of
`S` fixing a point `x` depends only on the orbit of `x`: conjugation by `g` maps the elements of `S`
fixing `x` bijectively onto those fixing `g • x`.

## Main results

* `MulAction.card_filter_smul_eq_self_eq_of_smul_eq`: the count is constant along orbits.
-/

@[expose] public section

open Finset

namespace MulAction

/-- If `S` is closed under conjugation and `g • x = y`, then `S` has as many elements fixing `x` as
elements fixing `y`. -/
theorem card_filter_smul_eq_self_eq_of_smul_eq {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq X] (S : Finset G) (hS : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) {x y : X} {g : G}
    (hg : g • x = y) :
    #{s ∈ S | s • x = x} = #{s ∈ S | s • y = y} := by
  apply Finset.card_bij (fun s _ => g * s * g⁻¹)
  · intro s hs
    simp only [Finset.mem_filter] at hs ⊢
    refine ⟨hS g s hs.1, ?_⟩
    have h1 : s • x = x := hs.2
    change (g * s * g⁻¹) • y = y
    rw [← hg, mul_assoc, mul_smul, mul_smul, inv_smul_smul, h1, hg]
  · intro s₁ hs₁ s₂ hs₂ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro s hs
    simp only [Finset.mem_filter] at hs ⊢
    refine ⟨g⁻¹ * s * g, ?_, ?_⟩
    · constructor
      · have h := hS g⁻¹ s hs.1
        rwa [inv_inv] at h
      · have h1 : s • y = y := hs.2
        change (g⁻¹ * s * g) • x = x
        rw [mul_assoc, mul_smul, mul_smul, hg, h1, ← hg, inv_smul_smul]
    · group

end MulAction
