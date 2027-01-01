/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The finite layer-cake argument for Følner sets

Removing the least weight from every point of a finite support separates a constant layer
from the remaining weight. The directed loss across each test map splits additively, so a
small total relative loss implies a nonempty finite set with small total relative exit count.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

variable {X I : Type*}

open Classical in
/-- The number of points of a finite set carried outside it by `f`. -/
@[expose] noncomputable def exits (f : X → X) (S : Finset X) : ℕ := (S.filter fun x => f x ∉ S).card

/-- Summed positive weight loss under `f` over the finite set `S`. -/
@[expose] def loss (f : X → X) (w : X → ℝ) (S : Finset X) : ℝ := ∑ x ∈ S, max (w x - w (f x)) 0

private theorem peel_loss (f : X → X) (S : Finset X) (w v : X → ℝ) (m : ℝ)
    (wout : ∀ x ∉ S, w x = 0) (vout : ∀ x ∉ S, v x = 0) (wpos : ∀ x, 0 ≤ w x)
    (vpos : ∀ x, 0 ≤ v x) (add : ∀ x ∈ S, w x = v x + m) :
    loss f w S = loss f v S + m * exits f S := by
  classical
  unfold loss exits
  rw [← Finset.sum_boole (R := ℝ), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : f x ∈ S
  · simp [h, add x hx, add (f x) h]
  · have hw : 0 ≤ v x + m := add x hx ▸ wpos x
    simp [h, wout _ h, vout _ h, add x hx, max_eq_left hw, max_eq_left (vpos x)]

private theorem layered_bound (F : I → X → X) (K : Finset I) (d : ℝ)
    (lower : ∀ A : Finset X, A.Nonempty → d * A.card ≤ ∑ g ∈ K, (exits (F g) A : ℝ))
    (S : Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (out : ∀ x ∉ S, w x = 0) :
    d * (∑ x ∈ S, w x) ≤ ∑ g ∈ K, loss (F g) w S := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [loss]
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image w hS
    let m := w x
    let v (y : X) := max (w y - m) 0
    have vpos (y : X) : 0 ≤ v y := le_max_right ..
    have vout (y : X) (hy : y ∉ S) : v y = 0 := by simp [v, out y hy, m, hw x]
    have zero : v x = 0 := by simp [v,m]
    have vout' (y : X) (hy : y ∉ S.erase x) : v y = 0 := by
      by_cases h : y = x
      · simpa [h] using zero
      · exact vout y (fun hs => hy (Finset.mem_erase.mpr ⟨h, hs⟩))
    have add (y : X) (hy : y ∈ S) : w y = v y + m := by
      change w y = max (w y - w x) 0 + w x
      rw [max_eq_left (sub_nonneg.mpr (hmin y hy)), sub_add_cancel]
    have step := ih (S.erase x) (S.erase_ssubset hx) v vpos vout'
    have mass : (∑ y ∈ S, w y) = (∑ y ∈ S.erase x, v y) + S.card * m := by
      rw [Finset.sum_congr rfl add, Finset.sum_add_distrib, ← S.sum_erase_add v hx]
      simp [zero]
    have peel (g : I) : loss (F g) w S = loss (F g) v (S.erase x) + m * exits (F g) S := by
      rw [peel_loss _ _ _ _ m out vout hw vpos add]
      congr 1
      unfold loss
      rw [← S.sum_erase_add _ hx, zero]
      simp [vpos]
    rw [mass, Finset.sum_congr rfl (fun g _ => peel g), Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [step, mul_le_mul_of_nonneg_left (lower S hS) (hw x), show w x = m from rfl]

/-- If a nonnegative weight supported on `S` has total directed loss strictly less than
`d` times its mass over the maps indexed by `K`, a nonempty finite set has total exit count
strictly less than `d` times its cardinality. -/
theorem exists_small_exits (F : I → X → X) (K : Finset I) (d : ℝ) (S : Finset X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (out : ∀ x ∉ S, w x = 0)
    (small : (∑ g ∈ K, loss (F g) w S) < d * (∑ x ∈ S, w x)) :
    ∃ A : Finset X, A.Nonempty ∧ (∑ g ∈ K, (exits (F g) A : ℝ)) < d * A.card := by
  by_contra! bad
  exact small.not_ge (layered_bound F K d bad S w hw out)

end MathlibExt.GroupTheory.JuschenkoMonod
