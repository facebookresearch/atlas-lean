/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Iterates of inflationary maps on finite partial orders reach fixed points

If `f` is an inflationary self-map (`x ≤ f x`) of a finite partial order, then for every `x₀`
some iterate `f^[n] x₀` is a fixed point of `f`: the iterates form an increasing sequence in a
finite set, so two of them coincide and the sequence is constant from there on.

## Main results

* `Function.exists_isFixedPt_iterate_of_le_self`
-/

@[expose] public section

namespace Function

/-- For an inflationary map `f` on a finite partial order and any `x₀`, some iterate `f^[n] x₀` is a
fixed point of `f`. -/
theorem exists_isFixedPt_iterate_of_le_self {L : Type*} [Finite L] [PartialOrder L]
    (f : L → L) (hf : ∀ x, x ≤ f x) (x₀ : L) :
    ∃ n : ℕ, f (f^[n] x₀) = f^[n] x₀ := by
  have mono : ∀ m n : ℕ, m ≤ n → f^[m] x₀ ≤ f^[n] x₀ := by
    intro m n hmn
    induction hmn with
    | refl => exact le_refl _
    | @step n hmn ih =>
      calc f^[m] x₀ ≤ f^[n] x₀ := ih
        _ ≤ f (f^[n] x₀) := hf _
        _ = f^[n + 1] x₀ := (Function.iterate_succ_apply' f n x₀).symm
  have ⟨m, n, hmn, heq⟩ : ∃ m n : ℕ, m < n ∧ f^[m] x₀ = f^[n] x₀ := by
    have h := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x₀)
    obtain ⟨a, b, hab, heq⟩ := h
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  have key : f^[m] x₀ = f^[m + 1] x₀ := by
    apply le_antisymm
    · exact mono m (m + 1) (Nat.le_succ m)
    · calc f^[m + 1] x₀ ≤ f^[n] x₀ := mono (m + 1) n (by omega)
        _ = f^[m] x₀ := heq.symm
  exact ⟨m, by rw [← Function.iterate_succ_apply' f m x₀, ← key]⟩

end Function
