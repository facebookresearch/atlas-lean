/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Sums over tuples with product weights

For a finite set `T`, weights `π : T → ℝ` and `n : ℕ`, the sum over all tuples `y : Fin n → T`
weighted by `∏ k, π (y k)` is the mean over `n` independent draws from `π` when `π` is a law. A
function of the tuple that depends on the draw `i` only through a factor whose `π`-mean is `0`
has weighted sum `0` (`MetaMathlibExt.sum_prod_mul_eq_zero_of_sum_mul_eq_zero`); the proof splits
the sum at the coordinate `i` with `Fin.insertNthEquiv`.
-/

@[expose] public section

open Finset

namespace MetaMathlibExt

/-- **A factor of mean zero in one coordinate.** Let $T$ be a finite set, $\pi : T \to \mathbb{R}$,
$n \in \mathbb{N}$, $i < n$, and $G : T \times T^n \to \mathbb{R}$ with
$\sum_{u \in T} \pi(u) G(u, z) = 0$ for every $z \in T^n$, such that $G(u, y)$ depends on $y$ only
through the coordinates $y_k$ with $k \ne i$. Then
$$\sum_{y \in T^n} \Bigl(\prod_{k < n} \pi(y_k)\Bigr) G(y_i, y) = 0.$$ -/
theorem sum_prod_mul_eq_zero_of_sum_mul_eq_zero {T : Type*} [Fintype T] (π : T → ℝ) {n : ℕ}
    (i : Fin n) (G : T → (Fin n → T) → ℝ) (hG : ∀ z, ∑ u, π u * G u z = 0)
    (hind : ∀ u y z, (∀ k, k ≠ i → y k = z k) → G u y = G u z) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * G (y i) y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [← (Fin.insertNthEquiv (fun _ ↦ T) i).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  have hprod : ∀ (u : T) (y : Fin m → T),
      ∏ k, π (Fin.insertNth (α := fun _ ↦ T) i u y k) = π u * ∏ k, π (y k) :=
    fun u y ↦ by rw [Fin.prod_univ_succAbove _ i]; simp
  simp only [hprod]
  rcases isEmpty_or_nonempty T with hT | ⟨⟨w⟩⟩
  · simp
  have hrw : ∀ (u : T) (y : Fin m → T), G u (Fin.insertNth (α := fun _ ↦ T) i u y) =
      G u (Fin.insertNth (α := fun _ ↦ T) i w y) :=
    fun u y ↦ hind u _ _ fun k hk ↦ by
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      simp
  simp only [hrw]
  rw [sum_comm]
  refine sum_eq_zero fun y _ ↦ ?_
  have := hG (Fin.insertNth (α := fun _ ↦ T) i w y)
  calc ∑ u, π u * (∏ k, π (y k)) * G u (Fin.insertNth (α := fun _ ↦ T) i w y)
      = (∏ k, π (y k)) * ∑ u, π u * G u (Fin.insertNth (α := fun _ ↦ T) i w y) := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [this, mul_zero]

end MetaMathlibExt
