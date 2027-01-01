/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Displacement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summation by parts on a Cayley graph

For a nonempty finite inverse-closed step set `S`, summation by parts pairs a real function `f`
with a test function `h` supported on a finite set `C`. The finite set of starting vertices `B`
must contain `C` and all its `S`-neighbors. Counting directed edges gives the factor `2 * |S|`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] {S B C : Finset G} {f h : G → ℝ}

/-- Sum of squared differences from vertices in `B` along the steps in `S`. -/
noncomputable def energy (S B : Finset G) (f : G → ℝ) : ℝ :=
  ∑ x ∈ B, ∑ s ∈ S, (f x - f (x * s)) ^ 2

/-- **Nonnegative energy.** The sum of squared differences of a real function along steps in `S`
from vertices in `B` is nonnegative. -/
theorem energy_nonneg (S B : Finset G) (f : G → ℝ) : 0 ≤ energy S B f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Enlarging the domain.** For fixed steps `S` and function `f`, the energy over starting
vertices in `C` is at most that over `B` whenever `C ⊆ B`. -/
theorem energy_mono (S : Finset G) (h : C ⊆ B) (f : G → ℝ) : energy S C f ≤ energy S B f :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma reversal (hs : ∀ s ∈ S, s⁻¹ ∈ S) (hc : ∀ x ∉ C, h x = 0)
    (hb : ∀ x ∈ C, ∀ s ∈ S, x * s ∈ B) :
    (∑ x ∈ B, ∑ s ∈ S, (f (x * s) - f x) * h (x * s)) =
      ∑ x ∈ C, ∑ s ∈ S, (f x - f (x * s)) * h x := by
  rw [sum_comm, sum_comm (s := C)]
  refine sum_bij' (fun s _ ↦ s⁻¹) (fun s _ ↦ s⁻¹) hs hs (by simp) (by simp) ?_
  intro s hs'
  have he := sum_shift_support (f := fun x ↦ (f x - f (x * s⁻¹)) * h x)
    (A := C) (fun x hx ↦ by simp [hc x hx]) s (B := B)
    (fun x hx ↦ hb x hx _ (hs s hs'))
  simpa using he

/-- Let `S` be finite, nonempty, and inverse-closed. Let `h` vanish outside a finite set `C`,
and suppose the finite set `B` contains `C` and every `x * s` with `x ∈ C` and `s ∈ S`. For any
`f`, the sum of `(f x - f (x * s)) * (h x - h (x * s))` over `x ∈ B` and `s ∈ S` equals
`2 * |S|` times the sum of `(f x - avg S f x) * h x` over `x ∈ C`. -/
theorem edge_identity (hs : ∀ s ∈ S, s⁻¹ ∈ S) (hp : 0 < S.card) (hc : ∀ x ∉ C, h x = 0)
    (hcb : C ⊆ B) (hb : ∀ x ∈ C, ∀ s ∈ S, x * s ∈ B) (f : G → ℝ) :
    (∑ x ∈ B, ∑ s ∈ S, (f x - f (x * s)) * (h x - h (x * s))) =
      2 * S.card * ∑ x ∈ C, (f x - avg S f x) * h x := by
  have hu : (∑ x ∈ B, ∑ s ∈ S, (f x - f (x * s)) * h x) =
      ∑ x ∈ C, ∑ s ∈ S, (f x - f (x * s)) * h x := by
    exact (sum_subset hcb fun x _ hx ↦ by simp [hc x hx]).symm
  have he (x s : G) : (f x - f (x * s)) * (h x - h (x * s)) =
      (f x - f (x * s)) * h x + (f (x * s) - f x) * h (x * s) := by ring
  simp_rw [he, sum_add_distrib]
  rw [hu, reversal hs hc hb, ← two_mul, mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, avg]
  field_simp

/-- Let `S` be finite, nonempty, and inverse-closed. Let `h` vanish outside a finite set `C`,
and suppose the finite set `B` contains `C` and every `x * s` with `x ∈ C` and `s ∈ S`. For any
`f`, multiply the sum of `(f x - avg S f x) * h x` over `x ∈ C` by `2 * |S|`. The square of the
result is at most `energy S B f * energy S B h`. -/
theorem pairing_sq_le (hs : ∀ s ∈ S, s⁻¹ ∈ S) (hp : 0 < S.card) (hc : ∀ x ∉ C, h x = 0)
    (hcb : C ⊆ B) (hb : ∀ x ∈ C, ∀ s ∈ S, x * s ∈ B) (f : G → ℝ) :
    (2 * S.card * ∑ x ∈ C, (f x - avg S f x) * h x) ^ 2 ≤ energy S B f * energy S B h := by
  rw [← edge_identity hs hp hc hcb hb]
  simpa only [sum_product, energy] using sum_mul_sq_le_sq_mul_sq (B ×ˢ S)
    (fun p ↦ f p.1 - f (p.1*p.2)) (fun p ↦ h p.1 - h (p.1*p.2))

end MathlibExt.GraphTheory.CayleyReturn
