/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.SquareTurns
import Mathlib.Tactic.Abel

/-!
# Cancellation of the signed link sums

For drawn tracks the common corner sign makes all interior circulations weakly of one
sign. With bend magnitudes at most two, zero frame values and zero circulations in the
outer ring of cells, telescoping forces every circulation to vanish.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Finset

namespace Mesh

variable {m : Mesh} {q : Link → ℤ}

/-- The sum of cell circulations vanishes for an assignment zero
on all four sides of the frame. -/
theorem curl_sum (he : ∀ x < m.w, q (east x 0) = 0 ∧ q (east x m.h) = 0)
    (hn : ∀ y < m.h, q (north 0 y) = 0 ∧ q (north m.w y) = 0) :
    ∑ x ∈ range m.w, ∑ y ∈ range m.h, curl q x y = 0 := by
  have h (x y) : curl q x y = (q (north (x+1) y) - q (north x y)) -
      (q (east x (y+1)) - q (east x y)) := by unfold curl; abel
  simp only [h]
  simp_rw [fun x => sum_sub_distrib (s := range m.h)
    (f := fun y => q (north (x+1) y) - q (north x y))
    (g := fun y => q (east x (y+1)) - q (east x y))]
  rw [sum_sub_distrib, sum_comm]
  have v : (∑ y ∈ range m.h, ∑ x ∈ range m.w, (q (north (x+1) y) - q (north x y))) = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨hl, hr⟩ := hn y (mem_range.mp hy)
    rw [sum_range_sub (fun x => q (north x y)), hl, hr, sub_zero]
  rw [v, zero_sub, neg_eq_zero]
  apply sum_eq_zero
  intro x hx
  obtain ⟨hb, ht⟩ := he x (mem_range.mp hx)
  rw [sum_range_sub (fun y => q (east x y)), hb, ht, sub_zero]

end Mesh

/-- A system of drawn tracks with bend sums bounded in magnitude by two
and zero frame values is balanced if every boundary cell has zero
circulation. The tracks need not bound the unbounded face along the frame. -/
theorem Tracks.balanced {m : Mesh} {q : Link → ℤ} (g : Tracks m q)
    (hs : ∀ e ∈ m.links, |q e| ≤ 2)
    (he : ∀ x < m.w, q (east x 0) = 0 ∧ q (east x m.h) = 0)
    (hn : ∀ y < m.h, q (north 0 y) = 0 ∧ q (north m.w y) = 0)
    (hb : ∀ x < m.w, ∀ y < m.h,
      x = 0 ∨ y = 0 ∨ x + 1 = m.w ∨ y + 1 = m.h → curl q x y = 0) :
    m.Balanced q := by
  let s : ℤ := if g.sense 1 1 = 1 then 1 else -1
  have h {x y : ℕ} (hx : x ∈ range m.w) (hy : y ∈ range m.h) : curl q x y * s ≤ 0 := by
    rw [mem_range] at hx hy
    by_cases hi : x = 0 ∨ y = 0 ∨ x + 1 = m.w ∨ y + 1 = m.h
    · rw [hb x hx y hy hi, zero_mul]
    have hw : x + 1 < m.w := by omega
    have hh : y + 1 < m.h := by omega
    have ho := g.orientation (by omega) hw (by omega) hh
    obtain ⟨ha, _, _, ht⟩ := g.turns (by omega) hw (by omega) hh
    unfold s
    split <;> simp only [mul_neg, mul_one] <;> omega
  have hz : (∑ x ∈ range m.w, ∑ y ∈ range m.h, curl q x y * s) = 0 := by
    simp_rw [← sum_mul]
    rw [Mesh.curl_sum he hn, zero_mul]
  refine ⟨hs, he, hn, fun x hx y hy => ?_⟩
  have hu := (sum_eq_zero_iff_of_nonpos (fun i hi => sum_nonpos fun j hj => h hi hj)).mp
    hz x (mem_range.mpr hx)
  have hv := (sum_eq_zero_iff_of_nonpos (fun j hj => h (mem_range.mpr hx) hj)).mp
    hu y (mem_range.mpr hy)
  exact (mul_eq_zero.mp hv).resolve_right (by unfold s; split <;> decide)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
