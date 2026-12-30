/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Bounded radial modes in a sector

For a positive mode order, boundedness at the vertex excludes the negative power of the
radius. Boundedness at infinity excludes the positive power. The two conditions can be
imposed independently.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.Analysis.InnerProductSpace

/-- The radial part of a sector mode of order `ν` with real coefficients `A` and `B`.
At a positive radius `r` the two terms are the real powers $A r^\nu$ and $B r^{-\nu}$.

Source: [Victor Ivrii, *Partial Differential Equations* (§6.5.2, (6.5.13) and cases (a)–(b)
following (6.5.14), p. 233)][ivrii2021pde] (not read; unverified). -/
noncomputable def sectorRadialMode (ν A B r : ℝ) : ℝ :=
  A * r ^ ν + B * r ^ (-ν)

private theorem coeff_eq_zero_of_bounded {l : Filter ℝ} [l.NeBot] {ν A B C : ℝ}
    (hr : ∀ᶠ r in l, 0 < r) (hp : Tendsto (fun r : ℝ => r ^ ν) l (𝓝 0))
    (h : ∀ᶠ r in l, |sectorRadialMode ν A B r| ≤ C) : B = 0 := by
  have hb : IsBoundedUnder (· ≤ ·) l (norm ∘ sectorRadialMode ν A B) := by
    apply isBoundedUnder_of_eventually_le (a := C)
    simpa only [Function.comp_apply, Real.norm_eq_abs] using h
  have ht : Tendsto (fun r : ℝ => A * r ^ ν * r ^ ν + B) l (𝓝 B) := by
    simpa using ((hp.const_mul A).mul hp).add_const B
  refine tendsto_nhds_unique_of_eventuallyEq ht (isBoundedUnder_le_mul_tendsto_zero hb hp) ?_
  filter_upwards [hr] with r hpos
  rw [sectorRadialMode, add_mul, mul_assoc B, ← rpow_add hpos, neg_add_cancel, rpow_zero, mul_one]

/-- For a sector of opening angle $\alpha > 0$, a circular boundary of radius $a > 0$,
and a positive integer $n$, put $\nu = n\pi/\alpha$. Let $A,B$ be arbitrary reals.
If the radial mode $A r^\nu + B r^{-\nu}$ is bounded in absolute value on $(0,a)$,
then $B = 0$. If it is bounded in absolute value on $(a,\infty)$, then $A = 0$.

Source: [Victor Ivrii, *Partial Differential Equations* (§6.5.2, (6.5.13) and cases (a)–(b)
following (6.5.14), p. 233)][ivrii2021pde] (not read; unverified). -/
theorem bounded_end_selection_sectorRadialMode {α a : ℝ} (A B : ℝ) {n : ℕ}
    (hα : 0 < α) (ha : 0 < a) (hn : 0 < n) :
    let ν := (n : ℝ) * π / α
    ((∃ C : ℝ, ∀ r ∈ Ioo 0 a, |sectorRadialMode ν A B r| ≤ C) → B = 0) ∧
    ((∃ C : ℝ, ∀ r ∈ Ioi a, |sectorRadialMode ν A B r| ≤ C) → A = 0) := by
  intro ν
  have hν : 0 < ν := div_pos (mul_pos (Nat.cast_pos.mpr hn) pi_pos) hα
  constructor
  · rintro ⟨C, hC⟩
    have ht : Tendsto (fun r : ℝ => r ^ ν) (𝓝[>] 0) (𝓝 0) := by
      have hc := (continuousAt_rpow_const 0 ν (.inr hν.le)).continuousWithinAt (s := Ioi 0)
      simpa only [ContinuousWithinAt, zero_rpow hν.ne'] using hc
    refine coeff_eq_zero_of_bounded (l := 𝓝[>] 0) (A := A) (C := C)
      self_mem_nhdsWithin ht ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with r hr
    exact hC r hr
  · rintro ⟨C, hC⟩
    refine coeff_eq_zero_of_bounded (A := B) (C := C) (eventually_gt_atTop 0)
      (tendsto_rpow_neg_atTop hν) ?_
    filter_upwards [eventually_gt_atTop a] with r hr
    simpa only [sectorRadialMode, neg_neg, add_comm] using hC r hr

end MathlibExt.Analysis.InnerProductSpace
