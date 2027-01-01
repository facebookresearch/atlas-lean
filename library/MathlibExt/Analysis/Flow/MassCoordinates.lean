/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Changing from mass to frequency coordinates

The clock changes the independent variable, while the two mass factors in the transformed
flow are evaluated at different times. All order assertions are restricted to positive mass.
-/

@[expose] public section

open Set MeasureTheory

namespace MassCoordinates

/-- The signed clock from `c` to `x` is the interval integral of `1 / f`. Its use as a change
of time is restricted to intervals on which the real mass profile is continuous and positive.
Sources: Aïdékon, Hu and Shi, *The stochastic Jacobi flow*, arXiv:2306.12716v1, §3.1. -/
noncomputable def clock (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ r in c..x, (f r)⁻¹

/-- On a real interval `I` containing `c`, the clock from `c` is strictly increasing when `f`
is continuous and strictly positive on `I`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, §3.1; derived from the clock integral. -/
theorem strictMonoOn_clock {I : Set ℝ} (hI : OrdConnected I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (hp : ∀ x ∈ I, 0 < f x) : StrictMonoOn (clock f c) I := by
  have hi := hf.inv₀ fun x hx ↦ (hp x hx).ne'
  have sub {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : uIcc a b ⊆ I := hI.uIcc_subset ha hb
  intro x hx y hy hxy
  have hpos : 0 < ∫ r in x..y, (f r)⁻¹ := intervalIntegral.integral_pos hxy
    (hi.mono (hI.out hx hy)) (fun r hr ↦ (inv_pos.mpr (hp r (hI.out hx hy ⟨hr.1.le, hr.2⟩))).le)
    ⟨x, ⟨le_rfl, hxy.le⟩, inv_pos.mpr (hp x hx)⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hi.mono (sub hc hx)).intervalIntegrable) ((hi.mono (sub hx hy)).intervalIntegrable)
  exact (lt_add_of_pos_right _ hpos).trans_eq hadd

/-- Given an inverse time map `q`, a mass profile `f` and a family of mass maps `S`, the
frequency from `s` to `t` at level `v` is `S(q s,q t,v f(q s)) / f(q t)`. This formula
is total (division by zero gives zero); as a coordinate change it requires positive masses.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definition 3.3. -/
noncomputable def transform (S : ℝ → ℝ → ℝ → ℝ) (f q : ℝ → ℝ) (s t v : ℝ) : ℝ :=
  S (q s) (q t) (v * f (q s)) / f (q t)

/-- If the starting mass is nonnegative, the ending mass positive, and `S` sends the
starting mass interval into the ending one, the transformed map sends `[0,1]` into `[0,1]`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, remark after Definition 3.3. -/
theorem mapsTo_transform {S : ℝ → ℝ → ℝ → ℝ} {f q : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ f (q s)) (ht : 0 < f (q t))
    (hS : MapsTo (S (q s) (q t)) (Icc 0 (f (q s))) (Icc 0 (f (q t)))) :
    MapsTo (transform S f q s t) (Icc 0 1) (Icc 0 1) := by
  intro v hv
  have h := hS (show v * f (q s) ∈ Icc 0 (f (q s)) from
    ⟨mul_nonneg hv.1 hs, by simpa using mul_le_mul_of_nonneg_right hv.2 hs⟩)
  exact ⟨div_nonneg h.1 ht.le, (div_le_one ht).mpr h.2⟩

/-- For nonnegative starting mass and positive ending mass, order preservation by `S` on
the starting mass interval implies order preservation by the transformed map on `[0,1]`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definitions 3.3 and 4.2; derived here. -/
theorem monotoneOn_transform {S : ℝ → ℝ → ℝ → ℝ} {f q : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ f (q s)) (ht : 0 < f (q t)) (hS : MonotoneOn (S (q s) (q t)) (Icc 0 (f (q s)))) :
    MonotoneOn (transform S f q s t) (Icc 0 1) := by
  have hscale {v : ℝ} (hv : v ∈ Icc 0 1) : v * f (q s) ∈ Icc 0 (f (q s)) :=
    ⟨mul_nonneg hv.1 hs, by simpa using mul_le_mul_of_nonneg_right hv.2 hs⟩
  intro v hv w hw hvw
  exact div_le_div_of_nonneg_right (hS (hscale hv) (hscale hw)
    (mul_le_mul_of_nonneg_right hvw hs)) ht.le

/-- At positive mass, an initial mass map fixing `v f(q s)` fixes `v` in frequency coordinates.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definitions 3.2–3.3. -/
theorem transform_initial {S : ℝ → ℝ → ℝ → ℝ} {f q : ℝ → ℝ} {s v : ℝ} (hs : 0 < f (q s))
    (h : S (q s) (q s) (v * f (q s)) = v * f (q s)) : transform S f q s s v = v := by
  simp [transform, h, hs.ne']

/-- A mass line agrees with the total mass at the ending time if and only if its transformed
frequency is one, provided the ending mass is positive.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (4.10)–(4.11); derived here. -/
theorem transform_eq_one_iff {S : ℝ → ℝ → ℝ → ℝ} {f q : ℝ → ℝ} {s t v : ℝ}
    (ht : 0 < f (q t)) : transform S f q s t v = 1 ↔ S (q s) (q t) (v * f (q s)) = f (q t) := by
  simpa [transform] using (div_eq_iff ht.ne' (a := S (q s) (q t) (v * f (q s))) (c := 1))

end MassCoordinates
