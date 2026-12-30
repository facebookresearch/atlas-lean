/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Ratio limits from a bounded deviation

If `|g x| → ∞` along a filter (for instance `g x → ∞` or `g x → -∞`) and `f x` stays
within a bounded distance of `L g x`, then `f x / g x → L`. With `g x = x`, this is the usual
way to read off a linear growth rate `lim f x / x = L` from an estimate `|f x - L x| ≤ C`.

## Main results

* `MathlibExt.Asymptotics.tendsto_div_of_abs_sub_mul_le`: if `|g| → ∞` along `l` and
  `|f x - L g x| ≤ C` eventually along `l`, then `f x / g x → L` along `l`.

The proof reduces to Mathlib's `tendsto_bdd_div_atTop_nhds_zero`.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Asymptotics

/-- **Ratio limit from a bounded deviation.** Let `l` be a filter, `f g` real functions and
`L C` reals. If `|g x| → ∞` along `l` and `|f x - L g x| ≤ C` eventually along `l`, then
`f x / g x → L` along `l`. The case `g x → ∞` is the special case obtained by composing with
`tendsto_abs_atTop_atTop`; `g x → -∞` is covered as well.

Source: derived here. -/
theorem tendsto_div_of_abs_sub_mul_le {α : Type*} {l : Filter α} {f g : α → ℝ} {L C : ℝ}
    (hg : Tendsto (fun x => |g x|) l atTop) (h : ∀ᶠ x in l, |f x - L * g x| ≤ C) :
    Tendsto (fun x => f x / g x) l (𝓝 L) := by
  have h0 : Tendsto (fun x => (f x - L * g x) / |g x|) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C) (B := C)
      (h.mono fun _ hx => (abs_le.1 hx).1) (h.mono fun _ hx => (abs_le.1 hx).2) hg
  have h0' : Tendsto (fun x => (f x - L * g x) / g x) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h2 := h0.abs
    rw [abs_zero] at h2
    refine h2.congr fun x => ?_
    simp [Function.comp, abs_div, abs_abs]
  have h1 := h0'.add_const L
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with x hx
  have hx' : g x ≠ 0 := abs_pos.mp hx
  field_simp
  ring

end MathlibExt.Asymptotics
