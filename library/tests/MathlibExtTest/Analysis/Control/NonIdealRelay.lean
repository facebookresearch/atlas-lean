/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.NonIdealRelay

/-!
# Tests for the non-ideal relay

Thresholds `α = 1 < β = 3`. The examples unfold `IsOn` directly, except the last four, which
apply the main theorems:

* an input reaching `β` for the first time at the current time switches the relay on (the upper
  threshold is inclusive and the switching time may be the current time);
* an input that reached `β` and has fallen exactly to `α` switches the relay off (the lower
  threshold is strict);
* a relay started on stays on while the input stays strictly between the thresholds, and a relay
  started off stays off there;
* a relay started on is off once the input has touched `α`, even if the input later rises
  between the thresholds;
* an input that was at `β` only before time `0` does not switch on a relay started off, and a
  relay switched on and then off by the input stays off when the input rises back between the
  thresholds;
* the main theorems applied to a constant input and to a continuous input.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExtTest.Analysis.Control.NonIdealRelay

open MathlibExt.Analysis.Control.NonIdealRelay

/-- An input `s + 1` that reaches `β = 3` only at time `2` switches the relay on at time `2`, via
the switching time `t₁ = 2` itself. -/
example : IsOn 1 3 false (fun s => s + 1) 2 :=
  Or.inl ⟨2, ⟨by norm_num, le_rfl⟩, by norm_num, fun τ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩

/-- Before time `2` the input `s + 1` stays below `β = 3`, so the relay started off is still off
at time `1`. -/
example : ¬ IsOn 1 3 false (fun s => s + 1) 1 := by
  rintro (⟨t₁, ht₁, hβ, -⟩ | ⟨hr, -⟩)
  · have := ht₁.2
    simp only at hβ
    linarith
  · exact Bool.false_ne_true hr

/-- The input `3 - s` starts at `β = 3` and falls to `α = 1` at time `2`: the relay is off at
time `2`, because the lower threshold is strict. -/
example : ¬ IsOn 1 3 false (fun s => 3 - s) 2 := by
  rintro (⟨t₁, ht₁, hβ, hα⟩ | ⟨hr, -⟩)
  · simp only at hβ
    have h0 : t₁ < 2 := by linarith [ht₁.1]
    have := hα 2 ⟨h0, le_rfl⟩
    norm_num at this
  · exact Bool.false_ne_true hr

/-- The same input is still on at time `1`, where it equals `2 ∈ (α, β)`. -/
example : IsOn 1 3 false (fun s => 3 - s) 1 :=
  Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, by norm_num, fun τ hτ => by
    simp only
    linarith [hτ.2]⟩

/-- A relay started on stays on while a constant input `2` stays between the thresholds. -/
example : IsOn 1 3 true (fun _ => 2) 5 :=
  Or.inr ⟨rfl, fun _ _ => by norm_num⟩

/-- A relay started off stays off while a constant input `2` stays between the thresholds. -/
example : ¬ IsOn 1 3 false (fun _ => 2) 5 := by
  rintro (⟨t₁, -, hβ, -⟩ | ⟨hr, -⟩)
  · norm_num at hβ
  · exact Bool.false_ne_true hr

/-- A relay started on is off at time `0` when the input is exactly `α = 1` there. -/
example : ¬ IsOn 1 3 true (fun _ => 1) 0 := by
  rintro (⟨t₁, -, hβ, -⟩ | ⟨-, hα⟩)
  · norm_num at hβ
  · exact lt_irrefl _ (hα 0 ⟨le_rfl, le_rfl⟩)

/-- A relay started on that sees the input `1 + s` touch `α = 1` at time `0` is off at time `1`,
although the input is then `2 ∈ (α, β)`. -/
example : ¬ IsOn 1 3 true (fun s => 1 + s) 1 := by
  rintro (⟨t₁, ht₁, hβ, -⟩ | ⟨-, hα⟩)
  · simp only at hβ
    linarith [ht₁.2]
  · have := hα 0 ⟨le_rfl, zero_le_one⟩
    norm_num at this

/-- An input `2 - s` that was at `β = 3` only at the negative time `-1` leaves the relay started
off still off at time `0`: switching times are taken in `[0, t]`. -/
example : ¬ IsOn 1 3 false (fun s => 2 - s) 0 := by
  rintro (⟨t₁, ht₁, hβ, -⟩ | ⟨hr, -⟩)
  · obtain rfl : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
    norm_num at hβ
  · exact Bool.false_ne_true hr

/-- The input `|s - 2| + 1` starts at `β = 3`, falls to `α = 1` at time `2` and rises back to
`2 ∈ (α, β)` at time `3`: the relay switched on at time `0` was switched off at time `2` and is
still off at time `3`. -/
example : ¬ IsOn 1 3 false (fun s => |s - 2| + 1) 3 := by
  rintro (⟨t₁, ht₁, hβ, hα⟩ | ⟨hr, -⟩)
  · simp only at hβ
    have ht : t₁ < 2 := by
      by_contra h
      push Not at h
      rw [abs_of_nonneg (by linarith)] at hβ
      linarith [ht₁.2]
    have := hα 2 ⟨ht, by norm_num⟩
    norm_num at this
  · exact Bool.false_ne_true hr

/-- `isOn_const_iff` at the constant input `2` reproduces the two examples above. -/
example : IsOn 1 3 true (fun _ => 2) 5 ∧ ¬ IsOn 1 3 false (fun _ => 2) 5 :=
  ⟨(isOn_const_iff (by norm_num)).2 (Or.inr ⟨rfl, by norm_num⟩),
    fun h => by
      rcases (isOn_const_iff (by norm_num)).1 h with h | h
      · norm_num at h
      · exact Bool.false_ne_true h.1⟩

/-- `not_isOn_iff` applied to the continuous input `3 - s` at time `2`: the input was at most
`α` at `t₁ = 2` and below `β` on `(2, 2]`. -/
example : ¬ IsOn 1 3 false (fun s => 3 - s) 2 :=
  (not_isOn_iff (by norm_num) (by fun_prop)).2
    (Or.inl ⟨2, ⟨by norm_num, le_rfl⟩, by norm_num, fun τ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩)

/-- `isOn_zero_iff` at the input `s + 1`: at time `0` the input is `1 = α`, so the relay started
on is off. -/
example : ¬ IsOn 1 3 true (fun s => s + 1) 0 := fun h => by
  rcases isOn_zero_iff.1 h with h | h
  · norm_num at h
  · norm_num at h

/-- `eventually_isOn_iff` for the continuous input `3 - s` at time `1`: the output is constant on
a right neighbourhood of `1`. -/
example : ∀ᶠ s in 𝓝[≥] (1 : ℝ), (IsOn 1 3 false (fun s => 3 - s) s ↔
    IsOn 1 3 false (fun s => 3 - s) 1) :=
  eventually_isOn_iff (by norm_num) zero_le_one (by fun_prop)

end MathlibExtTest.Analysis.Control.NonIdealRelay
