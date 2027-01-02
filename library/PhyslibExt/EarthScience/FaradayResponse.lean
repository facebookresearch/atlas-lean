/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# First subharmonic response of Faraday waves

In a first subharmonic response, the entire surface pattern repeats every two drive cycles.

## i. Overview

The drive records the vertical motion of a container of liquid. At each real time the
surface elevation in the container frame is a function on the horizontal footprint `X`.
A single time shift must preserve this entire function, even if some points never move.

## ii. Key results

* `FaradayResponse.first` compares the least positive periods of the drive and the field.
* `FaradayResponse.rules` gives the pointwise criterion and the frequency ratio.

## iii. Table of contents

* A. The period of the elevation field

## iv. References

The sources for the definition and the experimental background are listed under
`FaradayResponse.first`.
-/

@[expose] public section

namespace FaradayResponse

/-! ## A. The period of the elevation field -/

variable {X : Type*}

/-- **First subharmonic response of a Faraday wave.** The vertical drive has least positive
period `T`. The standing wave's elevation `η` changes with time at some point of the liquid's
horizontal footprint `X`. In the container frame the least positive period of the entire
pattern is `2 * T`, not necessarily the least period of each individual trace.

Source: [S. Qadeer, *Simulating Nonlinear Faraday Waves on a Cylinder* (2018, ch. 1, p. 1,
§4.4, p. 56, discussion of Figs. 4.3–4.7)][qadeer2018faraday] (not read; unverified).

Source: [Lord Rayleigh, *Scientific Papers*, vol. II (1900, art. 102 (1883), pp. 212–213
on the apparatus, 214–215 on the shutter test and 216–217 on the speed
measurement)][rayleigh1900scientificpapers2] (not read; unverified). -/
def first (drive : ℝ → ℝ) (η : X → ℝ → ℝ) (T : ℝ) : Prop :=
  IsLeast {s | 0 < s ∧ Function.Periodic drive s} T ∧
    (∃ x u v, η x u ≠ η x v) ∧
    IsLeast {s | 0 < s ∧ Function.Periodic (fun t x => η x t) s} (2 * T)

/-- The field period in `first` is the least positive shift preserving every elevation at
all times. After one drive cycle some elevation differs. In cycles per unit time the wave
frequency is `1 / (2 * T)`, half the drive frequency `1 / T`. These consequences follow
from the definition. -/
lemma rules (drive : ℝ → ℝ) (η : X → ℝ → ℝ) (T : ℝ) :
    (first drive η T ↔
      IsLeast {s | 0 < s ∧ Function.Periodic drive s} T ∧ (∃ x u v, η x u ≠ η x v) ∧
      0 < 2 * T ∧ (∀ x t, η x (t + 2 * T) = η x t) ∧
      ∀ s : ℝ, 0 < s → (∀ x t, η x (t + s) = η x t) → 2 * T ≤ s) ∧
    (first drive η T → 0 < T ∧ (∀ t, drive (t + T) = drive t) ∧
      (∃ x t, η x (t + T) ≠ η x t) ∧
      ∀ s, IsLeast {r | 0 < r ∧ Function.Periodic (fun t x => η x t) r} s →
        1 / s = 1 / (2 * T) ∧ 1 / s = (1 / T) / 2) := by
  constructor
  · constructor
    · rintro ⟨hd, hn, ⟨hp, hper⟩, hmin⟩
      exact ⟨hd, hn, hp, fun x t => congrFun (hper t) x,
        fun s hs he => hmin ⟨hs, fun t => funext fun x => he x t⟩⟩
    · rintro ⟨hd, hn, hp, hper, hmin⟩
      exact ⟨hd, hn, ⟨hp, fun t => funext fun x => hper x t⟩,
        fun s hs => hmin s hs.1 (fun x t => congrFun (hs.2 t) x)⟩
  · rintro ⟨hd, _, hw⟩
    have ht := hd.1.1
    refine ⟨ht, hd.1.2, ?_, ?_⟩
    · by_contra h
      apply (lt_two_mul_self ht).not_ge
      exact hw.2 ⟨ht, fun t => funext fun x => not_not.mp fun he => h ⟨x, t, he⟩⟩
    · intro s hs
      rw [hs.unique hw]
      exact ⟨rfl, by rw [div_div, mul_comm T]⟩

end FaradayResponse
