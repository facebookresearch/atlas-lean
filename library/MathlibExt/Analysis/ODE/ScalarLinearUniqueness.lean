/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vanishing solutions of scalar linear differential equations

A real function `d` with `d' = g d` on an interval `I`, where `g` is continuous on `I`, that
vanishes at one point of `I` vanishes on all of `I`. This is the uniqueness of solutions of the
scalar linear equation `x' = g(t) x`, whose coefficient need not be bounded on `I`, as it may be
on an open or unbounded interval.

## Main results

* `MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul`: the statement above, for a preconnected
  `I ⊆ ℝ`.

## Implementation notes

On the compact interval between the two points `g` is bounded, say by `C`, so `|d'| ≤ C |d|`
there, and Grönwall's inequality (`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`) gives
`d = 0`; the reflection `t ↦ -t` handles points to the left of the zero.
-/

@[expose] public section

namespace MetaMathlibExt

open Set

/- Hypotheses: `d' = g d` and `|g| ≤ C` on `[a, b]`, and `d a = 0`. Then `d = 0` on `[a, b]`. -/
private theorem eq_zero_of_hasDerivAt_eq_mul_Icc {d g : ℝ → ℝ} {a b C : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt d (g t * d t) t) (hC : ∀ t ∈ Icc a b, |g t| ≤ C)
    (ha : d a = 0) : ∀ t ∈ Icc a b, d t = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun t => g t * d t) (K := C)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ha fun t ht => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC t (Ico_subset_Icc_self ht)) (abs_nonneg _)

/-- **Vanishing solutions of scalar linear equations.** Let `I ⊆ ℝ` be preconnected (an interval
of any kind), let `g : ℝ → ℝ` be continuous on `I`, and let `d : ℝ → ℝ` have derivative
`g t * d t` at every `t ∈ I`. If `d t₀ = 0` for some `t₀ ∈ I`, then `d t = 0` for every
`t ∈ I`.

Source: derived here from Grönwall's inequality as Mathlib states it,
`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`, applied on the compact interval between
`t₀` and `t`, where `g` is bounded, and to `s ↦ d (-s)` when `t < t₀`. -/
theorem eq_zero_of_hasDerivAt_eq_mul {I : Set ℝ} (hI : IsPreconnected I) {d g : ℝ → ℝ}
    (hg : ContinuousOn g I) (hd : ∀ t ∈ I, HasDerivAt d (g t * d t) t) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : d t₀ = 0) : ∀ t ∈ I, d t = 0 := by
  intro t ht
  have hsub : uIcc t₀ t ⊆ I := (isPreconnected_iff_ordConnected.1 hI).uIcc_subset ht₀ ht
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hg.mono hsub)
  rcases le_total t₀ t with h | h
  · rw [uIcc_of_le h] at hsub hC
    exact eq_zero_of_hasDerivAt_eq_mul_Icc (fun s hs => hd s (hsub hs))
      (fun s hs => by simpa using hC s hs) h0 t ⟨h, le_rfl⟩
  · rw [uIcc_of_ge h] at hsub hC
    have hrefl := eq_zero_of_hasDerivAt_eq_mul_Icc (d := fun s => d (-s))
      (g := fun s => -g (-s)) (a := -t₀) (b := -t) (C := C) (fun s hs => ?_) (fun s hs => ?_)
      (by simpa using h0) (-t) ⟨neg_le_neg h, le_rfl⟩
    · simpa using hrefl
    · have hs' : -s ∈ Icc t t₀ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact ((hd (-s) (hsub hs')).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    · have hs' : -s ∈ Icc t t₀ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa using hC (-s) hs'

end MetaMathlibExt
