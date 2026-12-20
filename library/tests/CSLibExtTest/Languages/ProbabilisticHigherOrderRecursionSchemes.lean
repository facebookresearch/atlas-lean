/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.ProbabilisticHigherOrderRecursionSchemes

/-! # Tests for probabilistic higher-order recursion schemes -/

namespace Cslib.Languages.PHORS.Test

open LambdaCalculus.Stlc Direction
open scoped CslibStlc

-- The start symbol calls `apply` on `ignore` and the start symbol itself.
-- `apply f x` returns either `f x` or `x`; `ignore` can terminate without reducing `x`.
private def signature : Option Bool → Ty Unit
  | none => ground
  | some true => (ground ⇒ ground) ⇒ ground ⇒ ground
  | some false => ground ⇒ ground

private def recursiveScheme : Scheme (Option Bool) where
  ty := signature
  rule
    | none => ⟨⟨1 / 3, by decide +kernel⟩,
        .app (.app (.nt (some true)) (.nt (some false))) (.nt none), .omega⟩
    | some true => ⟨⟨1 / 4, by decide +kernel⟩,
        .app (.var .zero) (.var (.succ .zero)), .var (.succ .zero)⟩
    | some false => ⟨⟨0, by decide⟩, .omega, .e⟩
  start := none
  start_ty := rfl

example : recursiveScheme.order = 2 := by decide +kernel

example : recursiveScheme.headStep (Γ := [])
    (.app (.app (.nt (some true)) (.nt (some false))) (.nt none)) =
    .fork ⟨1 / 4, by decide +kernel⟩ (.app (.nt (some false)) (.nt none)) (.nt none) := rfl

example : recursiveScheme.wordWeight recursiveScheme.initial [left, left, right] = 1 / 12 := by
  decide +kernel

example : recursiveScheme.wordWeight recursiveScheme.initial [left, right, left, left, right] =
    1 / 48 := by decide +kernel

example : recursiveScheme.wordWeight recursiveScheme.initial [left, left] = 0 := by decide +kernel
example : recursiveScheme.wordWeight recursiveScheme.initial [left, left, right, left] = 0 := by
  decide +kernel
example : recursiveScheme.wordWeight recursiveScheme.initial [right] = 0 := by decide +kernel

-- A nullary rule permits a direct check of the entire infinite sum.
private def coin (p : Set.Icc (0 : ℚ) 1) : Scheme Unit where
  ty _ := ground
  rule _ := ⟨p, .e, .omega⟩
  start := ()
  start_ty := rfl

private theorem coin_probability (p : Set.Icc (0 : ℚ) 1) :
    (coin p).terminationProbability = (p.val : ℝ) := by
  rw [Scheme.terminationProbability, tsum_eq_single [left]]
  · change ((p.val * 1 : ℚ) : ℝ) = _
    rw [mul_one]
  · intro w hw
    cases w with
    | nil => exact Rat.cast_zero
    | cons d w =>
      cases d <;> cases w <;> simp [Scheme.wordWeight, Scheme.headStep, Scheme.inspect,
        Scheme.initial, coin, Term.subst] at *

example : (coin ⟨1, by decide⟩).AlmostSurelyTerminates := by
  rw [Scheme.AlmostSurelyTerminates, coin_probability]
  exact Rat.cast_one

-- Reaching the same term does not identify two words or merge their weights.
private def twins : Scheme Unit where
  ty _ := ground
  rule _ := ⟨⟨1 / 3, by decide +kernel⟩, .e, .e⟩
  start := ()
  start_ty := rfl

example : twins.wordWeight twins.initial [left] = 1 / 3 ∧
    twins.wordWeight twins.initial [right] = 2 / 3 := by decide +kernel

end Cslib.Languages.PHORS.Test
