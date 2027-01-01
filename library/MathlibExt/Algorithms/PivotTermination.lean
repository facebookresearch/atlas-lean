/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Pivot termination from a potential

If, along the orbit of a start point, a natural-valued
potential is bounded and strictly increases at every
non-fixed step, iteration reaches a fixed point.
The lexicographic potential for Bland's rule is not
included here.
-/

@[expose] public section

/-- Termination of pivot iteration from a bounded,
strictly increasing potential (ALG-30b anti-cycling
core). If, along the orbit of the start `s`, a
natural-valued potential is bounded by `B` (`hbound`)
and every non-fixed step strictly increases it
(`hincrease`), the iterates of `step` from `s` reach a
fixed point within `B + 1` steps. Only the iterates
`step^[k] s` are constrained; a potential bounded by `B`
everywhere and increasing at every non-fixed step of `S`
is the special case. Bland's rule supplies such a
potential through its lexicographic objective; that
construction is downstream. -/
theorem iterate_fixed_of_potential {S : Type*} (step : S → S)
    (Φ : S → ℕ) (B : ℕ) (s : S)
    (hbound : ∀ k, Φ (step^[k] s) ≤ B)
    (hincrease : ∀ k, step (step^[k] s) ≠ step^[k] s →
      Φ (step^[k] s) < Φ (step (step^[k] s))) :
    ∃ k ≤ B + 1, step^[k + 1] s = step^[k] s := by
  by_contra h
  have hne : ∀ k, k ≤ B + 1 → step^[k + 1] s ≠ step^[k] s := by
    intro k hk heq
    exact h ⟨k, hk, heq⟩
  have hgrow : ∀ k, k ≤ B + 1 → Φ s + k ≤ Φ (step^[k] s) := by
    intro k
    induction k with
    | zero =>
      intro _
      show Φ s + 0 ≤ Φ s
      omega
    | succ n ih =>
      intro hle
      have hle' : n ≤ B + 1 := by omega
      have ihn := ih hle'
      have hstep : step^[n.succ] s = step (step^[n] s) :=
        Function.iterate_succ_apply' step n s
      have h1 : step (step^[n] s) ≠ step^[n] s := by
        have h2 : step^[n.succ] s ≠ step^[n] s := hne n hle'
        rw [hstep] at h2
        exact h2
      have hlt := hincrease n h1
      have hgoal : Φ s + n.succ ≤ Φ (step^[n.succ] s) := by
        rw [hstep]
        omega
      exact hgoal
  have hbig := hgrow (B + 1) le_rfl
  have hle := hbound (B + 1)
  omega

end
