/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.FlipBasins
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! One-bit chains: a periodic negation and a constant update with a transient state. -/

open FlipBasins FlipBasins.Dynamics Finset Filter Topology

namespace FlipBasinsExample

private def off : State 1 := fun _ => false
private def on : State 1 := fun _ => true

private lemma states : (univ : Finset (State 1)) = {off, on} := by decide

private def negation : Dynamics 1 1 where
  dim := by decide
  f x i := !(x i)
  basin _ := 0
  stays _ := rfl
  cycle _ := {off, on}
  pos _ := by simp
  inside := by decide
  shift := by decide
  orbit := by decide
  depth _ := 0
  enter := by decide
  decrease := by decide

private def reset : Dynamics 1 1 where
  dim := by decide
  f _ := off
  basin _ := 0
  stays _ := rfl
  cycle _ := {off}
  pos _ := by simp
  inside := by decide
  shift := by decide
  orbit := by decide
  depth x := if x = off then 0 else 1
  enter := by decide
  decrease := by decide

private lemma flips {p : ℝ} (hp : 0 < p) : kernel p off on = 1 := by
  have hd : hammingDist off on = 1 := by decide
  simp [kernel, hd, b, show off ≠ on by decide, hp.ne']

-- In a two-cycle both the zero mask and the single flip toggle the bit.
example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! π, negation.stationary p π := negation.attractors.1 p hp

example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (π : State 1 → ℝ)
    (hs : negation.stationary p π) : π on = 1 / 2 := by
  have h := hs.2.2 on
  have hm := hs.2.1
  have hne : off ≠ on := by decide
  rw [states, sum_pair hne] at h hm
  rw [flips hp.1, show negation.f off = on from rfl, show negation.f on = off from rfl,
    show kernel p on on = 0 by simp [kernel]] at h
  simp only [hne, ↓reduceIte] at h
  linarith

-- For a reset the transient state's mass is p/(1+p), and its conditional limit is zero.
example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (π : State 1 → ℝ)
    (hs : reset.stationary p π) : π on = p / (1 + p) ∧ reset.balance p π := by
  refine ⟨?_, reset.attractors.2.1 p hp π hs⟩
  have h := hs.2.2 on
  have hm := hs.2.1
  have hne : off ≠ on := by decide
  rw [states, sum_pair hne] at h hm
  rw [flips hp.1, show kernel p on on = 0 by simp [kernel]] at h
  simp only [reset, hne, ↓reduceIte, b, pow_one] at h
  rw [eq_div_iff (by linarith [hp.1] : (1 : ℝ) + p ≠ 0)]
  linear_combination h + p * hm

example (π : ℝ → State 1 → ℝ) (hs : ∀ p ∈ Set.Ioo (0 : ℝ) 1, reset.stationary p (π p)) :
    Tendsto (fun p => reset.cond (π p) 0 on) (𝓝[>] 0) (𝓝 0) := by
  have he : reset.uniform 0 on = 0 := by simp [uniform, reset, show on ≠ off by decide]
  rw [← he]
  exact (reset.attractors.2.2 π hs).1 0 on

end FlipBasinsExample
