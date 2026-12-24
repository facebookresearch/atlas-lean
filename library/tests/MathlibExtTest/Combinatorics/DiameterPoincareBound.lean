/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DiameterPoincareBound
import Mathlib.Tactic

/-! # Sharp two-vertex walks and a four-vertex diameter witness

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.5, Problem 2.9(4),(6), p. 44, asks about the signed
spectral gap. The equality examples here retain one crossing port and fill arbitrary other
ports with loops. With no loops the negative eigenvalue is minus one, not a contraction in
absolute value. -/

open Finset SimpleGraph MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MathlibExt.Combinatorics.DiameterPoincare
open scoped BigOperators

private def two (L : Type*) : RotationMap Bool (Option L) where
  rot p := match p.2 with
    | none => (!p.1, none)
    | some _ => p
  rot_rot := by rintro ⟨u, _ | k⟩ <;> simp

private lemma full (L : Type*) : portGraph (two L) = ⊤ := by
  ext u v; constructor
  · exact fun h ↦ h.ne
  · intro h; have ne : u ≠ v := h
    refine ⟨ne, .inl ⟨none, ?_⟩⟩
    cases u <;> cases v <;> simp_all [two]

private def s (v : Bool) : ℝ := if v then 1 else -1

private lemma sharp (L : Type*) [Fintype L] :
    (two L).lambdaTwo = 1 - 2 / ((Fintype.card L : ℝ) + 1) := by
  have conn : (portGraph (two L)).Connected := by rw [full]; exact connected_top
  have up := signed_bound (two L) conn
  rw [full, diam_top] at up
  have hd : (0 : ℝ) < Fintype.card L + 1 := by positivity
  have ray : (two L).walkRayleigh s = 1 - 2 / ((Fintype.card L : ℝ) + 1) := by
    simp only [walkRayleigh, Fintype.expect_eq_sum_div_card, Fintype.sum_bool, normalizedWalk,
      Fintype.sum_option]
    simp [two, s]; field_simp; ring
  apply le_antisymm
  · convert up using 1; simp; field_simp; ring
  · rw [← ray, lambdaTwo, ite_eq_right (by decide)]
    apply le_csSup
    · refine ⟨1, ?_⟩; rintro r ⟨f, hf, _, rfl⟩
      exact ((two L).walkRayleigh_bounds_of_isWalkBound (two L).isWalkBound_one f hf).2
    · refine ⟨s, by rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]; norm_num [s], ?_, rfl⟩
      intro eq; have h := congrFun eq true; simp [s] at h

-- In particular this bipartite example has signed gap two, although it does not mix.
example : (two Empty).lambdaTwo = -1 := by norm_num [sharp]

example : (portGraph (padded (pathGraph 4))).diam = 3 ∧
    17 / 20 ≤ (padded (pathGraph 4)).lambdaTwo ∧ (padded (pathGraph 4)).lambdaTwo ≤ 11 / 12 := by
  have h := padded_path 2
  norm_num at h ⊢
  exact h
