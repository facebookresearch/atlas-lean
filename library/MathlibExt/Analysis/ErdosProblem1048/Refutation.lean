/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1048.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Analysis.ErdosProblem1048.SmallDiameter
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Monic

/-!
# A counterexample to the large-component conjecture in Erdős problem 1048

Choose `1 < a < r < 2`. For sufficiently large `n`, each component of the closed unit sublevel
set of `zⁿ - aⁿ` has diameter less than `2 - r`. A component of the strict sublevel set lies
in the closed-set component through the same point.

All roots have modulus `a < r`. The same counterexample therefore works for both the open
root disk `‖z‖ < r` and the closed root disk `‖z‖ ≤ r` in the statement below.
-/

@[expose] public section

open Filter Polynomial

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-- The strict sublevel set `{z : |f(z)| < 1}`. -/
def openLevelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ < 1}

/-- The historical large-diameter component claim. -/
def conjecture : Prop :=
  ∀ (r : ℝ) (f : ℂ[X]), 0 < r → r < 2 → f.Monic → f.degree ≥ 1 →
    (∀ z ∈ f.roots, ‖z‖ ≤ r) →
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z)

/-- Its disproof (companion). -/
def disprovedConjecture : Prop := ¬ conjecture

/--
**Negative form of Erdős problem #1048.** This is the statement that for some real `r` with
`0 < r < 2` some monic polynomial `f` of positive degree whose roots `z` all satisfy `‖z‖ ≤ r` has
every connected component of its strict unit sublevel set `{z : ‖f z‖ < 1}` of diameter at most
`2 - r`. Erdős Problems, Problem #1048, records the problem as disproved. Source: Pommerenke [Po61],
per erdosproblems.com/1048, https://www.erdosproblems.com/1048. Moved from
`OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨r, hr₁, hr₂⟩ := exists_between (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨a, ha, har⟩ := exists_between hr₁
  have ha₀ : 0 < a := zero_lt_one.trans ha
  obtain ⟨n, hsmall, hn⟩ :=
    ((smallDiameter_holds a ha (2 - r) (sub_pos.mpr hr₂)).and (eventually_gt_atTop 0)).exists
  let f : ℂ[X] := X ^ n - C ((a : ℂ) ^ n)
  have hmonic : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hdeg : f.degree ≥ 1 := by
    rw [show f.degree = n from degree_X_pow_sub_C hn _]
    exact_mod_cast (show 1 ≤ n from hn)
  have hroots : ∀ z ∈ f.roots, ‖z‖ < r := by
    intro z hz
    have hzpow : z ^ n = (a : ℂ) ^ n := by
      simpa [f, IsRoot, sub_eq_zero] using (mem_roots hmonic.ne_zero).mp hz
    refine lt_of_le_of_lt (le_of_pow_le_pow_left₀ hn.ne' ha₀.le ?_) har
    rw [← norm_pow, hzpow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha₀]
  obtain ⟨z, hz, hlarge⟩ :=
    h r f (ha₀.trans har) hr₂ hmonic hdeg (fun w hw => (hroots w hw).le)
  have hsub : openLevelSet f ⊆ levelSet f :=
    fun w hw => (show ‖f.eval w‖ < 1 from hw).le
  have hle := Metric.ediam_mono (connectedComponentIn_mono z hsub)
  exact (hsmall f rfl z (hsub hz)).not_ge (hlarge.le.trans hle)

end MathlibExt.Analysis.ErdosProblem1048Wanted
