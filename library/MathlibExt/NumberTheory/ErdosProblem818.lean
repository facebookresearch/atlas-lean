/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/818.lean` (Formal Conjectures), for the conjecture statement.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Ring.Pointwise.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.SolymosiSumProduct

/-!
# Erdős Problem 818

`conjecture_holds` gives a lower bound for the size of the product set of a finite set of
integers with small additive doubling. The proof uses Solymosi's multiplicative energy bound.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace MathlibExt.NumberTheory.ErdosProblem818Wanted

/-- **Erdős Problem 818.** The statement that for every real $K > 0$ there are reals $C > 0$ and
$c > 0$ such that every finite set $A$ of integers with $|A| \ge 2$ and $|A + A| \le K|A|$
satisfies $c|A|^2 / (\log |A|)^C \le |A \cdot A|$. Here $A + A = \{a + b : a, b \in A\}$,
$A \cdot A = \{ab : a, b \in A\}$ and $\log$ is the natural logarithm. -/
def conjecture : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
    ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
      c * (A.card : ℝ) ^ 2 / (Real.log (A.card : ℝ)) ^ C ≤ ((A * A).card : ℝ)

/--
**Erdős Problem 818, as a statement.** For every real $K > 0$ there are reals $C > 0$ and $c > 0$
such that every finite set $A$ of integers with $|A| \ge 2$ and $|A + A| \le K|A|$ satisfies
$c|A|^2 / (\log |A|)^C \le |A \cdot A|$. Here $A + A = \{a + b : a, b \in A\}$,
$A \cdot A = \{ab : a, b \in A\}$ and $\log$ is the natural logarithm.

erdosproblems.com/818 states: "This was proved by Solymosi [So09d], in the strong form
$\lvert AA\rvert \gg \frac{\lvert A\rvert^2}{\log \lvert A\rvert}$."

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
Its refereed source, as erdosproblems.com/818 states in the sentence quoted above, is J. Solymosi,
Adv. Math. 222(2) (2009), 402–408, https://doi.org/10.1016/j.aim.2009.04.006.

Source: J. Solymosi, Bounding multiplicative energy by the sumset, Adv. Math. 222(2) (2009),
402–408, https://doi.org/10.1016/j.aim.2009.04.006; T. F. Bloom, Erdős Problems, Problem #818,
https://www.erdosproblems.com/818 (status record: teorth/erdosproblems at commit
7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 15394–15398, informal status
"proved", last update 2026-04-25).
-/
theorem conjecture_holds : conjecture := by
  classical
  intro K hK
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1, zero_lt_one, Real.log 2 / (1296 * K ^ 2), by positivity, ?_⟩
  intro A hA hsum
  let f := Int.castRingHom ℝ
  have hcard (S : Finset ℤ) : (S.image f).card = S.card :=
    card_image_of_injective _ Int.cast_injective
  have hbound := MetaMathlibExt.solymosi_sum_product
    (A.image f) (by simpa only [hcard] using hA)
  rw [← image_mul f, ← image_add f] at hbound
  simp only [hcard] at hbound
  have hn : 1 < (A.card : ℝ) := by exact_mod_cast (show 1 < A.card from hA)
  have hlog := Real.log_pos hn
  have hsum' : ((A + A).card : ℝ) ^ 2 ≤ (K * A.card) ^ 2 := by gcongr
  have hamb : Real.log 2 * (A.card : ℝ) ^ 4 ≤
      1296 * (A * A).card * (K * A.card) ^ 2 * Real.log A.card := by
    apply hbound.trans
    gcongr
  rw [Real.rpow_one, div_le_iff₀ hlog, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a := (A.card : ℝ) ^ 2) _ (by positivity)
  nlinarith only [hamb]

end MathlibExt.NumberTheory.ErdosProblem818Wanted
