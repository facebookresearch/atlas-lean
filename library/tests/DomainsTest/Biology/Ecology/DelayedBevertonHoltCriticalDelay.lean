/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DelayedBevertonHoltCriticalDelay
import Mathlib.Tactic.NormNum

/-!
# Tests for the delayed Beverton–Holt critical delay

With `a = 8` and `b = c = 1`, the critical delay is three. Delays one and two
exercise persistence, including a history with a zero entry. Delays three
and four exercise threshold equality and strict extinction, respectively.
The positive equilibria at delays one and two are strictly ordered.

Sources: S. H. Streipert and G. S. K. Wolkowicz, "An alternative delayed
population growth difference equation model", arXiv:2010.04378 (2020),
Section 2 (model, equations for `H`, `m`, `M`, `τ_c`), Theorems 3.2, 3.6, 3.7,
3.11 and 3.14, Propositions 3.8, 3.12 and 3.13,
https://doi.org/10.48550/arXiv.2010.04378.
-/

open Filter Topology
open WantedExt.Biology.Ecology.DelayedBevertonHoltCriticalDelayWanted

namespace DomainsTest.Biology.Ecology.DelayedBevertonHoltCriticalDelay

private theorem critical_ceiling : ⌈tauCrit 8 1⌉ = (3 : ℤ) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have ht : tauCrit 8 1 = 3 := by
    unfold tauCrit
    rw [show (8 : ℝ) / 1 = 2 ^ 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.log_pow, mul_div_cancel_right₀ _ hl]
    norm_num
  rw [ht]
  norm_num

example : IsEquilibrium 8 1 1 3 0 ∧
    ∀ x, 0 ≤ x → IsEquilibrium 8 1 1 3 x → x = 0 := by
  apply (critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).1 3 (by norm_num)
  norm_num [critical_ceiling]

example : IsStable 8 1 1 3 0 ∧
    ∀ z : ℕ → ℝ, IsSolution 8 1 1 3 z → (∀ i, i < 3 → 0 ≤ z i) →
      Tendsto z atTop (𝓝 0) := by
  apply (critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).2.2.1 3 (by norm_num)
  norm_num [critical_ceiling]

example : IsStable 8 1 1 4 0 ∧
    ∀ z : ℕ → ℝ, IsSolution 8 1 1 4 z → (∀ i, i < 4 → 0 ≤ z i) →
      Tendsto z atTop (𝓝 0) := by
  apply (critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).2.2.1 4 (by norm_num)
  norm_num [critical_ceiling]

example : IsEquilibrium 8 1 1 1 0 ∧ IsEquilibrium 8 1 1 1 (posEq 8 1 1 1) ∧
    0 < posEq 8 1 1 1 ∧ ∀ x, 0 ≤ x → IsEquilibrium 8 1 1 1 x →
      x = 0 ∨ x = posEq 8 1 1 1 := by
  apply (critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).2.1 1 (by norm_num)
  norm_num [critical_ceiling]

example : ¬ IsStable 8 1 1 1 0 ∧ IsStable 8 1 1 1 (posEq 8 1 1 1) := by
  have h := (critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
    1 (by norm_num) (by norm_num [critical_ceiling])
  exact ⟨h.1, h.2.1⟩

example (z : ℕ → ℝ) (hsol : IsSolution 8 1 1 1 z) (hzero : z 0 = 1) :
    Tendsto z atTop (𝓝 (posEq 8 1 1 1)) := by
  apply ((critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
    1 (by norm_num) (by norm_num [critical_ceiling])).2.2 z hsol
  · intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0, hzero]
    norm_num
  · exact ⟨0, by norm_num, by rw [hzero]; norm_num⟩

example (z : ℕ → ℝ) (hsol : IsSolution 8 1 1 2 z)
    (hzero : z 0 = 0) (hone : z 1 = 1) : Tendsto z atTop (𝓝 (posEq 8 1 1 2)) := by
  apply ((critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
    2 (by norm_num) (by norm_num [critical_ceiling])).2.2 z hsol
  · intro i hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl <;> simp [hzero, hone]
  · exact ⟨1, by norm_num, by rw [hone]; norm_num⟩

example : posEq 8 1 1 2 < posEq 8 1 1 1 := by
  apply (critical_delay 8 1 1 (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
    1 2 (by norm_num) (by norm_num)
  norm_num [critical_ceiling]

end DomainsTest.Biology.Ecology.DelayedBevertonHoltCriticalDelay
