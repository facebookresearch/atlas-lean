/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareMaximinShareTight
import Mathlib.Tactic

/-!
# Tests for the tightness of the maximin share guarantee of maximum Nash welfare

In these tests the valuations are nonnegative and additive. With one agent no fraction of the
maximin share above `1` is guaranteed, and with two agents the fraction `(√5 - 1) / 2 + 1 / 100` is
not guaranteed; maximum Nash welfare is not `1 / 2`-MMS. From the bundled theorem: with two agents
and four goods every maximum Nash welfare allocation gives every agent at least `(√5 - 1) / 2` of
her maximin share, and with three agents the fraction `2 / (1 + 3) + 1 / 10` is not guaranteed.
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible.MaxNashWelfareMaximinShareTightTests

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- With one agent, no fraction of the maximin share above `1` is guaranteed. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (v : Fin 1 → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin 1, IsMaxNashWelfare v A →
        ∃ i, value v A i < (1 + ε) * maximinShare v i := by
  have hconst : 2 / (1 + √(4 * ((1 : ℕ) : ℝ) - 3)) = 1 := by norm_num
  have h := isMaxNashWelfare_maximinShare_bound_tight.1 1 ε hε
  rwa [hconst] at h

/-- With two agents, the fraction `(√5 - 1) / 2 + 1 / 100` of the maximin share is not
guaranteed. -/
example :
    ∃ (m : ℕ) (v : Fin 2 → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin 2, IsMaxNashWelfare v A →
        ∃ i, value v A i < ((√5 - 1) / 2 + 1 / 100) * maximinShare v i := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hconst : 2 / (1 + √(4 * ((2 : ℕ) : ℝ) - 3)) = (√5 - 1) / 2 := by
    norm_num
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  have h := isMaxNashWelfare_maximinShare_bound_tight.1 2 (1 / 100) (by norm_num)
  rwa [hconst] at h

/-- Maximum Nash welfare is not `1 / 2`-MMS. -/
example : ∃ (n m : ℕ) (v : Fin (n + 1) → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
    ∀ A : Fin m → Fin (n + 1), IsMaxNashWelfare v A →
      ∃ i, value v A i < 1 / 2 * maximinShare v i :=
  isMaxNashWelfare_maximinShare_bound_tight.2 (1 / 2) (by norm_num)

/-- The bundled theorem gives the guarantee: with two agents, four goods and nonnegative additive
valuations, every maximum Nash welfare allocation gives every agent at least `(√5 - 1) / 2` of her
maximin share. -/
example (v : Fin 2 → Fin 4 → ℝ) (hv : ∀ i g, 0 ≤ v i g) (A : Fin 4 → Fin 2)
    (hA : IsMaxNashWelfare v A) (i : Fin 2) :
    (√5 - 1) / 2 * maximinShare v i ≤ value v A i := by
  have h := isMaxNashWelfare_maximinShare_guarantee_tight.1 v hv A hA i
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hconst : 2 / (1 + √(4 * (Fintype.card (Fin 2) : ℝ) - 3)) = (√5 - 1) / 2 := by
    rw [Fintype.card_fin]
    norm_num
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  rwa [hconst] at h

/-- The bundled theorem gives the tightness: with three agents, the fraction `2 / (1 + 3) + 1 / 10`
of the maximin share is not guaranteed. -/
example :
    ∃ (m : ℕ) (v : Fin 3 → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin 3, IsMaxNashWelfare v A →
        ∃ i, value v A i < (2 / (1 + 3) + 1 / 10) * maximinShare v i := by
  have h3 : √(4 * ((3 : ℕ) : ℝ) - 3) = 3 := by
    rw [show 4 * ((3 : ℕ) : ℝ) - 3 = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := isMaxNashWelfare_maximinShare_guarantee_tight.{0, 0}.2.1 3 (1 / 10) (by norm_num)
  rwa [h3] at h

end MathlibExt.GameTheory.FairDivision.Indivisible.MaxNashWelfareMaximinShareTightTests
