/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.CournotLearners
import Mathlib.Tactic

/-!
# Tests for learners in the Cournot oligopoly

* For two firms with $b > 0$ and equal unit costs $c \le a$, $(q^*, q^*)$ with $q^* = (a - c)/(3b)$
  is the linear Cournot equilibrium.
* For two firms, the two rounds $(q^* + x, q^* - x)$ and $(q^* - x, q^* + x)$ with $|x| \le q^*$
  have external regret at most $0$ against every output; their total does not move, and for
  $x \ne 0$ the shares of the firms do.
* With $a = 10$, $b = 1$, $c = 1$ and two firms, every coarse correlated equilibrium with outputs
  $\ge 0$ and second moments has price $4$ almost surely and mean profit $9$ for each firm, and
  every correlated equilibrium of that kind has both outputs equal to $3$ almost surely.

The first two examples assume $b > 0$, the first also $c \le a$ and the second $s = q^*$; the third
assumes $x \ne 0$. The last two assume a probability law of outputs $\ge 0$ with second moments and
the equilibrium inequalities; every other hypothesis is proved.
-/

open MeasureTheory
open MathlibExt.Economics Domains.Economics.CournotLearners

namespace DomainsTest.Economics.CournotLearners

-- For two firms, `q*` is the linear Cournot equilibrium output.
example {a b c : ℝ} (hb : 0 < b) (hca : c ≤ a) :
    Cournot.IsCournotNash a b c c ((a - c) / (b * ((2 : ℕ) + 1)))
      ((a - c) / (b * ((2 : ℕ) + 1))) := by
  have h := Cournot.isCournotNash_linear (c₁ := c) (c₂ := c) hb (by linarith) (by linarith)
  have he : (a - 2 * c + c) / (3 * b) = (a - c) / (b * ((2 : ℕ) + 1)) := by
    push_cast; ring_nf
  rwa [he] at h

-- Two rounds in which the two firms exchange the shares `s + x` and `s - x`.
private def play (s x : ℝ) : Fin 2 → Fin 2 → ℝ := ![![s + x, s - x], ![s - x, s + x]]

-- These two rounds around `q*` have external regret at most `0` against every output.
example {a b c s x : ℝ} (hb : 0 < b) (hs : s = (a - c) / (b * ((2 : ℕ) + 1))) (j : Fin 2)
    (y : ℝ) :
    ∑ t, Cournot.profit a b c y (∑ k, play s x t k - play s x t j) -
      ∑ t, Cournot.profit a b c (play s x t j) (∑ k, play s x t k - play s x t j) ≤ 0 := by
  have hA : a - c = 3 * b * s := by rw [hs]; push_cast; field_simp; ring
  fin_cases j <;>
  · simp only [play, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Cournot.profit,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [show a = c + 3 * b * s by linarith]
    nlinarith [mul_nonneg hb.le (sq_nonneg (y - s))]

-- The rounds differ from `(s, s)` as soon as `x ≠ 0`, while their total is `2 s`.
example (s x : ℝ) (hx : x ≠ 0) (t : Fin 2) : play s x t ≠ ![s, s] ∧ ∑ k, play s x t k = 2 * s := by
  fin_cases t <;>
  · refine ⟨fun h => hx ?_, ?_⟩
    · have := congrFun h 0
      simp [play] at this
      linarith
    · simp [play, Fin.sum_univ_two]; ring

-- With `a = 10`, `b = 1`, `c = 1` and two firms: price `4` and mean profit `9`.
example {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ] (hnn : ∀ᵐ q ∂μ, ∀ j, 0 ≤ q j)
    (hL2 : ∀ j, MemLp (fun q : Fin 2 → ℝ => q j) 2 μ)
    (hcce : ∀ j x, 0 ≤ x → ∫ q, Cournot.profit 10 1 1 x (∑ k, q k - q j) ∂μ ≤
      ∫ q, Cournot.profit 10 1 1 (q j) (∑ k, q k - q j) ∂μ) :
    (∀ᵐ q ∂μ, 10 - 1 * ∑ k, q k = 4) ∧
      ∀ j, ∫ q, Cournot.profit 10 1 1 (q j) (∑ k, q k - q j) ∂μ = 9 := by
  obtain ⟨h1, h2⟩ := price_eq_of_isCCE (by norm_num) (by norm_num) hnn hL2 hcce
  refine ⟨h1.mono fun q hq => ?_, fun j => ?_⟩
  · rw [hq]; norm_num
  · rw [h2 j]; norm_num

-- With the same numbers, every correlated equilibrium has both outputs `3`.
example {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ] (hnn : ∀ᵐ q ∂μ, ∀ j, 0 ≤ q j)
    (hL2 : ∀ j, MemLp (fun q : Fin 2 → ℝ => q j) 2 μ)
    (hce : ∀ j (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
      ∫ q, Cournot.profit 10 1 1 (φ (q j)) (∑ k, q k - q j) ∂μ ≤
        ∫ q, Cournot.profit 10 1 1 (q j) (∑ k, q k - q j) ∂μ) (j : Fin 2) :
    ∀ᵐ q ∂μ, q j = 3 := by
  filter_upwards [eq_of_isCorrelatedEq (by norm_num) (by norm_num) hnn hL2 hce j] with q hq
  rw [hq]; norm_num

end DomainsTest.Economics.CournotLearners
