/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.PrimeCounts
import Mathlib.Tactic.FieldSimp

/-!
# Prime counts in the numerical semigroup of two generators

Fix a natural number `ℓ`. As `c` tends to infinity, uniformly over larger coprime
natural numbers `d`, consider the primes up to `g = (ℓ+1)cd - c - d` with more than
`ℓ` representations as `cx + dy` for natural `x,y`. The sum of their logarithms
is asymptotic to `cd / 2`, and their count is asymptotic to `π(g) / (2ℓ + 2)`.
-/

open ArithmeticFunction

namespace MetaMathlibExt

@[expose] public section

/-- For every natural `ℓ` and positive `ε`, uniformly for all sufficiently large
`c` and larger coprime `d`, the sum of `log p` over primes `p ≤ (ℓ+1)cd - c - d`
with more than `ℓ` representations `p = cx + dy` in natural numbers differs
from `cd / 2` by less than `ε * (cd / 2)`. -/
public theorem log_sum_primes_ellNumericalSemigroup_asymptotic (ℓ : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℕ, ∀ c d : ℕ, C ≤ c → c < d → c.Coprime d →
      |(∑ n ∈ (Finset.range ((ℓ + 1) * c * d - c - d + 1)).filter
          (fun n => n.Prime ∧ ℓ < {p : ℕ × ℕ | c * p.1 + d * p.2 = n}.ncard), Real.log n) -
        (c : ℝ) * d / 2| < ε * ((c : ℝ) * d / 2) := by
  have h := (Metric.tendsto_nhds.mp (SemigroupPrimes.Generators.triangle_limit ℓ))
    (ε / 2) (by positivity)
  obtain ⟨C, hC⟩ := SemigroupPrimes.Generators.uniform h
  refine ⟨max C 2, fun c d hc hcd hcop => ?_⟩
  let g : SemigroupPrimes.Generators := ⟨c, d, (le_max_right _ _).trans hc, hcd, hcop⟩
  have he := hC g ((le_max_left _ _).trans hc)
  rw [Real.dist_eq] at he
  change |SemigroupPrimes.Generators.mass (g.selected ℓ) - g.area / 2| < ε * (g.area / 2)
  have hp := g.area_pos
  have hh := mul_lt_mul_of_pos_right he hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne',
    div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, mul_div_assoc] at hh
  exact hh

/-- **Asymptotic count of primes with more than $\ell$ representations.** For every natural
number $\ell$ and every $\varepsilon > 0$ there is a natural number $C$ such that the following
holds for all coprime natural numbers $c$ and $d$ with $C \le c < d$. Put
$g_\ell(c, d) = (\ell + 1)cd - c - d$, and let $\pi_{\ell,c,d}$ be the number of primes
$n \le g_\ell(c, d)$ such that the equation $n = cx + dy$ has more than $\ell$ solutions
$(x, y)$ in natural numbers. Then, with $\pi$ the prime-counting function,
$$
\left|\pi_{\ell,c,d} - \frac{\pi(g_\ell(c, d))}{2\ell + 2}\right| <
\varepsilon \, \frac{\pi(g_\ell(c, d))}{2\ell + 2}.
$$
That is, $\pi_{\ell,c,d} \sim \pi(g_\ell(c, d))/(2\ell + 2)$ as $c \to \infty$, uniformly over
coprime $d > c$.

Source: Yuchen Ding and Takao Komatsu, *On a Conjecture of Ramírez Alfonsín and
Skałba, III*, INTEGERS 25 (2025), Article A51, Theorem 1 (`integers-2025-A51-thm-1`),
with `g_ℓ(c, d)` from equation (1). -/
public theorem card_primes_ellNumericalSemigroup_asymptotic (ℓ : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℕ, ∀ c d : ℕ, C ≤ c → c < d → c.Coprime d →
      |(((Finset.range ((ℓ + 1) * c * d - c - d + 1)).filter fun n =>
            n.Prime ∧ ℓ < {p : ℕ × ℕ | c * p.1 + d * p.2 = n}.ncard).card : ℝ) -
          (Nat.primeCounting ((ℓ + 1) * c * d - c - d) : ℝ) / (2 * ℓ + 2)| <
        ε * ((Nat.primeCounting ((ℓ + 1) * c * d - c - d) : ℝ) / (2 * ℓ + 2)) := by
  have h1 := SemigroupPrimes.Generators.selected_count_limit ℓ
  have h2 := (SemigroupPrimes.Generators.full_count_limit ℓ).div_const (2 * ℓ + 2 : ℝ)
  rw [show (ℓ + 1 : ℝ) / (2 * ℓ + 2) = 1 / 2 by field_simp] at h2
  have h := (h1.sub h2).abs.eventually_lt (h2.const_mul ε) (by
    rw [sub_self, abs_zero]
    positivity)
  have hp := (SemigroupPrimes.Generators.tendsto_cutoff ℓ).eventually
    (Filter.eventually_gt_atTop 1)
  obtain ⟨C, hC⟩ := SemigroupPrimes.Generators.uniform (h.and hp)
  refine ⟨max C 2, fun c d hc hcd hcop => ?_⟩
  let g : SemigroupPrimes.Generators := ⟨c, d, (le_max_right _ _).trans hc, hcd, hcop⟩
  obtain ⟨he, hg⟩ := hC g ((le_max_left _ _).trans hc)
  change |((g.selected ℓ).card : ℝ) - (g.cutoff ℓ).primeCounting / (2 * ℓ + 2 : ℝ)| <
    ε * ((g.cutoff ℓ).primeCounting / (2 * ℓ + 2 : ℝ))
  have hl : 0 < Real.log (g.cutoff ℓ) / g.area := div_pos (Real.log_pos hg) g.area_pos
  apply lt_of_mul_lt_mul_right _ hl.le
  rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl, sub_mul]
  convert he using 1
  · congr 1
    ring
  · ring

end

end MetaMathlibExt
