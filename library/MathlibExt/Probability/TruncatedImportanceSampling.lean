/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated importance sampling with bias correction

Let `π` (the target distribution) be nonnegative weights on a finite set `A` and `μ` (the
behaviour distribution) real weights with `μ a > 0` wherever `π a > 0`, and let
`ρ a = π a / μ a` be the importance ratio. For a level `c ≥ 0`, the importance-sampling identity
`∑ μ ρ f = ∑ π f` splits into a truncated part, with the weight `min c ρ ≤ c` under `μ`, and a
correction part, with the weight `max (1 - c / ρ) 0 ≤ 1` under `π`:

`∑ a, π a • f a = ∑ a, (μ a * min c (ρ a)) • f a + ∑ a, (π a * max (1 - c / ρ a) 0) • f a`.

So for distributions `μ` and `π`, the expectation of `f` under `π` is the expectation under `μ` of
`f` weighted by the truncated ratio, plus the expectation under `π` of `f` weighted by the
correction weight: the target expectation is estimated without bias by two estimators whose
weights are bounded, by `c` and by `1`. The statement is pointwise in `a`, so it holds for any
function `f` with values in a real vector space and for weights that need not sum to `1`.

## Implementation notes

The ratio is written inline as `π a / μ a`. Lean's convention `t / 0 = 0` gives `ρ a = 0` where
`μ a = 0`, and `c / ρ a = 0`, hence a correction weight `1`, where `ρ a = 0`. Both cases only
occur at points with `π a = 0`, where the corresponding terms vanish. The behaviour weights need
not be nonnegative: a point with `μ a ≤ 0` has `π a = 0`, so `ρ a = 0` and its terms vanish. The
variance bounds that the bounded weights give are not formalized here.

## References

* Z. Wang, V. Bapst, N. Heess, V. Mnih, R. Munos, K. Kavukcuoglu and N. de Freitas, *Sample
  Efficient Actor-Critic with Experience Replay*, International Conference on Learning
  Representations (ICLR), 2017 (not read; unverified), as background.
-/

@[expose] public section

namespace MathlibExt.Probability

variable {A E : Type*} [Fintype A] [AddCommGroup E] [Module ℝ E]

-- The ratio `p / m` is nonnegative when `p ≥ 0` and `m > 0` wherever `p > 0`.
private theorem ratio_nonneg {m p : ℝ} (hp : 0 ≤ p) (hac : 0 < p → 0 < m) : 0 ≤ p / m := by
  rcases hp.eq_or_lt with h0 | hp0
  · rw [← h0, zero_div]
  · exact div_nonneg hp (hac hp0).le

-- The decomposition at one point: `m ρ = p` and `p = m min(c, ρ) + p (1 - c/ρ)₊` for `ρ = p/m`.
private theorem truncated_pointwise {m p c : ℝ} (hp : 0 ≤ p) (hac : 0 < p → 0 < m)
    (hc : 0 ≤ c) :
    m * (p / m) = p ∧ p = m * min c (p / m) + p * max (1 - c / (p / m)) 0 := by
  rcases hp.eq_or_lt with h0 | hp0
  · subst h0
    simp [min_eq_right hc]
  · have hm0 : 0 < m := hac hp0
    have hrpos : 0 < p / m := div_pos hp0 hm0
    have hpm : m * (p / m) = p := by field_simp
    refine ⟨hpm, ?_⟩
    rcases le_or_gt (p / m) c with hle | hlt
    · rw [min_eq_right hle]
      have hneg : 1 - c / (p / m) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hrpos]
        linarith
      rw [max_eq_right hneg, mul_zero, add_zero, hpm]
    · rw [min_eq_left hlt.le]
      have hpos : 0 ≤ 1 - c / (p / m) := by
        rw [sub_nonneg, div_le_one hrpos]
        exact hlt.le
      rw [max_eq_left hpos]
      field_simp
      ring

/-- **Truncated importance sampling with bias correction.** Let $A$ be a finite set, let $\pi$ be
nonnegative real weights on $A$ and $\mu$ real weights on $A$ with $\mu(a) > 0$ wherever
$\pi(a) > 0$, and let
$\rho(a) = \pi(a)/\mu(a)$, with the convention $t/0 = 0$, so that $\rho(a) = 0$ where $\mu(a) = 0$.
Let $c \ge 0$, and let $f$ be a function on $A$ with values in a real vector space. Write
$(t)_+ = \max(t, 0)$, with $c/\rho(a) = 0$ where $\rho(a) = 0$. Then:

1. $\sum_a \mu(a)\, \rho(a)\, f(a) = \sum_a \pi(a)\, f(a)$;
2. $\sum_a \pi(a)\, f(a) = \sum_a \mu(a) \min(c, \rho(a))\, f(a) +
   \sum_a \pi(a) \bigl(1 - c/\rho(a)\bigr)_+ f(a)$;
3. for every $a$, $0 \le \min(c, \rho(a)) \le c$ and $0 \le \bigl(1 - c/\rho(a)\bigr)_+ \le 1$.

Source: derived here. Background: Z. Wang, V. Bapst, N. Heess, V. Mnih, R. Munos,
K. Kavukcuoglu and N. de Freitas, *Sample Efficient Actor-Critic with Experience Replay*,
International Conference on Learning Representations (ICLR), 2017 (not read; unverified). -/
theorem truncated_importance_sampling_bias_correction (μ π : A → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hac : ∀ a, 0 < π a → 0 < μ a) {c : ℝ} (hc : 0 ≤ c) (f : A → E) :
    ∑ a, (μ a * (π a / μ a)) • f a = ∑ a, π a • f a ∧
      ∑ a, π a • f a = ∑ a, (μ a * min c (π a / μ a)) • f a +
        ∑ a, (π a * max (1 - c / (π a / μ a)) 0) • f a ∧
      ∀ a, (0 ≤ min c (π a / μ a) ∧ min c (π a / μ a) ≤ c) ∧
        (0 ≤ max (1 - c / (π a / μ a)) 0 ∧ max (1 - c / (π a / μ a)) 0 ≤ 1) := by
  have hpt := fun a => truncated_pointwise (hπ a) (hac a) hc
  refine ⟨Finset.sum_congr rfl fun a _ => by rw [(hpt a).1], ?_, fun a => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, ← (hpt a).2]
  · have hr : 0 ≤ π a / μ a := ratio_nonneg (hπ a) (hac a)
    exact ⟨⟨le_min hc hr, min_le_left _ _⟩,
      ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg hc hr)) zero_le_one⟩⟩

end MathlibExt.Probability
