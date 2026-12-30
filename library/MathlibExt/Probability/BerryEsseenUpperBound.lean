/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
import MathlibExt.Probability.BerryEsseenUpperBound.LargeParameter
import MathlibExt.Probability.BerryEsseenUpperBound.Table1
import MathlibExt.Probability.BerryEsseenUpperBound.Table2
import MathlibExt.Probability.BerryEsseenUpperBound.Table3
import MathlibExt.Probability.BerryEsseenUpperBound.Table4

/-!
# The Berry–Esseen constant is at most 0.5129

The Berry–Esseen constant `BerryEsseenConstant.value` is the least real number `C` such that, for
every probability measure on the real line with mean `0`, variance `1` and finite third absolute
moment `ρ`, and every positive integer `n`, the distribution function of the normalized sum of `n`
independent variables with this law differs from the standard normal one by at most `C * ρ / √n` at
every point. The theorem `BerryEsseenWanted.korolevShevtsova2009UpperBound_holds` states that this
constant is at most `0.5129`.
-/

@[expose] public section

open BerryEsseenModel BerryEsseenConstant

namespace MathlibExt.Probability.BerryEsseenUpperBound

/-- For `1 / 2 ≤ m`, `0 < l ≤ 1` and `l ≤ m` such that `m ^ 2` is a natural multiple of `l ^ 2`, the
envelope has the integral bound at `m` and `l`. -/
private lemma hasIntegralBound {m l : ℝ} (hm : 1 / 2 ≤ m) (hl : 0 < l) (hl' : l ≤ 1)
    (hlm : l ≤ m) (hr : ∃ i : ℕ, m ^ 2 = i * l ^ 2) : HasIntegralBound m l := by
  rcases lt_or_ge m (13 / 8) with h1 | h1
  · exact hasIntegralBound_of_mem_table1 hm h1 hl hl' hlm hr
  rcases lt_or_ge m (9 / 4) with h2 | h2
  · exact hasIntegralBound_of_mem_table2 h1 h2 hl hl' hlm hr
  rcases lt_or_ge m (27 / 8) with h3 | h3
  · exact hasIntegralBound_of_mem_table3 h2 h3 hl hl' hlm hr
  rcases lt_or_ge m 128 with h4 | h4
  · exact hasIntegralBound_of_mem_table4 h3 h4 hl hl' hlm hr
  · exact hasIntegralBound_of_le h4 hl hl'

/-- The number `0.5129` is an admissible Berry–Esseen coefficient. -/
private lemma isAdmissible : IsAdmissible (5129 / 10000) := by
  intro μ hμ n
  have hρ := one_le_thirdMoment hμ
  have hp : 0 < thirdMoment μ := zero_lt_one.trans_le hρ
  have hn : (1 : ℝ) ≤ n.val := by exact_mod_cast n.2
  have hs : 0 < √(n.val : ℝ) := Real.sqrt_pos.mpr (by linarith)
  rcases lt_or_ge (thirdMoment μ) (2 * √(n.val : ℝ)) with h | h
  · refine kolmogorovError_le_of_hasIntegralBound hμ n (hasIntegralBound
      ((div_le_div_iff₀ two_pos hp).mpr (by linarith)) (inv_pos.mpr hp)
      (inv_le_one_of_one_le₀ hρ) ?_ ⟨n.val, ?_⟩)
    · rw [← one_div, div_le_div_iff_of_pos_right hp]
      exact Real.one_le_sqrt.mpr hn
    · rw [div_pow, Real.sq_sqrt (by linarith), inv_pow, div_eq_mul_inv]
  · refine (kolmogorovError_le_one μ n).trans ((le_div_iff₀ hs).mpr ?_)
    linarith

end MathlibExt.Probability.BerryEsseenUpperBound

namespace BerryEsseenWanted

/-- **Statement of the Korolev–Shevtsova upper bound.** For a probability measure $\mu$ on
$\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, and let $\beta_3(\mu) = \int |x|^3 \, d\mu$. Let $C_0$ be
the optimal i.i.d. Berry–Esseen constant, the infimum of all real $C$ such that
$\Delta_n(\mu) \le C \beta_3(\mu) / \sqrt{n}$ for every integer $n \ge 1$ and every probability
measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment. This
is the proposition that $C_0 \le 0.5129$.

Source: catalogue C19a, upper row KS2009; retained Shevtsova2011 lines 141-148. -/
def korolevShevtsova2009UpperBound : Prop := value ≤ (5129 / 10000 : ℝ)

/-- **Korolev–Shevtsova upper bound for the Berry–Esseen constant.** For a probability measure
$\mu$ on $\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, and let $\beta_3(\mu) = \int |x|^3 \, d\mu$. Let $C_0$ be
the optimal i.i.d. Berry–Esseen constant, the infimum of all real $C$ such that
$\Delta_n(\mu) \le C \beta_3(\mu) / \sqrt{n}$ for every integer $n \ge 1$ and every probability
measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment. Then
$C_0 \le 0.5129$.

Source: catalogue C19a, KS2009 upper row; retained Shevtsova2011 quotation. -/
theorem korolevShevtsova2009UpperBound_holds : korolevShevtsova2009UpperBound := by
  exact value_le_of_isAdmissible MathlibExt.Probability.BerryEsseenUpperBound.isAdmissible

end BerryEsseenWanted
