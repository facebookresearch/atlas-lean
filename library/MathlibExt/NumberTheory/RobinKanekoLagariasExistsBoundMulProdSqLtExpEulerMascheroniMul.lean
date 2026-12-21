/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit logarithmic bound for the prime product with one prime omitted

The comparison with $e^\gamma \log((k+1)/2)$ used for the primorial bound also suffices here:
for large $k$, $L^-(k) \ge 2(k+1)$ and $\log p_j \le (k+1)/2$.
-/

namespace MetaMathlibExt

open Filter Real

/-- **Eventual bound for $C(k)B(k)$ by an explicit logarithm.** Let $p_\ell$ denote the $\ell$-th
prime ($p_1 = 2$), $\log$ the natural logarithm, $\gamma$ the Euler–Mascheroni constant and $c_1$
the Meissel–Mertens constant. For $j \in \{1, 2, 3\}$ and $k \in \mathbb{N}$ put
$L(k) = (k+1)(\log(k+1) + \log\log(k+1))$, $L^-(k) = (k+1)(\log(k+1) + \log\log(k+1) - 1)$ and
$$C(k) = \log L(k) \cdot \exp\Bigl(c_1 - \frac{1}{p_j} + \frac{5}{\log L^-(k)}\Bigr),
\qquad B(k) = \prod_{\substack{1 \le \ell \le k+1 \\ \ell \ne j}} \frac{p_\ell^2}{p_\ell^2 - 1}.$$
Then there is $K \in \mathbb{N}$ such that for every $k \ge K$,
$$C(k)\,B(k) < e^{\gamma} \log\bigl(L^-(k) \log 2.51 - \log p_j\bigr).$$

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Proposition 1
(`integers-2026-A86-prop-1`). -/
public theorem exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul (j : ℕ) (hj : 1 ≤ j)
    (hj3 : j ≤ 3) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
          exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
            5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
          ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
            (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
        exp eulerMascheroniConstant *
          log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) -
            log (Nat.nth Nat.Prime (j - 1))) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_half j hj hj3,
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (2 * log (Nat.nth Nat.Prime (j - 1))))] with k hk hu hp
  refine hk.trans_le (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (exp_pos _).le)
  change 3 ≤ log ((k : ℝ) + 1) at hu
  have hv := log_nonneg (show 1 ≤ log ((k : ℝ) + 1) by linarith)
  have hc : 1 / 2 ≤ log (251 / 100 : ℝ) :=
    le_trans (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ log 2)
      (log_le_log (by norm_num) (by norm_num))
  have hL : (k : ℝ) + 1 ≤
      ((k : ℝ) + 1) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) := by
    rw [mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    calc
      (1 : ℝ) = 2 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) hc (by norm_num) (by linarith)
  linarith only [hL, hp]

end MetaMathlibExt
