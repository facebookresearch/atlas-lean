/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ComputerScience.PivotalCoalitions
public import MathlibExt.GameTheory.WeightedVoting

/-!
# Exact Shapley–Shubik power from the coalition counts

`ShapleyShubikPower.card_pivotalOrders_weightedGame` states that, for `n ≥ 1` players `Fin n`
with natural-number weights `w` of total `W` and a quota `q` with `W < 2 q` and `q ≤ W`, the
number `P_i` of orders of the players in which player `i` is pivotal in the weighted majority game
(`MathlibExt.GameTheory.SimpleGame.pivotalOrders` of
`MathlibExt.GameTheory.WeightedVoting.weightedGame w q`) equals the sum over coalition sizes `c` of
`(c - 1)! (n - c)!` times the number of coalitions of size `c` for which `i` is critical
(`PivotalCoalitions.pivotalCount`), and the sum over sizes `s` of `s! (n - 1 - s)!` times the
coalition counts of the other players (`CoalitionCounts.coalitionCount`) with weights from
`q - w i` to `q - 1`; and that `P_i / n!` equals the sum over `c` of the critical-coalition
counts divided by `c binom(n, c)`. That `P_i / n!` is the payoff of `i` under Shapley's formula
(`MathlibExt.GameTheory.SimpleGame.shapleyFormula_eq_card_pivotalOrders_div`) and that the
numbers `P_i` sum to `n!` (`MathlibExt.GameTheory.SimpleGame.sum_card_pivotalOrders`) are not
restated.
-/

@[expose] public section

open scoped BigOperators

namespace ShapleyShubikPower

open MathlibExt.GameTheory.SimpleGame (pivotalOrders)
open MathlibExt.GameTheory.WeightedVoting (weightedGame)

/-- **Exact Shapley–Shubik power from the coalition counts.** Let $N = \{1, \dots, n\}$ with
$n \ge 1$ be a set of players with natural-number weights $w_1, \dots, w_n$ of total $W$, and let
$q$ be a quota with $W/2 < q \le W$ (so $q \ge 1$). For player $i$, let $P_i$ be the number of
orders of $N$ in which $i$ is pivotal in the weighted majority game $[q; w_1, \dots, w_n]$, that
is, the players before $i$ have total weight less than $q$ and, together with $i$, at least $q$
(`pivotalOrders` of `weightedGame w q`); let $\eta_i(c)$ be the number of coalitions of size $c$
for which $i$ is critical (`PivotalCoalitions.pivotalCount`), and let $H_i(x, s)$ be the number of
coalitions of the players other than $i$ of size $s$ and weight $x$
(`CoalitionCounts.coalitionCount`). Then
$$P_i = \sum_{c=1}^{n} (c - 1)!\,(n - c)!\,\eta_i(c)
  = \sum_{s=0}^{n-1} s!\,(n - 1 - s)! \sum_{x = \max(0,\, q - w_i)}^{q - 1} H_i(x, s),$$
and the Shapley–Shubik power $\varphi_i = P_i / n!$ satisfies
$\varphi_i = \sum_{c=1}^{n} \eta_i(c) / (c \binom{n}{c})$.

The lower summation bound $\max(0, q - w_i)$ is the truncated subtraction `q - w i`. The
hypotheses `_hn` ($n \ge 1$) and `_hqW` ($q \le W$) are kept from the result as stated; the
statement needs neither, since the three identities hold for every quota $q \ge 1$, which
$W < 2q$ supplies (and $W/2 < q \le W$ forces $W \ge 1$, hence $n \ge 1$). That $\varphi_i$ is
the payoff of player $i$ under Shapley's formula is
`MathlibExt.GameTheory.SimpleGame.shapleyFormula_eq_card_pivotalOrders_div` (in the weighted form,
`MathlibExt.GameTheory.WeightedVoting.shapleyFormula_weightedGame`). That
$P_1 + \dots + P_n = n!$ (each order has exactly one pivot, since the game is simple when
$q \le W$) is `MathlibExt.GameTheory.SimpleGame.sum_card_pivotalOrders`; it is not restated.

Source: T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of
weighted majority games*, Journal of the Operations Research Society of Japan 43(1) (2000),
§§2–3.1 and §5.2 (not read; unverified); Staudacher et al., *Computing power indices for
weighted voting games via dynamic programming*, Operations Research and Decisions 31(2) (2021),
§2, Definition 1, Example 1 and Theorem 4 (not read; unverified). -/
public theorem_wanted card_pivotalOrders_weightedGame {n : ℕ} (_hn : 1 ≤ n) (w : Fin n → ℕ)
    (q : ℕ) (hW : ∑ j, w j < 2 * q) (_hqW : q ≤ ∑ j, w j) (i : Fin n) :
    (pivotalOrders (weightedGame w q (by omega)) i).card =
        ∑ c ∈ Finset.Icc 1 n,
          (c - 1).factorial * (n - c).factorial * PivotalCoalitions.pivotalCount w i q c ∧
      (pivotalOrders (weightedGame w q (by omega)) i).card =
        ∑ s ∈ Finset.range n, s.factorial * (n - 1 - s).factorial *
          ∑ x ∈ Finset.Ico (q - w i) q, CoalitionCounts.coalitionCount w i x s ∧
      ((pivotalOrders (weightedGame w q (by omega)) i).card : ℝ) / n.factorial =
        ∑ c ∈ Finset.Icc 1 n,
          (PivotalCoalitions.pivotalCount w i q c : ℝ) / ((c : ℝ) * (n.choose c : ℝ))

end ShapleyShubikPower
