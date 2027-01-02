/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FictitiousPlay.SteadyState
public import MathlibExt.GameTheory.LemkeHowson
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Limits of fictitious play are Nash equilibria

For a run `r` of two-player fictitious play (`Run A B`) in a finite game, the empirical frequency
of a row `i` after `t` rounds is the fraction of the rounds `0, …, t - 1` in which `r.row` plays
`i`, and similarly for columns. `isBimatrixNash_of_tendsto_frequency`: if both players' empirical
frequencies converge, to mixed strategies `x` and `y`, then `(x, y)` is a Nash equilibrium
(`IsBimatrixNash`). The convergence is of the frequencies, not of the actions, and along the whole
sequence. Priors and tie-breaking are arbitrary.

`MathlibExt.GameTheory.ShapleyFictitiousPlay.complementary_of_tendsto_row` and
`complementary_of_tendsto_col` give the same conclusion for Shapley's 3 × 3 example, for its own
process from zero priors; that process is not a `Run`, whose prior counts are positive.
`isBimatrixNash_of_absorbing_of_played` treats the case where a pure pair is played at every
round from some round on.

## Implementation notes

By the best response condition `isBimatrixNash_iff`, it suffices that every row `i` with
`x i ≠ 0` is a best response to `y`. Otherwise some row `k` does strictly better against `y`. By
`score_succ`, the difference of the two scores after `t` rounds is a constant plus `t` times the
payoff difference against the empirical frequencies of the columns, so it is eventually positive;
then row `i` is never played again, and its frequency tends to `0`. The same argument, with the
roles exchanged, applies to the columns.

## References

* Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical
  Foundations*, authors’ revision 1.1 (2010) (not read; unverified), for fictitious play.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FictitiousPlay

open Finset Filter Topology Convexity LemkeHowsonWanted

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
-- A sum along the observations is the sum against the observation counts.
private theorem sum_range_eq_sum_card (obs : ℕ → J) (v : J → ℝ) (t : ℕ) :
    ∑ s ∈ range t, v (obs s) = ∑ j, (#{s ∈ range t | obs s = j} : ℝ) * v j := by
  rw [← sum_fiberwise (range t) obs fun s => v (obs s)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul]

omit [Fintype I] in
-- If an action is not played from round `T` on, its count stays at its value at round `T`.
private theorem card_filter_eq_of_ne (act : ℕ → I) (i : I) {T : ℕ} (hne : ∀ t, T ≤ t → act t ≠ i)
    {t : ℕ} (ht : T ≤ t) : #{s ∈ range t | act s = i} = #{s ∈ range T | act s = i} := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => simp [range_add_one, filter_insert, hne t ht, ih]

omit [Fintype I] in
-- One player's half: if the frequencies converge, every action of positive limit frequency is a
-- best response to the limit of the opponent's frequencies.
private theorem le_of_tendsto_frequency (u : I → J → ℝ) (p : StdSimplex ℝ J) (mass : ℝ)
    (obs : ℕ → J) (act : ℕ → I)
    (hbest : ∀ t k, score u p mass obs t k ≤ score u p mass obs t (act t)) {x : I → ℝ}
    {y : J → ℝ}
    (hx : ∀ i, Tendsto (fun t : ℕ => (#{s ∈ range t | act s = i} : ℝ) / t) atTop (𝓝 (x i)))
    (hy : ∀ j, Tendsto (fun t : ℕ => (#{s ∈ range t | obs s = j} : ℝ) / t) atTop (𝓝 (y j)))
    {i : I} (hi : x i ≠ 0) (k : I) : ∑ j, u k j * y j ≤ ∑ j, u i j * y j := by
  by_contra! hlt
  set c := mass * ∑ j, u k j * p.weights j - mass * ∑ j, u i j * p.weights j with hc
  have hdiff : ∀ t, score u p mass obs t k - score u p mass obs t i =
      c + ∑ j, (#{s ∈ range t | obs s = j} : ℝ) * (u k j - u i j) := by
    intro t
    simp only [score, hc, sum_range_eq_sum_card obs (u k), sum_range_eq_sum_card obs (u i),
      mul_sub, sum_sub_distrib]
    ring
  have hlim : Tendsto (fun t : ℕ =>
      c / t + ∑ j, (#{s ∈ range t | obs s = j} : ℝ) / t * (u k j - u i j)) atTop
      (𝓝 (0 + ∑ j, y j * (u k j - u i j))) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).add
      (tendsto_finsetSum _ fun j _ => (hy j).mul_const _)
  have hpos : (0 : ℝ) < 0 + ∑ j, y j * (u k j - u i j) := by
    simp only [zero_add, mul_sub, sum_sub_distrib]
    simp only [mul_comm (y _)]
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hlim.eventually_const_lt hpos).and
    (eventually_ge_atTop 1))
  have hne : ∀ t, T ≤ t → act t ≠ i := by
    intro t ht hti
    obtain ⟨h1, h2⟩ := hT t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast h2
    have e : c + ∑ j, (#{s ∈ range t | obs s = j} : ℝ) * (u k j - u i j) =
        t * (c / t + ∑ j, (#{s ∈ range t | obs s = j} : ℝ) / t * (u k j - u i j)) := by
      rw [mul_add, mul_sum]
      congr 1
      · field_simp
      · exact sum_congr rfl fun j _ => by field_simp
    have hd := hdiff t
    rw [e] at hd
    have hb := hbest t k
    rw [hti] at hb
    nlinarith [mul_pos htpos h1]
  have hzero : Tendsto (fun t : ℕ => (#{s ∈ range t | act s = i} : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (#{s ∈ range T | act s = i} : ℝ)).congr' (by
      filter_upwards [eventually_ge_atTop T] with t ht
      rw [card_filter_eq_of_ne act i hne ht])
  exact hi (tendsto_nhds_unique (hx i) hzero)

/-- **Limits of fictitious play are Nash equilibria.** Consider a finite two-player game in
which the row player receives $A(i, j)$ and the column player receives $B(i, j)$ when row $i$ and
column $j$ are played, and a run of fictitious play: each player starts with a prior distribution
on the opponent's actions and a positive total prior count, and in every round both players
choose pure best replies to their current assessments, with ties broken arbitrarily. For
$t \ge 1$, let $x_t(i)$ be the fraction of the rounds $0, \dots, t - 1$ in which the row player
played $i$, and $y_t(j)$ the fraction of these rounds in which the column player played $j$. If
$x_t(i) \to x(i)$ for every row $i$ and $y_t(j) \to y(j)$ for every column $j$ as $t \to \infty$,
where $x$ and $y$ are mixed strategies, then $(x, y)$ is a Nash equilibrium of the game.

Source: derived here. Background: Y. Shoham and K. Leyton-Brown, *Multiagent Systems:
Algorithmic, Game-Theoretic, and Logical Foundations*, authors’ revision 1.1 (2010) (not read;
unverified). -/
theorem isBimatrixNash_of_tendsto_frequency {A B : I → J → ℝ} (r : Run A B)
    {x : StdSimplex ℝ I} {y : StdSimplex ℝ J}
    (hx : ∀ i, Tendsto (fun t : ℕ => (#{s ∈ range t | r.row s = i} : ℝ) / t) atTop
      (𝓝 (x.weights i)))
    (hy : ∀ j, Tendsto (fun t : ℕ => (#{s ∈ range t | r.col s = j} : ℝ) / t) atTop
      (𝓝 (y.weights j))) :
    IsBimatrixNash A B x y := by
  rw [isBimatrixNash_iff]
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · simp only [bestResponses₁, mem_filter, mem_univ, true_and]
    exact fun k => le_of_tendsto_frequency A r.priorRow r.massRow r.col r.row r.row_best hx hy hi k
  · simp only [bestResponses₂, mem_filter, mem_univ, true_and]
    intro l
    have h := le_of_tendsto_frequency (Function.swap B) r.priorCol r.massCol r.row r.col
      r.col_best hy hx hj l
    simpa only [Function.swap, mul_comm] using h

end MathlibExt.GameTheory.FictitiousPlay
