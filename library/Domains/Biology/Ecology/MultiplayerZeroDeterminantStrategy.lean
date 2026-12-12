/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IteratedMultiplayerDilemma
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-determinant strategies in multiplayer social dilemmas

In the iterated game of `n ≥ 2` players with stage payoffs `a j` for a cooperator and `b j` for
a defector when `j` co-players cooperate, a memory-one strategy `p = (p_{C,j}; p_{D,j})` is a
zero-determinant (ZD) strategy with baseline `l`, slope `s` and convergence factor `φ ≠ 0`
(`IsZeroDeterminant`) when

`p_{C,j} = 1 + φ ((1 - s)(l - a_j) - (n - j - 1)/(n - 1) (b_{j+1} - a_j))`,
`p_{D,j} = φ ((1 - s)(l - b_j) + j/(n - 1) (b_j - a_{j-1}))`.

Equivalently `p - p^Rep = φ (s g^i - g^{-i} + (1 - s) l 1)`, where `g^i` is the focal player's
stage payoff and `g^{-i}` her co-players' average stage payoff in each state `(S, j)`
(`IsZeroDeterminant.sub_ite_eq`). With Akin's lemma
(`IteratedMultiplayerDilemma.sum_range_akin`) this gives, against any behaviour strategies of the
co-players, `|π_{-i}(N) - s π_i(N) - (1 - s) l| ≤ 1 / (|φ| N)` for the mean payoffs over the
first `N` rounds, and so `π_{-i} = s π_i + (1 - s) l` for the long-run payoffs.

Since the entries of `p` are probabilities, not every `(l, s, φ)` is feasible: in a social
dilemma, a ZD strategy with baseline `l` and slope `s` exists exactly when `s = 1`, or `s < 1`
and `l` satisfies the bounds of Eq. 6 of Hilbe, Wu, Traulsen and Nowak (2014)
(`exists_isZeroDeterminant_iff`); hence `-1/(n - 1) ≤ s ≤ 1`, and `b_0 ≤ l ≤ a_{n-1}` when
`s < 1` (`IsZeroDeterminant.slope_mem_and_baseline_mem`).

## Main results

* `zeroDeterminant_payoff_relations`: ZD strategies enforce the linear relation, in the limit and
  with the rate `1 / (|φ| N)`; equal baselines `l` and slopes `s`, with `s ≠ 1` and
  `(n - 1) s ≠ -1`, or one shared ZD strategy with `s ≠ 1` and one first-round probability, give
  every player the payoff `l`; and in the linear public goods game proportional Tit-for-Tat, ALLD
  and ALLC are ZD strategies and extortionate and generous ZD strategies guarantee
  `π_i ≥ π_{-i}` and `π_i ≤ π_{-i}`.
* `exists_isZeroDeterminant_iff`: the feasible baselines and slopes in a social dilemma.
* `IsZeroDeterminant.slope_mem_and_baseline_mem`: the bounds on slopes and baselines that follow.

## References

* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, "Evolutionary performance of zero-determinant
  strategies in multiplayer games", J. Theor. Biol. 374 (2015), 115–124, Section 2.2, Eqs. (1)–(2)
  and Table 2. https://doi.org/10.1016/j.jtbi.2015.03.032
* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, "Cooperation and control in multiplayer social
  dilemmas", Proc. Natl. Acad. Sci. USA 111 (2014), 16425–16430, Eqs. 1–7.
  https://doi.org/10.1073/pnas.1407887111
-/

@[expose] public section

namespace Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy

open Finset Filter Topology
open Domains.Biology.Ecology.IteratedMultiplayerDilemma

variable {n : ℕ}

/-- **Zero-determinant strategy of a multiplayer dilemma.** For stage payoffs `a j` of a
cooperator and `b j` of a defector with `j` cooperating co-players, the memory-one strategy `p`
(read as `p S j`, with `S = true` for `C` and `S = false` for `D`) is a zero-determinant
strategy of the `n`-player game with baseline `l`, slope `s` and convergence factor `φ` when
every entry `p S j` with `j < n` lies in `[0, 1]`, `φ ≠ 0` and, for every `j < n`,
`p_{C,j} = 1 + φ ((1 - s)(l - a_j) - (n - j - 1)/(n - 1) (b_{j+1} - a_j))` and
`p_{D,j} = φ ((1 - s)(l - b_j) + j/(n - 1) (b_j - a_{j-1}))`. Here `j - 1` is truncated
subtraction, which matters only for `j = 0`, where the coefficient `j/(n - 1)` is `0`; the value
`b_n` taken for `j = n - 1` also has coefficient `0`; and `x / 0 = 0`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, J. Theor. Biol. 374 (2015), 115–124,
Sections 2.1–2.2, Eq. (1). -/
def IsZeroDeterminant (n : ℕ) (a b : ℕ → ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ) : Prop :=
  (∀ S, ∀ j < n, p S j ∈ Set.Icc (0 : ℝ) 1) ∧ φ ≠ 0 ∧ ∀ j < n,
    p true j = 1 + φ * ((1 - s) * (l - a j) -
      ((n : ℝ) - j - 1) / ((n : ℝ) - 1) * (b (j + 1) - a j)) ∧
    p false j = φ * ((1 - s) * (l - b j) + (j : ℝ) / ((n : ℝ) - 1) * (b j - a (j - 1)))

private theorem sub_one_ne_zero (hn : 2 ≤ n) : (n : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/- The vector form of a zero-determinant strategy, at a profile `x`:
`p - p^Rep = φ (s g^i - g^{-i} + (1 - s) l)`, where `g^i` is player `i`'s stage payoff and
`g^{-i}` her co-players' average stage payoff. -/
theorem IsZeroDeterminant.sub_ite_eq {a b : ℕ → ℝ} {p : Bool → ℕ → ℝ} {l s φ : ℝ} (hn : 2 ≤ n)
    (hp : IsZeroDeterminant n a b p l s φ) (x : Fin n → Bool) (i : Fin n) :
    p (x i) (numCoopOthers x i) - (if x i = true then 1 else 0) =
      φ * (s * stagePayoff a b x i -
        (∑ k ∈ univ.erase i, stagePayoff a b x k) / ((n : ℝ) - 1) + (1 - s) * l) := by
  have hn1 := sub_one_ne_zero hn
  obtain ⟨hC, hD⟩ := hp.2.2 _ (numCoopOthers_lt x i)
  rw [sum_erase_stagePayoff]
  unfold stagePayoff
  cases hx : x i
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [hD]
    field_simp
    ring
  · simp only [↓reduceIte]
    rw [hC]
    field_simp
    ring

section Enforcement

variable {a b : ℕ → ℝ} {p : Bool → ℕ → ℝ} {l s φ : ℝ}

/- Summed over the first `N` rounds, the zero-determinant identity reads
`φ (s A_i - (∑_{k ≠ i} A_k) / (n - 1) + N (1 - s) l) = q(N) - q(0)`, where
`A_k = N · meanPayoff a b σ N k` and `q(t)` is the probability that `i` cooperates in round
`t`. -/
theorem IsZeroDeterminant.mul_meanPayoff_eq (hn : 2 ≤ n) (hp : IsZeroDeterminant n a b p l s φ)
    {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i)) (N : ℕ) :
    φ * (s * (N * meanPayoff a b σ N i) -
        (∑ k ∈ univ.erase i, N * meanPayoff a b σ N k) / ((n : ℝ) - 1) + N * ((1 - s) * l)) =
      coopProb σ N i - coopProb σ 0 i := by
  have hmean (k : Fin n) : (N : ℝ) * meanPayoff a b σ N k =
      ∑ t ∈ range N, ∑ x, outcomeDist σ t x * stagePayoff a b x k := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [meanPayoff]
    · rw [meanPayoff, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
  have hround (t : ℕ) : ∑ x, outcomeDist σ t x *
      (p (x i) (numCoopOthers x i) - if x i = true then 1 else 0) =
      φ * (s * ∑ x, outcomeDist σ t x * stagePayoff a b x i -
        (∑ k ∈ univ.erase i, ∑ x, outcomeDist σ t x * stagePayoff a b x k) / ((n : ℝ) - 1) +
          (1 - s) * l) := by
    have hsplit (x : Fin n → Bool) : outcomeDist σ t x *
        (p (x i) (numCoopOthers x i) - if x i = true then 1 else 0) =
        φ * s * (outcomeDist σ t x * stagePayoff a b x i) -
          φ / ((n : ℝ) - 1) * (outcomeDist σ t x * ∑ k ∈ univ.erase i, stagePayoff a b x k) +
          φ * (1 - s) * l * outcomeDist σ t x := by
      rw [hp.sub_ite_eq hn]
      ring
    have hswap : ∑ x, outcomeDist σ t x * ∑ k ∈ univ.erase i, stagePayoff a b x k =
        ∑ k ∈ univ.erase i, ∑ x, outcomeDist σ t x * stagePayoff a b x k := by
      rw [sum_comm (s := univ.erase i) (t := univ)]
      exact sum_congr rfl fun x _ => mul_sum _ _ _
    rw [sum_congr rfl fun x _ => hsplit x, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, hswap, sum_outcomeDist]
    ring
  have hsum (B : ℕ → Fin n → ℝ) : ∑ t ∈ range N, φ * (s * B t i -
      (∑ k ∈ univ.erase i, B t k) / ((n : ℝ) - 1) + (1 - s) * l) =
      φ * (s * ∑ t ∈ range N, B t i -
        (∑ k ∈ univ.erase i, ∑ t ∈ range N, B t k) / ((n : ℝ) - 1) + N * ((1 - s) * l)) := by
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div,
      sum_comm (s := range N) (t := univ.erase i), sum_const, card_range, nsmul_eq_mul]
  simp only [hmean]
  rw [← sum_range_akin σ hσ N]
  simp only [hround]
  exact (hsum fun t k => ∑ x, outcomeDist σ t x * stagePayoff a b x k).symm

/- **The enforced payoff relation, with its rate.** Against any behaviour strategies of the
co-players, the mean payoffs over the first `N ≥ 1` rounds satisfy
`|π_{-i}(N) - (s π_i(N) + (1 - s) l)| ≤ 1 / (|φ| N)`. -/
theorem IsZeroDeterminant.abs_coplayer_sub_le (hn : 2 ≤ n) (hp : IsZeroDeterminant n a b p l s φ)
    {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i)) {N : ℕ} (hN : 0 < N) :
    |(∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
        (s * meanPayoff a b σ N i + (1 - s) * l)| ≤ 1 / (|φ| * N) := by
  have hid := hp.mul_meanPayoff_eq hn σ hσ N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hφ : 0 < |φ| := abs_pos.2 hp.2.1
  have hq := coopProb_mem σ N i
  have hq0 := coopProb_mem σ 0 i
  have hΔ : |coopProb σ N i - coopProb σ 0 i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hq.1, hq.2, hq0.1, hq0.2]
  set D := (∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
    (s * meanPayoff a b σ N i + (1 - s) * l) with hD
  have hDeq : φ * N * D = -(coopProb σ N i - coopProb σ 0 i) := by
    rw [← hid, ← mul_sum, hD]
    ring
  have habs : |D| * (|φ| * N) = |coopProb σ N i - coopProb σ 0 i| := by
    rw [← abs_neg (coopProb σ N i - coopProb σ 0 i), ← hDeq, abs_mul, abs_mul,
      abs_of_pos hN']
    ring
  rw [le_div_iff₀ (mul_pos hφ hN'), habs]
  exact hΔ

/- **The enforced payoff relation for long-run payoffs.** If every player's mean payoff converges,
the limits satisfy `π_{-i} = s π_i + (1 - s) l`. -/
theorem IsZeroDeterminant.coplayer_eq_of_tendsto (hn : 2 ≤ n)
    (hp : IsZeroDeterminant n a b p l s φ) {i : Fin n} (σ : Fin n → Strategy n)
    (hσ : IsMemoryOne i p (σ i)) {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) :
    (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = s * π i + (1 - s) * l := by
  have hlim : Tendsto (fun N => (∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
      (s * meanPayoff a b σ N i + (1 - s) * l)) atTop
      (𝓝 ((∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) - (s * π i + (1 - s) * l))) :=
    ((tendsto_finsetSum _ fun k _ => hπ k).div_const _).sub
      (((hπ i).const_mul s).add_const _)
  have hzero : Tendsto (fun N => (∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
      (s * meanPayoff a b σ N i + (1 - s) * l)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun N : ℕ => 1 / (|φ| * (N : ℝ))) atTop (𝓝 0) := by
      have h := tendsto_const_div_atTop_nhds_zero_nat (1 / |φ|)
      simpa only [div_div] using h
    have hev : ∀ᶠ N in atTop,
        ‖(∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
          (s * meanPayoff a b σ N i + (1 - s) * l)‖ ≤ 1 / (|φ| * (N : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [Real.norm_eq_abs]
      exact hp.abs_coplayer_sub_le hn σ hσ hN
    exact squeeze_zero_norm' hev hbound
  have := tendsto_nhds_unique hlim hzero
  linarith

/- **Equal baselines.** If every player uses a zero-determinant strategy with the same baseline
`l` and slope `s`, where `s ≠ 1` and `(n - 1) s ≠ -1`, and every player's mean payoff converges,
then every limit is `l`. -/
theorem IsZeroDeterminant.eq_baseline_of_tendsto (hn : 2 ≤ n) (hs₁ : s ≠ 1)
    (hs₂ : ((n : ℝ) - 1) * s ≠ -1) {p : Fin n → Bool → ℕ → ℝ} {φ : Fin n → ℝ}
    (hp : ∀ k, IsZeroDeterminant n a b (p k) l s (φ k)) (σ : Fin n → Strategy n)
    (hσ : ∀ k, IsMemoryOne k (p k) (σ k)) {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) (k : Fin n) :
    π k = l := by
  have hn1 := sub_one_ne_zero hn
  set S := ∑ m, π m with hS
  have hrel (m : Fin n) : S - π m = ((n : ℝ) - 1) * (s * π m + (1 - s) * l) := by
    have h := (hp m).coplayer_eq_of_tendsto hn σ (hσ m) hπ
    rw [div_eq_iff hn1] at h
    rw [hS, ← add_sum_erase _ _ (mem_univ m), h]
    ring
  have hsum : ∑ m, (S - π m) = ∑ m, ((n : ℝ) - 1) * (s * π m + (1 - s) * l) :=
    sum_congr rfl fun m _ => hrel m
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← hS] at hsum
  have hSl : S = n * l := by
    have h0 : ((n : ℝ) - 1) * (1 - s) * (S - n * l) = 0 := by linear_combination hsum
    have h1 : ((n : ℝ) - 1) * (1 - s) ≠ 0 := mul_ne_zero hn1 (sub_ne_zero.2 (Ne.symm hs₁))
    have := (mul_eq_zero.1 h0).resolve_left h1
    linarith
  have h2 : (1 + ((n : ℝ) - 1) * s) * (π k - l) = 0 := by
    linear_combination -(hrel k) + hSl
  have h3 : 1 + ((n : ℝ) - 1) * s ≠ 0 := by
    intro h
    exact hs₂ (by linarith)
  have := (mul_eq_zero.1 h2).resolve_left h3
  linarith

/- **One shared strategy.** If every player uses the same zero-determinant strategy `p`, with slope
`s ≠ 1` and with the same first-round cooperation probability `p₀`, then every player's mean payoff
converges to the baseline `l`. -/
theorem IsZeroDeterminant.tendsto_meanPayoff_memoryOne (hn : 2 ≤ n)
    (hp : IsZeroDeterminant n a b p l s φ) (hs : s ≠ 1) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin n) :
    Tendsto (fun N => meanPayoff a b (fun m => memoryOne m p p₀ hp.1 hp₀) N k) atTop (𝓝 l) := by
  set σ : Fin n → Strategy n := fun m => memoryOne m p p₀ hp.1 hp₀ with hσdef
  have hσ : IsMemoryOne k p (σ k) := isMemoryOne_memoryOne k p p₀ hp.1 hp₀
  have hn1 := sub_one_ne_zero hn
  have hs' : 0 < |1 - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hs))
  have hφ : 0 < |φ| := abs_pos.2 hp.2.1
  have hsym (N : ℕ) :
      (∑ m ∈ univ.erase k, meanPayoff a b σ N m) / ((n : ℝ) - 1) = meanPayoff a b σ N k := by
    rw [sum_congr rfl fun m _ => meanPayoff_memoryOne_eq p p₀ hp.1 hp₀ a b N m k, sum_const,
      card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    rfl
  have hbound (N : ℕ) (hN : 0 < N) :
      |meanPayoff a b σ N k - l| ≤ 1 / (|φ| * |1 - s|) / N := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := hp.abs_coplayer_sub_le hn σ hσ hN
    rw [hsym, show meanPayoff a b σ N k - (s * meanPayoff a b σ N k + (1 - s) * l) =
      (1 - s) * (meanPayoff a b σ N k - l) by ring, abs_mul] at h
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < |φ| * N)).1 h
    rw [div_div, le_div_iff₀ (by positivity)]
    calc |meanPayoff a b σ N k - l| * (|φ| * |1 - s| * N)
        = |1 - s| * |meanPayoff a b σ N k - l| * (|φ| * N) := by ring
      _ ≤ 1 := h'
  have hlim : Tendsto (fun N => meanPayoff a b σ N k - l) atTop (𝓝 0) := by
    have hev : ∀ᶠ N in atTop, ‖meanPayoff a b σ N k - l‖ ≤ 1 / (|φ| * |1 - s|) / N := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [Real.norm_eq_abs]
      exact hbound N hN
    exact squeeze_zero_norm' hev (tendsto_const_div_atTop_nhds_zero_nat _)
  exact tendsto_sub_nhds_zero_iff.1 hlim

end Enforcement

/-! ### Feasible zero-determinant strategies -/

section Feasibility

variable {a b : ℕ → ℝ} {l s : ℝ}

/- If `X j ≤ 0 ≤ Y j` for every `j < n`, some `φ > 0` puts every `1 + φ X j` and `φ Y j`
in `[0, 1]`. -/
private theorem exists_pos_mem_Icc {X Y : ℕ → ℝ} (h : ∀ j < n, X j ≤ 0 ∧ 0 ≤ Y j) :
    ∃ φ : ℝ, 0 < φ ∧ ∀ j < n,
      1 + φ * X j ∈ Set.Icc (0 : ℝ) 1 ∧ φ * Y j ∈ Set.Icc (0 : ℝ) 1 := by
  set M := ∑ j ∈ range n, (|X j| + |Y j|) with hM
  have hM0 : 0 ≤ M := sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hφ : 0 < 1 / (1 + M) := by positivity
  refine ⟨1 / (1 + M), hφ, fun j hj => ?_⟩
  have hjM : |X j| + |Y j| ≤ M :=
    single_le_sum (f := fun j => |X j| + |Y j|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_range.2 hj)
  obtain ⟨hX, hY⟩ := h j hj
  have hkey : 1 / (1 + M) * (|X j| + |Y j|) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hXle : 1 / (1 + M) * (-X j) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hφ.le) hkey
    linarith [abs_of_nonpos hX, abs_nonneg (Y j)]
  have hYle : 1 / (1 + M) * Y j ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hφ.le) hkey
    linarith [abs_of_nonneg hY, abs_nonneg (X j)]
  refine ⟨⟨by linarith, ?_⟩, ⟨mul_nonneg hφ.le hY, hYle⟩⟩
  linarith [mul_nonpos_of_nonneg_of_nonpos hφ.le hX]

/-- **Feasible zero-determinant strategies of a multiplayer social dilemma.** If `n ≥ 2` and the
stage payoffs `a j` of a cooperator and `b j` of a defector with `j` cooperating co-players form
a social dilemma (`IsSocialDilemma`), then some memory-one strategy `p` and some `φ` make `p` a
zero-determinant strategy with baseline `l`, slope `s` and convergence factor `φ`
(`IsZeroDeterminant`) if and only if `s = 1`, or `s < 1` and, for every `j < n`,
`b_j - j/(n - 1) (b_j - a_{j-1}) / (1 - s) ≤ l` and
`l ≤ a_j + (n - j - 1)/(n - 1) (b_{j+1} - a_j) / (1 - s)`. Here `j - 1` is truncated
subtraction, which matters only for `j = 0`, where the coefficient `j/(n - 1)` is `0`, and the
value `b_n` taken for `j = n - 1` also has coefficient `0`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, "Zero-Determinant Strategies in Multiplayer Social Dilemmas", Eq. 6 and the
sentence that introduces it. -/
theorem exists_isZeroDeterminant_iff (hn : 2 ≤ n) (hsd : IsSocialDilemma n a b) :
    (∃ p φ, IsZeroDeterminant n a b p l s φ) ↔
      s = 1 ∨ s < 1 ∧ ∀ j < n,
        b j - (j : ℝ) / ((n : ℝ) - 1) * (b j - a (j - 1)) / (1 - s) ≤ l ∧
          l ≤ a j + ((n : ℝ) - j - 1) / ((n : ℝ) - 1) * (b (j + 1) - a j) / (1 - s) := by
  obtain ⟨-, hdef, hend⟩ := hsd
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set X : ℕ → ℝ := fun j =>
    (1 - s) * (l - a j) - ((n : ℝ) - j - 1) / ((n : ℝ) - 1) * (b (j + 1) - a j) with hXdef
  set Y : ℕ → ℝ := fun j =>
    (1 - s) * (l - b j) + (j : ℝ) / ((n : ℝ) - 1) * (b j - a (j - 1)) with hYdef
  have hX_last : X (n - 1) = (1 - s) * (l - a (n - 1)) := by
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp only [hXdef, this]
    ring
  have hY_zero : Y 0 = (1 - s) * (l - b 0) := by
    simp [hYdef]
  have hX_zero : X 0 = (1 - s) * (l - a 0) - (b 1 - a 0) := by
    simp only [hXdef, Nat.cast_zero, sub_zero, zero_add]
    rw [div_self hn1'.ne', one_mul]
  have hY_one : Y 1 = (1 - s) * (l - b 1) + (b 1 - a 0) / ((n : ℝ) - 1) := by
    simp only [hYdef, Nat.cast_one, Nat.sub_self]
    ring
  have hgap : a 0 < b 1 := hdef 0 (by omega)
  -- Both end conditions together contradict `b_0 < a_{n-1}`.
  have hends (hX : (1 - s) * (l - a (n - 1)) * (1 - s) ≥ 0)
      (hY : (1 - s) * (l - b 0) * (1 - s) ≤ 0) (hs : s ≠ 1) : False := by
    have hq : 0 < (1 - s) * (1 - s) := mul_self_pos.2 (sub_ne_zero.2 (Ne.symm hs))
    have h1 : a (n - 1) ≤ l := by nlinarith
    have h2 : l ≤ b 0 := by nlinarith
    linarith
  constructor
  · rintro ⟨p, φ, hfeas, hφ, hform⟩
    have hXφ (j : ℕ) (hj : j < n) : φ * X j ≤ 0 := by
      have h1 := (hfeas true j hj).2
      rw [(hform j hj).1] at h1
      simp only [hXdef]
      linarith
    have hYφ (j : ℕ) (hj : j < n) : 0 ≤ φ * Y j := by
      have h0 := (hfeas false j hj).1
      rw [(hform j hj).2] at h0
      simpa only [hYdef] using h0
    rcases lt_trichotomy φ 0 with hneg | h0 | hpos
    · exfalso
      have hX (j : ℕ) (hj : j < n) : 0 ≤ X j := by nlinarith [hXφ j hj]
      have hY (j : ℕ) (hj : j < n) : Y j ≤ 0 := by nlinarith [hYφ j hj]
      rcases lt_trichotomy s 1 with hs | rfl | hs
      · have h1 := hX (n - 1) (by omega)
        have h2 := hY 0 (by omega)
        rw [hX_last] at h1
        rw [hY_zero] at h2
        exact hends (by nlinarith) (by nlinarith) hs.ne
      · have h1 := hX 0 (by omega)
        rw [hX_zero] at h1
        linarith
      · have h1 := hX 0 (by omega)
        have h2 := hY 1 (by omega)
        rw [hX_zero] at h1
        rw [hY_one] at h2
        have hdiv : 0 < (b 1 - a 0) / ((n : ℝ) - 1) := div_pos (by linarith) hn1'
        have h1' : l < a 0 := by nlinarith
        have h2' : b 1 < l := by nlinarith
        linarith
    · exact absurd h0 hφ
    · have hX (j : ℕ) (hj : j < n) : X j ≤ 0 := by nlinarith [hXφ j hj]
      have hY (j : ℕ) (hj : j < n) : 0 ≤ Y j := by nlinarith [hYφ j hj]
      rcases lt_trichotomy s 1 with hs | rfl | hs
      · right
        have hq : 0 < 1 - s := by linarith
        refine ⟨hs, fun j hj => ⟨?_, ?_⟩⟩
        · have h := hY j hj
          simp only [hYdef] at h
          have : b j - l ≤ (j : ℝ) / ((n : ℝ) - 1) * (b j - a (j - 1)) / (1 - s) := by
            rw [le_div_iff₀ hq]
            linarith
          linarith
        · have h := hX j hj
          simp only [hXdef] at h
          have : l - a j ≤ ((n : ℝ) - j - 1) / ((n : ℝ) - 1) * (b (j + 1) - a j) / (1 - s) := by
            rw [le_div_iff₀ hq]
            linarith
          linarith
      · exact Or.inl rfl
      · exfalso
        have h1 := hX (n - 1) (by omega)
        have h2 := hY 0 (by omega)
        rw [hX_last] at h1
        rw [hY_zero] at h2
        exact hends (by nlinarith) (by nlinarith) hs.ne'
  · intro h
    have hXY (j : ℕ) (hj : j < n) : X j ≤ 0 ∧ 0 ≤ Y j := by
      rcases h with rfl | ⟨hs, hb⟩
      · have hc : 0 ≤ ((n : ℝ) - j - 1) / ((n : ℝ) - 1) := by
          apply div_nonneg _ hn1'.le
          have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
          linarith
        have hd : 0 ≤ (j : ℝ) / ((n : ℝ) - 1) := div_nonneg (Nat.cast_nonneg j) hn1'.le
        constructor
        · simp only [hXdef, sub_self, zero_mul, zero_sub, neg_nonpos]
          rcases Nat.lt_or_ge (j + 1) n with hj1 | hj1
          · exact mul_nonneg hc (by linarith [hdef j hj1])
          · have hjn : (j : ℝ) + 1 = n := by exact_mod_cast (show j + 1 = n by omega)
            have : (n : ℝ) - j - 1 = 0 := by linarith
            simp [this]
        · simp only [hYdef, sub_self, zero_mul, zero_add]
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp
          · have hgap' := hdef (j - 1) (by omega)
            rw [Nat.sub_add_cancel hj0] at hgap'
            exact mul_nonneg hd (by linarith)
      · have hq : 0 < 1 - s := by linarith
        obtain ⟨hlo, hhi⟩ := hb j hj
        constructor
        · have : l - a j ≤ ((n : ℝ) - j - 1) / ((n : ℝ) - 1) * (b (j + 1) - a j) / (1 - s) := by
            linarith
          rw [le_div_iff₀ hq] at this
          simp only [hXdef]
          linarith
        · have : b j - l ≤ (j : ℝ) / ((n : ℝ) - 1) * (b j - a (j - 1)) / (1 - s) := by
            linarith
          rw [le_div_iff₀ hq] at this
          simp only [hYdef]
          linarith
    obtain ⟨φ, hφ, hbounds⟩ := exists_pos_mem_Icc hXY
    refine ⟨fun S j => if S then 1 + φ * X j else φ * Y j, φ, ?_, hφ.ne', fun j _ => ⟨rfl, rfl⟩⟩
    intro S j hj
    cases S
    · exact (hbounds j hj).2
    · exact (hbounds j hj).1

/-- **Slope and baseline bounds for multiplayer zero-determinant strategies.** If `n ≥ 2`, the
stage payoffs `a j` of a cooperator and `b j` of a defector with `j` cooperating co-players form a
social dilemma (`IsSocialDilemma`) and `p` is a zero-determinant strategy with baseline `l`, slope
`s` and convergence factor `φ` (`IsZeroDeterminant`), then `-1/(n - 1) ≤ s ≤ 1`, and if `s < 1`
then `b_0 ≤ l ≤ a_{n-1}`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, "Zero-Determinant Strategies in Multiplayer Social Dilemmas", the bounds stated after
Eq. 6. -/
theorem IsZeroDeterminant.slope_mem_and_baseline_mem (hn : 2 ≤ n) (hsd : IsSocialDilemma n a b)
    {p : Bool → ℕ → ℝ} {φ : ℝ} (hp : IsZeroDeterminant n a b p l s φ) :
    -1 / ((n : ℝ) - 1) ≤ s ∧ s ≤ 1 ∧ (s < 1 → b 0 ≤ l ∧ l ≤ a (n - 1)) := by
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hgap : a 0 < b 1 := hsd.2.1 0 (by omega)
  rcases (exists_isZeroDeterminant_iff hn hsd).1 ⟨p, φ, hp⟩ with rfl | ⟨hs, hb⟩
  · refine ⟨?_, le_rfl, fun h => absurd h (lt_irrefl 1)⟩
    have : -1 / ((n : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hn1'
    linarith
  have hq : 0 < 1 - s := by linarith
  refine ⟨?_, hs.le, fun _ => ⟨?_, ?_⟩⟩
  · obtain ⟨hlo1, -⟩ := hb 1 (by omega)
    obtain ⟨-, hhi0⟩ := hb 0 (by omega)
    simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, sub_zero, zero_add] at hlo1 hhi0
    rw [div_self hn1'.ne', one_mul] at hhi0
    -- `b₁ - a₀ ≤ (b₁ - a₀) n / ((n - 1)(1 - s))`, so `(n - 1)(1 - s) ≤ n`.
    have hD : 0 < b 1 - a 0 := by linarith
    have key : (b 1 - a 0) * (((n : ℝ) - 1) * (1 - s)) ≤ (b 1 - a 0) * n := by
      have h := le_trans hlo1 hhi0
      have e : b 1 - a 0 ≤ (b 1 - a 0) / (1 - s) + 1 / ((n : ℝ) - 1) * (b 1 - a 0) / (1 - s) := by
        linarith
      rw [← add_div, le_div_iff₀ hq] at e
      have e' : (b 1 - a 0) * (1 - s) * ((n : ℝ) - 1) ≤
          (b 1 - a 0 + 1 / ((n : ℝ) - 1) * (b 1 - a 0)) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right e hn1'.le
      have e'' : (b 1 - a 0 + 1 / ((n : ℝ) - 1) * (b 1 - a 0)) * ((n : ℝ) - 1) =
          (b 1 - a 0) * n := by
        field_simp
        ring
      nlinarith
    have key' : ((n : ℝ) - 1) * (1 - s) ≤ n := le_of_mul_le_mul_left key hD
    rw [div_le_iff₀ hn1']
    nlinarith
  · obtain ⟨hlo, -⟩ := hb 0 (by omega)
    simpa using hlo
  · obtain ⟨-, hhi⟩ := hb (n - 1) (by omega)
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [this] at hhi
    simpa using hhi

end Feasibility

/-! ### The linear public goods game -/

section PublicGoods

variable {r c : ℝ}

/- Proportional Tit-for-Tat `p_{C,j} = p_{D,j} = j / (n - 1)` is a zero-determinant strategy of
the linear public goods game with slope `1`, convergence factor `1 / c` and any baseline. -/
theorem isZeroDeterminant_proportionalTitForTat (hn : 2 ≤ n) (hc : c ≠ 0) (l : ℝ) :
    IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c)
      (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) l 1 (1 / c) := by
  have hn1 := sub_one_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨fun S j hj => ⟨div_nonneg (Nat.cast_nonneg j) hn1'.le, ?_⟩, one_div_ne_zero hc,
    fun j _ => ⟨?_, ?_⟩⟩
  · rw [div_le_one hn1']
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    linarith
  · simp only [publicGoodsA, publicGoodsB]
    push_cast
    field_simp
    ring
  · rcases j with _ | j
    · simp
    · simp only [publicGoodsA, publicGoodsB, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/- The slope `((n - 1) r - n) / ((n - 1) r)` of ALLD and ALLC in the linear public goods
game. -/
private theorem one_sub_slope (hn : 2 ≤ n) (hr : r ≠ 0) :
    1 - (((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r) = n / (((n : ℝ) - 1) * r) := by
  have hn1 := sub_one_ne_zero hn
  field_simp
  ring

/- ALLD is a zero-determinant strategy of the linear public goods game with baseline `0`, slope
`((n - 1) r - n) / ((n - 1) r)` and convergence factor `(n - 1) r / (c n (r - 1))`. -/
theorem isZeroDeterminant_allD (hn : 2 ≤ n) (hc : c ≠ 0) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 0) 0
      ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
      (((n : ℝ) - 1) * r / (c * n * (r - 1))) := by
  have hn1 := sub_one_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr₁
  refine ⟨fun _ _ _ => ⟨by norm_num, by norm_num⟩,
    div_ne_zero (mul_ne_zero hn1 hr₀) (mul_ne_zero (mul_ne_zero hc hn0) hr1),
    fun j _ => ⟨?_, ?_⟩⟩
  · rw [one_sub_slope hn hr₀]
    simp only [publicGoodsA, publicGoodsB]
    push_cast
    field_simp
    ring
  · rw [one_sub_slope hn hr₀]
    rcases j with _ | j
    · simp [publicGoodsB]
    · simp only [publicGoodsA, publicGoodsB, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/- ALLC is a zero-determinant strategy of the linear public goods game with baseline `r c - c`,
slope `((n - 1) r - n) / ((n - 1) r)` and convergence factor `(n - 1) r / (c n (r - 1))`. -/
theorem isZeroDeterminant_allC (hn : 2 ≤ n) (hc : c ≠ 0) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 1) (r * c - c)
      ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
      (((n : ℝ) - 1) * r / (c * n * (r - 1))) := by
  have hn1 := sub_one_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr₁
  refine ⟨fun _ _ _ => ⟨by norm_num, by norm_num⟩,
    div_ne_zero (mul_ne_zero hn1 hr₀) (mul_ne_zero (mul_ne_zero hc hn0) hr1),
    fun j _ => ⟨?_, ?_⟩⟩
  · rw [one_sub_slope hn hr₀]
    simp only [publicGoodsA, publicGoodsB]
    push_cast
    field_simp
    ring
  · rw [one_sub_slope hn hr₀]
    rcases j with _ | j
    · simp only [publicGoodsA, publicGoodsB]
      push_cast
      field_simp
      ring
    · simp only [publicGoodsA, publicGoodsB, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/- The players' total long-run payoff in the linear public goods game lies in
`[0, n (r - 1) c]`. -/
private theorem sum_limit_mem (hc : 0 < c) (hr : 1 < r) (σ : Fin n → Strategy n)
    {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k)
      atTop (𝓝 (π k))) :
    ∑ k, π k ∈ Set.Icc 0 (n * ((r - 1) * c)) := by
  have hlim := tendsto_finsetSum univ fun k (_ : k ∈ univ) => hπ k
  exact isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun N =>
    sum_meanPayoff_publicGoods_mem σ hc.le hr.le N)

/- **Extortionate strategies.** In the linear public goods game with `c > 0` and `r > 1`, a
player using a zero-determinant strategy with baseline `0` and slope `0 < s < 1` earns at least
her co-players' average long-run payoff, whatever they do. -/
theorem IsZeroDeterminant.coplayer_le_of_extortionate (hn : 2 ≤ n) (hc : 0 < c) (hr : 1 < r)
    {p : Bool → ℕ → ℝ} {s φ : ℝ}
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p 0 s φ)
    (hs₀ : 0 < s) (hs₁ : s < 1) {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i))
    {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k)
      atTop (𝓝 (π k))) :
    (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) ≤ π i := by
  have hn1 := sub_one_ne_zero hn
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrel := hp.coplayer_eq_of_tendsto hn σ hσ hπ
  simp only [mul_zero, add_zero] at hrel
  have htot := (sum_limit_mem hc hr σ hπ).1
  rw [← add_sum_erase _ _ (mem_univ i)] at htot
  have hsum : ∑ k ∈ univ.erase i, π k = ((n : ℝ) - 1) * (s * π i) := by
    rw [div_eq_iff hn1] at hrel
    rw [hrel]
    ring
  rw [hsum] at htot
  have hk : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith
  have hpos : 0 ≤ π i := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hk
    linarith
  rw [hrel]
  nlinarith

/- **Generous strategies.** In the linear public goods game with `c > 0` and `r > 1`, a player
using a zero-determinant strategy with baseline `r c - c` and slope `0 < s < 1` earns at most
her co-players' average long-run payoff, whatever they do. -/
theorem IsZeroDeterminant.le_coplayer_of_generous (hn : 2 ≤ n) (hc : 0 < c) (hr : 1 < r)
    {p : Bool → ℕ → ℝ} {s φ : ℝ}
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p (r * c - c) s φ)
    (hs₀ : 0 < s) (hs₁ : s < 1) {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i))
    {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k)
      atTop (𝓝 (π k))) :
    π i ≤ (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) := by
  have hn1 := sub_one_ne_zero hn
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrel := hp.coplayer_eq_of_tendsto hn σ hσ hπ
  have htot := (sum_limit_mem hc hr σ hπ).2
  rw [← add_sum_erase _ _ (mem_univ i)] at htot
  have hsum : ∑ k ∈ univ.erase i, π k =
      ((n : ℝ) - 1) * (s * π i + (1 - s) * (r * c - c)) := by
    rw [div_eq_iff hn1] at hrel
    rw [hrel]
    ring
  rw [hsum] at htot
  have hk : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith
  have hle : π i ≤ r * c - c := by
    by_contra h
    have := mul_pos (sub_pos.2 (not_le.1 h)) hk
    nlinarith
  rw [hrel]
  nlinarith

end PublicGoods

/-- **Payoff relations enforced by zero-determinant strategies in multiplayer social dilemmas.**
Let `n ≥ 2` players play the iterated game with stage payoffs `a j` for a cooperator and `b j` for
a defector when `j` co-players cooperate, and write `π_k(N)` for player `k`'s mean payoff over the
first `N` rounds (`meanPayoff`) and `π_{-i}(N) = (∑_{k ≠ i} π_k(N)) / (n - 1)`.

1. If `p` is a zero-determinant strategy with baseline `l`, slope `s` and convergence factor `φ`
  (`IsZeroDeterminant`), player `i` uses it (`IsMemoryOne`) and the other players use any
  behaviour strategies, then `|π_{-i}(N) - (s π_i(N) + (1 - s) l)| ≤ 1 / (|φ| N)` for every
  `N ≥ 1`; and if every `π_k(N)` converges to some `π_k`, then
  `(∑_{k ≠ i} π_k) / (n - 1) = s π_i + (1 - s) l`.
2. If every player `k` uses a zero-determinant strategy with the same baseline `l` and slope
  `s`, where `s ≠ 1` and `(n - 1) s ≠ -1`, and every `π_k(N)` converges to some `π_k`, then
  every `π_k` is `l`. If every player uses the same zero-determinant strategy `p`, with
  baseline `l` and slope `s ≠ 1`, from the second round on, and cooperates in the first round
  with the same probability `p₀` (`memoryOne`), then every `π_k(N)` converges to `l`.
3. In the linear public goods game, `a j = r c (j + 1) / n - c` and `b j = r c j / n` with
  `c > 0` and `r > 1`: the payoffs form a social dilemma (`IsSocialDilemma`); proportional
  Tit-for-Tat, `p_{C,j} = p_{D,j} = j / (n - 1)`, is a zero-determinant strategy with slope `1`,
  convergence factor `1 / c` and any baseline, and if player `i` uses it and every `π_k(N)`
  converges to some `π_k`, then `(∑_{k ≠ i} π_k) / (n - 1) = π_i`; under the same convergence,
  a player using a zero-determinant strategy with baseline `0` and slope `0 < s < 1` has
  `π_i ≥ (∑_{k ≠ i} π_k) / (n - 1)`, and one using a zero-determinant strategy with baseline
  `r c - c` and slope `0 < s < 1` has `π_i ≤ (∑_{k ≠ i} π_k) / (n - 1)`; and ALLD (all
  entries `0`) and ALLC (all entries `1`) are zero-determinant strategies with slope
  `((n - 1) r - n) / ((n - 1) r)`, convergence factor `(n - 1) r / (c n (r - 1))` and baselines
  `0` and `r c - c`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, J. Theor. Biol. 374 (2015), 115–124,
Section 2.2, Eqs. (1)–(2) and Table 2; C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl.
Acad. Sci. USA 111 (2014), 16425–16430, Eqs. 1–5 and 7. -/
theorem zeroDeterminant_payoff_relations (hn : 2 ≤ n) :
    (∀ (a b : ℕ → ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ), IsZeroDeterminant n a b p l s φ →
      ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        (∀ N : ℕ, 0 < N →
          |(∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
            (s * meanPayoff a b σ N i + (1 - s) * l)| ≤ 1 / (|φ| * N)) ∧
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = s * π i + (1 - s) * l) ∧
    (∀ (a b : ℕ → ℝ) (p : Fin n → Bool → ℕ → ℝ) (l s : ℝ) (φ : Fin n → ℝ), s ≠ 1 →
      ((n : ℝ) - 1) * s ≠ -1 → (∀ k, IsZeroDeterminant n a b (p k) l s (φ k)) →
      ∀ σ : Fin n → Strategy n, (∀ k, IsMemoryOne k (p k) (σ k)) →
      ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) →
        ∀ k, π k = l) ∧
    (∀ (a b : ℕ → ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ) (hp : IsZeroDeterminant n a b p l s φ),
      s ≠ 1 → ∀ (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (k : Fin n),
        Tendsto (fun N => meanPayoff a b (fun m => memoryOne m p p₀ hp.1 hp₀) N k) atTop
          (𝓝 l)) ∧
    ∀ r c : ℝ, 0 < c → 1 < r →
      IsSocialDilemma n (publicGoodsA n r c) (publicGoodsB n r c) ∧
      (∀ l, IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c)
        (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) l 1 (1 / c)) ∧
      (∀ (i : Fin n) (σ : Fin n → Strategy n),
        IsMemoryOne i (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = π i) ∧
      (∀ (p : Bool → ℕ → ℝ) (s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p 0 s φ → 0 < s → s < 1 →
        ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) ≤ π i) ∧
      (∀ (p : Bool → ℕ → ℝ) (s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p (r * c - c) s φ →
        0 < s → s < 1 →
        ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          π i ≤ (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1)) ∧
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 0) 0
        ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
        (((n : ℝ) - 1) * r / (c * n * (r - 1))) ∧
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 1) (r * c - c)
        ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
        (((n : ℝ) - 1) * r / (c * n * (r - 1))) := by
  refine ⟨fun a b p l s φ hp i σ hσ =>
      ⟨fun N hN => hp.abs_coplayer_sub_le hn σ hσ hN, fun π hπ =>
        hp.coplayer_eq_of_tendsto hn σ hσ hπ⟩,
    fun a b p l s φ hs₁ hs₂ hp σ hσ π hπ k => IsZeroDeterminant.eq_baseline_of_tendsto hn hs₁ hs₂
      hp σ hσ hπ k,
    fun a b p l s φ hp hs p₀ hp₀ k => hp.tendsto_meanPayoff_memoryOne hn hs hp₀ k,
    fun r c hc hr => ⟨isSocialDilemma_publicGoods (by omega) hc hr,
      fun l => isZeroDeterminant_proportionalTitForTat hn hc.ne' l, fun i σ hσ π hπ => ?_,
      fun p s φ hp hs₀ hs₁ i σ hσ π hπ => hp.coplayer_le_of_extortionate hn hc hr hs₀ hs₁ σ hσ hπ,
      fun p s φ hp hs₀ hs₁ i σ hσ π hπ => hp.le_coplayer_of_generous hn hc hr hs₀ hs₁ σ hσ hπ,
      isZeroDeterminant_allD hn hc.ne' (by linarith) hr.ne',
      isZeroDeterminant_allC hn hc.ne' (by linarith) hr.ne'⟩⟩
  have h := (isZeroDeterminant_proportionalTitForTat hn hc.ne' 0).coplayer_eq_of_tendsto
    hn σ hσ hπ
  simpa using h

end Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
