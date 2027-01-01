/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.KellyAllocation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Learners in the lottery contest

Players $1, \dots, n$, with $n \ge 2$, spend efforts $x_1, \dots, x_n \ge 0$ on a prize worth $1$,
which they share in proportion to their efforts; nothing is shared when every effort is $0$. This
is Kelly's mechanism with capacity $1$ and linear utilities. Do players who learn without regret,
or a mediator who correlates their efforts, spend less in total than the pure Nash equilibrium?

* `contest`: Kelly's mechanism with capacity $1$ and utility $z \mapsto z$ for each of $n$ players.
* `isPriceAnticipatingEquilibrium_iff`: for $n \ge 2$, a profile of efforts is a pure Nash
  equilibrium if and only if every effort is $(n - 1)/n^2$, and then each payoff is $1/n^2$.
* `ae_eq_of_isCCE`: for $n \ge 2$, in every coarse correlated equilibrium with integrable efforts
  each player spends $(n - 1)/n^2$ almost surely.
* `abs_sqrt_sub_le`: for $n \ge 2$ and a real $\varepsilon \le 1/(n(n - 1))$, every coarse
  correlated $\varepsilon$-equilibrium with integrable efforts has mean total effort $M$ with
  $|\sqrt{(n - 1)M/n} - (n - 1)/n| \le \sqrt{(n - 1)\varepsilon/n}$.
* `eq_of_regret_nonpos`: for $n \ge 2$, in $T \ge 1$ rounds with regrets at most $0$ against every
  fixed effort, each player spends $(n - 1)/n^2$ in every round.
* `abs_sqrt_average_sub_le`: for $n \ge 2$, a real $\varepsilon \le 1/(n(n - 1))$ and $T \ge 1$
  rounds with regrets at most $\varepsilon T$, the average total effort $M$ satisfies the same
  bound.

**Reading.** Neither a mediator nor learning lowers the total effort: every coarse correlated
equilibrium with integrable efforts, and every history of $T \ge 1$ rounds without positive regret,
plays the pure Nash equilibrium, with total effort $(n - 1)/n$. For two players and
$\varepsilon = 1/32$ the mean total effort of a coarse correlated $\varepsilon$-equilibrium with
integrable efforts lies in $[9/32, 25/32]$.

## References

* G. Tullock, *Efficient rent seeking*, in J. M. Buchanan, R. D. Tollison and G. Tullock (eds.),
  *Toward a theory of the rent-seeking society*, Texas A&M University Press (1980).
* F. Szidarovszky and K. Okuguchi, *On the existence and uniqueness of pure Nash equilibrium in
  rent-seeking games*, Games and Economic Behavior 18 (1997).
* E. Even-Dar, Y. Mansour, and U. Nadav, *On the convergence of regret minimization dynamics in
  concave games*, STOC 2009.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.KellyLearners

open Kelly

/-- **The lottery contest of $n$ players for a prize worth $1$.** Kelly's mechanism with capacity
$1$ and the utility $z \mapsto z$ for every player: a player who spends $x_j$ while the others spend
$x_k$ receives the share $x_j / \sum_k x_k$ of the prize, $0$ when every effort is $0$, and earns
this share minus $x_j$.

Source: in substance G. Tullock, *Efficient rent seeking*, in J. M. Buchanan, R. D. Tollison and
G. Tullock (eds.), *Toward a theory of the rent-seeking society*, Texas A&M University Press (1980);
written here as an instance of Kelly's mechanism, as notation. -/
def contest (n : ℕ) : Model (Fin n) := ⟨1, one_pos, fun _ z => z⟩

variable {n : ℕ}

/-! ### Payoffs -/

-- The payoff of a player: its share of the prize minus its effort.
private theorem payoff_eq (b : Fin n → ℝ≥0) (j : Fin n) :
    (contest n).payoff b j = (b j : ℝ) / totalBid b - b j := by
  simp [Model.payoff, Model.allocation, contest]

-- The total effort of the other players.
private theorem totalBid_sub_nonneg (b : Fin n → ℝ≥0) (j : Fin n) :
    0 ≤ totalBid b - b j := by
  unfold totalBid
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
  exact Finset.sum_nonneg fun k _ => (b k).2

-- The total effort after player `j` alone changes its effort to `w`.
private theorem totalBid_update [DecidableEq (Fin n)] (b : Fin n → ℝ≥0) (j : Fin n)
    (w : ℝ≥0) : totalBid (Function.update b j w) = w + (totalBid b - b j) := by
  unfold totalBid
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _
    (Finset.mem_univ j), Function.update_self, add_sub_cancel_left]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

-- The payoff of player `j` after it alone changes its effort to `w`.
private theorem payoff_update (b : Fin n → ℝ≥0) (j : Fin n) (w : ℝ≥0) :
    (contest n).payoff (Function.update b j w) j = w / (w + (totalBid b - b j)) - w := by
  rw [payoff_eq, totalBid_update, Function.update_self]

-- The payoffs add up to at most one minus the total effort.
private theorem sum_payoff_le (b : Fin n → ℝ≥0) :
    ∑ j, (contest n).payoff b j ≤ 1 - totalBid b := by
  simp only [payoff_eq, Finset.sum_sub_distrib, ← Finset.sum_div]
  change (∑ j, (b j : ℝ)) / totalBid b - totalBid b ≤ 1 - totalBid b
  rcases (totalBid_nonneg b).eq_or_lt with h | h
  · rw [show (∑ j, (b j : ℝ)) = totalBid b from rfl, ← h]
    simp
  · rw [show (∑ j, (b j : ℝ)) = totalBid b from rfl, div_self h.ne']

/-! ### A second-order identity -/

-- The gap between `w / (w + s)` and its tangent at `m`.
private noncomputable def gap (w s m : ℝ) : ℝ :=
  w / (w + s) - w / (w + m) + w * (s - m) / (w + m) ^ 2

-- The gap as a nonnegative fraction.
private theorem gap_eq {w s m : ℝ} (hw : 0 < w) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    gap w s m = w * (s - m) ^ 2 / ((w + s) * (w + m) ^ 2) := by
  unfold gap
  have h1 : w + s ≠ 0 := by positivity
  have h2 : w + m ≠ 0 := by positivity
  field_simp
  ring

-- The gap is nonnegative.
private theorem gap_nonneg {w s m : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hm : 0 ≤ m) : 0 ≤ gap w s m := by
  rcases hw.eq_or_lt with h | h
  · subst h; simp [gap]
  · rw [gap_eq h hs hm]; positivity

-- The gap vanishes only at the point of tangency.
private theorem eq_of_gap_eq_zero {w s m : ℝ} (hw : 0 < w) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (h : gap w s m = 0) : s = m := by
  rw [gap_eq hw hs hm, div_eq_zero_iff] at h
  rcases h with h | h
  · have : (s - m) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hw.ne'
      · exact h'
    nlinarith [sq_nonneg (s - m)]
  · exfalso
    have : 0 < (w + s) * (w + m) ^ 2 := by positivity
    linarith

/-! ### Means -/

variable {μ : Measure (Fin n → ℝ≥0)}

-- The total effort is measurable.
private theorem measurable_totalBid : Measurable fun b : Fin n → ℝ≥0 => totalBid b :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).coe_nnreal_real

-- A measurable function with values in `[0, 1]` is integrable.
private theorem integrable_of_mem [IsFiniteMeasure μ] {f : (Fin n → ℝ≥0) → ℝ} (hf : Measurable f)
    (h : ∀ b, 0 ≤ f b ∧ f b ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun b => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h b).1]; exact (h b).2)

-- The share `w / (w + s)` lies in `[0, 1]` for `w, s ≥ 0`.
private theorem share_mem {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) : 0 ≤ w / (w + s) ∧ w / (w + s) ≤ 1 :=
  ⟨div_nonneg hw (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

-- The total effort is integrable when the efforts are.
private theorem integrable_totalBid (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ) :
    Integrable (fun b => totalBid b) μ :=
  integrable_finsetSum _ fun j _ => hint j

-- The share of a fixed effort is integrable.
private theorem integrable_share [IsFiniteMeasure μ] (w : ℝ≥0) (j : Fin n) :
    Integrable (fun b : Fin n → ℝ≥0 => (w : ℝ) / (w + (totalBid b - b j))) μ :=
  integrable_of_mem (measurable_const.div (measurable_const.add (measurable_totalBid.sub
    (measurable_pi_apply j).coe_nnreal_real)))
    fun b => share_mem w.coe_nonneg (totalBid_sub_nonneg b j)

-- The payoffs are integrable when the efforts are.
private theorem integrable_payoff [IsFiniteMeasure μ]
    (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ) (j : Fin n) :
    Integrable (fun b => (contest n).payoff b j) μ := by
  simp only [payoff_eq]
  refine (integrable_of_mem ((measurable_pi_apply j).coe_nnreal_real.div measurable_totalBid)
    fun b => ?_).sub (hint j)
  have h := share_mem (b j).coe_nonneg (totalBid_sub_nonneg b j)
  have e : (b j : ℝ) + (totalBid b - b j) = totalBid b := by ring
  rw [e] at h
  exact h

-- The mean payoff of a fixed effort.
private theorem integral_payoff_update [IsFiniteMeasure μ] (j : Fin n) (w : ℝ≥0) :
    ∫ b, (contest n).payoff (Function.update b j w) j ∂μ =
      ∫ b, (w : ℝ) / (w + (totalBid b - b j)) ∂μ - (w : ℝ) * μ.real Set.univ := by
  simp only [payoff_update]
  rw [integral_sub (integrable_share w j) (integrable_const _), integral_const, smul_eq_mul,
    mul_comm]

/-! ### Coarse correlated equilibria -/

-- The total effort is at most `1 + n ε` and positive.
private theorem total_bounds [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ) {ε : ℝ} (hε : ε < 3 / 4)
    (hcce : ∀ j (w : ℝ≥0), ∫ b, (contest n).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest n).payoff b j ∂μ + ε) :
    0 < ∫ b, totalBid b ∂μ ∧ ∫ b, totalBid b ∂μ ≤ 1 + n * ε := by
  have hU : ∀ j, -ε ≤ ∫ b, (contest n).payoff b j ∂μ := fun j => by
    have h := hcce j 0
    rw [integral_payoff_update] at h
    simp at h
    linarith
  have hsum : ∑ j, ∫ b, (contest n).payoff b j ∂μ ≤ 1 - ∫ b, totalBid b ∂μ := by
    rw [← integral_finsetSum _ fun j _ => integrable_payoff hint j]
    calc ∫ b, ∑ j, (contest n).payoff b j ∂μ ≤ ∫ b, (1 - totalBid b) ∂μ :=
          integral_mono (integrable_finsetSum _ fun j _ => integrable_payoff hint j)
            ((integrable_const 1).sub (integrable_totalBid hint)) fun b => sum_payoff_le b
      _ = 1 - ∫ b, totalBid b ∂μ := by
          rw [integral_sub (integrable_const 1) (integrable_totalBid hint)]; simp
  have hle : -(n * ε) ≤ ∑ j, ∫ b, (contest n).payoff b j ∂μ := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hU j
    simpa [Finset.sum_const, Finset.card_univ] using this
  refine ⟨?_, by linarith⟩
  -- with no effort at all, a small effort wins the whole prize
  by_contra hM
  push Not at hM
  have hM0 : ∫ b, totalBid b ∂μ = 0 :=
    le_antisymm hM (integral_nonneg fun b => totalBid_nonneg b)
  have hae : ∀ᵐ b ∂μ, totalBid b = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun b => totalBid_nonneg b)
      (integrable_totalBid hint)).1 hM0
    filter_upwards [this] with b hb using hb
  have hj : ∀ j : Fin n, ∀ᵐ b ∂μ, (b j : ℝ) = 0 := fun j => by
    filter_upwards [hae] with b hb
    have := totalBid_sub_nonneg b j
    exact le_antisymm (by linarith) (b j).2
  have j0 : Fin n := ⟨0, by omega⟩
  have h := hcce j0 (1 / 4)
  rw [integral_payoff_update] at h
  have h1 : ∫ b, ((1 / 4 : ℝ≥0) : ℝ) / ((1 / 4 : ℝ≥0) + (totalBid b - b j0)) ∂μ = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    · filter_upwards [hae, hj j0] with b hb hb'
      rw [hb, hb']
      norm_num
  have h2 : ∫ b, (contest n).payoff b j0 ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [hae, hj j0] with b hb hb'
      rw [payoff_eq, hb, hb']
      simp
  rw [h1, h2] at h
  norm_num at h
  linarith

-- The deviation of every player to the effort `√t - t`, with `t` the mean effort of the rivals
-- averaged over the players.
private theorem key [IsProbabilityMeasure μ]
    (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ) {ε : ℝ}
    (hcce : ∀ j (w : ℝ≥0), ∫ b, (contest n).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest n).payoff b j ∂μ + ε)
    (hn : 2 ≤ n) {t : ℝ} (ht : t = (n - 1) * (∫ b, totalBid b ∂μ) / n) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    n * (1 - √t) ^ 2 + ∑ j, (∫ b, gap (√t - t) (totalBid b - b j)
      (∫ b, totalBid b ∂μ - ∫ b, (b j : ℝ) ∂μ) ∂μ +
        gap (√t - t) (∫ b, totalBid b ∂μ - ∫ b, (b j : ℝ) ∂μ) t) ≤
      1 - ∫ b, totalBid b ∂μ + n * ε := by
  set M := ∫ b, totalBid b ∂μ with hM
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hMsum : M = ∑ j, ∫ b, (b j : ℝ) ∂μ := integral_finsetSum _ fun j _ => hint j
  have hst : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hw : 0 ≤ √t - t := by
    have : √t ≤ 1 := by rw [Real.sqrt_le_one]; exact ht1
    nlinarith
  set w := √t - t with hwdef
  set wN : ℝ≥0 := ⟨w, hw⟩
  have hwN : (wN : ℝ) = w := rfl
  -- the deviation of player `j`
  have hdev : ∀ j, ∫ b, (contest n).payoff (Function.update b j wN) j ∂μ =
      ∫ b, gap w (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ +
        gap w (M - ∫ b, (b j : ℝ) ∂μ) t + (w / (w + t) - w * ((M - ∫ b, (b j : ℝ) ∂μ) - t) /
          (w + t) ^ 2) - w := by
    intro j
    set m := M - ∫ b, (b j : ℝ) ∂μ
    have hS : ∫ b, (totalBid b - b j) ∂μ = m := integral_sub (integrable_totalBid hint) (hint j)
    have hpt : ∀ b : Fin n → ℝ≥0, w / (w + (totalBid b - b j)) =
        gap w (totalBid b - b j) m + w / (w + m) - w * ((totalBid b - b j) - m) / (w + m) ^ 2 :=
      fun b => by unfold gap; ring
    have hint_gap : Integrable (fun b => gap w (totalBid b - b j) m) μ := by
      unfold gap
      exact (((integrable_share wN j).sub (integrable_const _)).add
        ((((integrable_totalBid hint).sub (hint j)).sub (integrable_const m)).const_mul w
          |>.div_const _))
    have hSint : Integrable (fun b : Fin n → ℝ≥0 => totalBid b - b j) μ :=
      (integrable_totalBid hint).sub (hint j)
    have hlinInt : Integrable (fun b : Fin n → ℝ≥0 =>
        w * ((totalBid b - b j) - m) / (w + m) ^ 2) μ :=
      ((hSint.sub (integrable_const m)).const_mul w).div_const _
    have hlin0 : ∫ b, w * ((totalBid b - b j) - m) / (w + m) ^ 2 ∂μ = 0 := by
      rw [integral_div, integral_const_mul, integral_sub hSint (integrable_const m), hS,
        integral_const]
      simp
    have hc : ∫ b, (w / (w + m) - w * ((totalBid b - b j) - m) / (w + m) ^ 2) ∂μ = w / (w + m) := by
      rw [integral_sub (integrable_const _) hlinInt, integral_const, hlin0]
      simp
    have hcInt : Integrable (fun b : Fin n → ℝ≥0 =>
        w / (w + m) - w * ((totalBid b - b j) - m) / (w + m) ^ 2) μ :=
      (integrable_const _).sub hlinInt
    have e : (fun b : Fin n → ℝ≥0 => w / (w + (totalBid b - b j))) = fun b =>
        gap w (totalBid b - b j) m + (w / (w + m) - w * ((totalBid b - b j) - m) / (w + m) ^ 2) :=
      funext fun b => by rw [hpt b]; ring
    rw [integral_payoff_update, probReal_univ, mul_one, hwN, e, integral_add hint_gap hcInt, hc]
    unfold gap
    ring
  -- sum over the players
  have hsum : ∑ j, ∫ b, (contest n).payoff b j ∂μ ≤ 1 - M := by
    rw [← integral_finsetSum _ fun j _ => integrable_payoff hint j]
    calc ∫ b, ∑ j, (contest n).payoff b j ∂μ ≤ ∫ b, (1 - totalBid b) ∂μ :=
          integral_mono (integrable_finsetSum _ fun j _ => integrable_payoff hint j)
            ((integrable_const 1).sub (integrable_totalBid hint)) fun b => sum_payoff_le b
      _ = 1 - M := by
          rw [integral_sub (integrable_const 1) (integrable_totalBid hint)]; simp [hM]
  have hcce' := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcce j wN
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcce'
  simp only [hdev] at hcce'
  have hlin : ∑ j : Fin n, ((M - ∫ b, (b j : ℝ) ∂μ) - t) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hMsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ht]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hval : w / (w + t) - w = (1 - √t) ^ 2 := by
    have hwt : w + t = √t := by rw [hwdef]; ring
    have hdiv : w / √t = 1 - √t := by
      rw [div_eq_iff hs0.ne', hwdef]
      linear_combination hst
    rw [hwt, hdiv, hwdef]
    linear_combination (-1 : ℝ) * hst
  have hexp : ∑ j : Fin n, (∫ b, gap w (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ +
      gap w (M - ∫ b, (b j : ℝ) ∂μ) t + (w / (w + t) - w * ((M - ∫ b, (b j : ℝ) ∂μ) - t) /
        (w + t) ^ 2) - w) =
      ∑ j : Fin n, (∫ b, gap w (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ +
        gap w (M - ∫ b, (b j : ℝ) ∂μ) t) + n * (1 - √t) ^ 2 := by
    rw [← hval]
    have : ∀ j : Fin n, (∫ b, gap w (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ +
        gap w (M - ∫ b, (b j : ℝ) ∂μ) t + (w / (w + t) - w * ((M - ∫ b, (b j : ℝ) ∂μ) - t) /
          (w + t) ^ 2) - w) =
        (∫ b, gap w (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ +
          gap w (M - ∫ b, (b j : ℝ) ∂μ) t) + (w / (w + t) - w) -
          w / (w + t) ^ 2 * ((M - ∫ b, (b j : ℝ) ∂μ) - t) := fun j => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hlin,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp] at hcce'
  linarith

-- The mean effort of the rivals of each player is nonnegative.
private theorem rival_nonneg (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ)
    (j : Fin n) : 0 ≤ ∫ b, totalBid b ∂μ - ∫ b, (b j : ℝ) ∂μ := by
  rw [← integral_sub (integrable_totalBid hint) (hint j)]
  exact integral_nonneg fun b => totalBid_sub_nonneg b j

-- For `0 ≤ t ≤ 1`, the effort `√t - t` is nonnegative.
private theorem sqrt_sub_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ √t - t := by
  have h1 : √t ≤ 1 := by rw [Real.sqrt_le_one]; exact ht1
  have h2 := Real.mul_self_sqrt ht0
  nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.2 h1)]

-- With `ε ≤ 1 / (n (n - 1))`, the averaged rival effort `t` lies in `(0, 1]`.
private theorem t_mem [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ) {ε : ℝ}
    (hε : ε ≤ 1 / (n * (n - 1)))
    (hcce : ∀ j (w : ℝ≥0), ∫ b, (contest n).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest n).payoff b j ∂μ + ε) :
    0 < (n - 1) * (∫ b, totalBid b ∂μ) / n ∧ (n - 1) * (∫ b, totalBid b ∂μ) / n ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hε1 : (n : ℝ) * (n - 1) * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε (by nlinarith : (0 : ℝ) ≤ n * (n - 1))
    rwa [mul_one_div_cancel (by positivity)] at this
  have hε' : ε < 3 / 4 := by
    by_contra h
    push Not at h
    have h2 : (2 : ℝ) ≤ n * (n - 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ ε)]
  obtain ⟨hM0, hM1⟩ := total_bounds hn hint hε' hcce
  refine ⟨div_pos (mul_pos (by linarith) hM0) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  nlinarith

-- The quadratic step: `n (1 - y)² ≤ 1 - M + n ε` with `y² = (n - 1) M / n`.
private theorem quad_step {N y M ε : ℝ} (hN : 2 ≤ N) (hy : y ^ 2 = (N - 1) * M / N)
    (h : N * (1 - y) ^ 2 ≤ 1 - M + N * ε) : (N * y - (N - 1)) ^ 2 ≤ N * (N - 1) * ε := by
  have hN0 : N ≠ 0 := by linarith
  have hM : (N - 1) * M = N * y ^ 2 := by rw [hy]; field_simp
  nlinarith

/-- **In the lottery contest with $n \ge 2$ players and a prize worth $1$, every coarse correlated
$\varepsilon$-equilibrium with integrable efforts, for a real $\varepsilon \le 1/(n(n - 1))$, has
mean total effort $M$ with $|\sqrt{(n - 1)M/n} - (n - 1)/n| \le \sqrt{(n - 1)\varepsilon/n}$.**
Player $j$ spends the effort $x_j \ge 0$ and earns $x_j / (x_1 + \dots + x_n) - x_j$, where the
share is $0$ when every effort is $0$. Let $\mu$ be a probability law of the profile of efforts with
integrable efforts such that for each player $j$ and every effort $w \ge 0$, the mean payoff of $j$
when it chooses $w$ instead is at most its mean payoff plus $\varepsilon$. Then the bound holds, its
right side being $0$ for $\varepsilon < 0$.

Source: in substance E. Even-Dar, Y. Mansour, and U. Nadav, *On the convergence of regret
minimization dynamics in concave games*, STOC 2009, for the argument that bounds the mean payoff of
a fixed deviation by convexity in the efforts of the others. Derived here: the bound with
$\varepsilon$. -/
theorem abs_sqrt_sub_le [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ) {ε : ℝ}
    (hε : ε ≤ 1 / (n * (n - 1)))
    (hcce : ∀ j (w : ℝ≥0), ∫ b, (contest n).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest n).payoff b j ∂μ + ε) :
    |√((n - 1) * (∫ b, totalBid b ∂μ) / n) - (n - 1) / n| ≤ √((n - 1) * ε / n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ht0, ht1⟩ := t_mem hn hint hε hcce
  have hk := key hint hcce hn rfl ht0 ht1
  set t := (n - 1) * (∫ b, totalBid b ∂μ) / n with ht
  have hw := sqrt_sub_nonneg ht0.le ht1
  have hgaps : 0 ≤ ∑ j, (∫ b, gap (√t - t) (totalBid b - b j)
      (∫ b, totalBid b ∂μ - ∫ b, (b j : ℝ) ∂μ) ∂μ +
        gap (√t - t) (∫ b, totalBid b ∂μ - ∫ b, (b j : ℝ) ∂μ) t) :=
    Finset.sum_nonneg fun j _ => add_nonneg (integral_nonneg fun b =>
      gap_nonneg hw (totalBid_sub_nonneg b j) (rival_nonneg hint j))
      (gap_nonneg hw (rival_nonneg hint j) ht0.le)
  have hq := quad_step (M := ∫ b, totalBid b ∂μ) (ε := ε) hn' (Real.sq_sqrt ht0.le) (by linarith)
  apply Real.abs_le_sqrt
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have e : (√t - (n - 1) / n) ^ 2 = (n * √t - (n - 1)) ^ 2 / n ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (pow_pos (by linarith) 2)]
  calc (n * √t - (n - 1)) ^ 2 ≤ n * (n - 1) * ε := hq
    _ = (n - 1) * ε / n * n ^ 2 := by field_simp

/-- **In the lottery contest with $n \ge 2$ players and a prize worth $1$, in every coarse
correlated equilibrium with integrable efforts each player spends $(n - 1)/n^2$ almost surely.**
Player $j$ spends the effort $x_j \ge 0$ and earns $x_j / (x_1 + \dots + x_n) - x_j$, where the
share is $0$ when every effort is $0$. Let $\mu$ be a probability law of the profile of efforts with
integrable efforts such that no player raises its mean payoff by choosing a fixed $w \ge 0$ instead.
Then $\mu$-almost surely $x_j = (n - 1)/n^2$ for every $j$.

Source: in substance E. Even-Dar, Y. Mansour, and U. Nadav, *On the convergence of regret
minimization dynamics in concave games*, STOC 2009, for the fact that in a socially concave game the
mean profile of a coarse correlated equilibrium is a Nash equilibrium; linear resource allocation
games such as this one are among their examples. Derived here: the efforts are almost surely equal
to their means. -/
theorem ae_eq_of_isCCE [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (hint : ∀ j, Integrable (fun b : Fin n → ℝ≥0 => (b j : ℝ)) μ)
    (hcce : ∀ j (w : ℝ≥0), ∫ b, (contest n).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest n).payoff b j ∂μ) :
    ∀ᵐ b ∂μ, ∀ j, (b j : ℝ) = (n - 1) / n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcce0 : ∀ j (w : ℝ≥0), ∫ b, (contest n).payoff (Function.update b j w) j ∂μ ≤
      ∫ b, (contest n).payoff b j ∂μ + 0 := fun j w => by rw [add_zero]; exact hcce j w
  obtain ⟨ht0, ht1⟩ := t_mem hn hint (one_div_nonneg.2 (by nlinarith)) hcce0
  have hk := key hint hcce0 hn rfl ht0 ht1
  set M := ∫ b, totalBid b ∂μ with hM
  set t := (n - 1) * M / n with ht
  have hst : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hw0 := sqrt_sub_nonneg ht0.le ht1
  have hterm : ∀ j, 0 ≤ ∫ b, gap (√t - t) (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ +
      gap (√t - t) (M - ∫ b, (b j : ℝ) ∂μ) t := fun j =>
    add_nonneg (integral_nonneg fun b => gap_nonneg hw0 (totalBid_sub_nonneg b j)
      (rival_nonneg hint j)) (gap_nonneg hw0 (rival_nonneg hint j) ht0.le)
  -- the quadratic identity
  have hMt : (n - 1) * M = n * √t ^ 2 := by rw [Real.sq_sqrt ht0.le, ht]; field_simp
  have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j
  have hq : ((n : ℝ) - 1) * (n * (1 - √t) ^ 2 - (1 - M)) = (n * √t - (n - 1)) ^ 2 := by
    linear_combination hMt
  have hle : (n : ℝ) * (1 - √t) ^ 2 - (1 - M) ≤ 0 := by
    simp only [mul_zero, add_zero] at hk
    linarith
  have hy : (n * √t - (n - 1)) ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [← hq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
  have hsum0 : ∑ j, (∫ b, gap (√t - t) (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ +
      gap (√t - t) (M - ∫ b, (b j : ℝ) ∂μ) t) = 0 := by
    refine le_antisymm ?_ hsum
    have h0 : (n : ℝ) * (1 - √t) ^ 2 - (1 - M) = 0 := by
      rw [hy] at hq
      rcases mul_eq_zero.1 hq with h | h
      · exact absurd h hn1
      · exact h
    simp only [mul_zero, add_zero] at hk
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 hsum0
  have hsqrt : √t = (n - 1) / n := by
    have : (n : ℝ) * √t - (n - 1) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hy
    field_simp
    linarith
  have ht' : t = (n - 1) ^ 2 / n ^ 2 := by rw [← hst, hsqrt]; ring
  have hw : 0 < √t - t := by
    rw [hsqrt, ht', show ((n : ℝ) - 1) / n - (n - 1) ^ 2 / n ^ 2 = (n - 1) / n ^ 2 by
      field_simp; ring]
    exact div_pos (by linarith) (by positivity)
  -- the rivals' efforts are constant
  have hS : ∀ j, ∀ᵐ b ∂μ, totalBid b - b j = t := by
    intro j
    have hj := hzero j (Finset.mem_univ j)
    have hpos : 0 ≤ ∫ b, gap (√t - t) (totalBid b - b j) (M - ∫ b, (b j : ℝ) ∂μ) ∂μ :=
      integral_nonneg fun b => gap_nonneg hw0 (totalBid_sub_nonneg b j) (rival_nonneg hint j)
    have hpos' := gap_nonneg hw0 (rival_nonneg hint j) ht0.le
    have hmt : M - ∫ b, (b j : ℝ) ∂μ = t :=
      eq_of_gap_eq_zero hw (rival_nonneg hint j) ht0.le (by linarith)
    have hint_gap : Integrable (fun b => gap (√t - t) (totalBid b - b j)
        (M - ∫ b, (b j : ℝ) ∂μ)) μ := by
      unfold gap
      exact (((integrable_share ⟨√t - t, hw0⟩ j).sub (integrable_const _)).add
        ((((integrable_totalBid hint).sub (hint j)).sub (integrable_const _)).const_mul _
          |>.div_const _))
    have h3 := (integral_eq_zero_iff_of_nonneg (fun b =>
      gap_nonneg hw0 (totalBid_sub_nonneg b j) (rival_nonneg hint j)) hint_gap).1
        (by linarith)
    filter_upwards [h3] with b hb
    rw [← hmt]
    exact eq_of_gap_eq_zero hw (totalBid_sub_nonneg b j) (rival_nonneg hint j) hb
  filter_upwards [ae_all_iff.2 hS] with b hb j
  -- the total effort is `n t / (n - 1)`
  have hsum' : ∑ k, (totalBid b - b k) = (n - 1) * totalBid b := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold totalBid
    ring
  have hnt : ∑ k : Fin n, (totalBid b - b k) = n * t := by
    simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot : (n - 1) * totalBid b = n * t := by rw [← hsum', hnt]
  have hbj := hb j
  rw [ht'] at htot hbj
  have : (b j : ℝ) = totalBid b - (n - 1) ^ 2 / n ^ 2 := by linarith
  rw [this]
  have htot' : totalBid b = n * ((n - 1) ^ 2 / n ^ 2) / (n - 1) := by
    rw [eq_div_iff hn1]
    linarith
  rw [htot']
  field_simp
  ring

/-! ### Pure Nash equilibria -/

/-- **In the lottery contest with $n \ge 2$ players and a prize worth $1$, a profile of efforts is a
pure Nash equilibrium if and only if every effort is $(n - 1)/n^2$, and then each payoff is
$1/n^2$.** Player $j$ spends the effort $x_j \ge 0$ and earns $x_j / (x_1 + \dots + x_n) - x_j$,
where the share is $0$ when every effort is $0$. No player raises its payoff by changing its own
effort alone if and only if $x_j = (n - 1)/n^2$ for every $j$; at that profile each player earns
$1/n^2$.

Source: in substance G. Tullock, *Efficient rent seeking*, in J. M. Buchanan, R. D. Tollison and
G. Tullock (eds.), *Toward a theory of the rent-seeking society*, Texas A&M University Press (1980),
for the equilibrium efforts, and F. Szidarovszky and K. Okuguchi, *On the existence and uniqueness
of pure Nash equilibrium in rent-seeking games*, Games and Economic Behavior 18 (1997), for
uniqueness. Derived here: the proof through coarse correlated equilibria. -/
theorem isPriceAnticipatingEquilibrium_iff (hn : 2 ≤ n) (b : Fin n → ℝ≥0) :
    ((contest n).IsPriceAnticipatingEquilibrium b ↔ ∀ j, (b j : ℝ) = (n - 1) / n ^ 2) ∧
      ((∀ j, (b j : ℝ) = (n - 1) / n ^ 2) → ∀ j, (contest n).payoff b j = 1 / n ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  -- the payoffs at the equal efforts `(n - 1) / n²`
  have htot : ∀ b : Fin n → ℝ≥0, (∀ j, (b j : ℝ) = (n - 1) / n ^ 2) →
      totalBid b = (n - 1) / n := fun b hb => by
    unfold totalBid
    simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpay : ∀ b : Fin n → ℝ≥0, (∀ j, (b j : ℝ) = (n - 1) / n ^ 2) →
      ∀ j, (contest n).payoff b j = 1 / n ^ 2 := fun b hb j => by
    rw [payoff_eq, htot b hb, hb j]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨⟨fun h => ?_, fun hb => ?_⟩, hpay b⟩
  · -- the point mass at a pure Nash equilibrium is a coarse correlated equilibrium
    rw [Model.isPriceAnticipatingEquilibrium_iff] at h
    have hae := ae_eq_of_isCCE (μ := Measure.dirac b) hn
      (fun j => integrable_dirac (by simp)) fun j w => by
        rw [integral_dirac, integral_dirac]
        exact h j w
    rw [ae_dirac_eq, Filter.eventually_pure] at hae
    exact hae
  · rw [Model.isPriceAnticipatingEquilibrium_iff]
    intro j w
    rw [payoff_update, hpay b hb j, htot b hb, hb j]
    set a : ℝ := (n - 1) / n with ha
    have ha0 : 0 < a := div_pos (by linarith) (by linarith)
    have hS : (n - 1 : ℝ) / n - (n - 1) / n ^ 2 = a ^ 2 := by
      rw [ha]; field_simp
    have h1n : (1 : ℝ) / n ^ 2 = (1 - a) ^ 2 := by
      rw [ha]; field_simp; ring
    rw [hS, h1n]
    have hD : 0 < (w : ℝ) + a ^ 2 := by positivity
    rw [div_sub' hD.ne', div_le_iff₀ hD]
    nlinarith [sq_nonneg ((w : ℝ) + a ^ 2 - a)]

/-! ### Learners -/

-- The empirical law of `T ≥ 1` rounds of efforts.
private theorem empirical_facts {T : ℕ} [NeZero T] (play : Fin T → Fin n → ℝ≥0) :
    IsProbabilityMeasure (∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t)) ∧
    (∀ f : (Fin n → ℝ≥0) → ℝ, Integrable f (∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t))) ∧
    ∀ f : (Fin n → ℝ≥0) → ℝ, ∫ b, f b ∂(∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t)) =
      (∑ t, f (play t)) / T := by
  have hTinv : (T : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp [NeZero.ne T])
  refine ⟨⟨?_⟩, fun f => integrable_finsetSum_measure.2 fun t _ =>
    (integrable_dirac (by simp)).smul_measure hTinv, fun f => ?_⟩
  · simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [NeZero.ne T]) (by simp)
  · rw [integral_finsetSum_measure fun t _ => (integrable_dirac (by simp)).smul_measure hTinv]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_eq_div]

/-- **In $T \ge 1$ rounds of the lottery contest with $n \ge 2$ players and a prize worth $1$,
regrets at most $0$ against every fixed effort force every player to spend $(n - 1)/n^2$ in every
round.** Player $j$ spends the effort $x_j \ge 0$ and earns $x_j / (x_1 + \dots + x_n) - x_j$, where
the share is $0$ when every effort is $0$. The regret of player $j$ against an effort $w \ge 0$ is
its total payoff when it spends $w$ in every round, the other efforts unchanged, minus its total
payoff. If every such regret is at most $0$, then $x_j(t) = (n - 1)/n^2$ for every round $t$ and
player $j$.

Source: derived here, from the coarse correlated equilibria applied to the empirical law of the
rounds, in which each round has mass at least $1/T$. -/
theorem eq_of_regret_nonpos (hn : 2 ≤ n) {T : ℕ} [NeZero T] (play : Fin T → Fin n → ℝ≥0)
    (hreg : ∀ j (w : ℝ≥0), ∑ t, (contest n).payoff (Function.update (play t) j w) j -
      ∑ t, (contest n).payoff (play t) j ≤ 0) (t : Fin T) (j : Fin n) :
    (play t j : ℝ) = (n - 1) / n ^ 2 := by
  obtain ⟨hprob, hintμ, hav⟩ := empirical_facts play
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hae := ae_eq_of_isCCE hn (fun j => hintμ _) fun j w => by
    rw [hav, hav]
    exact div_le_div_of_nonneg_right (by linarith [hreg j w]) hT.le
  -- a round has mass at least `1 / T` in the empirical law
  by_contra hne
  rw [ae_iff] at hae
  have hmem : play t ∈ {b : Fin n → ℝ≥0 | ¬ ∀ j, (b j : ℝ) = (n - 1) / n ^ 2} :=
    fun h => hne (h j)
  have hle : (T : ℝ≥0∞)⁻¹ * Measure.dirac (play t)
      {b : Fin n → ℝ≥0 | ¬ ∀ j, (b j : ℝ) = (n - 1) / n ^ 2} ≤ 0 := by
    rw [← hae]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.single_le_sum (f := fun t' => (T : ℝ≥0∞)⁻¹ * Measure.dirac (play t')
      {b : Fin n → ℝ≥0 | ¬ ∀ j, (b j : ℝ) = (n - 1) / n ^ 2}) (fun _ _ => bot_le)
      (Finset.mem_univ t)
  rw [Measure.dirac_apply_of_mem hmem, mul_one, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at hle
  exact ENNReal.natCast_ne_top T hle

/-- **In $T \ge 1$ rounds of the lottery contest with $n \ge 2$ players and a prize worth $1$,
regrets at most $\varepsilon T$ against every fixed effort, for a real
$\varepsilon \le 1/(n(n - 1))$, give an average total effort $M$ with
$|\sqrt{(n - 1)M/n} - (n - 1)/n| \le \sqrt{(n - 1)\varepsilon/n}$.** Player $j$ spends the effort
$x_j \ge 0$ and earns $x_j / (x_1 + \dots + x_n) - x_j$, where the share is $0$ when every effort is
$0$. The regret of player $j$ against an effort $w \ge 0$ is its total payoff when it spends $w$ in
every round, the other efforts unchanged, minus its total payoff. If every such regret is at most
$\varepsilon T$, the bound holds for $M = \frac{1}{T} \sum_t \sum_j x_j(t)$.

Source: derived here, from the bound for coarse correlated $\varepsilon$-equilibria applied to the
empirical law of the rounds. -/
theorem abs_sqrt_average_sub_le (hn : 2 ≤ n) {T : ℕ} [NeZero T] (play : Fin T → Fin n → ℝ≥0)
    {ε : ℝ} (hε : ε ≤ 1 / (n * (n - 1)))
    (hreg : ∀ j (w : ℝ≥0), ∑ t, (contest n).payoff (Function.update (play t) j w) j -
      ∑ t, (contest n).payoff (play t) j ≤ T * ε) :
    |√((n - 1) * ((∑ t, totalBid (play t)) / T) / n) - (n - 1) / n| ≤ √((n - 1) * ε / n) := by
  obtain ⟨hprob, hintμ, hav⟩ := empirical_facts play
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have h := abs_sqrt_sub_le hn (fun j => hintμ _) hε fun j w => by
    rw [hav, hav]
    have key : (∑ t, (contest n).payoff (Function.update (play t) j w) j) / T -
        (∑ t, (contest n).payoff (play t) j) / T ≤ ε := by
      rw [← sub_div, div_le_iff₀ hT]; linarith [hreg j w]
    linarith
  rwa [hav (fun b => totalBid b)] at h

end MathlibExt.GameTheory.MechanismDesign.KellyLearners
