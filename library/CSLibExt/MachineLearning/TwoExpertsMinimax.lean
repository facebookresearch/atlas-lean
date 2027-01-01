/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BalancedAdversaryRegret
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Central
import MathlibExt.Analysis.Sequences.ArithmeticSubsequences
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Analysis.Real.Pi.Wallis

/-!
# The exact minimax regret against two constant forecasts

A forecaster sees binary outcomes one at a time. Before each outcome it chooses a probability $p$ of
predicting $1$ and pays $|p - y|$ when the outcome is $y$. It is compared with the better of the two
constant forecasts, $0$ in every round and $1$ in every round. What is the least regret that a
forecaster can guarantee on every sequence of length $T$, and which forecaster guarantees it?

The forecaster is a policy on two experts with complementary losses: in round $t$ expert $0$ loses
$y_t$ and expert $1$ loses $1 - y_t$. A policy chooses, in each round, weights on the two experts
from the losses of the earlier rounds; its regret on $y$ is its expected loss minus the smaller of
the total losses of the two experts. Write $S_k$ for a sum of $k$ independent uniform random signs
$\pm 1$, $E$ for the mean, and $V_T = E|S_T|/2$.

* `outcomeLosses`: the losses of the two experts on an outcome sequence.
* `walkAbs`: $E|d + S_m|$, as an average over the $2^m$ sign sequences.
* `minimaxValue`: $V_T$.
* `equalizer`: the policy that puts weight $\tfrac12 + \tfrac14 (E|d + 1 + S_k| - E|d - 1 + S_k|)$
  on expert $1$, where $d$ is the number of earlier ones minus the number of earlier zeros and $k$
  the number of later rounds.
* `policyRegret_outcomeLosses`: the regret of a policy on $y$ is $\sum_t |p_t - y_t|$ minus the
  smaller of the numbers of ones and zeros of $y$, where $p_t$ is its weight on expert $1$.
* `policyRegret_equalizer`: for every $T \ge 0$, the regret of the equalizing policy is $V_T$ on
  every outcome sequence of length $T$.
* `sum_policyRegret_div`: for every $T \ge 0$, every policy has average regret $V_T$ over the $2^T$
  outcome sequences.
* `minimaxValue_eq_iInf_iSup`: for every $T \ge 0$, every policy has regret at least $V_T$ on some
  sequence, and the least worst-case regret over all policies is the minimum $V_T$, attained by the
  equalizing policy.
* `minimaxValue_closed_form`: for all $m, T \ge 0$, $V_{2m} = m \binom{2m}{m} / 4^m$,
  $V_{2m+1} = (2m+1) \binom{2m}{m} / (2 \cdot 4^m) = V_{2m+2}$ and
  $\sqrt{T/8} \le V_T \le \sqrt{T}/2$.
* `tendsto_minimaxValue_div_sqrt`: $V_T / \sqrt{T} \to 1/\sqrt{2\pi}$.

**Reading.** Against the better of the two constant forecasts, with the absolute loss, the least
regret that a forecaster can guarantee on every binary sequence of length $T \ge 0$ is exactly
$V_T = E|S_T|/2$: between $\sqrt{T/8}$ and $\sqrt{T}/2$ for every $T$, and $V_T/\sqrt{T}$ tends to
$1/\sqrt{2\pi} \approx 0.399$. The equalizing policy guarantees it, and its regret is the same
number on every one of the $2^T$ sequences, so that no sequence is harder for it than another. No
policy has a smaller average regret over the $2^T$ sequences.

Not claimed: the value for more than two experts or for other losses.

## References

* T. M. Cover, *Behavior of sequential predictors of binary sequences*, Transactions of the 4th
  Prague Conference on Information Theory, Statistical Decision Functions, Random Processes, 1965.
* A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017 (authors'
  version of 13 December 2016, Section 18.5).
* P. Diaconis and S. Zabell, *Closed form summation for classical distributions: variations on a
  theme of de Moivre*, Statistical Science 6 (1991).
* S. J. Szarek, *On the best constants in the Khinchin inequality*, Studia Mathematica 58 (1976).
-/

@[expose] public section

open Finset Convexity Filter Topology
open scoped ENNReal
open MathlibExt.GameTheory.Regret MathlibExt.GameTheory.Regret.BalancedAdversary
open MathlibExt.GameTheory.InteractiveEpistemology

namespace Cslib.MachineLearning.TwoExpertsMinimax

/-- **Losses of the two constant forecasts.** For $T \ge 0$ and an outcome sequence
$y \in \{0, 1\}^T$, expert $0$, the constant forecast $0$, loses $y_t$ in round $t$, and expert $1$,
the constant forecast $1$, loses $1 - y_t$; each loss is written as a truth value, true for loss
$1$.

Source: the two constant forecasts of T. M. Cover, *Behavior of sequential predictors of binary
sequences*, Transactions of the 4th Prague Conference on Information Theory, Statistical Decision
Functions, Random Processes, 1965; written here as two experts with binary losses, as in A. R.
Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017, Section 18.5. -/
def outcomeLosses {T : ℕ} (y : Fin T → Bool) : Fin T → Fin 2 → Bool :=
  fun t i ↦ if i = 0 then y t else !y t

/-- **Mean distance from $0$ of a shifted sum of signs.** For $m \ge 0$ and real $d$, the average of
$|d + z_1 + \dots + z_m|$ over the $2^m$ sequences $z \in \{-1, 1\}^m$; it is the mean $E|d + S_m|$
for a sum $S_m$ of $m$ independent uniform random signs.

Source: introduced here as notation. -/
noncomputable def walkAbs (m : ℕ) (d : ℝ) : ℝ :=
  (∑ z : Fin m → Bool, |d + ∑ i, (if z i then 1 else -1 : ℝ)|) / 2 ^ m

/-- **The value of two experts.** For $T \ge 0$, $V_T = E|S_T|/2$, half the average of
$|z_1 + \dots + z_T|$ over the $2^T$ sequences $z \in \{-1, 1\}^T$; $V_0 = 0$.

Source: the least worst-case regret of T. M. Cover, *Behavior of sequential predictors of binary
sequences*, Transactions of the 4th Prague Conference on Information Theory, Statistical Decision
Functions, Random Processes, 1965, and in substance of A. R. Karlin and Y. Peres, *Game Theory,
Alive*, American Mathematical Society, 2017, Section 18.5; written here as an average over sign
sequences. -/
noncomputable def minimaxValue (T : ℕ) : ℝ := walkAbs T 0 / 2

/-! ### The walk -/

-- `E|d + S_0| = |d|`.
private theorem walkAbs_zero (d : ℝ) : walkAbs 0 d = |d| := by
  simp [walkAbs]

-- One more sign: `E|d + S_{m+1}| = (E|d + 1 + S_m| + E|d - 1 + S_m|) / 2`.
private theorem walkAbs_succ (m : ℕ) (d : ℝ) :
    walkAbs (m + 1) d = (walkAbs m (d + 1) + walkAbs m (d - 1)) / 2 := by
  unfold walkAbs
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ite_true,
    Bool.false_eq_true, ite_false, pow_succ]
  have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_ <;> ring_nf

-- The difference of two shifted walks is at most `2` in absolute value.
private theorem abs_walkAbs_sub_le (m : ℕ) (d : ℝ) :
    |walkAbs m (d + 1) - walkAbs m (d - 1)| ≤ 2 := by
  unfold walkAbs
  have h2 : (0 : ℝ) < 2 ^ m := pow_pos two_pos _
  rw [← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2, ← Finset.sum_sub_distrib]
  calc |∑ z : Fin m → Bool, (|d + 1 + ∑ i, (if z i then 1 else -1 : ℝ)| -
        |d - 1 + ∑ i, (if z i then 1 else -1 : ℝ)|)|
      ≤ ∑ z : Fin m → Bool, |(|d + 1 + ∑ i, (if z i then 1 else -1 : ℝ)| -
        |d - 1 + ∑ i, (if z i then 1 else -1 : ℝ)|)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : Fin m → Bool, (2 : ℝ) := Finset.sum_le_sum fun z _ ↦ by
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
        rw [show d + 1 + ∑ i, (if z i then 1 else -1 : ℝ) - (d - 1 + ∑ i, (if z i then 1 else -1))
          = 2 by ring, abs_two]
    _ = 2 * 2 ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The equalizing strategy -/

-- The weight on expert `1`, the constant forecast `1`, lies in `[0, 1]`.
private theorem eqWeight_mem (m : ℕ) (d : ℝ) :
    0 ≤ 1 / 2 + (walkAbs m (d + 1) - walkAbs m (d - 1)) / 4 ∧
      1 / 2 + (walkAbs m (d + 1) - walkAbs m (d - 1)) / 4 ≤ 1 := by
  have h := abs_le.1 (abs_walkAbs_sub_le m d)
  constructor <;> linarith [h.1, h.2]

/-- **The equalizing policy.** For a horizon $T \ge 0$ and a round $t \in \{0, \dots, T-1\}$, let
$d$ be the number of rounds $s < t$ in which expert $0$ had loss $1$ minus the number in which it
had loss $0$, and let $k = T - t - 1$. The policy puts weight
$p = \tfrac12 + \tfrac14 (E|d + 1 + S_k| - E|d - 1 + S_k|)$ on expert $1$ and $1 - p$ on expert $0$,
where $S_k$ is a sum of $k$ independent uniform random signs; $0 \le p \le 1$.

Source: in substance T. M. Cover, *Behavior of sequential predictors of binary sequences*,
Transactions of the 4th Prague Conference on Information Theory, Statistical Decision Functions,
Random Processes, 1965; the formula with the mean distances of sums of signs is written here. -/
noncomputable def equalizer (T : ℕ) : Policy (Fin 2) T := fun t h ↦
  StdSimplex.ofWeights
    ![1 - (1 / 2 + (walkAbs (T - t - 1) ((∑ s, if h s 0 then 1 else -1) + 1) -
        walkAbs (T - t - 1) ((∑ s, if h s 0 then 1 else -1) - 1)) / 4),
      1 / 2 + (walkAbs (T - t - 1) ((∑ s, if h s 0 then 1 else -1) + 1) -
        walkAbs (T - t - 1) ((∑ s, if h s 0 then 1 else -1) - 1)) / 4]
    (fun i ↦ by
      have := eqWeight_mem (T - t - 1) (∑ s, if h s 0 then 1 else -1)
      fin_cases i <;> simp <;> linarith [this.1, this.2])
    (by simp)

/-! ### The regret of a forecaster -/

-- The least of two numbers indexed by `Fin 2`.
private theorem inf'_fin_two (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (inf'_le _ (mem_univ 0)) (inf'_le _ (mem_univ 1))
  · refine le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **On the losses of the two constant forecasts, the regret of a policy is its total absolute
error minus the smaller of the numbers of ones and zeros.** Let $T \ge 0$ and $y \in \{0, 1\}^T$; in
round $t$ expert $0$ loses $y_t$ and expert $1$ loses $1 - y_t$. Let a policy choose in each round
$t$, from the losses of the rounds before $t$, weights $1 - p_t$ and $p_t$ on experts $0$ and $1$;
its regret on $y$ is $\sum_t ((1 - p_t) y_t + p_t (1 - y_t))$ minus the smaller of the total losses
$n_1$ and $n_0$ of the two experts, where $n_1$ and $n_0$ are the numbers of rounds with $y_t = 1$
and with $y_t = 0$. Then the regret equals $\sum_t |p_t - y_t| - \min(n_1, n_0)$.

Source: T. M. Cover, *Behavior of sequential predictors of binary sequences*, Transactions of the
4th Prague Conference on Information Theory, Statistical Decision Functions, Random Processes, 1965,
states the game with the absolute loss $|p_t - y_t|$; the identity with the regret on two experts is
derived here. -/
theorem policyRegret_outcomeLosses {T : ℕ} (π : Policy (Fin 2) T) (y : Fin T → Bool) :
    policyRegret π (outcomeLosses y) =
      ∑ t, |(π t (Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le
        (outcomeLosses y))).weights 1 - (if y t then 1 else 0)| -
        min ((univ.filter (fun t ↦ y t = true)).card : ℝ)
          ((univ.filter (fun t ↦ y t = false)).card : ℝ) := by
  unfold policyRegret externalRegret expectedLoss
  rw [inf'_fin_two]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    set w := (π t (Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le
      (outcomeLosses y))).weights
    have htot : w 0 + w 1 = 1 := by
      have := (π t (Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le
        (outcomeLosses y))).total_of_fintype
      rwa [Fin.sum_univ_two] at this
    have h0 : 0 ≤ w 0 := StdSimplex.weights_nonneg 0
    have h1 : 0 ≤ w 1 := StdSimplex.weights_nonneg 1
    rw [Fin.sum_univ_two]
    simp only [loss, outcomeLosses, Fin.isValue, ite_true, one_ne_zero, ite_false]
    cases y t
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, mul_zero, mul_one,
        zero_add, sub_zero]
      rw [abs_of_nonneg h1]
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
        add_zero]
      rw [abs_of_nonpos (by linarith)]
      linarith
  · congr 1
    · simp only [cumulativeLoss, loss, outcomeLosses, Fin.isValue, ite_true]
      rw [Finset.sum_boole]
    · simp only [cumulativeLoss, loss, outcomeLosses, Fin.isValue, one_ne_zero, ite_false]
      rw [Finset.sum_boole]
      simp only [Bool.not_eq_true']

/-! ### The equalizer's regret -/

-- The weight that the equalizer gives expert `1` in round `t` on the outcomes `y`.
private theorem equalizer_weight_one {T : ℕ} (y : Fin T → Bool) (t : Fin T) :
    (equalizer T t (Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le
      (outcomeLosses y))).weights 1 =
      1 / 2 + (walkAbs (T - t - 1) ((∑ s ∈ range t, if h : s < T then
          (if y ⟨s, h⟩ then 1 else -1) else 0) + 1) -
        walkAbs (T - t - 1) ((∑ s ∈ range t, if h : s < T then
          (if y ⟨s, h⟩ then 1 else -1) else 0) - 1)) / 4 := by
  have hd : (∑ s : Fin t, if Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le
      (outcomeLosses y) s 0 then (1 : ℝ) else -1) =
      ∑ s ∈ range t, if h : s < T then (if y ⟨s, h⟩ then 1 else -1) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ if h : s < T then
      (if y ⟨s, h⟩ then (1 : ℝ) else -1) else 0) t.val]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : (s : ℕ) < T := s.isLt.trans t.isLt
    simp only [Fin.take_apply, outcomeLosses, Fin.isValue, ite_true, dite_eq_left hs]
    rfl
  simp only [equalizer, StdSimplex.ofWeights_weights, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hd]

/-- **For every horizon $T \ge 0$, the regret of the equalizing policy is $E|S_T|/2$ on every
outcome sequence of length $T$.** Let $y \in \{0, 1\}^T$; in round $t$ expert $0$ loses $y_t$ and
expert $1$ loses $1 - y_t$. In round $t$ let $d_t$ be the number of rounds $s < t$ with $y_s = 1$
minus the number with $y_s = 0$, let $k = T - t - 1$, and let the policy put weight
$p_t = \tfrac12 + \tfrac14 (E|d_t + 1 + S_k| - E|d_t - 1 + S_k|)$ on expert $1$ and $1 - p_t$ on
expert $0$, where $S_k$ is a sum of $k$ independent uniform random signs. Then
$\sum_t |p_t - y_t| - \min(n_1, n_0) = E|S_T|/2$, where $n_1$ and $n_0$ are the numbers of rounds
with $y_t = 1$ and with $y_t = 0$: the regret is the same number on every one of the $2^T$
sequences.

Source: in substance T. M. Cover, *Behavior of sequential predictors of binary sequences*,
Transactions of the 4th Prague Conference on Information Theory, Statistical Decision Functions,
Random Processes, 1965, and in substance A. R. Karlin and Y. Peres, *Game Theory, Alive*, American
Mathematical Society, 2017, Section 18.5. -/
theorem policyRegret_equalizer (T : ℕ) (y : Fin T → Bool) :
    policyRegret (equalizer T) (outcomeLosses y) = minimaxValue T := by
  set Y : ℕ → ℝ := fun s ↦ if h : s < T then (if y ⟨s, h⟩ then 1 else -1) else 0 with hY
  set e : ℕ → ℝ := fun s ↦ if h : s < T then
    |(equalizer T ⟨s, h⟩ (Fin.take (α := fun _ ↦ Fin 2 → Bool) s h.le
      (outcomeLosses y))).weights 1 - (if y ⟨s, h⟩ then 1 else 0)| else 0 with he
  -- the potential is constant along the rounds
  have key : ∀ k, k ≤ T → (∑ s ∈ range k, e s) + walkAbs (T - k) (∑ s ∈ range k, Y s) / 2 -
      k / 2 = walkAbs T 0 / 2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkT : k < T := hk
      have h := ih hkT.le
      have hw := equalizer_weight_one y ⟨k, hkT⟩
      simp only at hw
      have hT : T - k = (T - k - 1) + 1 := by omega
      rw [hT, walkAbs_succ] at h
      have hek : e k = |(equalizer T ⟨k, hkT⟩ (Fin.take (α := fun _ ↦ Fin 2 → Bool) k hkT.le
          (outcomeLosses y))).weights 1 - (if y ⟨k, hkT⟩ then 1 else 0)| := by
        simp only [he, dite_eq_left hkT]
      have hYk : Y k = if y ⟨k, hkT⟩ then 1 else -1 := by simp only [hY, dite_eq_left hkT]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hek, hYk,
        show T - (k + 1) = T - k - 1 by omega, hw]
      set D := ∑ s ∈ range k, Y s
      set A := walkAbs (T - k - 1) (D + 1)
      set B := walkAbs (T - k - 1) (D - 1)
      have hm := eqWeight_mem (T - k - 1) D
      push_cast
      cases hy : y ⟨k, hkT⟩
      · simp only [Bool.false_eq_true, ite_false, sub_zero]
        rw [abs_of_nonneg hm.1, show D + -1 = D - 1 by ring]
        linarith
      · simp only [ite_true]
        rw [abs_of_nonpos (by linarith [hm.2])]
        linarith
  have hfin := key T le_rfl
  rw [Nat.sub_self, walkAbs_zero] at hfin
  rw [policyRegret_outcomeLosses, minimaxValue, ← hfin]
  have hL : (∑ t : Fin T, |(equalizer T t (Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le
      (outcomeLosses y))).weights 1 - (if y t then 1 else 0)|) = ∑ s ∈ range T, e s := by
    rw [← Fin.sum_univ_eq_sum_range e T]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [he, dite_eq_left t.isLt]
  have hDT : (∑ s ∈ range T, Y s) = ((univ.filter (fun t ↦ y t = true)).card : ℝ) -
      (univ.filter (fun t ↦ y t = false)).card := by
    rw [← Fin.sum_univ_eq_sum_range Y T]
    simp only [hY, Fin.is_lt, dite_eq_left, Fin.eta]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    simp only [mul_one, mul_neg, Bool.not_eq_true]
    ring
  have hsum : ((univ.filter (fun t ↦ y t = true)).card : ℝ) +
      (univ.filter (fun t ↦ y t = false)).card = T := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
      (fun t ↦ y t = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [hL, hDT]
  rcases le_total ((univ.filter (fun t ↦ y t = true)).card : ℝ)
    (univ.filter (fun t ↦ y t = false)).card with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hle, abs_of_nonneg (by linarith)]
    linarith

/-! ### Fair coins -/

-- The law of the loss arrays of fair coin outcomes.
private noncomputable def coinLaw (T : ℕ) : PMF (Fin T → Fin 2 → Bool) :=
  PMF.ofFintype (fun x ↦ ∑ y : Fin T → Bool, if outcomeLosses y = x then (2 ^ T : ℝ≥0∞)⁻¹ else 0)
    (by
      change ∑ x : Fin T → Fin 2 → Bool, ∑ y : Fin T → Bool,
        (if outcomeLosses y = x then (2 ^ T : ℝ≥0∞)⁻¹ else 0) = 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact ENNReal.mul_inv_cancel (by simp) (by simp))

-- The weights of the law as real numbers.
private theorem coinLaw_toReal (T : ℕ) (x : Fin T → Fin 2 → Bool) :
    (coinLaw T x).toReal =
      ∑ y : Fin T → Bool, if outcomeLosses y = x then ((2 : ℝ) ^ T)⁻¹ else 0 := by
  rw [coinLaw, PMF.ofFintype_apply, ENNReal.toReal_sum (fun y _ ↦ by split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

-- Expectations under the law are averages over the `2 ^ T` outcome sequences.
private theorem expect_coinLaw (T : ℕ) (g : (Fin T → Fin 2 → Bool) → ℝ) :
    (coinLaw T).expect g = (∑ y : Fin T → Bool, g (outcomeLosses y)) / 2 ^ T := by
  rw [PMF.expect_eq_sum]
  simp only [coinLaw_toReal, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

-- Flipping the losses of round `t`.
private def flipRound {T : ℕ} (t : Fin T) (x : Fin T → Fin 2 → Bool) : Fin T → Fin 2 → Bool :=
  Function.update x t fun i ↦ !x t i

-- Flipping twice changes nothing.
private theorem flipRound_flipRound {T : ℕ} (t : Fin T) (x : Fin T → Fin 2 → Bool) :
    flipRound t (flipRound t x) = x := by
  ext s i
  by_cases h : s = t
  · subst h; simp [flipRound]
  · simp [flipRound, Function.update_of_ne h]

-- Flipping round `t` of the losses of `y` gives the losses of `y` with outcome `t` flipped.
private theorem flipRound_outcomeLosses {T : ℕ} (t : Fin T) (y : Fin T → Bool) :
    flipRound t (outcomeLosses y) = outcomeLosses (Function.update y t (!y t)) := by
  ext s i
  by_cases h : s = t
  · subst h; fin_cases i <;> simp [flipRound, outcomeLosses]
  · simp [flipRound, outcomeLosses, Function.update_of_ne h]

-- The law does not change when round `t` is flipped.
private theorem coinLaw_flipRound {T : ℕ} (t : Fin T) (x : Fin T → Fin 2 → Bool) :
    coinLaw T (flipRound t x) = coinLaw T x := by
  simp only [coinLaw, PMF.ofFintype_apply]
  let e : (Fin T → Bool) ≃ (Fin T → Bool) :=
    { toFun := fun y ↦ Function.update y t (!y t)
      invFun := fun y ↦ Function.update y t (!y t)
      left_inv := fun y ↦ by ext s; by_cases h : s = t <;> simp_all [Function.update_of_ne]
      right_inv := fun y ↦ by ext s; by_cases h : s = t <;> simp_all [Function.update_of_ne] }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have : (outcomeLosses (e y) = flipRound t x) ↔ (outcomeLosses y = x) := by
    change outcomeLosses (Function.update y t (!y t)) = flipRound t x ↔ _
    rw [← flipRound_outcomeLosses]
    constructor
    · intro h
      rw [← flipRound_flipRound t (outcomeLosses y), h, flipRound_flipRound]
    · intro h; rw [h]
  simp only [this]

-- Flipping round `t` keeps the history before round `t`.
private theorem take_flipRound {T : ℕ} (t : Fin T) (x : Fin T → Fin 2 → Bool) :
    Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le (flipRound t x) =
      Fin.take (α := fun _ ↦ Fin 2 → Bool) t.val t.isLt.le x := by
  ext s i
  have hne : Fin.castLE t.isLt.le s ≠ t := fun h ↦
    (Nat.ne_of_lt s.isLt) (by simpa using congrArg Fin.val h)
  simp [Fin.take_apply, flipRound, Function.update_of_ne hne]

-- The fair coin law is balanced.
private theorem isBalanced_coinLaw (T : ℕ) : IsBalanced (coinLaw T) := by
  intro t x _ i j
  have key : ∀ i j : Fin 2, ∑ y ∈ cellFinset (Setoid.ker (Fin.take (α := fun _ ↦ Fin 2 → Bool)
      t.val t.isLt.le)) x, (coinLaw T y).toReal * loss y t i =
      ∑ y ∈ cellFinset (Setoid.ker (Fin.take (α := fun _ ↦ Fin 2 → Bool)
        t.val t.isLt.le)) x, (coinLaw T y).toReal * loss y t j := by
    have h01 : ∑ y ∈ cellFinset (Setoid.ker (Fin.take (α := fun _ ↦ Fin 2 → Bool)
        t.val t.isLt.le)) x, (coinLaw T y).toReal * loss y t 0 =
        ∑ y ∈ cellFinset (Setoid.ker (Fin.take (α := fun _ ↦ Fin 2 → Bool)
          t.val t.isLt.le)) x, (coinLaw T y).toReal * loss y t 1 := by
      refine Finset.sum_nbij' (flipRound t) (flipRound t) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        (fun y _ ↦ flipRound_flipRound t y) (fun y _ ↦ flipRound_flipRound t y) (fun y _ ↦ ?_)
      · simp only [mem_cellFinset, Setoid.ker_def] at hy ⊢
        rw [take_flipRound]; exact hy
      · simp only [mem_cellFinset, Setoid.ker_def] at hy ⊢
        rw [take_flipRound]; exact hy
      · rw [coinLaw_flipRound]
        by_cases h0 : (coinLaw T y).toReal = 0
        · rw [h0, zero_mul, zero_mul]
        · obtain ⟨z, hz⟩ : ∃ z, outcomeLosses z = y := by
            by_contra hn
            push Not at hn
            apply h0
            rw [coinLaw_toReal]
            exact Finset.sum_eq_zero fun z _ ↦ by rw [ite_eq_right_iff.2 fun h ↦ absurd h (hn z)]
          subst hz
          congr 1
          simp [loss, flipRound, outcomeLosses]
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01
    · exact h01.symm
    · rfl
  unfold condExpCell
  rw [key i j]

/-! ### Every strategy has the same average regret -/

/-- **For every horizon $T \ge 0$, every policy on the losses of the two constant forecasts has
average regret $E|S_T|/2$ over the $2^T$ outcome sequences.** In round $t$ expert $0$ loses $y_t$
and expert $1$ loses $1 - y_t$. Let a policy choose in each round, from the losses of the earlier
rounds, a weight $p_t \in [0, 1]$ on expert $1$ and $1 - p_t$ on expert $0$; its regret on $y$ is
$\sum_t |p_t - y_t| - \min(n_1, n_0)$, where $n_1$ and $n_0$ are the numbers of rounds with
$y_t = 1$ and with $y_t = 0$. Then the average of the regret over all $y \in \{0, 1\}^T$ equals
$E|S_T|/2$, for a sum $S_T$ of $T$ independent uniform random signs.

Source: a case of A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society,
2017 (authors' version of 13 December 2016), Section 18.5.3, p. 325, formula (18.16), with
independent fair coins as outcomes. -/
theorem sum_policyRegret_div (T : ℕ) (π : Policy (Fin 2) T) :
    (∑ y : Fin T → Bool, policyRegret π (outcomeLosses y)) / 2 ^ T = minimaxValue T := by
  have h := expected_regret_two (isBalanced_coinLaw T) π
  rw [expect_coinLaw, expect_coinLaw] at h
  rw [h, minimaxValue, walkAbs]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [zero_add]
  congr 1
  simp only [cumulativeLoss, loss, outcomeLosses, Fin.isValue, ite_true, one_ne_zero, ite_false,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  cases y t <;> norm_num

/-! ### The minimax value -/

/-- **For every horizon $T \ge 0$, every policy on the losses of the two constant forecasts has
regret at least $E|S_T|/2$ on some outcome sequence, and the least worst-case regret over all
policies is the minimum $E|S_T|/2$, attained by the equalizing policy.** In round $t$ expert $0$
loses $y_t$ and expert $1$ loses $1 - y_t$. Let a policy choose in each round, from the losses of
the earlier rounds, a weight $p_t \in [0, 1]$ on expert $1$ and $1 - p_t$ on expert $0$; its regret
on $y$ is $\sum_t |p_t - y_t| - \min(n_1, n_0)$, where $n_1$ and $n_0$ are the numbers of rounds
with $y_t = 1$ and with $y_t = 0$. Let $S_T$ be a sum of $T$ independent uniform random signs. Then

1. every policy has regret at least $E|S_T|/2$ on some $y \in \{0, 1\}^T$;
2. the infimum over all policies of the largest regret over $y \in \{0, 1\}^T$ is $E|S_T|/2$;
3. the largest regret over $y$ of the policy with
   $p_t = \tfrac12 + \tfrac14 (E|d_t + 1 + S_{T-t-1}| - E|d_t - 1 + S_{T-t-1}|)$, where $d_t$ is the
   number of rounds $s < t$ with $y_s = 1$ minus the number with $y_s = 0$, is $E|S_T|/2$.

Source: T. M. Cover, *Behavior of sequential predictors of binary sequences*, Transactions of the
4th Prague Conference on Information Theory, Statistical Decision Functions, Random Processes, 1965,
and in substance A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society,
2017, Section 18.5. -/
theorem minimaxValue_eq_iInf_iSup (T : ℕ) :
    (∀ π : Policy (Fin 2) T, ∃ y, minimaxValue T ≤ policyRegret π (outcomeLosses y)) ∧
    (⨅ π : Policy (Fin 2) T, ⨆ y, policyRegret π (outcomeLosses y)) = minimaxValue T ∧
    (⨆ y, policyRegret (equalizer T) (outcomeLosses y)) = minimaxValue T := by
  have heq : (⨆ y, policyRegret (equalizer T) (outcomeLosses y)) = minimaxValue T := by
    simp only [policyRegret_equalizer, ciSup_const]
  have hex : ∀ π : Policy (Fin 2) T, ∃ y, minimaxValue T ≤ policyRegret π (outcomeLosses y) := by
    intro π
    by_contra hn
    push Not at hn
    have hlt : ∑ y : Fin T → Bool, policyRegret π (outcomeLosses y) <
        ∑ _y : Fin T → Bool, minimaxValue T :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hn y
    have h := sum_policyRegret_div T π
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [div_eq_iff (by positivity)] at h
    push_cast at hlt
    linarith
  refine ⟨hex, le_antisymm ?_ ?_, heq⟩
  · refine (ciInf_le ⟨minimaxValue T, ?_⟩ (equalizer T)).trans heq.le
    rintro _ ⟨π, rfl⟩
    obtain ⟨y, hy⟩ := hex π
    exact le_ciSup_of_le (Finite.bddAbove_range _) y hy
  · have : Nonempty (Policy (Fin 2) T) := ⟨equalizer T⟩
    refine le_ciInf fun π ↦ ?_
    obtain ⟨y, hy⟩ := hex π
    exact le_ciSup_of_le (Finite.bddAbove_range _) y hy

/-! ### Closed forms and bounds -/

-- A sum of signs is twice the number of ones minus the number of signs.
private theorem sum_sign_eq {n : ℕ} (z : Fin n → Bool) :
    (∑ i, (if z i then 1 else -1 : ℝ)) =
      2 * ((univ.filter (fun i ↦ z i = true)).card : ℝ) - n := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i ↦ z i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  simp only [mul_one, mul_neg, Bool.not_eq_true]
  have h' : ((univ.filter (fun i ↦ z i = false)).card : ℝ) =
      n - (univ.filter (fun i ↦ z i = true)).card := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show (univ.filter (fun i ↦ z i = false)).card +
      (univ.filter (fun i ↦ z i = true)).card = n by omega)
  rw [h']
  ring

-- For an integer `k`, `(|k + 1| + |k - 1|) / 2 = |k| + [k = 0]`.
private theorem half_abs_add_abs (k : ℤ) :
    (|(k : ℝ) + 1| + |(k : ℝ) - 1|) / 2 = |(k : ℝ)| + if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with h | h | h
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [ite_eq_right h.ne, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · subst h; norm_num
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h
    rw [ite_eq_right h.ne', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring

-- `E|S_{n+1}| = E|S_n| + P(S_n = 0)`.
private theorem walkAbs_succ_zero (n : ℕ) :
    walkAbs (n + 1) 0 = walkAbs n 0 +
      ((univ.filter (fun z : Fin n → Bool ↦
        2 * (univ.filter (fun i ↦ z i = true)).card = n)).card : ℝ) / 2 ^ n := by
  have key : ∀ z : Fin n → Bool,
      |0 + 1 + ∑ i, (if z i then 1 else -1 : ℝ)| + |0 - 1 + ∑ i, (if z i then 1 else -1 : ℝ)| =
        2 * (|0 + ∑ i, (if z i then 1 else -1 : ℝ)| +
          if 2 * (univ.filter (fun i ↦ z i = true)).card = n then 1 else 0) := by
    intro z
    rw [sum_sign_eq]
    have := half_abs_add_abs (2 * ((univ.filter (fun i ↦ z i = true)).card : ℤ) - n)
    push_cast at this
    have hiff : (2 * ((univ.filter (fun i ↦ z i = true)).card : ℤ) - n = 0) ↔
        2 * (univ.filter (fun i ↦ z i = true)).card = n := by omega
    rw [show (0 : ℝ) + 1 + (2 * ((univ.filter (fun i ↦ z i = true)).card : ℝ) - n) =
        2 * ((univ.filter (fun i ↦ z i = true)).card : ℝ) - n + 1 by ring,
      show (0 : ℝ) - 1 + (2 * ((univ.filter (fun i ↦ z i = true)).card : ℝ) - n) =
        2 * ((univ.filter (fun i ↦ z i = true)).card : ℝ) - n - 1 by ring, zero_add]
    by_cases hc : 2 * (univ.filter (fun i ↦ z i = true)).card = n
    · rw [ite_eq_left (hiff.2 hc)] at this
      rw [ite_eq_left hc]
      linarith
    · rw [ite_eq_right (fun h ↦ hc (hiff.1 h))] at this
      rw [ite_eq_right hc]
      linarith
  rw [walkAbs_succ]
  unfold walkAbs
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsum : (∑ z : Fin n → Bool, |0 + 1 + ∑ i, (if z i then 1 else -1 : ℝ)|) +
      ∑ z : Fin n → Bool, |0 - 1 + ∑ i, (if z i then 1 else -1 : ℝ)| =
      2 * ((∑ z : Fin n → Bool, |0 + ∑ i, (if z i then 1 else -1 : ℝ)|) +
        ((univ.filter (fun z : Fin n → Bool ↦
          2 * (univ.filter (fun i ↦ z i = true)).card = n)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun z _ ↦ key z, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_boole]
  field_simp
  linarith [hsum]

-- The number of sign sequences of length `2 m` with sum `0` is `C(2m, m)`.
private theorem card_balanced (m : ℕ) :
    (univ.filter (fun z : Fin (2 * m) → Bool ↦
      2 * (univ.filter (fun i ↦ z i = true)).card = 2 * m)).card = (2 * m).choose m := by
  let e : (Fin (2 * m) → Bool) ≃ Finset (Fin (2 * m)) :=
    { toFun := fun z ↦ univ.filter (fun i ↦ z i = true)
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun z ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  have h : (univ.filter (fun z : Fin (2 * m) → Bool ↦
      2 * (univ.filter (fun i ↦ z i = true)).card = 2 * m)) =
      (univ.filter (fun s : Finset (Fin (2 * m)) ↦ s.card = m)).map e.symm.toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm]
    change _ ↔ (univ.filter (fun i ↦ z i = true)).card = m
    omega
  rw [h, Finset.card_map, ← Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fin]

-- No sign sequence of odd length has sum `0`.
private theorem card_balanced_odd (m : ℕ) :
    (univ.filter (fun z : Fin (2 * m + 1) → Bool ↦
      2 * (univ.filter (fun i ↦ z i = true)).card = 2 * m + 1)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _
  omega

-- The values at even and odd lengths.
private theorem walkAbs_even_odd (m : ℕ) :
    walkAbs (2 * m) 0 = 2 * m * (2 * m).choose m / 4 ^ m ∧
      walkAbs (2 * m + 1) 0 = (2 * m + 1) * (2 * m).choose m / 4 ^ m ∧
      walkAbs (2 * m + 2) 0 = walkAbs (2 * m + 1) 0 := by
  have hodd : ∀ m : ℕ, walkAbs (2 * m + 2) 0 = walkAbs (2 * m + 1) 0 := fun m ↦ by
    rw [walkAbs_succ_zero (2 * m + 1), card_balanced_odd]; simp
  have hstep : ∀ m : ℕ, walkAbs (2 * m + 1) 0 = walkAbs (2 * m) 0 + (2 * m).choose m / 4 ^ m :=
    fun m ↦ by
      rw [walkAbs_succ_zero (2 * m), card_balanced, pow_mul]; norm_num
  have heven : ∀ m : ℕ, walkAbs (2 * m) 0 = 2 * m * (2 * m).choose m / 4 ^ m := by
    intro m
    induction m with
    | zero => simp [walkAbs_zero]
    | succ k ih =>
      have hc := Nat.succ_mul_centralBinom_succ k
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hc
      have hc' : ((k : ℝ) + 1) * (2 * (k + 1)).choose (k + 1) =
          2 * (2 * k + 1) * (2 * k).choose k := by exact_mod_cast hc
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hodd, hstep, ih]
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]
      push_cast
      rw [pow_succ]
      field_simp
      nlinarith [hc']
  refine ⟨heven m, ?_, hodd m⟩
  rw [hstep, heven]
  field_simp

-- The ratio of two consecutive central binomial weights `C(2m, m) / 4^m`.
private theorem centralWeight_succ (m : ℕ) :
    ((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1) =
      (2 * m).choose m / 4 ^ m * ((2 * m + 1) / (2 * m + 2)) := by
  have hc := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hc
  have hc' : ((m : ℝ) + 1) * (2 * (m + 1)).choose (m + 1) =
      2 * (2 * m + 1) * (2 * m).choose m := by exact_mod_cast hc
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hC : ((2 * (m + 1)).choose (m + 1) : ℝ) = 2 * (2 * m + 1) * (2 * m).choose m / (m + 1) := by
    rw [eq_div_iff hm]; linarith [hc']
  rw [hC, pow_succ]
  field_simp
  ring

-- `1 / (4m) ≤ (C(2m, m) / 4^m)² ≤ 1 / (2m + 1)`.
private theorem centralWeight_sq_bounds (m : ℕ) :
    ((2 * m).choose m / 4 ^ m : ℝ) ^ 2 * (2 * m + 1) ≤ 1 ∧
      (1 ≤ m → 1 ≤ 4 * m * ((2 * m).choose m / 4 ^ m : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [centralWeight_succ]
    set a : ℝ := (2 * k).choose k / 4 ^ k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ha : 0 ≤ a ^ 2 := sq_nonneg a
    have hpos : (0 : ℝ) < 2 * k + 2 := by positivity
    constructor
    · have h3 : (2 * k + 1) * (2 * k + 3) / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      calc _ = a ^ 2 * (2 * k + 1) * ((2 * k + 1) * (2 * k + 3) / (2 * k + 2) ^ 2) := by
            push_cast; field_simp; ring
        _ ≤ 1 * 1 := mul_le_mul ih1 h3 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · intro _
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [a]; norm_num
      · have h2 := ih2 h0
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
        have h3 : 1 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * k * (k + 1)) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ 4 * k * a ^ 2 * ((2 * k + 1) ^ 2 / (4 * k * (k + 1))) :=
            mul_le_mul h2 h3 zero_le_one (by positivity)
          _ = _ := by push_cast; field_simp; ring

-- The walk values are nonnegative.
private theorem walkAbs_nonneg (m : ℕ) (d : ℝ) : 0 ≤ walkAbs m d :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)

/-- **For all $m, T \ge 0$, the value $V_T = E|S_T|/2$ of two experts satisfies
$V_{2m} = m \binom{2m}{m} / 4^m$, $V_{2m+1} = (2m+1) \binom{2m}{m} / (2 \cdot 4^m) = V_{2m+2}$ and
$\sqrt{T/8} \le V_T \le \sqrt{T}/2$.** Here $S_T$ is a sum of $T$ independent uniform random signs
and $E$ is the mean.

Source: the closed forms are, for $T$ fair coins, de Moivre's formula for the mean absolute
deviation $E|N - T/2| = E|S_T|/2$ of the number $N$ of ones: P. Diaconis and S. Zabell, *Closed form
summation for classical distributions: variations on a theme of de Moivre*, Statistical Science 6
(1991). In substance, a value of order $\sqrt{T}$ is in A. R. Karlin and Y. Peres, *Game Theory,
Alive*, American Mathematical Society, 2017, Section 18.5. The lower bound is the case of equal
weights of the inequality $\sqrt{2}\, E|\sum_j \varepsilon_j v_j| \ge (\sum_j v_j^2)^{1/2}$ for
independent uniform random signs $\varepsilon_j$ and real $v_j$ of S. J. Szarek, *On the best
constants in the Khinchin inequality*, Studia Mathematica 58 (1976). The upper bound follows from $E
S_T^2 = T$. -/
theorem minimaxValue_closed_form (m T : ℕ) :
    minimaxValue (2 * m) = m * (2 * m).choose m / 4 ^ m ∧
    minimaxValue (2 * m + 1) = (2 * m + 1) * (2 * m).choose m / (2 * 4 ^ m) ∧
    minimaxValue (2 * m + 1) = minimaxValue (2 * m + 2) ∧
    √(T / 8) ≤ minimaxValue T ∧ minimaxValue T ≤ √T / 2 := by
  have hev : ∀ m : ℕ, minimaxValue (2 * m) = m * (2 * m).choose m / 4 ^ m := fun m ↦ by
    rw [minimaxValue, (walkAbs_even_odd m).1]; ring
  have hod : ∀ m : ℕ, minimaxValue (2 * m + 1) = (2 * m + 1) * (2 * m).choose m / (2 * 4 ^ m) :=
    fun m ↦ by rw [minimaxValue, (walkAbs_even_odd m).2.1]; field_simp
  refine ⟨hev m, hod m, by rw [minimaxValue, minimaxValue, (walkAbs_even_odd m).2.2], ?_⟩
  have hV : 0 ≤ minimaxValue T := div_nonneg (walkAbs_nonneg T 0) zero_le_two
  -- the square of the value lies between `T / 8` and `T / 4`
  have hsq : T / 8 ≤ minimaxValue T ^ 2 ∧ minimaxValue T ^ 2 ≤ T / 4 := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' T
    · rw [hev]
      obtain ⟨h1, h2⟩ := centralWeight_sq_bounds k
      set a : ℝ := (2 * k).choose k / 4 ^ k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [show (k : ℝ) * (2 * k).choose k / 4 ^ k = k * a by simp only [a]; ring]
      push_cast
      constructor
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp
        · have := h2 h0
          nlinarith
      · nlinarith [sq_nonneg a]
    · rw [hod]
      obtain ⟨h1, h2⟩ := centralWeight_sq_bounds k
      set a : ℝ := (2 * k).choose k / 4 ^ k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [show (2 * (k : ℝ) + 1) * (2 * k).choose k / (2 * 4 ^ k) = (2 * k + 1) * a / 2 by
        simp only [a]; field_simp]
      push_cast
      constructor
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp [a]; norm_num
        · have := h2 h0
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
          nlinarith [sq_nonneg a]
      · nlinarith [sq_nonneg a]
  constructor
  · rw [← Real.sqrt_sq hV]
    exact Real.sqrt_le_sqrt hsq.1
  · rw [← Real.sqrt_sq hV, show √(T : ℝ) / 2 = √((T : ℝ) / 4) by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hsq.2

/-! ### The limit -/

-- Wallis' product is the inverse of `(C(2k, k) / 4^k)² (2k + 1)`.
private theorem wallis_mul_centralWeight (k : ℕ) :
    Real.Wallis.W k * (((2 * k).choose k / 4 ^ k : ℝ) ^ 2 * (2 * k + 1)) = 1 := by
  induction k with
  | zero => simp [Real.Wallis.W]
  | succ k ih =>
    rw [Real.Wallis.W_succ, centralWeight_succ]
    calc _ = Real.Wallis.W k * (((2 * k).choose k / 4 ^ k : ℝ) ^ 2 * (2 * k + 1)) := by
          push_cast; field_simp; ring
      _ = 1 := ih

/-- **The value $V_T = E|S_T|/2$ of two experts satisfies $V_T / \sqrt{T} \to 1/\sqrt{2\pi}$ as
$T \to \infty$.** Here $S_T$ is a sum of $T$ independent uniform random signs and $E$ is the mean.

Source: in substance A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society,
2017, Section 18.5. -/
theorem tendsto_minimaxValue_div_sqrt :
    Tendsto (fun T : ℕ ↦ minimaxValue T / √T) atTop (𝓝 (1 / √(2 * Real.pi))) := by
  -- `(C(2k, k) / 4^k)² (2k + 1) → 2 / π`
  have hg : Tendsto (fun k : ℕ ↦ ((2 * k).choose k / 4 ^ k : ℝ) ^ 2 * (2 * k + 1)) atTop
      (𝓝 (2 / Real.pi)) := by
    have h := Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
    rw [inv_div] at h
    exact h.congr fun k ↦ (eq_inv_of_mul_eq_one_right (wallis_mul_centralWeight k)).symm
  have hsq : Tendsto (fun T : ℕ ↦ minimaxValue T ^ 2 / T) atTop (𝓝 (1 / (2 * Real.pi))) := by
    refine (tendsto_iff_even_and_odd _ _).2 ⟨?_, ?_⟩
    · have hr : Tendsto (fun m : ℕ ↦ (m : ℝ) / (m + 1 / 2)) atTop (𝓝 1) :=
        tendsto_natCast_div_add_atTop (1 / 2 : ℝ)
      have := (hg.mul hr).const_mul (1 / 4)
      rw [show (1 : ℝ) / 4 * (2 / Real.pi * 1) = 1 / (2 * Real.pi) by field_simp; ring] at this
      refine this.congr' (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      dsimp only
      rw [(minimaxValue_closed_form m 0).1]
      push_cast
      field_simp
      ring
    · have := hg.const_mul (1 / 4)
      rw [show (1 : ℝ) / 4 * (2 / Real.pi) = 1 / (2 * Real.pi) by field_simp; ring] at this
      refine this.congr fun m ↦ ?_
      rw [(minimaxValue_closed_form m 0).2.1]
      push_cast
      field_simp
      ring
  have hnn : ∀ T : ℕ, 0 ≤ minimaxValue T / √T := fun T ↦
    div_nonneg (div_nonneg (walkAbs_nonneg T 0) zero_le_two) (Real.sqrt_nonneg _)
  have h := hsq.sqrt
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one] at h
  refine h.congr fun T ↦ ?_
  rw [← Real.sqrt_sq (hnn T), div_pow, Real.sq_sqrt (Nat.cast_nonneg T)]

end Cslib.MachineLearning.TwoExpertsMinimax
