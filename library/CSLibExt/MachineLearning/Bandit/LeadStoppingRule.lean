/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping an A/B test when one variant leads by m successes

Users come in pairs, one shown variant A and one shown variant B, and the test stops as soon as one
variant has $m$ more successes than the other; that variant is chosen. How often is the choice
wrong, and how long does the test last? A pair moves the lead of A up by one with probability $u$ (A
succeeds and B fails), down by one with probability $v$ (A fails and B succeeds), and leaves it
unchanged otherwise. For independent variants of success rates $p$ and $q$, $u = p(1 - q)$ and
$v = q(1 - p)$.

* `leadChain`, `ends`, `stopTime`, `leadLaw`: the lead as a Markov chain on the states
  $0, \dots, 2m$, state $k$ standing for the lead $k - m$, with absorbing ends; the two ends; the
  first time the chain is at an end; and the law of the paths of the chain started at lead $0$.
* `leadLaw_stops_behind`: for $m \ge 1$ and $u, v \ge 0$ with $0 < u + v \le 1$, the test stops
  almost surely, and it stops with B ahead by $m$ with probability $v^m / (u^m + v^m)$.
* `lintegral_stopTime`: under the same hypotheses, the mean number of pairs is finite; it is
  $m (u^m - v^m) / ((u - v)(u^m + v^m))$ when $u \ne v$ and $m^2 / (u + v)$ when $u = v$.
* `wrong_le_iff`: for $0 < q < p < 1$, $u = p(1 - q)$ and $v = q(1 - p)$, the probability of
  choosing the worse variant is $1 / (1 + \theta^m)$ with the odds ratio
  $\theta = p(1 - q) / (q(1 - p))$, and for $0 < \delta < 1$ it is at most $\delta$ exactly when
  $m \ge \ln((1 - \delta)/\delta) / \ln \theta$.

**Reading.** For $0 < q < p < 1$ the error depends only on the odds ratio $\theta$ and on $m$, so
the rule needs no guess of the test length; the ties, pairs in which both variants succeed or both
fail, change the mean length but not the error. For $p = 3/5$, $q = 2/5$ and $m = 5$ the error is
$1024/60073$ and the mean length is $1450625/60073$ pairs.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley
  (1968), Chapter XIV.
* M. Sobel and G. H. Weiss, *Play-the-winner sampling for selecting the better of two binomial
  populations*, Biometrika 57 (1970).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.LeadStoppingRule

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.FiniteMarkovChain (finiteChainKernel)

-- a sum over the states of one weighted value
private lemma sum_ite_val_mul {N : ℕ} (k : ℕ) (hk : k < N) (a : ℝ) (g : Fin N → ℝ) :
    ∑ j : Fin N, (if (j : ℕ) = k then a else 0) * g j = a * g ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp [this]
  · simp

-- the three moves of an interior row, weighted by a function of the states
private lemma sum_interior_mul {N : ℕ} (i : Fin N) (hi0 : 0 < (i : ℕ)) (hi : (i : ℕ) + 1 < N)
    (u v : ℝ) (g : Fin N → ℝ) :
    ∑ j : Fin N, ((if (j : ℕ) = i + 1 then u else 0) + (if (j : ℕ) + 1 = i then v else 0) +
      (if j = i then 1 - u - v else 0)) * g j =
      u * g ⟨i + 1, hi⟩ + v * g ⟨i - 1, by omega⟩ + (1 - u - v) * g i := by
  have hB : ∀ j : Fin N, (if (j : ℕ) + 1 = i then v else 0) = (if (j : ℕ) = i - 1 then v else 0) :=
    fun j => by
      by_cases h : (j : ℕ) + 1 = i
      · rw [ite_eq_left_iff.2 (fun h' => absurd h h'), ite_eq_left_iff.2 (fun h' => by omega)]
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' h), ite_eq_right_iff.2 (fun h' => by omega)]
  have h1 := sum_ite_val_mul ((i : ℕ) + 1) hi u g
  have h2 := sum_ite_val_mul ((i : ℕ) - 1) (by omega) v g
  simp only [hB, add_mul, Finset.sum_add_distrib, h1, h2]
  simp [ite_mul]

/-- **The lead as a Markov chain.** For $m \in \mathbb{N}$ and $u, v \ge 0$ with $u + v \le 1$, the
transition matrix on the states $0, \dots, 2m$ in which state $k$ stands for the lead $k - m$ of A
over B: from a state $0 < k < 2m$ the chain moves to $k + 1$ with probability $u$, to $k - 1$ with
probability $v$, and stays with probability $1 - u - v$; the states $0$ and $2m$ are absorbing. With
$u$ the probability that A succeeds and B fails in a pair and $v$ the probability that A fails and B
succeeds, it stands for the lead after each pair of independent users.

Source: introduced here as notation. -/
noncomputable def leadChain (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    StochasticMatrix (2 * m) where
  prob i j := if (i : ℕ) = 0 ∨ (i : ℕ) = 2 * m then (if j = i then 1 else 0) else
    (if (j : ℕ) = i + 1 then u else 0) + (if (j : ℕ) + 1 = i then v else 0) +
      (if j = i then 1 - u - v else 0)
  nonneg i j := by
    split_ifs <;> linarith
  row_sum i := by
    split_ifs with h
    · rw [Finset.sum_ite_eq']
      simp
    · have hi0 : 0 < (i : ℕ) := by omega
      have hi : (i : ℕ) + 1 < 2 * m + 1 := by omega
      have := sum_interior_mul i hi0 hi u v (fun _ => 1)
      simp only [mul_one] at this
      rw [this]
      ring

/-- **The two ends.** For $m \in \mathbb{N}$, the states $0$ and $2m$, which stand for the leads
$-m$ and $m$.

Source: introduced here as notation. -/
def ends (m : ℕ) : Set (Fin (2 * m + 1)) := {i | (i : ℕ) = 0 ∨ (i : ℕ) = 2 * m}

/-- **The stopping time of the test.** For $m \in \mathbb{N}$ and a path $\omega$ of states, the
first time $n \ge 0$ at which $\omega_n$ is one of the two ends: the first time at which one variant
leads by $m$; it is $\infty$ if the path never reaches an end.

Source: introduced here as notation. -/
noncomputable def stopTime (m : ℕ) (ω : ℕ → Fin (2 * m + 1)) : ℕ∞ :=
  hittingAfter (fun n (ω : ℕ → Fin (2 * m + 1)) => ω n) (ends m) 0 ω

/-- **The law of the paths of the lead.** For $m \in \mathbb{N}$ and $u, v \ge 0$ with
$u + v \le 1$, the law of the paths of the Markov chain of the lead with these probabilities,
started at the state $m$, which stands for lead $0$.

Source: introduced here as notation. -/
noncomputable def leadLaw (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    Measure (ℕ → Fin (2 * m + 1)) :=
  markovChainMeasure (finiteChainKernel (leadChain m hu hv huv)) (Measure.dirac ⟨m, by omega⟩)

section Proofs

variable {m : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)

-- the chain moves up from an interior state with probability `u`
private lemma prob_up (i : Fin (2 * m + 1)) (hi0 : 0 < (i : ℕ)) (hi : (i : ℕ) < 2 * m) :
    (leadChain m hu hv huv).prob i ⟨i + 1, by omega⟩ = u := by
  change (if (i : ℕ) = 0 ∨ (i : ℕ) = 2 * m then _ else _) = u
  rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  have h1 : ¬ ((i : ℕ) + 1 + 1 = i) := by omega
  have h2 : (⟨(i : ℕ) + 1, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h => by
    have := congrArg Fin.val h; simp at this
  simp [h1, h2]

-- the chain moves down from an interior state with probability `v`
private lemma prob_down (i : Fin (2 * m + 1)) (hi0 : 0 < (i : ℕ)) (hi : (i : ℕ) < 2 * m) :
    (leadChain m hu hv huv).prob i ⟨i - 1, by omega⟩ = v := by
  change (if (i : ℕ) = 0 ∨ (i : ℕ) = 2 * m then _ else _) = v
  rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  have h1 : ¬ ((i : ℕ) - 1 = i + 1) := by omega
  have h3 : (i : ℕ) - 1 + 1 = i := by omega
  have h2 : (⟨(i : ℕ) - 1, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [h1, h2, h3]

-- one step from an interior state, weighted by a function of the states
private lemma sum_prob_mul (i : Fin (2 * m + 1)) (hi0 : 0 < (i : ℕ)) (hi : (i : ℕ) < 2 * m)
    (g : Fin (2 * m + 1) → ℝ) :
    ∑ j, (leadChain m hu hv huv).prob i j * g j =
      u * g ⟨i + 1, by omega⟩ + v * g ⟨i - 1, by omega⟩ + (1 - u - v) * g i := by
  change ∑ j, (if (i : ℕ) = 0 ∨ (i : ℕ) = 2 * m then _ else _) * g j = _
  have hne : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 2 * m) := by omega
  simp only [hne, ite_false]
  exact sum_interior_mul i hi0 (by omega) u v g

-- from an interior state the chain reaches the top along the straight path
private lemma pow_le_matPow_top : ∀ (n i : ℕ) (_hi0 : 0 < i) (hin : i + n = 2 * m),
    u ^ n ≤ (leadChain m hu hv huv).matPow n ⟨i, by omega⟩ ⟨2 * m, by omega⟩
  | 0, i, _, hin => by
    simp only [StochasticMatrix.matPow, pow_zero]
    rw [ite_eq_left_iff.2 (fun h => absurd (Fin.ext (by simp; omega)) h)]
  | n + 1, i, hi0, hin => by
    have ih := pow_le_matPow_top n (i + 1) (by omega) (by omega)
    change u ^ (n + 1) ≤ ∑ k, (leadChain m hu hv huv).prob ⟨i, by omega⟩ k *
      (leadChain m hu hv huv).matPow n k ⟨2 * m, by omega⟩
    have hsingle := Finset.single_le_sum (f := fun k =>
      (leadChain m hu hv huv).prob ⟨i, by omega⟩ k *
      (leadChain m hu hv huv).matPow n k ⟨2 * m, by omega⟩)
      (fun k _ => mul_nonneg ((leadChain m hu hv huv).nonneg _ _)
        (StochasticMatrix.matPow_nonneg _ n k _))
      (Finset.mem_univ (⟨i + 1, by omega⟩ : Fin (2 * m + 1)))
    have hp := prob_up (m := m) hu hv huv ⟨i, by omega⟩ hi0 (by simp; omega)
    simp only at hsingle hp
    rw [hp] at hsingle
    calc u ^ (n + 1) = u * u ^ n := by ring
      _ ≤ u * (leadChain m hu hv huv).matPow n ⟨i + 1, by omega⟩ ⟨2 * m, by omega⟩ :=
          mul_le_mul_of_nonneg_left ih hu
      _ ≤ _ := hsingle

-- from an interior state the chain reaches the bottom along the straight path
private lemma pow_le_matPow_bottom : ∀ (n : ℕ) (hn : n < 2 * m),
    v ^ n ≤ (leadChain m hu hv huv).matPow n ⟨n, by omega⟩ ⟨0, by omega⟩
  | 0, _ => by simp [StochasticMatrix.matPow]
  | n + 1, hn => by
    have ih := pow_le_matPow_bottom n (by omega)
    change v ^ (n + 1) ≤ ∑ k, (leadChain m hu hv huv).prob ⟨n + 1, by omega⟩ k *
      (leadChain m hu hv huv).matPow n k ⟨0, by omega⟩
    have hsingle := Finset.single_le_sum (f := fun k =>
      (leadChain m hu hv huv).prob ⟨n + 1, by omega⟩ k *
      (leadChain m hu hv huv).matPow n k ⟨0, by omega⟩)
      (fun k _ => mul_nonneg ((leadChain m hu hv huv).nonneg _ _)
        (StochasticMatrix.matPow_nonneg _ n k _))
      (Finset.mem_univ (⟨n, by omega⟩ : Fin (2 * m + 1)))
    have hp := prob_down (m := m) hu hv huv ⟨n + 1, by omega⟩ (by simp) (by simp; omega)
    simp only [Nat.add_sub_cancel] at hsingle hp
    rw [hp] at hsingle
    calc v ^ (n + 1) = v * v ^ n := by ring
      _ ≤ v * (leadChain m hu hv huv).matPow n ⟨n, by omega⟩ ⟨0, by omega⟩ :=
          mul_le_mul_of_nonneg_left ih hv
      _ ≤ _ := hsingle

-- the chain started at an interior state enters the ends with positive probability
private lemma pos_measure_hitting (hpos : 0 < u + v) (x : Fin (2 * m + 1)) (hx : x ∉ ends m) :
    0 < markovChainMeasure (finiteChainKernel (leadChain m hu hv huv)) (Measure.dirac x)
      {ω | hittingAfter (fun n (ω : ℕ → Fin (2 * m + 1)) => ω n) (ends m) 0 ω < ⊤} := by
  have hx' : 0 < (x : ℕ) ∧ (x : ℕ) < 2 * m := by
    simp only [ends, Set.mem_ofPred_eq, not_or] at hx
    omega
  -- a state of the ends reached with positive probability at some time
  obtain ⟨n, a, ha, hpow⟩ : ∃ n, ∃ a ∈ ends m, 0 < (leadChain m hu hv huv).matPow n x a := by
    rcases lt_or_eq_of_le hu with hu' | hu'
    · refine ⟨2 * m - x, ⟨2 * m, by omega⟩, Or.inr rfl, ?_⟩
      have h := pow_le_matPow_top (m := m) hu hv huv (2 * m - x) x hx'.1 (by omega)
      exact lt_of_lt_of_le (pow_pos hu' _) h
    · have hv' : 0 < v := by linarith
      refine ⟨x, ⟨0, by omega⟩, Or.inl rfl, ?_⟩
      have h := pow_le_matPow_bottom (m := m) hu hv huv x hx'.2
      exact lt_of_lt_of_le (pow_pos hv' _) h
  have hmeas := MathlibExt.Probability.FiniteMarkovChain.measureReal_eval_eq_matPow
    (leadChain m hu hv huv) n x a
  have hpos' : 0 < markovChainMeasure (finiteChainKernel (leadChain m hu hv huv))
      (Measure.dirac x) {ω | ω n = a} := by
    rw [← hmeas] at hpow
    exact ENNReal.toReal_pos_iff.1 hpow |>.1
  refine lt_of_lt_of_le hpos' (measure_mono fun ω hω => ?_)
  exact (MathlibExt.Probability.FiniteMarkovChain.hittingAfter_coord_lt_top_iff (ends m) ω).2
    ⟨n, by rw [show ω n = a from hω]; exact ha⟩

-- the chain enters the ends almost surely from every state
private lemma ae_hitting (hpos : 0 < u + v) (x : Fin (2 * m + 1)) :
    ∀ᵐ ω ∂markovChainMeasure (finiteChainKernel (leadChain m hu hv huv)) (Measure.dirac x),
      hittingAfter (fun n (ω : ℕ → Fin (2 * m + 1)) => ω n) (ends m) 0 ω < ⊤ :=
  MathlibExt.Probability.FiniteMarkovChain.ae_hittingAfter_lt_top _ (ends m)
    (fun y hy => pos_measure_hitting hu hv huv hpos y hy) x

omit hu hv huv in
-- the weights of the bottom end: `f(i) = ∑_{i ≤ j < 2m} v^j u^{2m - 1 - j}`
private lemma botWeight_step (m : ℕ) (u v : ℝ) (i : ℕ) (hi : i < 2 * m) :
    ∑ j ∈ Ico i (2 * m), v ^ j * u ^ (2 * m - 1 - j) =
      v ^ i * u ^ (2 * m - 1 - i) + ∑ j ∈ Ico (i + 1) (2 * m), v ^ j * u ^ (2 * m - 1 - j) :=
  Finset.sum_eq_sum_Ico_succ_bot hi _

omit hu hv huv in
-- the weights of the bottom end are harmonic for the chain
private lemma botWeight_harmonic (m : ℕ) (u v : ℝ) (i : ℕ) (hi0 : 0 < i) (hi : i < 2 * m) :
    u * ∑ j ∈ Ico (i + 1) (2 * m), v ^ j * u ^ (2 * m - 1 - j) +
      v * ∑ j ∈ Ico (i - 1) (2 * m), v ^ j * u ^ (2 * m - 1 - j) +
      (1 - u - v) * ∑ j ∈ Ico i (2 * m), v ^ j * u ^ (2 * m - 1 - j) =
      ∑ j ∈ Ico i (2 * m), v ^ j * u ^ (2 * m - 1 - j) := by
  have h1 := botWeight_step m u v i hi
  have h2 := botWeight_step m u v (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at h2
  rw [h2, h1]
  have hv' : v * v ^ (i - 1) = v ^ i := by rw [← pow_succ']; congr 1; omega
  have hu' : u * u ^ (2 * m - 1 - i) = u ^ (2 * m - 1 - (i - 1)) := by
    rw [← pow_succ']; congr 1; omega
  linear_combination (u ^ (2 * m - 1 - (i - 1))) * hv' - (v ^ i) * hu'

omit hu hv huv in
-- the weights at the start and at the centre
private lemma botWeight_zero_centre (m : ℕ) (u v : ℝ) :
    ∑ j ∈ Ico 0 (2 * m), v ^ j * u ^ (2 * m - 1 - j) =
      (u ^ m + v ^ m) * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) ∧
    ∑ j ∈ Ico m (2 * m), v ^ j * u ^ (2 * m - 1 - j) =
      v ^ m * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
  have hc : ∑ j ∈ Ico m (2 * m), v ^ j * u ^ (2 * m - 1 - j) =
      v ^ m * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * m - m = m by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show 2 * m - 1 - (m + k) = m - 1 - k by omega, pow_add]
    ring
  refine ⟨?_, hc⟩
  rw [← Finset.range_eq_Ico, show 2 * m = m + m by omega, Finset.sum_range_add,
    show m + m = 2 * m by omega]
  have hl : ∑ j ∈ range m, v ^ j * u ^ (2 * m - 1 - j) =
      u ^ m * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show 2 * m - 1 - k = m + (m - 1 - k) by omega, pow_add]
    ring
  have hr : ∑ k ∈ range m, v ^ (m + k) * u ^ (2 * m - 1 - (m + k)) =
      v ^ m * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show 2 * m - 1 - (m + k) = m - 1 - k by omega, pow_add]
    ring
  rw [hl, hr]
  ring

include hu hv in
-- a sum of the form `∑_{j < n} v^j u^{n - 1 - j}` is positive
private lemma geomSum_pos (hpos : 0 < u + v) {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ j ∈ range n, v ^ j * u ^ (n - 1 - j) := by
  have hnn : ∀ j ∈ range n, 0 ≤ v ^ j * u ^ (n - 1 - j) := fun j _ => by positivity
  rcases lt_or_eq_of_le hu with hu' | hu'
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_range.2 (by omega : 0 < n)))
    simp only [pow_zero, one_mul]
    positivity
  · have hv' : 0 < v := by linarith
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_range.2 (by omega : n - 1 < n)))
    rw [show n - 1 - (n - 1) = 0 by omega, pow_zero, mul_one]
    positivity

end Proofs

/-- **For $m \ge 1$ and $u, v \ge 0$ with $0 < u + v \le 1$, the test that stops when one variant
leads by $m$ stops almost surely, and it stops with B ahead with probability $v^m / (u^m + v^m)$.**
The function $f(k) / f(0)$ with $f(k) = \sum_{k \le j < 2m} v^j u^{2m - 1 - j}$ is harmonic for the
chain, is $1$ at the bottom and $0$ at the top, and equals $v^m / (u^m + v^m)$ at the centre. Let
$m \ge 1$, $u \ge 0$, $v \ge 0$ and $0 < u + v \le 1$, and let the lead start at $0$ and move up
with probability $u$, down with probability $v$ and stay otherwise. Then:

1. almost surely the lead reaches $m$ or $-m$ at a finite time; the stopping time is infinite only
   on the paths that never reach either, which have probability $0$;
2. the probability that the lead reaches $-m$ first is $v^m / (u^m + v^m)$.

Source: the probability of ruin of a random walk on an interval is, in substance, in W. Feller, *An
Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley (1968), Chapter
XIV, for the walk without ties; the rule that stops when the difference of the numbers of successes
reaches a fixed number, sampling in pairs, is, in substance, in M. Sobel and G. H. Weiss,
*Play-the-winner sampling for selecting the better of two binomial populations*, Biometrika 57
(1970). Derived here: this statement on the chain of the lead, with ties, and its proof from the
boundary-value equation of the first entry. -/
theorem leadLaw_stops_behind {m : ℕ} (hm : 1 ≤ m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (hpos : 0 < u + v) :
    (∀ᵐ ω ∂leadLaw m hu hv huv, stopTime m ω < ⊤) ∧
    (leadLaw m hu hv huv {ω | ∃ n : ℕ, stopTime m ω = n ∧ (ω n : ℕ) = 0}).toReal =
      v ^ m / (u ^ m + v ^ m) := by
  have hT := fun x : Fin (2 * m + 1) => ae_hitting hu hv huv hpos x
  refine ⟨hT ⟨m, by omega⟩, ?_⟩
  have H := MathlibExt.Probability.FiniteMarkovChain.measure_hittingAfter_mem_unique
    (leadChain m hu hv huv) (ends m) {i | (i : ℕ) = 0} (fun i hi => Or.inl hi) hT
  dsimp only at H
  obtain ⟨-, -, huniq⟩ := H
  set F : ℕ → ℝ := fun i => ∑ j ∈ Ico i (2 * m), v ^ j * u ^ (2 * m - 1 - j) with hF
  obtain ⟨h0, hc⟩ := botWeight_zero_centre m u v
  have hS := geomSum_pos hu hv hpos hm
  have hS2 : 0 < ∑ j ∈ range (2 * m), v ^ j * u ^ (2 * m - 1 - j) :=
    geomSum_pos hu hv hpos (n := 2 * m) (by omega)
  have hF0 : 0 < F 0 := by
    simp only [hF]
    rw [← Finset.range_eq_Ico]
    exact hS2
  have hg := huniq (fun i => F i / F 0) (fun x hx => ?_) (fun a ha => ?_)
  · have key := congrFun hg ⟨m, by omega⟩
    simp only at key
    change ((markovChainMeasure (finiteChainKernel (leadChain m hu hv huv))
        (Measure.dirac ⟨m, by omega⟩)) {ω | ∃ n : ℕ,
          hittingAfter (fun k ω => ω k) (ends m) 0 ω = n ∧
            ω n ∈ {i : Fin (2 * m + 1) | (i : ℕ) = 0}}).toReal = _
    rw [← key]
    have hm0 : 0 < u ^ m + v ^ m := by
      have : 0 < (u ^ m + v ^ m) * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
        rw [← h0]; exact hF0
      exact pos_of_mul_pos_left this hS.le
    simp only [hF]
    rw [hc, h0]
    field_simp
  · have hx' : 0 < (x : ℕ) ∧ (x : ℕ) < 2 * m := by
      simp only [ends, Set.mem_ofPred_eq, not_or] at hx
      omega
    rw [sum_prob_mul hu hv huv x hx'.1 hx'.2]
    simp only
    rw [show u * (F ((x : ℕ) + 1) / F 0) + v * (F ((x : ℕ) - 1) / F 0) +
        (1 - u - v) * (F x / F 0) =
        (u * F ((x : ℕ) + 1) + v * F ((x : ℕ) - 1) + (1 - u - v) * F x) / F 0 by ring]
    rw [botWeight_harmonic m u v x hx'.1 hx'.2]
  · rcases ha with ha | ha
    · have hmem : a ∈ {i : Fin (2 * m + 1) | (i : ℕ) = 0} := ha
      rw [Set.indicator_of_mem hmem]
      simp only [ha, Pi.one_apply]
      exact div_self hF0.ne'
    · have hmem : a ∉ {i : Fin (2 * m + 1) | (i : ℕ) = 0} := by
        simp only [Set.mem_ofPred_eq]; omega
      rw [Set.indicator_of_notMem hmem]
      simp only [ha, hF, Finset.Ico_self, Finset.sum_empty, zero_div]


/-- **For $m \ge 1$ and $u, v \ge 0$ with $0 < u + v \le 1$, the mean number of pairs before one
variant leads by $m$ is finite; it is $m (u^m - v^m) / ((u - v)(u^m + v^m))$ when $u \ne v$ and
$m^2 / (u + v)$ when $u = v$.** The mean time to an end from the state
$k$ is the only solution of $g(k) = 1 + \sum_j P(k, j)\, g(j)$ for $0 < k < 2m$ with $g = 0$ at the
ends, and $(2m(1 - f(k)/f(0)) - k)/(u - v)$, respectively $k (2m - k) / (2u)$, solves it. Unlike the
probability of choosing B, the mean length depends on the ties: it depends on $u$ and $v$, and not
only on their ratio. Let $m \ge 1$, $u \ge 0$, $v \ge 0$ and $0 < u + v \le 1$, let the lead start
at $0$, and let $\tau$ be the first time at which it reaches $m$ or $-m$. Then:

1. $E \tau < \infty$;
2. if $u \ne v$, then $E \tau = m (u^m - v^m) / ((u - v)(u^m + v^m))$;
3. if $u = v$, then $E \tau = m^2 / (u + v)$.

Source: the duration of a random walk on an interval is, in substance, in W. Feller, *An
Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley (1968), Chapter
XIV, for the walk without ties. Derived here: this statement on the chain of the lead, with ties,
and its proof from the mean-time equation of the first entry. -/
theorem lintegral_stopTime {m : ℕ} (hm : 1 ≤ m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (hpos : 0 < u + v) :
    ∫⁻ ω, (stopTime m ω : ENNReal) ∂leadLaw m hu hv huv < ⊤ ∧
    (u ≠ v → (∫⁻ ω, (stopTime m ω : ENNReal) ∂leadLaw m hu hv huv).toReal =
      m * (u ^ m - v ^ m) / ((u - v) * (u ^ m + v ^ m))) ∧
    (u = v → (∫⁻ ω, (stopTime m ω : ENNReal) ∂leadLaw m hu hv huv).toReal = m ^ 2 / (u + v)) := by
  have hT := fun x : Fin (2 * m + 1) => ae_hitting hu hv huv hpos x
  have H := MathlibExt.Probability.FiniteMarkovChain.lintegral_hittingAfter_unique
    (leadChain m hu hv huv) (ends m) hT
  dsimp only at H
  obtain ⟨hfin, -, -, huniq⟩ := H
  refine ⟨hfin ⟨m, by omega⟩, fun huv' => ?_, fun huv' => ?_⟩
  · -- `u ≠ v`: the candidate from the probability of stopping at the bottom
    set F : ℕ → ℝ := fun i => ∑ j ∈ Ico i (2 * m), v ^ j * u ^ (2 * m - 1 - j) with hF
    obtain ⟨h0, hc⟩ := botWeight_zero_centre m u v
    have hS := geomSum_pos hu hv hpos hm
    have hF0 : 0 < F 0 := by
      simp only [hF]
      rw [← Finset.range_eq_Ico]
      exact geomSum_pos hu hv hpos (n := 2 * m) (by omega)
    have hd : u - v ≠ 0 := sub_ne_zero.2 huv'
    have hk := huniq (fun i => (2 * m * (1 - F i / F 0) - i) / (u - v)) (fun x hx => ?_)
      (fun a ha => ?_)
    · have key := congrFun hk ⟨m, by omega⟩
      simp only at key
      change (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * m + 1)) => ω n)
        (ends m) 0 ω) ∂markovChainMeasure (finiteChainKernel (leadChain m hu hv huv))
          (Measure.dirac ⟨m, by omega⟩)).toReal = _
      rw [← key]
      have hm0 : 0 < u ^ m + v ^ m := by
        have : 0 < (u ^ m + v ^ m) * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
          rw [← h0]; exact hF0
        exact pos_of_mul_pos_left this hS.le
      simp only [hF]
      rw [hc, h0]
      field_simp
      ring
    · have hx' : 0 < (x : ℕ) ∧ (x : ℕ) < 2 * m := by
        simp only [ends, Set.mem_ofPred_eq, not_or] at hx
        omega
      rw [sum_prob_mul hu hv huv x hx'.1 hx'.2]
      simp only
      have hh : u * F ((x : ℕ) + 1) + v * F ((x : ℕ) - 1) + (1 - u - v) * F x = F x :=
        botWeight_harmonic m u v x hx'.1 hx'.2
      have hc1 : (((x : ℕ) + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
      have hc2 : (((x : ℕ) - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc1, hc2]
      field_simp
      linear_combination (2 * (m : ℝ)) * hh
    · rcases ha with ha | ha
      · simp only [ha, CharP.cast_eq_zero, div_self hF0.ne', sub_self, mul_zero, zero_div]
      · simp only [ha, hF, Finset.Ico_self, Finset.sum_empty, zero_div, sub_zero, mul_one]
        push_cast
        simp
  · -- `u = v`: the parabola `i (2m - i) / (2u)`
    subst huv'
    have hu0 : 0 < u := by linarith
    have hk := huniq (fun i => (i : ℝ) * (2 * m - i) / (2 * u)) (fun x hx => ?_) (fun a ha => ?_)
    · have key := congrFun hk ⟨m, by omega⟩
      simp only at key
      change (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (2 * m + 1)) => ω n)
        (ends m) 0 ω) ∂markovChainMeasure (finiteChainKernel (leadChain m hu hv huv))
          (Measure.dirac ⟨m, by omega⟩)).toReal = _
      rw [← key]
      field_simp
      ring
    · have hx' : 0 < (x : ℕ) ∧ (x : ℕ) < 2 * m := by
        simp only [ends, Set.mem_ofPred_eq, not_or] at hx
        omega
      rw [sum_prob_mul hu hv huv x hx'.1 hx'.2]
      simp only
      have hc1 : (((x : ℕ) + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
      have hc2 : (((x : ℕ) - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc1, hc2]
      field_simp
      ring
    · rcases ha with ha | ha
      · simp [ha]
      · simp only [ha]
        push_cast
        ring


/-- **For $0 < q < p < 1$ and $0 < \delta < 1$: with the odds ratio $\theta = p(1 - q)/(q(1 - p))$,
the probability $v^m/(u^m + v^m)$ of choosing the worse variant, $u = p(1 - q)$ and $v = q(1 - p)$,
is $1/(1 + \theta^m)$, and it is at most $\delta$ exactly when
$m \ge \ln((1 - \delta)/\delta) / \ln \theta$.** Here $\theta > 1$. Let $0 < q < p < 1$,
$0 < \delta < 1$ and $m \in \mathbb{N}$. Then:

1. $(q(1 - p))^m / ((p(1 - q))^m + (q(1 - p))^m) = 1/(1 + \theta^m)$;
2. $1/(1 + \theta^m) \le \delta$ if and only if $\ln((1 - \delta)/\delta)/\ln \theta \le m$.

So the least such natural number $m$ is the ceiling of $\ln((1 - \delta)/\delta)/\ln \theta$ when
$\delta < 1/2$; when $\delta \ge 1/2$ that ratio is at most $0$ and every $m$ works.

Source: in substance, that the probability of a wrong choice of this rule with sampling in pairs is
$1/(1 + \theta^m)$, a function of the odds ratio only, is in M. Sobel and G. H. Weiss,
*Play-the-winner sampling for selecting the better of two binomial populations*, Biometrika 57
(1970). Derived here: the threshold on $m$ and the proofs. -/
theorem wrong_le_iff {p q δ : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (m : ℕ) :
    (q * (1 - p)) ^ m / ((p * (1 - q)) ^ m + (q * (1 - p)) ^ m) =
      1 / (1 + (p * (1 - q) / (q * (1 - p))) ^ m) ∧
    (1 / (1 + (p * (1 - q) / (q * (1 - p))) ^ m) ≤ δ ↔
      Real.log ((1 - δ) / δ) / Real.log (p * (1 - q) / (q * (1 - p))) ≤ m) := by
  have hu : 0 < p * (1 - q) := mul_pos (by linarith) (by linarith)
  have hv : 0 < q * (1 - p) := mul_pos hq (by linarith)
  set θ := p * (1 - q) / (q * (1 - p)) with hθ
  have hθ1 : 1 < θ := by
    rw [hθ, one_lt_div hv]
    nlinarith
  have hθm : 0 < θ ^ m := pow_pos (by linarith) m
  refine ⟨?_, ?_⟩
  · rw [hθ, div_pow]
    field_simp
    ring
  · have hlog : 0 < Real.log θ := Real.log_pos hθ1
    have hr : 0 < (1 - δ) / δ := div_pos (by linarith) hδ0
    rw [div_le_iff₀ (by positivity), div_le_iff₀ hlog, ← Real.log_pow,
      Real.log_le_log_iff hr hθm, div_le_iff₀ hδ0]
    constructor <;> intro h <;> nlinarith


end Cslib.MachineLearning.Bandit.LeadStoppingRule
