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

-- the three moves of an interior row, weighted by a function of the states
private lemma sum_interior_mul {N : ℕ} (i : Fin N) (hi0 : 0 < (i : ℕ)) (hi : (i : ℕ) + 1 < N)
    (u v : ℝ) (g : Fin N → ℝ) :
    ∑ j : Fin N, ((if (j : ℕ) = i + 1 then u else 0) + (if (j : ℕ) + 1 = i then v else 0) +
      (if j = i then 1 - u - v else 0)) * g j =
      u * g ⟨i + 1, hi⟩ + v * g ⟨i - 1, by omega⟩ + (1 - u - v) * g i := by
  have hup (j : Fin N) : (j : ℕ) = i + 1 ↔ j = ⟨i + 1, hi⟩ := by simp only [Fin.ext_iff]
  have hdown (j : Fin N) : (j : ℕ) + 1 = i ↔ j = ⟨i - 1, by omega⟩ := by
    simp only [Fin.ext_iff]
    omega
  simp [hup, hdown, add_mul, Finset.sum_add_distrib, ite_mul]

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

-- one step from an interior state, weighted by a function of the states
private lemma sum_prob_mul (x : Fin (2 * m + 1)) {i : ℕ} (hx : (x : ℕ) = i + 1)
    (hi : i + 1 < 2 * m) (f : ℕ → ℝ) :
    ∑ j : Fin (2 * m + 1), (leadChain m hu hv huv).prob x j * f j =
      u * f (i + 2) + v * f i + (1 - u - v) * f (i + 1) := by
  change ∑ j : Fin (2 * m + 1), (if (x : ℕ) = 0 ∨ (x : ℕ) = 2 * m then _ else _) * f j = _
  simp only [show ¬ ((x : ℕ) = 0 ∨ (x : ℕ) = 2 * m) by omega, ite_false]
  rw [sum_interior_mul x (by omega) (by omega) u v fun j => f j]
  simp [hx]

-- a state off the ends is a successor below `2m`
private lemma exists_of_notMem_ends {x : Fin (2 * m + 1)} (hx : x ∉ ends m) :
    ∃ i, (x : ℕ) = i + 1 ∧ i + 1 < 2 * m := by
  simp only [ends, Set.mem_ofPred_eq, not_or] at hx
  exact ⟨x - 1, by omega, by omega⟩

-- If each step along a path has probability at least r ≥ 0, the n-step transition probability
-- from its start to its endpoint is at least rⁿ.
private lemma pow_le_matPow {M : ℕ} (P : StochasticMatrix M) {r : ℝ} (hr : 0 ≤ r) :
    ∀ (n : ℕ) (x : ℕ → Fin (M + 1)), (∀ k < n, r ≤ P.prob (x k) (x (k + 1))) →
      r ^ n ≤ P.matPow n (x 0) (x n)
  | 0, _, _ => by simp [StochasticMatrix.matPow]
  | n + 1, x, h => by
    have ih := pow_le_matPow P hr n (fun k => x (k + 1)) fun k hk => h (k + 1) (by omega)
    rw [pow_succ']
    exact (mul_le_mul (h 0 n.succ_pos) ih (pow_nonneg hr n) (P.nonneg _ _)).trans
      (Finset.single_le_sum (f := fun k => P.prob (x 0) k * P.matPow n k (x (n + 1)))
        (fun k _ => mul_nonneg (P.nonneg _ _) (P.matPow_nonneg n k _)) (Finset.mem_univ (x 1)))

-- the chain moves up from an interior state with probability `u` and down with probability `v`
private lemma prob_up {i j : Fin (2 * m + 1)} (hi0 : 0 < (i : ℕ)) (hi : (i : ℕ) < 2 * m)
    (hj : (j : ℕ) = i + 1) : (leadChain m hu hv huv).prob i j = u := by
  grind [leadChain]

private lemma prob_down {i j : Fin (2 * m + 1)} (hi0 : 0 < (i : ℕ)) (hi : (i : ℕ) < 2 * m)
    (hj : (i : ℕ) = j + 1) : (leadChain m hu hv huv).prob i j = v := by
  grind [leadChain]

-- the chain started at an interior state enters the ends with positive probability
private lemma pos_measure_hitting (hpos : 0 < u + v) (x : Fin (2 * m + 1)) (hx : x ∉ ends m) :
    0 < markovChainMeasure (finiteChainKernel (leadChain m hu hv huv)) (Measure.dirac x)
      {ω | hittingAfter (fun n (ω : ℕ → Fin (2 * m + 1)) => ω n) (ends m) 0 ω < ⊤} := by
  obtain ⟨i, hxi, hi⟩ := exists_of_notMem_ends hx
  -- a state of the ends reached with positive probability at some time, along the straight path
  obtain ⟨n, a, ha, hpow⟩ : ∃ n, ∃ a ∈ ends m, 0 < (leadChain m hu hv huv).matPow n x a := by
    rcases hu.lt_or_eq with hu' | hu'
    · have h := pow_le_matPow (leadChain m hu hv huv) hu (2 * m - x)
        (fun k => ⟨min (x + k) (2 * m), by omega⟩) fun k hk => by
          refine (prob_up hu hv huv ?_ ?_ ?_).ge <;> simp only <;> omega
      simp only [Nat.add_zero, min_eq_left (show (x : ℕ) ≤ 2 * m by omega), Fin.eta] at h
      exact ⟨_, _, Or.inr (by simp only; omega), (pow_pos hu' _).trans_le h⟩
    · have h := pow_le_matPow (leadChain m hu hv huv) hv x
        (fun k => ⟨x - k, by omega⟩) fun k hk => by
          refine (prob_down hu hv huv ?_ ?_ ?_).ge <;> simp only <;> omega
      exact ⟨_, _, Or.inl (Nat.sub_self _), (pow_pos (by linarith) _).trans_le h⟩
  rw [← MathlibExt.Probability.FiniteMarkovChain.measureReal_eval_eq_matPow] at hpow
  refine (ENNReal.toReal_pos_iff.1 hpow).1.trans_le (measure_mono fun ω hω => ?_)
  exact (MathlibExt.Probability.FiniteMarkovChain.hittingAfter_coord_lt_top_iff (ends m) ω).2
    ⟨n, by rw [show ω n = a from hω]; exact ha⟩

-- the chain enters the ends almost surely from every state
private lemma ae_hitting (hpos : 0 < u + v) (x : Fin (2 * m + 1)) :
    ∀ᵐ ω ∂markovChainMeasure (finiteChainKernel (leadChain m hu hv huv)) (Measure.dirac x),
      hittingAfter (fun n (ω : ℕ → Fin (2 * m + 1)) => ω n) (ends m) 0 ω < ⊤ :=
  MathlibExt.Probability.FiniteMarkovChain.ae_hittingAfter_lt_top _ (ends m)
    (fun y hy => pos_measure_hitting hu hv huv hpos y hy) x

-- For nonnegative u and v with 0 < u + v ≤ 1, a solution of the interior Poisson equation
-- vanishing at both ends gives the mean stopping time from the centre.
private lemma toReal_lintegral_stopTime (hpos : 0 < u + v) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (h1 : f (2 * m) = 0) (h : ∀ i, i + 1 < 2 * m →
      f (i + 1) = 1 + (u * f (i + 2) + v * f i + (1 - u - v) * f (i + 1))) :
    (∫⁻ ω, (stopTime m ω : ENNReal) ∂leadLaw m hu hv huv).toReal = f m := by
  have H := (MathlibExt.Probability.FiniteMarkovChain.lintegral_hittingAfter_unique
    (leadChain m hu hv huv) (ends m) (ae_hitting hu hv huv hpos)).2.2.2 (fun x => f x)
    (fun x hx => by
      obtain ⟨i, hxi, hi⟩ := exists_of_notMem_ends hx
      rw [sum_prob_mul hu hv huv x hxi hi, hxi, ← h i hi])
    fun a ha => by rcases ha with ha | ha <;> simp only [ha, h0, h1]
  exact (congrFun H ⟨m, by omega⟩).symm

-- Unnormalised weight for reaching the bottom end first.
private noncomputable def botWeight (m : ℕ) (u v : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Ico i (2 * m), v ^ j * u ^ (2 * m - 1 - j)

omit hu hv huv in
-- the weights of the bottom end are harmonic for the chain
private lemma botWeight_harmonic {i : ℕ} (hi : i + 1 < 2 * m) :
    u * botWeight m u v (i + 2) + v * botWeight m u v i + (1 - u - v) * botWeight m u v (i + 1) =
      botWeight m u v (i + 1) := by
  unfold botWeight
  rw [Finset.sum_eq_sum_Ico_succ_bot (show i < 2 * m by omega),
    Finset.sum_eq_sum_Ico_succ_bot hi, show 2 * m - 1 - i = 2 * m - 1 - (i + 1) + 1 by omega]
  ring

omit hu hv huv in
-- Split the full sum at the centre to exhibit the common factor of the two weights.
private lemma botWeight_zero_centre (m : ℕ) (u v : ℝ) :
    botWeight m u v 0 = (u ^ m + v ^ m) * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) ∧
      botWeight m u v m = v ^ m * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
  have hc : ∑ k ∈ range m, v ^ (m + k) * u ^ (2 * m - 1 - (m + k)) =
      v ^ m * ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * m - 1 - (m + k) = m - 1 - k by omega, pow_add, mul_assoc]
  unfold botWeight
  refine ⟨?_, by rw [Finset.sum_Ico_eq_sum_range, show 2 * m - m = m by omega, hc]⟩
  rw [← Finset.range_eq_Ico, show range (2 * m) = range (m + m) by rw [two_mul],
    Finset.sum_range_add, hc, add_mul, Finset.mul_sum (range m) _ (u ^ m)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [show 2 * m - 1 - k = m + (m - 1 - k) by omega, pow_add]
  ring

include hu hv in
-- When u, v ≥ 0 and u + v > 0, at least one end term of this nonempty sum is positive.
private lemma geomSum_pos (hpos : 0 < u + v) (hm : 1 ≤ m) :
    0 < ∑ j ∈ range m, v ^ j * u ^ (m - 1 - j) := by
  have hnn : ∀ j ∈ range m, 0 ≤ v ^ j * u ^ (m - 1 - j) := fun j _ => by positivity
  rcases hu.lt_or_eq with hu' | hu'
  · exact Finset.sum_pos' hnn ⟨0, Finset.mem_range.2 hm, by simpa using pow_pos hu' _⟩
  · exact Finset.sum_pos' hnn ⟨m - 1, Finset.mem_range.2 (by omega), by
      simpa using pow_pos (by linarith : 0 < v) _⟩

include hu hv in
private lemma botWeight_normalization (hpos : 0 < u + v) (hm : 1 ≤ m) :
    0 < botWeight m u v 0 ∧ 0 < u ^ m + v ^ m ∧
      botWeight m u v m / botWeight m u v 0 = v ^ m / (u ^ m + v ^ m) := by
  obtain ⟨h0, hc⟩ := botWeight_zero_centre m u v
  have hS := geomSum_pos hu hv hpos hm
  have hF0 : 0 < botWeight m u v 0 := by
    rw [botWeight, ← Finset.range_eq_Ico]
    exact geomSum_pos hu hv hpos (m := 2 * m) (by omega)
  refine ⟨hF0, ?_, ?_⟩
  · rw [h0] at hF0
    exact pos_of_mul_pos_left hF0 hS.le
  · rw [hc, h0, mul_div_mul_right _ _ hS.ne']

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
  have hT := ae_hitting (m := m) hu hv huv hpos
  refine ⟨hT ⟨m, by omega⟩, ?_⟩
  obtain ⟨hF0, -, hcentre⟩ := botWeight_normalization hu hv hpos hm
  let f := fun i => botWeight m u v i / botWeight m u v 0
  have H := (MathlibExt.Probability.FiniteMarkovChain.measure_hittingAfter_mem_unique
    (leadChain m hu hv huv) (ends m) {i | (i : ℕ) = 0} (fun i hi => Or.inl hi) hT).2.2
    (fun x => f x) (fun x hx => ?_) fun a ha => ?_
  · exact (congrFun H ⟨m, by omega⟩).symm.trans hcentre
  · obtain ⟨i, hxi, hi⟩ := exists_of_notMem_ends hx
    rw [sum_prob_mul hu hv huv x hxi hi f, hxi]
    unfold f
    linear_combination (-1 / botWeight m u v 0) * botWeight_harmonic (u := u) (v := v) hi
  · rcases ha with ha | ha
    · rw [Set.indicator_of_mem (show a ∈ {i : Fin (2 * m + 1) | (i : ℕ) = 0} from ha)]
      simp [ha, f, hF0.ne']
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega)]
      simp [ha, f, botWeight]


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
  refine ⟨(MathlibExt.Probability.FiniteMarkovChain.lintegral_hittingAfter_unique
    (leadChain m hu hv huv) (ends m) (ae_hitting hu hv huv hpos)).1 ⟨m, by omega⟩,
    fun huv' => ?_, fun huv' => ?_⟩
  · -- `u ≠ v`: the candidate from the probability of stopping at the bottom
    obtain ⟨hF0, hden, hcentre⟩ := botWeight_normalization hu hv hpos hm
    have hd : u - v ≠ 0 := sub_ne_zero.2 huv'
    rw [toReal_lintegral_stopTime hu hv huv hpos
      (fun i => (2 * m * (1 - botWeight m u v i / botWeight m u v 0) - i) / (u - v))
      (by simp [hF0.ne']) (by simp [botWeight]) fun i hi => ?_]
    · rw [hcentre]
      field_simp
      ring
    · have := botWeight_harmonic (u := u) (v := v) hi
      push_cast
      field_simp
      linear_combination (2 * m : ℝ) * this
  · -- `u = v`: the parabola `i (2m - i) / (2u)`
    subst huv'
    have hu0 : 0 < u := by linarith
    rw [toReal_lintegral_stopTime hu hv huv hpos (fun i => (i : ℝ) * (2 * m - i) / (2 * u))
      (by simp) (by simp) fun i hi => ?_]
    · field_simp
      ring
    · push_cast
      field_simp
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
