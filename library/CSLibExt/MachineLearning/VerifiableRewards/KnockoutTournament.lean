/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.DecisionAmplification
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A knockout tournament with a noisy judge

A model writes $n$ answers, and a judge compares two of them. One answer $x$ is preferred: against
any other answer, the judge prefers $x$ with probability at least $1/2 + \gamma$, in both orders.
Nothing is assumed on the comparisons between the other answers: they may be arbitrary, for instance
cyclic. How many comparisons find $x$?

A knockout tournament on $2^L$ answers plays $L$ rounds of matches between pairs, and each match
keeps the winner.

* For any matches, if $x$ is among the answers and loses a match of round $r$ with probability at
  most $e_r$, whoever it plays and in either order, then the champion is $x$ with probability at
  least $1 - (e_1 + \cdots + e_L)$.
* For $\gamma > 0$, by a bound of the library for majorities of independent votes, a match between
  $x$ and any distinct opponent decided by the majority of $m$ independent comparisons, with ties to
  the second answer, goes to the opponent with probability at most $e^{-2\gamma^2 m}$, in both
  orders.
* For $\gamma > 0$ and $0 < \delta \le 1$, with
  $m_r = \lceil (\log(1/\delta) + r \log 2)/(2\gamma^2) \rceil$ comparisons per match in round $r$,
  the champion is $x$ with probability at least $1 - \delta$, and the tournament makes
  $\sum_{r=1}^{L} 2^{L-r} m_r \le 2^L (1 + (\log(1/\delta) + 2\log 2)/(2\gamma^2))$ comparisons, a
  number fixed in advance.

The later rounds make longer matches because they have fewer of them: round $r$ has $2^{L-r}$
matches, so its matches can be made longer at little cost, and the error bounds $\delta 2^{-r}$ of
the rounds add up to at most $\delta$. The judge must be right more than half of the time only on
the pairs that contain $x$.

## Results

* `knockout_champion`: the champion for any matches.
* `knockout_noisy_judge`: longer matches in later rounds, and the number of comparisons.

## Implementation notes

The law of the champion is `champion`, a probability mass function defined by recursion on $L$: the
champions of the two halves are drawn independently, then the final is drawn from the round-$L$
match law for those champions. A match decided by a majority is `majorityMatch`, the law of the
majority of the comparisons (`true` when more than half are `true`, so a tie goes to the second
answer) under the product of their laws. The number of comparisons is `comparisons`, defined by the
same recursion, and `matchLength` is $m_r$.

* The first result is an induction on $L$: if $x$ is in the first half, the champion is $x$ when the
  first half gives $x$ and $x$ then wins the final, which fails with probability at most the error
  of the first half plus $e_L$; the second half is the same.
* A match decided by a majority: the bound of the library for a majority of independent votes, each
  wrong with probability at most $1/2 - \gamma$; for the second answer, a strict majority for the
  first answer is a failure of the majority of the negated comparisons.
* In the second result, $e^{-2\gamma^2 m_r} \le \delta 2^{-r}$, $\sum_{r=1}^{L} 2^{-r} \le 1$ and
  $\sum_{r=1}^{L} r 2^{-r} \le 2$.

## References

* U. Feige, P. Raghavan, D. Peleg and E. Upfal, *Computing with Noisy Information*, SIAM Journal on
  Computing 23(5) (1994), Section 1.3, p. 1003, and p. 1012 (not read; unverified): noisy
  comparisons, and a knockout tournament with longer matches in the later rounds, stated there to
  find the largest element with error probability at most $\delta$ using $O(n \log(1/\delta))$
  comparisons.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58, 1963 (not read; unverified): the bound for a majority of
  independent votes.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.KnockoutTournament

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Y : Type*}

/-! ### The tournament -/

/-- **Law of the champion of a knockout tournament.** Let $Y$ be a set of answers and, for each
round $r$ and answers $a$ and $b$, a law on $\{\text{true}, \text{false}\}$, true meaning that $a$
wins the match of round $r$ against $b$. The law of the champion of the tournament on $2^L$ answers
$y_0, \dots, y_{2^L - 1}$ is the point mass at $y_0$ for $L = 0$; for $L + 1$ rounds, the champion
$a$ of the first $2^L$ answers and the champion $b$ of the last $2^L$ answers are drawn
independently, then a match of round $L + 1$ between $a$ and $b$, whose winner is the champion.

Source: introduced here. -/
noncomputable def champion (win : ℕ → Y → Y → PMF Bool) : (L : ℕ) → (Fin (2 ^ L) → Y) → PMF Y
  | 0, y => PMF.pure (y ⟨0, Nat.two_pow_pos 0⟩)
  | L + 1, y =>
    (champion win L fun i => y ⟨i, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right two_pos
      (Nat.le_succ L))⟩).bind fun a =>
    (champion win L fun i => y ⟨2 ^ L + i, by rw [pow_succ, mul_two]; omega⟩).bind fun b =>
      (win (L + 1) a b).map fun w => if w then a else b

section Champion

variable {win : ℕ → Y → Y → PMF Bool} {e : ℕ → ℝ≥0∞} {x : Y}

-- The match of `x` against `b` gives `x` with probability at least `1 - e`.
private theorem one_le_match_left {r : ℕ} (he : ∀ b, b ≠ x → win r x b false ≤ e r) (b : Y) :
    1 ≤ ((win r x b).map fun w => if w then x else b) x + e r := by
  classical
  have hsum : win r x b true + win r x b false = 1 := by
    have := (win r x b).tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at this
  by_cases hb : b = x
  · subst hb
    have : ((win r b b).map fun w => if w then b else b) = PMF.pure b := by
      simp only [ite_self]
      exact PMF.map_const _ _
    simp only [this, PMF.pure_apply, ↓reduceIte]
    exact le_self_add
  · have hge : win r x b true ≤ ((win r x b).map fun w => if w then x else b) x := by
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ true)
      simp
    calc 1 = win r x b true + win r x b false := hsum.symm
      _ ≤ _ := add_le_add hge (he b hb)

private theorem one_le_match_right {r : ℕ} (he : ∀ b, b ≠ x → win r b x true ≤ e r) (a : Y) :
    1 ≤ ((win r a x).map fun w => if w then a else x) x + e r := by
  classical
  have hsum : win r a x true + win r a x false = 1 := by
    have := (win r a x).tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at this
  by_cases ha : a = x
  · subst ha
    have : ((win r a a).map fun w => if w then a else a) = PMF.pure a := by
      simp only [ite_self]
      exact PMF.map_const _ _
    simp only [this, PMF.pure_apply, ↓reduceIte]
    exact le_self_add
  · have hge : win r a x false ≤ ((win r a x).map fun w => if w then a else x) x := by
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ false)
      simp
    calc 1 = win r a x true + win r a x false := hsum.symm
      _ ≤ _ := by rw [add_comm (win r a x true)]; exact add_le_add hge (he a ha)

-- A probability `p ≤ 1` and `1 ≤ t + e` give `p ≤ p t + e`.
private theorem le_mul_add {p t e : ℝ≥0∞} (hp : p ≤ 1) (h : 1 ≤ t + e) : p ≤ p * t + e := by
  calc p = p * 1 := (mul_one p).symm
    _ ≤ p * (t + e) := by gcongr
    _ = p * t + p * e := mul_add _ _ _
    _ ≤ p * t + e := by gcongr; exact mul_le_of_le_one_left (by positivity) hp

-- A law `Q` and `c ≤ f b + e` for every `b` give `c ≤ ∑ Q b f b + e`.
private theorem le_tsum_mul_add (Q : PMF Y) {f : Y → ℝ≥0∞} {c e : ℝ≥0∞}
    (h : ∀ b, c ≤ f b + e) : c ≤ ∑' b, Q b * f b + e := by
  calc c = ∑' b, Q b * c := by rw [ENNReal.tsum_mul_right, Q.tsum_coe, one_mul]
    _ ≤ ∑' b, Q b * (f b + e) := tsum_le_tsum fun b => by gcongr; exact h b
    _ = ∑' b, Q b * f b + e := by
      simp_rw [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, Q.tsum_coe, one_mul]

end Champion

/-! ### Any matches -/

/-- **Champion probability bound for a participating answer with uniform per-round bounds on its
match loss probabilities in either order.** A knockout tournament on $2^L$ answers $y_0, \dots,
y_{2^L - 1}$, possibly with repetitions, is played in $L$ rounds: for $L \ge 1$ the champions of the
tournaments on the first and on the second half play a match of round $L$, and the champion of one
answer is that answer. Each match uses fresh randomness: given the round $r$ and the participants
$a$ and $b$, the answer $a$ wins with a probability determined by $r$, $a$ and $b$, and $b$ wins
otherwise. Let $x$ be an answer and $e_1, e_2, \dots \ge 0$ such that, in every round $r$ and
against every answer $b \ne x$, the answer $x$ loses the match with probability at most $e_r$, in
either order. Nothing is assumed on the matches between other answers. If $x$ is one of $y_0, \dots,
y_{2^L - 1}$, then the champion is $x$ with probability at least $1 - (e_1 + \cdots + e_L)$.

Source: derived here. -/
theorem knockout_champion (win : ℕ → Y → Y → PMF Bool) (e : ℕ → ℝ≥0∞) {x : Y}
    (he : ∀ r b, b ≠ x → win r x b false ≤ e r ∧ win r b x true ≤ e r) (L : ℕ)
    (y : Fin (2 ^ L) → Y) (hy : ∃ i, y i = x) :
    1 - ∑ r ∈ Icc 1 L, e r ≤ champion win L y x := by
  rw [tsub_le_iff_right]
  induction L with
  | zero =>
    obtain ⟨i, hi⟩ := hy
    have h0 : i = ⟨0, Nat.two_pow_pos 0⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
    subst h0
    have hi' : x = y 0 := hi.symm
    simp [champion, hi']
  | succ L ih =>
    obtain ⟨i, hi⟩ := hy
    rw [sum_Icc_succ_top (by omega)]
    set P := champion win L fun i => y ⟨i, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right two_pos
      (Nat.le_succ L))⟩ with hP
    set Q := champion win L fun i => y ⟨2 ^ L + i, by rw [pow_succ, mul_two]; omega⟩ with hQ
    set F : Y → Y → PMF Y := fun a b => (win (L + 1) a b).map fun w => if w then a else b
    have hstep : champion win (L + 1) y = P.bind fun a => Q.bind fun b => F a b := rfl
    have hval : champion win (L + 1) y x = ∑' a, P a * ∑' b, Q b * F a b x := by
      rw [hstep, PMF.bind_apply]
      simp_rw [PMF.bind_apply]
    by_cases hlt : (i : ℕ) < 2 ^ L
    · -- the preferred answer is in the first half
      have hPx := ih (fun i => y ⟨i, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right two_pos
        (Nat.le_succ L))⟩) ⟨⟨i, hlt⟩, hi⟩
      have hG : 1 ≤ ∑' b, Q b * F x b x + e (L + 1) :=
        le_tsum_mul_add Q fun b =>
          one_le_match_left (r := L + 1) (fun b hb => (he (L + 1) b hb).1) b
      have hge : P x * ∑' b, Q b * F x b x ≤ champion win (L + 1) y x := by
        rw [hval]
        exact le_tsum (fun a => P a * ∑' b, Q b * F a b x) x
      have h1 := le_mul_add (P.coe_le_one x) hG
      calc 1 ≤ P x + ∑ r ∈ Icc 1 L, e r := hPx
        _ ≤ P x * ∑' b, Q b * F x b x + e (L + 1) + ∑ r ∈ Icc 1 L, e r := by gcongr
        _ ≤ champion win (L + 1) y x + e (L + 1) + ∑ r ∈ Icc 1 L, e r := by gcongr
        _ = champion win (L + 1) y x + (∑ r ∈ Icc 1 L, e r + e (L + 1)) := by ring
    · -- the preferred answer is in the second half
      have hi2 : (i : ℕ) - 2 ^ L < 2 ^ L := by
        have := lt_of_lt_of_eq i.isLt (by ring : 2 ^ (L + 1) = 2 ^ L + 2 ^ L)
        omega
      have hQx := ih (fun i => y ⟨2 ^ L + i, by rw [pow_succ, mul_two]; omega⟩)
        ⟨⟨i - 2 ^ L, hi2⟩, by rw [← hi]; congr 1; ext; simp only; omega⟩
      have hle : Q x ≤ champion win (L + 1) y x + e (L + 1) := by
        rw [hval]
        refine le_tsum_mul_add P fun a => ?_
        have h1 := le_mul_add (Q.coe_le_one x)
          (one_le_match_right (r := L + 1) (fun b hb => (he (L + 1) b hb).2) a)
        exact h1.trans (add_le_add (le_tsum (fun b => Q b * F a b x) x) le_rfl)
      calc 1 ≤ Q x + ∑ r ∈ Icc 1 L, e r := hQx
        _ ≤ champion win (L + 1) y x + e (L + 1) + ∑ r ∈ Icc 1 L, e r := by gcongr
        _ = champion win (L + 1) y x + (∑ r ∈ Icc 1 L, e r + e (L + 1)) := by ring

/-! ### Matches decided by a majority of comparisons -/

open Cslib.Complexity.BPPAmplification in
/-- **Law of a match decided by the majority of independent comparisons.** For a law $p$ on
$\{\text{true}, \text{false}\}$ and $m \in \mathbb{N}$, the law of the majority of $m$ independent
comparisons of law $p$: true when strictly more than half of them are true, false otherwise, so that
a tie gives false.

Source: introduced here. -/
noncomputable def majorityMatch (p : PMF Bool) (m : ℕ) : PMF Bool :=
  (Measure.pi fun _ : Fin m => p.toMeasure).toPMF.map majority

section Majority

open Cslib.Complexity.BPPAmplification

-- A strict majority of `true` gives no strict majority of `true` among the negations.
private theorem majority_not {m : ℕ} {v : Fin m → Bool} (h : majority v = true) :
    majority (fun i => !v i) = false := by
  simp only [majority, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at h ⊢
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i => v i = true)
  have heq : (univ.filter fun i => (!v i) = true) = univ.filter fun i => ¬ v i = true := by
    ext i
    simp
  rw [heq]
  rw [card_univ, Fintype.card_fin] at hc
  omega

private theorem majorityMatch_apply (p : PMF Bool) (m : ℕ) (w : Bool) :
    majorityMatch p m w = (Measure.pi fun _ : Fin m => p.toMeasure) (majority ⁻¹' {w}) := by
  rw [majorityMatch, ← PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w),
    PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (measurableSet_singleton w),
    Measure.toPMF_toMeasure]

private theorem pi_coord (p : PMF Bool) (m : ℕ) (i : Fin m) (b : Bool) :
    (Measure.pi fun _ : Fin m => p.toMeasure) {ω | ω i = b} = p b := by
  have h := (measurePreserving_eval (fun _ : Fin m => p.toMeasure) i).measure_preimage
    (measurableSet_singleton b).nullMeasurableSet
  rw [PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)] at h
  exact h

end Majority

open Cslib.Complexity.BPPAmplification Cslib.Algorithms.Lean.RandomizedConversion in
-- A match decided by the majority of `m` independent comparisons goes to the second answer with
-- probability at most `e^{-2γ²m}` when each comparison prefers it with probability at most
-- `1/2 - γ`, and the same for the first answer: the bound of `majority_failure_le` for a majority
-- of independent votes, applied to the comparisons and to their negations.
private theorem majority_match_error (p : PMF Bool) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    ((p false).toReal ≤ 1 / 2 - γ →
      (majorityMatch p m false).toReal ≤ Real.exp (-2 * γ ^ 2 * m)) ∧
    ((p true).toReal ≤ 1 / 2 - γ →
      (majorityMatch p m true).toReal ≤ Real.exp (-2 * γ ^ 2 * m)) := by
  set μ := Measure.pi fun _ : Fin m => p.toMeasure with hμ
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hind : iIndepFun (fun i (ω : Fin m → Bool) => ω i) μ :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    have h := majority_failure_le μ (fun i (ω : Fin m → Bool) => ω i)
      (fun i => measurable_pi_apply i) hind hγ fun i => by
        rw [measureReal_def, pi_coord]
        exact hp
    rw [majorityMatch_apply]
    exact h
  · have hind : iIndepFun (fun i (ω : Fin m → Bool) => !ω i) μ :=
      iIndepFun_pi (X := fun _ => not) fun _ => (measurable_of_countable _).aemeasurable
    have h := majority_failure_le μ (fun i (ω : Fin m → Bool) => !ω i)
      (fun i => (measurable_of_countable not).comp (measurable_pi_apply i)) hind hγ fun i => by
        have hset : {ω : Fin m → Bool | (!ω i) = false} = {ω | ω i = true} := by
          ext ω
          simp
        rw [hset, measureReal_def, pi_coord]
        exact hp
    rw [majorityMatch_apply]
    refine le_trans (measureReal_mono (fun ω hω => ?_)) h
    exact majority_not hω

/-! ### Longer matches in later rounds -/

/-- **Number of comparisons of a knockout tournament.** For numbers $m_r$ of comparisons per match
of the round $r$, the number of comparisons of the tournament on $2^L$ answers is $C_0 = 0$ and
$C_{L+1} = 2 C_L + m_{L+1}$: those of the two halves and those of the final.

Source: introduced here. -/
def comparisons (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => 2 * comparisons m L + m (L + 1)

/-- **Number of comparisons of a match of round $r$.** For real numbers $\gamma$ and $\delta$ and $r
\in \mathbb{N}$, $m_r = \lceil (\log(1/\delta) + r \log 2) / (2\gamma^2) \rceil$, where the ceiling
of a negative number is read as $0$, $x / 0$ as $0$ and $\log x$ as $\log |x|$, with $\log 0 = 0$.

Source: introduced here. -/
noncomputable def matchLength (γ δ : ℝ) (r : ℕ) : ℕ :=
  ⌈(Real.log (1 / δ) + r * Real.log 2) / (2 * γ ^ 2)⌉₊

section Sums

private theorem sum_half_pow (L : ℕ) : ∑ r ∈ Icc 1 L, (1 / 2 : ℝ) ^ r = 1 - (1 / 2) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega), ih, pow_succ]
    ring

private theorem sum_mul_half_pow (L : ℕ) :
    ∑ r ∈ Icc 1 L, (r : ℝ) * (1 / 2 : ℝ) ^ r = 2 - (L + 2) * (1 / 2) ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega), ih, pow_succ]
    push_cast
    ring

private theorem comparisons_eq (m : ℕ → ℕ) (L : ℕ) :
    comparisons m L = ∑ r ∈ Icc 1 L, 2 ^ (L - r) * m r := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [comparisons, ih, sum_Icc_succ_top (by omega), mul_sum, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr' : r ≤ L := (mem_Icc.mp hr).2
    rw [show L + 1 - r = L - r + 1 by omega, pow_succ]
    ring

end Sums

open Cslib.Complexity.BPPAmplification in
/-- **Success probability and comparison count for a knockout tournament with majority matches and a
participating answer preferred by a uniform positive margin in either order.** A judge compares two
answers $a$ and $b$ and prefers $a$ with a probability that depends on the pair, independently in
every comparison. Let $x$ be an answer and $\gamma > 0$ such that, for every answer $b \ne x$, the
judge prefers $x$ to $b$ with probability at least $1/2 + \gamma$, whether $x$ is compared first or
second; nothing is assumed on the pairs without $x$. A knockout tournament on $2^L$ answers $y_0,
\dots, y_{2^L - 1}$, possibly with repetitions, is played in $L$ rounds: for $L \ge 1$ the champions
of the tournaments on the first and on the second half play a match of round $L$, and the champion
of one answer is that answer. Let $0 < \delta \le 1$. Given its participants $a$ and $b$, each match
of round $r$ uses $m_r = \lceil (\log(1/\delta) + r \log 2)/(2\gamma^2) \rceil$ fresh independent
comparisons from the judge's law for that pair and is decided by their majority, with ties to $b$.
If $x$ is one of $y_0, \dots, y_{2^L - 1}$, then:

1. the champion is $x$ with probability at least $1 - \delta$;
2. the tournament makes $\sum_{r=1}^{L} 2^{L-r} m_r$ comparisons, a number fixed in advance;
3. this number is at most $2^L \bigl(1 + (\log(1/\delta) + 2 \log 2)/(2\gamma^2)\bigr)$.

Source: a knockout tournament with longer matches in the later rounds, which finds the largest of
$n$ elements with error probability at most $\delta$ using a number of noisy comparisons
proportional to $n \log(1/\delta)$, is described, with this bound stated without proof, by U. Feige,
P. Raghavan, D. Peleg and E. Upfal, *Computing with Noisy Information*, SIAM Journal on Computing
23(5) (1994), Section 1.3, p. 1003 (not read; unverified), there for comparisons each wrong with a
probability at most $p < 1/2$, for every pair, and used again on p. 1012 (not read; unverified). The
bound for one match is Hoeffding's inequality, W. Hoeffding, *Probability inequalities for sums of
bounded random variables*, Journal of the American Statistical Association 58, 1963 (not read;
unverified), for a majority of independent votes. Derived here: the hypothesis only on the pairs
that contain $x$, the lengths $m_r$, the explicit number of comparisons, and the proof. -/
theorem knockout_noisy_judge (judge : Y → Y → PMF Bool) {x : Y} {γ δ : ℝ} (hγ : 0 < γ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : ∀ b, b ≠ x →
      (judge x b false).toReal ≤ 1 / 2 - γ ∧ (judge b x true).toReal ≤ 1 / 2 - γ)
    (L : ℕ) (y : Fin (2 ^ L) → Y) (hy : ∃ i, y i = x) :
    1 - ENNReal.ofReal δ ≤
        champion (fun r a b => majorityMatch (judge a b) (matchLength γ δ r)) L y x ∧
      comparisons (matchLength γ δ) L = ∑ r ∈ Icc 1 L, 2 ^ (L - r) * matchLength γ δ r ∧
      (comparisons (matchLength γ δ) L : ℝ) ≤
        2 ^ L * (1 + (Real.log (1 / δ) + 2 * Real.log 2) / (2 * γ ^ 2)) := by
  set A := Real.log (1 / δ) with hA
  have hA0 : 0 ≤ A := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ2 : 0 < 2 * γ ^ 2 := by positivity
  -- the error of a match of round `r` is at most `δ / 2 ^ r`
  have hexp : ∀ r : ℕ, Real.exp (-2 * γ ^ 2 * matchLength γ δ r) ≤ δ * (1 / 2) ^ r := by
    intro r
    have hm : (A + r * Real.log 2) / (2 * γ ^ 2) ≤ matchLength γ δ r := Nat.le_ceil _
    rw [div_le_iff₀ hγ2] at hm
    have h1 : Real.exp (-2 * γ ^ 2 * matchLength γ δ r) ≤ Real.exp (-(A + r * Real.log 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(A + r * Real.log 2)) = δ * (1 / 2) ^ r := by
      rw [neg_add, Real.exp_add, hA, Real.exp_neg, Real.exp_log (by positivity), Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
      field_simp
      rw [← mul_pow]
      norm_num
    exact h1.trans h2.le
  set e : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (δ * (1 / 2) ^ r) with he
  have hwin : ∀ r b, b ≠ x →
      majorityMatch (judge x b) (matchLength γ δ r) false ≤ e r ∧
        majorityMatch (judge b x) (matchLength γ δ r) true ≤ e r := by
    intro r b hb
    obtain ⟨h1, h2⟩ := majority_match_error (judge x b) hγ (matchLength γ δ r)
    obtain ⟨h3, h4⟩ := majority_match_error (judge b x) hγ (matchLength γ δ r)
    constructor
    · rw [he, ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)]
      exact (h1 (hx b hb).1).trans (hexp r)
    · rw [he, ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)]
      exact (h4 (hx b hb).2).trans (hexp r)
  have hchamp := knockout_champion (fun r a b => majorityMatch (judge a b) (matchLength γ δ r))
    e hwin L y hy
  have hsum : ∑ r ∈ Icc 1 L, e r ≤ ENNReal.ofReal δ := by
    rw [he, ← ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_sum, sum_half_pow]
    have : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
    nlinarith
  refine ⟨(tsub_le_tsub_left hsum 1).trans hchamp, comparisons_eq _ L, ?_⟩
  -- the number of comparisons
  rw [comparisons_eq]
  push_cast
  have hpow : ∀ r ∈ Icc 1 L, (2 : ℝ) ^ (L - r) = 2 ^ L * (1 / 2) ^ r := by
    intro r hr
    rw [pow_sub₀ _ (by norm_num) (mem_Icc.mp hr).2, one_div_pow, one_div]
  have hterm : ∀ r ∈ Icc 1 L, (2 : ℝ) ^ (L - r) * (matchLength γ δ r : ℝ) ≤
      2 ^ L * (1 + A / (2 * γ ^ 2)) * (1 / 2) ^ r +
        2 ^ L * (Real.log 2 / (2 * γ ^ 2)) * ((r : ℝ) * (1 / 2) ^ r) := by
    intro r hr
    have hle : (matchLength γ δ r : ℝ) ≤ (A + r * Real.log 2) / (2 * γ ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    rw [hpow r hr]
    calc 2 ^ L * (1 / 2 : ℝ) ^ r * (matchLength γ δ r : ℝ)
        ≤ 2 ^ L * (1 / 2) ^ r * ((A + r * Real.log 2) / (2 * γ ^ 2) + 1) := by gcongr
      _ = _ := by rw [add_div, mul_div_assoc]; ring
  calc ∑ r ∈ Icc 1 L, (2 : ℝ) ^ (L - r) * (matchLength γ δ r : ℝ)
      ≤ ∑ r ∈ Icc 1 L, (2 ^ L * (1 + A / (2 * γ ^ 2)) * (1 / 2) ^ r +
          2 ^ L * (Real.log 2 / (2 * γ ^ 2)) * ((r : ℝ) * (1 / 2) ^ r)) := sum_le_sum hterm
    _ = 2 ^ L * (1 + A / (2 * γ ^ 2)) * (1 - (1 / 2) ^ L) +
          2 ^ L * (Real.log 2 / (2 * γ ^ 2)) * (2 - (L + 2) * (1 / 2) ^ L) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_half_pow, sum_mul_half_pow]
    _ ≤ 2 ^ L * (1 + A / (2 * γ ^ 2)) * 1 + 2 ^ L * (Real.log 2 / (2 * γ ^ 2)) * 2 := by
      have h1 : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
      have h2 : 0 ≤ ((L : ℝ) + 2) * (1 / 2) ^ L := by positivity
      have h3 : 0 ≤ (2 : ℝ) ^ L * (1 + A / (2 * γ ^ 2)) := by positivity
      have h4 : 0 ≤ (2 : ℝ) ^ L * (Real.log 2 / (2 * γ ^ 2)) := by positivity
      gcongr <;> linarith
    _ = 2 ^ L * (1 + (A + 2 * Real.log 2) / (2 * γ ^ 2)) := by ring

end Cslib.MachineLearning.VerifiableRewards.KnockoutTournament
