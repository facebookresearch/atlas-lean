/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FinitePrefixStopping
import MathlibExt.Probability.FinitePrefixGeometric
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# When a language model stops with probability 1

A language model on a finite set of tokens gives, after each prefix of tokens, a law on the tokens
and an end mark. Let $s_n$ be the probability of producing $n$ tokens without stopping and
$\mathrm{stop}_n$ the probability of stopping right after $n$ tokens, so that
$s_{n+1} = s_n - \mathrm{stop}_n$. The model gives a finite answer with probability $1$ exactly when
$s_n = 0$ for some $n$ or $\sum_n \mathrm{stop}_n/s_n = \infty$, the quotient being the stopping
probability after $n$ tokens averaged over the prefixes that are reached. Stopping probabilities at
least $f(n)$ with $\sum f = \infty$ suffice, and stopping probabilities at most $g(n) < 1$ with
$\sum g < \infty$ leave a positive probability of never stopping. With the stopping probability
$1/(n + 2)^2$ the model never stops with probability exactly $1/2$; with $1/(n + 2)$ it stops with
probability $1$ but its mean number of tokens is infinite.

* `survivalMass_succ_eq`: $s_{n+1} = (1 - \mathrm{stop}_n/s_n)\, s_n$.
* `totalTerminatedMass_eq_one_iff`: a finite answer with probability $1$ exactly when $s_n = 0$ for
  some $n$ or $\sum_n \mathrm{stop}_n/s_n = \infty$.
* `totalTerminatedMass_eq_one_of_le`: stopping probabilities at least $f(n)$ with $\sum f = \infty$
  suffice; the constant case is `uniformEOS_termination`.
* `totalTerminatedMass_lt_one_of_le`: stopping probabilities at most $g(n) < 1$ with
  $\sum g < \infty$ leave a positive probability of never stopping.
* `totalTerminatedMass_eq_half`, `totalTerminatedMass_eq_one_and_tsum_survivalMass`: the stopping
  probabilities $1/(n + 2)^2$ and $1/(n + 2)$.

## References

* L. Du, L. Torroba Hennigen, T. Pimentel, C. Meister, J. Eisner and R. Cotterell, *A
  measure-theoretic characterization of tight language models*, Annual Meeting of the Association
  for Computational Linguistics (2023).
-/

@[expose] public section

namespace MathlibExt.Probability.FinitePrefix

open scoped ENNReal
open Filter Topology

variable {Token : Type*} [Fintype Token]

-- The total mass of the finite answers is one minus the limit of the survival masses.
private lemma total_eq_one_sub_iInf (q : List Token → PMF (Option Token)) :
    totalTerminatedMass q = 1 - ⨅ n, survivalMass q n := by
  rw [ENNReal.sub_iInf, totalTerminatedMass, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  have h := partial_mass_balance q N
  have hfin : survivalMass q N ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (survivalMass_le_one q N)
  rw [← h, ENNReal.add_sub_cancel_right hfin]

-- A stopping probability at least `f n` at every prefix of length `n` stops at least that share.
private lemma mul_survivalMass_le_stopMass (n : ℕ) :
    ∀ (q : List Token → PMF (Option Token)) (f : ℕ → ℝ≥0∞),
      (∀ w, f w.length ≤ eosProb q w) → f n * survivalMass q n ≤ stopMass q n := by
  induction n with
  | zero =>
    intro q f hf
    simpa [survivalMass_zero, stopMass_zero] using hf []
  | succ n ih =>
    intro q f hf
    rw [survivalMass_succ, stopMass_succ, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    gcongr
    exact ih (fun p => q (a :: p)) (fun k => f (k + 1)) fun w => hf (a :: w)

-- A stopping probability at most `g n` at every prefix of length `n` stops at most that share.
private lemma stopMass_le_mul_survivalMass (n : ℕ) :
    ∀ (q : List Token → PMF (Option Token)) (g : ℕ → ℝ≥0∞),
      (∀ w, eosProb q w ≤ g w.length) → stopMass q n ≤ g n * survivalMass q n := by
  induction n with
  | zero =>
    intro q g hg
    simpa [survivalMass_zero, stopMass_zero] using hg []
  | succ n ih =>
    intro q g hg
    rw [survivalMass_succ, stopMass_succ, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    gcongr
    exact ih (fun p => q (a :: p)) (fun k => g (k + 1)) fun w => hg (a :: w)

-- The survival masses are finite.
private lemma survivalMass_ne_top (q : List Token → PMF (Option Token)) (n : ℕ) :
    survivalMass q n ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (survivalMass_le_one q n)

-- The stopping mass is at most the survival mass.
private lemma stopMass_le_survivalMass (q : List Token → PMF (Option Token)) (n : ℕ) :
    stopMass q n ≤ survivalMass q n := by
  rw [← stop_add_survival_succ q n]; exact le_self_add

/-- **After $n$ tokens, a language model goes on with probability one minus its averaged stopping
probability: $s_{n+1} = (1 - \mathrm{stop}_n/s_n)\, s_n$.** A language model on a finite set of
tokens gives, after each prefix $w$ of tokens, a law on the tokens and an end mark; $s_n$ is the
probability of producing $n$ tokens without stopping and $\mathrm{stop}_n$ the probability of
stopping right after $n$ tokens, with values in $[0, \infty]$ and $0/0 = 0$. For every such model
and every $n$, $s_{n+1} = (1 - \mathrm{stop}_n/s_n)\, s_n$; the quotient is the stopping probability
after $n$ tokens averaged over the prefixes that are reached, and it is $0$ when $s_n = 0$.

Source: in substance, L. Du, L. Torroba Hennigen, T. Pimentel, C. Meister, J. Eisner and R.
Cotterell, *A measure-theoretic characterization of tight language models*, Annual Meeting of the
Association for Computational Linguistics (2023); derived here: this statement. -/
theorem survivalMass_succ_eq (q : List Token → PMF (Option Token)) (n : ℕ) :
    survivalMass q (n + 1) = (1 - stopMass q n / survivalMass q n) * survivalMass q n := by
  have hbal := stop_add_survival_succ q n
  by_cases h0 : survivalMass q n = 0
  · rw [h0, mul_zero]
    have := survivalMass_antitone q (Nat.le_succ n)
    simp only at this
    rw [h0] at this
    exact le_antisymm this zero_le
  · have hfin := survivalMass_ne_top q n
    have hstop : stopMass q n ≠ ∞ := ne_top_of_le_ne_top hfin (stopMass_le_survivalMass q n)
    rw [ENNReal.sub_mul (fun _ _ => hfin), one_mul, ENNReal.div_mul_cancel h0 hfin]
    rw [← hbal, ENNReal.add_sub_cancel_left hstop]

-- One step of the survival masses, in subtractive form.
private lemma survivalMass_succ_eq_sub (q : List Token → PMF (Option Token)) (n : ℕ) :
    survivalMass q (n + 1) =
      survivalMass q n - stopMass q n / survivalMass q n * survivalMass q n := by
  rw [survivalMass_succ_eq, ENNReal.sub_mul (fun _ _ => survivalMass_ne_top q n), one_mul]

-- When the averaged stopping probabilities have a finite sum, the survival masses stay above
-- half of one of them.
private lemma half_le_survivalMass (q : List Token → PMF (Option Token))
    (hfin : ∑' n, stopMass q n / survivalMass q n ≠ ∞) :
    ∃ N, ∀ n, survivalMass q N * 2⁻¹ ≤ survivalMass q n := by
  set h : ℕ → ℝ≥0∞ := fun n => stopMass q n / survivalMass q n with hh
  obtain ⟨N, hN⟩ := ((tendsto_order.1 (ENNReal.tendsto_sum_nat_add h hfin)).2 2⁻¹
    (by norm_num)).exists_forall_of_atTop
  refine ⟨N, ?_⟩
  have hNle := (hN N le_rfl).le
  have key : ∀ m, survivalMass q N * (1 - ∑ k ∈ Finset.range m, h (N + k)) ≤
      survivalMass q (N + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hanti : survivalMass q (N + m) ≤ survivalMass q N :=
        survivalMass_antitone q (Nat.le_add_right N m)
      rw [← add_assoc, survivalMass_succ_eq_sub, Finset.sum_range_succ]
      calc survivalMass q N * (1 - (∑ k ∈ Finset.range m, h (N + k) + h (N + m)))
          = survivalMass q N * (1 - ∑ k ∈ Finset.range m, h (N + k)) -
              survivalMass q N * h (N + m) := by
            rw [← tsub_tsub, ENNReal.mul_sub (fun _ _ => survivalMass_ne_top q N)]
        _ ≤ survivalMass q (N + m) - h (N + m) * survivalMass q N := by
            rw [mul_comm (survivalMass q N) (h (N + m))]
            exact tsub_le_tsub_right ih _
        _ ≤ survivalMass q (N + m) - h (N + m) * survivalMass q (N + m) := by
            gcongr
  intro n
  rcases le_or_gt N n with hn | hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine le_trans ?_ (key m)
    gcongr
    have hsum : ∑ k ∈ Finset.range m, h (N + k) ≤ 2⁻¹ := by
      refine le_trans ?_ hNle
      rw [show (fun k => h (k + N)) = fun k => h (N + k) by funext k; rw [add_comm]]
      exact sum_le_tsum _
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - ∑ k ∈ Finset.range m, h (N + k) := tsub_le_tsub_left hsum _
  · calc survivalMass q N * 2⁻¹ ≤ survivalMass q N * 1 := by gcongr; norm_num
      _ = survivalMass q N := mul_one _
      _ ≤ survivalMass q n := survivalMass_antitone q hn.le

/-- **A language model gives a finite answer with probability $1$ exactly when it has surely stopped
after some number of tokens or its averaged stopping probabilities have an infinite sum.** A
language model on a finite set of tokens gives, after each prefix $w$ of tokens, a law on the tokens
and an end mark; $s_n$ is the probability of producing $n$ tokens without stopping and
$\mathrm{stop}_n$ the probability of stopping right after $n$ tokens, with values in $[0, \infty]$
and $0/0 = 0$. For every such model, the probability of a finite answer is $1$ if and only if
$s_n = 0$ for some $n$, which says that the model has surely stopped within $n$ tokens, or
$\sum_n \mathrm{stop}_n/s_n = \infty$.

Source: in substance, L. Du, L. Torroba Hennigen, T. Pimentel, C. Meister, J. Eisner and R.
Cotterell, *A measure-theoretic characterization of tight language models*, Annual Meeting of the
Association for Computational Linguistics (2023); derived here: this statement, with the case of a
model that surely stops. -/
theorem totalTerminatedMass_eq_one_iff (q : List Token → PMF (Option Token)) :
    totalTerminatedMass q = 1 ↔
      (∃ n, survivalMass q n = 0) ∨ ∑' n, stopMass q n / survivalMass q n = ∞ := by
  set L := ⨅ n, survivalMass q n with hL
  have hL1 : L ≤ 1 := (iInf_le _ 0).trans_eq (survivalMass_zero q)
  have htot : totalTerminatedMass q = 1 ↔ L = 0 := by
    rw [total_eq_one_sub_iInf, ← hL]
    constructor
    · intro h
      by_contra hne
      have := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne
      rw [h] at this
      exact lt_irrefl _ this
    · intro h; rw [h, tsub_zero]
  rw [htot]
  constructor
  · intro h0
    by_cases hz : ∃ n, survivalMass q n = 0
    · exact Or.inl hz
    · right
      by_contra hfin
      obtain ⟨N, hN⟩ := half_le_survivalMass q hfin
      push Not at hz
      have hpos : survivalMass q N * 2⁻¹ ≠ 0 := mul_ne_zero (hz N) (by norm_num)
      exact hpos (le_antisymm ((le_iInf hN).trans_eq h0) zero_le)
  · rintro (⟨n, hn⟩ | hsum)
    · exact le_antisymm ((iInf_le _ n).trans_eq hn) zero_le
    · by_contra hne
      have hle : ∀ n, stopMass q n / survivalMass q n ≤ stopMass q n * L⁻¹ := fun n =>
        ENNReal.div_le_div_left (iInf_le _ n) _
      have : ∑' n, stopMass q n / survivalMass q n ≤ 1 * L⁻¹ := by
        calc ∑' n, stopMass q n / survivalMass q n ≤ ∑' n, stopMass q n * L⁻¹ :=
              tsum_le_tsum hle
          _ = totalTerminatedMass q * L⁻¹ := by rw [ENNReal.tsum_mul_right]; rfl
          _ ≤ 1 * L⁻¹ := by gcongr; exact total_terminatedMass_le_one q
      rw [hsum, one_mul, top_le_iff, ENNReal.inv_eq_top] at this
      exact hne this

/-- **A language model whose stopping probability after every prefix of $n$ tokens is at least
$f(n)$, with $\sum_n f(n) = \infty$, gives a finite answer with probability $1$.** A language model
on a finite set of tokens gives, after each prefix $w$ of tokens, a law on the tokens and an end
mark; $s_n$ is the probability of producing $n$ tokens without stopping and $\mathrm{stop}_n$ the
probability of stopping right after $n$ tokens, with values in $[0, \infty]$ and $0/0 = 0$. For
every such model and every $f : \mathbb{N} \to [0, \infty]$ with $\sum_n f(n) = \infty$ and a
stopping probability at least $f(|w|)$ after every prefix $w$, the probability of a finite answer is
$1$. A constant $f = \varepsilon > 0$ gives the case of one lower bound for all prefixes.

Source: in substance, L. Du, L. Torroba Hennigen, T. Pimentel, C. Meister, J. Eisner and R.
Cotterell, *A measure-theoretic characterization of tight language models*, Annual Meeting of the
Association for Computational Linguistics (2023); derived here: this statement. -/
theorem totalTerminatedMass_eq_one_of_le (q : List Token → PMF (Option Token)) (f : ℕ → ℝ≥0∞)
    (hf : ∀ w, f w.length ≤ eosProb q w) (hsum : ∑' n, f n = ∞) :
    totalTerminatedMass q = 1 := by
  rw [totalTerminatedMass_eq_one_iff]
  by_cases hz : ∃ n, survivalMass q n = 0
  · exact Or.inl hz
  · right
    push Not at hz
    refine top_le_iff.1 (hsum ▸ tsum_le_tsum fun n => ?_)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (hz n)) (Or.inl (survivalMass_ne_top q n))]
    exact mul_survivalMass_le_stopMass n q f hf

/-- **A language model whose stopping probability after every prefix of $n$ tokens is at most
$g(n) < 1$, with $\sum_n g(n) < \infty$, goes on for ever with positive probability:
$s_n \ge \prod_{k<n} (1 - g(k))$ and the probability of a finite answer is less than $1$.** A
language model on a finite set of tokens gives, after each prefix $w$ of tokens, a law on the tokens
and an end mark; $s_n$ is the probability of producing $n$ tokens without stopping and
$\mathrm{stop}_n$ the probability of stopping right after $n$ tokens, with values in $[0, \infty]$
and $0/0 = 0$. For every such model and every $g : \mathbb{N} \to [0, \infty]$ with $g(n) < 1$ for
every $n$, $\sum_n g(n) < \infty$ and a stopping probability at most $g(|w|)$ after every prefix
$w$: $s_n \ge \prod_{k<n} (1 - g(k))$ for every $n$, and the probability of a finite answer is less
than $1$.

Source: in substance, L. Du, L. Torroba Hennigen, T. Pimentel, C. Meister, J. Eisner and R.
Cotterell, *A measure-theoretic characterization of tight language models*, Annual Meeting of the
Association for Computational Linguistics (2023); derived here: this statement. -/
theorem totalTerminatedMass_lt_one_of_le (q : List Token → PMF (Option Token)) (g : ℕ → ℝ≥0∞)
    (hg : ∀ w, eosProb q w ≤ g w.length) (hg1 : ∀ n, g n < 1) (hsum : ∑' n, g n ≠ ∞) :
    (∀ n, ∏ k ∈ Finset.range n, (1 - g k) ≤ survivalMass q n) ∧ totalTerminatedMass q < 1 := by
  have hprod : ∀ n, ∏ k ∈ Finset.range n, (1 - g k) ≤ survivalMass q n := by
    intro n
    induction n with
    | zero => simp [survivalMass_zero]
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have hstep : (1 - g n) * survivalMass q n ≤ survivalMass q (n + 1) := by
        rw [ENNReal.sub_mul (fun _ _ => survivalMass_ne_top q n), one_mul]
        calc survivalMass q n - g n * survivalMass q n
            = stopMass q n + survivalMass q (n + 1) - g n * survivalMass q n := by
              rw [stop_add_survival_succ q n]
          _ ≤ g n * survivalMass q n + survivalMass q (n + 1) - g n * survivalMass q n := by
              gcongr
              exact stopMass_le_mul_survivalMass n q g hg
          _ = survivalMass q (n + 1) := by
              rw [ENNReal.add_sub_cancel_left]
              exact ENNReal.mul_ne_top (hg1 n).ne_top (survivalMass_ne_top q n)
      calc (∏ k ∈ Finset.range n, (1 - g k)) * (1 - g n) ≤ survivalMass q n * (1 - g n) := by
            gcongr
        _ = (1 - g n) * survivalMass q n := mul_comm _ _
        _ ≤ survivalMass q (n + 1) := hstep
  refine ⟨hprod, lt_of_le_of_ne (total_terminatedMass_le_one q) fun h1 => ?_⟩
  have hpos : ∀ n, survivalMass q n ≠ 0 := fun n h0 => by
    have := hprod n
    rw [h0, nonpos_iff_eq_zero, Finset.prod_eq_zero_iff] at this
    obtain ⟨k, -, hk⟩ := this
    exact (tsub_pos_iff_lt.2 (hg1 k)).ne' hk
  rcases (totalTerminatedMass_eq_one_iff q).1 h1 with ⟨n, hn⟩ | htop
  · exact hpos n hn
  · refine hsum (top_le_iff.1 (htop ▸ tsum_le_tsum fun n => ?_))
    exact ENNReal.div_le_of_le_mul (stopMass_le_mul_survivalMass n q g hg)

-- With a stopping probability that depends only on the length, each step keeps `1 - p n`.
private lemma survivalMass_succ_of_eq (q : List Token → PMF (Option Token)) (p : ℕ → ℝ≥0∞)
    (hp : ∀ w, eosProb q w = p w.length) (n : ℕ) :
    survivalMass q (n + 1) = survivalMass q n - p n * survivalMass q n := by
  have hs : stopMass q n = p n * survivalMass q n :=
    le_antisymm (stopMass_le_mul_survivalMass n q p fun w => (hp w).le)
      (mul_survivalMass_le_stopMass n q p fun w => (hp w).ge)
  rw [← hs, ← stop_add_survival_succ q n, ENNReal.add_sub_cancel_left]
  exact ne_top_of_le_ne_top (survivalMass_ne_top q n) (stopMass_le_survivalMass q n)

-- `(n + 2)⁻¹` as a real number.
private lemma inv_add_two (n : ℕ) :
    ((n : ℝ≥0∞) + 2)⁻¹ = ENNReal.ofReal ((n : ℝ) + 2)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- **A language model that stops with probability $1/(n + 2)^2$ after every prefix of $n$ tokens
gives a finite answer with probability exactly $1/2$.** A language model on a finite set of tokens
gives, after each prefix $w$ of tokens, a law on the tokens and an end mark; $s_n$ is the
probability of producing $n$ tokens without stopping and $\mathrm{stop}_n$ the probability of
stopping right after $n$ tokens, with values in $[0, \infty]$ and $0/0 = 0$. For every such model
whose stopping probability after every prefix $w$ is $1/(|w| + 2)^2$, the probability of a finite
answer is $1/2$.

Source: derived here. -/
theorem totalTerminatedMass_eq_half (q : List Token → PMF (Option Token))
    (h : ∀ w, eosProb q w = ((w.length : ℝ≥0∞) + 2)⁻¹ ^ 2) :
    totalTerminatedMass q = 2⁻¹ := by
  have hs : ∀ n, survivalMass q n = ENNReal.ofReal (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) := by
    intro n
    induction n with
    | zero => rw [survivalMass_zero]; norm_num
    | succ n ih =>
      rw [survivalMass_succ_of_eq q (fun k => ((k : ℝ≥0∞) + 2)⁻¹ ^ 2) h, ih, inv_add_two,
        ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    have : (fun n : ℕ => ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) =
        fun n : ℕ => 1 / 2 + 1 / 2 * (1 / ((n : ℝ) + 1)) := by
      funext n; field_simp; ring
    rw [this]
    have h1 := h0.const_add (1 / 2)
    rw [mul_zero, add_zero] at h1
    exact h1
  have hL : ⨅ n, survivalMass q n = 2⁻¹ := by
    refine le_antisymm ?_ (le_iInf fun n => ?_)
    · have ht := (ENNReal.continuous_ofReal.tendsto _).comp hlim
      rw [show ENNReal.ofReal (1 / 2) = 2⁻¹ by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]] at ht
      exact ge_of_tendsto' ht fun n => (iInf_le _ n).trans_eq (hs n)
    · rw [hs n, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
  rw [total_eq_one_sub_iInf, hL, ENNReal.one_sub_inv_two]

/-- **A language model that stops with probability $1/(n + 2)$ after every prefix of $n$ tokens
gives a finite answer with probability $1$, but its mean number of tokens is infinite.** A language
model on a finite set of tokens gives, after each prefix $w$ of tokens, a law on the tokens and an
end mark; $s_n$ is the probability of producing $n$ tokens without stopping and $\mathrm{stop}_n$
the probability of stopping right after $n$ tokens, with values in $[0, \infty]$ and $0/0 = 0$. For
every such model whose stopping probability after every prefix $w$ is $1/(|w| + 2)$, the probability
of a finite answer is $1$ and the mean number of tokens, $\sum_{n \ge 1} s_n$, is infinite.

Source: derived here. -/
theorem totalTerminatedMass_eq_one_and_tsum_survivalMass (q : List Token → PMF (Option Token))
    (h : ∀ w, eosProb q w = ((w.length : ℝ≥0∞) + 2)⁻¹) :
    totalTerminatedMass q = 1 ∧ ∑' n, survivalMass q (n + 1) = ∞ := by
  have hs : ∀ n, survivalMass q n = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => rw [survivalMass_zero]; norm_num
    | succ n ih =>
      rw [survivalMass_succ_of_eq q (fun k => ((k : ℝ≥0∞) + 2)⁻¹) h, ih, inv_add_two,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
  constructor
  · rw [total_eq_one_sub_iInf]
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at hlim
    have h0 : ⨅ n, survivalMass q n = 0 :=
      le_antisymm (ge_of_tendsto' hlim fun n =>
        (iInf_le _ n).trans_eq (by rw [hs n, Function.comp_apply, one_div]))
        zero_le
    rw [h0, tsub_zero]
  · by_contra hfin
    have hsum := ENNReal.summable_toReal hfin
    have heq : ∀ n : ℕ, (survivalMass q (n + 1)).toReal = (((n + 2 : ℕ) : ℝ))⁻¹ := by
      intro n
      rw [hs, ENNReal.toReal_ofReal (by positivity)]
      push_cast
      ring_nf
    have : Summable fun n : ℕ => ((n : ℝ))⁻¹ := by
      rw [← summable_nat_add_iff 2]
      exact hsum.congr heq
    exact Real.not_summable_natCast_inv this

end MathlibExt.Probability.FinitePrefix
