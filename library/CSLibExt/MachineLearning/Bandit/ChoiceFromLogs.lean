/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Probability.HoeffdingBounded

/-!
# Choosing one option from old logs

Old logs hold some scores of each of $K$ options (prompts, models or tools), many for some and few
for others, and one option must be chosen now, without new trials. Should one take the best average,
the best optimistic value or the best pessimistic value? Option $i$ has the average $m_i$, an
unknown mean $\mu_i$ and a width $b_i \ge 0$; the greedy choice maximizes $m_i$, the optimistic
choice $m_i + b_i$ and the pessimistic choice $m_i - b_i$.

* `choice_loss_bounds`: when $m_j - b_j \le \mu_j$ for the chosen option $j$ and
  $\mu_i \le m_i + b_i$ for an option $i$, the pessimistic choice has $\mu_j \ge \mu_i - 2b_i$, the
  greedy choice $\mu_j \ge \mu_i - b_i - b_j$ and the optimistic choice $\mu_j \ge \mu_i - 2b_j$.
* `choice_loss_bounds_sharp`: for each of the three rules, all widths $b \ge 0$ on a set, options
  $i \ne j$ and $\varepsilon > 0$, some means and averages within the widths make $j$ the only
  choice of the rule, with $\mu_i - \mu_j$ above $2b_i - \varepsilon$ (pessimistic),
  $b_i + b_j - \varepsilon$ (greedy) or $2b_j - \varepsilon$ (optimistic).
* `pessimistic_choice_from_scores`: with $n_i \ge 1$ independent scores in $[0, 1]$ for each option,
  $\delta > 0$ and $b_i = \sqrt{\log(2K/\delta)/(2n_i)}$, all averages are within their widths with
  probability at least $1 - \delta$, and so every pessimistic choice $j$ has
  $\mu_j \ge \mu_i - 2b_i$ for every $i$ with probability at least $1 - \delta$.
* `coinAverages`: the averages in an example with $k$ independent fair coins, each observed once,
  and one option whose scores are all $3/4$.
* `coinMeans`: the means in this example.
* `greedy_choice_can_fail`: in this example, for every $k \ge 0$, every greedy choice takes a coin,
  and loses $1/4$ in mean, with probability exactly $1 - 2^{-k}$, however many scores the good
  option has, while every pessimistic choice takes the good option when the width of the coins
  exceeds that of the good option by more than $1/4$.

**Reading.** The pessimistic bound depends only on the width of the option it is compared with, the
greedy bound on both widths, and the optimistic bound only on the width of the chosen option. With
three options of means $0.9$, $0.69$, $0.14$, averages $0.8$, $0.81$, $0.54$ and widths $0.1$,
$0.12$, $0.4$, the greedy choice takes the second option and loses $0.21$ against its bound $0.22$,
the optimistic choice takes the third option and loses $0.76$ against its bound $0.8$, both close to
their bounds, while the pessimistic choice takes the first option, the best one (a test). For a
single decision, subtracting a width penalizes uncertain estimates. With repeated sampling, an
optimistic bonus can instead encourage further observations of uncertain options; no guarantee for
that online setting is proved here. With $K = 100$ options, $\delta = 1/10$ and $100$ scores of the
good option, the widths are about $1.95$ for one score and $0.195$ for $100$ scores (not
formalized), and their difference exceeds $1/4$ (a test).

The bounds are guarantees, not typical losses. In the result on scores the numbers $n_i \ge 1$ are
fixed and the scores of one option are independent; scores of different options may depend on each
other. Nothing is claimed for numbers of scores that depend on the scores, for dependent scores of
one option, or about whether the widths $\sqrt{\log(2K/\delta)/(2n_i)}$ can be improved.

## References

* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1 (not read;
  unverified).
* Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR
  139:5084–5096; arXiv:2012.15085v3, Theorem 4.2 (not read; unverified).
* Rashidinejad, Zhu, Ma, Jiao and Russell, *Bridging Offline Reinforcement Learning and Imitation
  Learning: A Tale of Pessimism* (NeurIPS 2021) (not read; unverified).
* T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for
  Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34 (NeurIPS
  2021), arXiv:2106.06926v6, Section 3 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Cslib.MachineLearning.Bandit.ChoiceFromLogs

/-! ### Three choices -/

/-- **For real numbers $m_k$, $\mu_k$ and $b_k$ indexed by a set, and options $i$ and $j$ with
$m_j - b_j \le \mu_j$ and $\mu_i \le m_i + b_i$: if $j$ maximizes $m - b$, then
$\mu_j \ge \mu_i - 2b_i$; if $j$ maximizes $m$, then $\mu_j \ge \mu_i - b_i - b_j$; and if $j$
maximizes $m + b$, then $\mu_j \ge \mu_i - 2b_j$.** Let $m$, $\mu$ and $b$ be real functions on a
set, and let $i$ and $j$ be elements with $m_j - b_j \le \mu_j$ and $\mu_i \le m_i + b_i$; both hold
when $\lvert m_k - \mu_k \rvert \le b_k$ for every $k$. Then:

1. if $m_k - b_k \le m_j - b_j$ for every $k$, then $\mu_i - 2b_i \le \mu_j$;
2. if $m_k \le m_j$ for every $k$, then $\mu_i - b_i - b_j \le \mu_j$;
3. if $m_k + b_k \le m_j + b_j$ for every $k$, then $\mu_i - 2b_j \le \mu_j$.

When $b_i = 0$, item 1 gives $\mu_j \ge \mu_i$.

Source: derived here, except that item 1 is, for finitely many options with
$\lvert m_k - \mu_k \rvert \le b_k$ for every $k$, a case of the regret bound of Bellman-consistent
pessimism (one state, discount $0$, no data, threshold $0$ and the class of the three functions
$m - b$, $\mu$ and $m + b$): T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal,
*Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information
Processing Systems 34 (NeurIPS 2021), arXiv:2106.06926v6, Section 3, the paragraph after the
definitions of $f_{\pi,\min}$, $f_{\pi,\max}$ and $\Delta f_\pi$, which states that if $Q^\pi$ lies
in $\mathcal{F}_{\pi,\varepsilon}$ for all $\pi \in \Pi$, then $\Delta f_\pi(s_0, \pi)$ bounds the
regret $J(\pi) - J(\hat\pi)$ against every $\pi$ (not read; unverified); and, under the same
conditions, for an option $i$ of largest mean and means in $[0, 1]$, a case of the bound for
pessimistic value iteration (one state and one stage): Y. Jin, Z. Yang and Z. Wang, *Is Pessimism
Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Theorem 4.2
(not read; unverified). Background: Rashidinejad, Zhu, Ma, Jiao and Russell, *Bridging Offline
Reinforcement Learning and Imitation Learning: A Tale of Pessimism* (NeurIPS 2021) (not read;
unverified). -/
theorem choice_loss_bounds {ι : Type*} (m μ b : ι → ℝ) {i j : ι}
    (hlow : m j - b j ≤ μ j) (hup : μ i ≤ m i + b i) :
    ((∀ k, m k - b k ≤ m j - b j) → μ i - 2 * b i ≤ μ j) ∧
    ((∀ k, m k ≤ m j) → μ i - b i - b j ≤ μ j) ∧
    ((∀ k, m k + b k ≤ m j + b j) → μ i - 2 * b j ≤ μ j) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have := h i
    linarith

/-- **For widths $b_k \ge 0$ on a set, two elements $i \ne j$ and $\varepsilon > 0$, there are real
functions $\mu$ and $m$ with $\lvert m_k - \mu_k \rvert \le b_k$ for every $k$ such that $j$ is the
only maximizer of $m - b$ and $\mu_i - \mu_j > 2b_i - \varepsilon$; others such that $j$ is the only
maximizer of $m$ and $\mu_i - \mu_j > b_i + b_j - \varepsilon$; and others such that $j$ is the only
maximizer of $m + b$ and $\mu_i - \mu_j > 2b_j - \varepsilon$.** Let $b$ be a function on a set with
$b_k \ge 0$ for every $k$, let $i \ne j$ be two elements and $\varepsilon > 0$. Then:

1. there are $m$ and $\mu$ with $\lvert m_k - \mu_k \rvert \le b_k$ for every $k$,
   $m_k - b_k < m_j - b_j$ for every $k \ne j$, and $2b_i - \varepsilon < \mu_i - \mu_j$;
2. there are $m$ and $\mu$ with $\lvert m_k - \mu_k \rvert \le b_k$ for every $k$, $m_k < m_j$ for
   every $k \ne j$, and $b_i + b_j - \varepsilon < \mu_i - \mu_j$;
3. there are $m$ and $\mu$ with $\lvert m_k - \mu_k \rvert \le b_k$ for every $k$,
   $m_k + b_k < m_j + b_j$ for every $k \ne j$, and $2b_j - \varepsilon < \mu_i - \mu_j$.

Equality in the bounds $2b_i$, $b_i + b_j$ and $2b_j$ requires a tie with $i$ (not formalized); with
a unique choice a bound is approached as closely as wanted, by positive losses when it is positive
and from below when it is $0$.

Source: derived here. -/
theorem choice_loss_bounds_sharp {ι : Type*} (b : ι → ℝ) (hb : ∀ k, 0 ≤ b k)
    {i j : ι} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) :
    (∃ m μ : ι → ℝ, (∀ k, |m k - μ k| ≤ b k) ∧ (∀ k, k ≠ j → m k - b k < m j - b j) ∧
      2 * b i - ε < μ i - μ j) ∧
    (∃ m μ : ι → ℝ, (∀ k, |m k - μ k| ≤ b k) ∧ (∀ k, k ≠ j → m k < m j) ∧
      b i + b j - ε < μ i - μ j) ∧
    (∃ m μ : ι → ℝ, (∀ k, |m k - μ k| ≤ b k) ∧ (∀ k, k ≠ j → m k + b k < m j + b j) ∧
      2 * b j - ε < μ i - μ j) := by
  classical
  -- every other option `k` gets the mean and the average `-L k`, below every choice
  set L : ι → ℝ := fun k ↦ 2 * b k + 2 * b i + 1 with hL
  have hji : j ≠ i := hij.symm
  -- the option `i` is underestimated by `b i`, the option `j` overestimated by `b j`
  have key : ∀ x : ℝ, ∃ m μ : ι → ℝ, (∀ k, |m k - μ k| ≤ b k) ∧ μ i = 0 ∧ m i = -b i ∧
      μ j = x ∧ m j = x + b j ∧ ∀ k, k ≠ i → k ≠ j → m k = -L k ∧ μ k = -L k := by
    intro x
    refine ⟨fun k ↦ if k = i then -b i else if k = j then x + b j else -L k,
      fun k ↦ if k = i then 0 else if k = j then x else -L k, fun k ↦ ?_, by simp, by simp,
      by simp [hji], by simp [hji], fun k hki hkj ↦ by simp [hki, hkj]⟩
    by_cases hki : k = i
    · subst hki; simp [abs_of_nonneg (hb k)]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, abs_of_nonneg (hb k)]
      · simp [hki, hkj, hb k]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, μ, hmμ, hμi, hmi, hμj, hmj, hk⟩ := key (-2 * b i + ε / 2)
    refine ⟨m, μ, hmμ, fun k hkj ↦ ?_, by rw [hμi, hμj]; linarith⟩
    rw [hmj]
    by_cases hki : k = i
    · subst hki; rw [hmi]; linarith
    · rw [(hk k hki hkj).1]; simp only [hL]; linarith [hb i, hb j, hb k]
  · obtain ⟨m, μ, hmμ, hμi, hmi, hμj, hmj, hk⟩ := key (-b i - b j + ε / 2)
    refine ⟨m, μ, hmμ, fun k hkj ↦ ?_, by rw [hμi, hμj]; linarith⟩
    rw [hmj]
    by_cases hki : k = i
    · subst hki; rw [hmi]; linarith
    · rw [(hk k hki hkj).1]; simp only [hL]; linarith [hb i, hb j, hb k]
  · obtain ⟨m, μ, hmμ, hμi, hmi, hμj, hmj, hk⟩ := key (-2 * b j + ε / 2)
    refine ⟨m, μ, hmμ, fun k hkj ↦ ?_, by rw [hμi, hμj]; linarith⟩
    rw [hmj]
    by_cases hki : k = i
    · subst hki; rw [hmi]; linarith
    · rw [(hk k hki hkj).1]; simp only [hL]; linarith [hb i, hb j, hb k]

/-! ### Widths from independent scores -/

/-- **On a probability space, for a finite set of $K$ options, each option $i$ with $n_i \ge 1$
independent scores in $[0, 1]$ almost surely whose means average to $\mu_i$, and for $\delta > 0$
and $b_i = \sqrt{\log(2K/\delta)/(2n_i)}$, the averages $m_i$ of the scores satisfy
$\lvert m_i - \mu_i \rvert \le b_i$ for every $i$ with probability at least $1 - \delta$; and for
every rule that picks an option $J$ maximizing $m - b$, the inequality $\mu_J \ge \mu_i - 2b_i$
holds for every $i$ with probability at least $1 - \delta$.** Let $(\Omega, P)$ be a probability
space and $I$ a finite set with $K$ elements. For each $i \in I$ let $n_i \ge 1$ and let
$X_{i,1}, \dots, X_{i,n_i}$ be independent real random variables with values in $[0, 1]$ almost
surely and $\sum_k E[X_{i,k}] = n_i \mu_i$; scores of different options may depend on each other.
Let $\delta > 0$, $b_i = \sqrt{\log(2K/\delta)/(2n_i)}$ and $m_i = \frac{1}{n_i} \sum_k X_{i,k}$.
Then:

1. the probability that $\lvert m_i - \mu_i \rvert \le b_i$ for every $i$ is at least $1 - \delta$;
2. for every map $J : \Omega \to I$ with $m_i - b_i \le m_J - b_J$ for every $i$ at every point, the
   probability that $\mu_i - 2b_i \le \mu_J$ for every $i$ is at least $1 - \delta$.

The map $J$ need not be measurable; the probability in item 2 is then that of the outer measure. The
square root of a negative number is read as $0$: for $K \ge 1$ and $\delta \ge 2K$ all the widths
are $0$ and the lower bound $1 - \delta$ is negative. For $K = 0$ there is no width, the event of
item 1 is the whole space, and there is no map $J$, as $\Omega$ is not empty.

Source: derived here, except that the bound
$P(\lvert m_i - \mu_i \rvert \ge b_i) \le 2\exp(-2n_i b_i^2)$ for each option is Hoeffding's
two-sided inequality for averages: F. Bach, *Learning Theory from First Principles*, MIT Press
(2024), Section 1.2.1, Corollary 1.1 (stated for $Z_i \in [0, 1]$) and the first bullet after it
(the range $[a, b]$) (not read; unverified). On the event of item 1, the bound of item 2 is a case
of the regret bound of Bellman-consistent pessimism (one state, discount $0$, no data, threshold $0$
and the class of the functions $m - b$, $\mu$ and $m + b$): T. Xie, C.-A. Cheng, N. Jiang, P.
Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances
in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2106.06926v6, Section 3, the
paragraph after the definitions of $f_{\pi,\min}$, $f_{\pi,\max}$ and $\Delta f_\pi$ (not read;
unverified). Background: Rashidinejad, Zhu, Ma, Jiao and Russell, *Bridging Offline Reinforcement
Learning and Imitation Learning: A Tale of Pessimism* (NeurIPS 2021) (not read; unverified). -/
theorem pessimistic_choice_from_scores {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i)
    (X : (i : ι) → Fin (n i) → Ω → ℝ) (hind : ∀ i, iIndepFun (X i) P)
    (hmeas : ∀ i k, AEMeasurable (X i k) P) (hX : ∀ i k, ∀ᵐ ω ∂P, X i k ω ∈ Set.Icc 0 1)
    (μ : ι → ℝ) (hμ : ∀ i, ∑ k, ∫ ω, X i k ω ∂P = n i * μ i) {δ : ℝ} (hδ : 0 < δ) :
    let b : ι → ℝ := fun i ↦ √(log (2 * Fintype.card ι / δ) / (2 * n i))
    let m : ι → Ω → ℝ := fun i ω ↦ (1 / n i : ℝ) * ∑ k, X i k ω
    1 - δ ≤ P.real {ω | ∀ i, |m i ω - μ i| ≤ b i} ∧
    ∀ J : Ω → ι, (∀ ω i, m i ω - b i ≤ m (J ω) ω - b (J ω)) →
      1 - δ ≤ P.real {ω | ∀ i, μ i - 2 * b i ≤ μ (J ω)} := by
  intro b m
  set K := Fintype.card ι with hK
  have hgood : 1 - δ ≤ P.real {ω | ∀ i, |m i ω - μ i| ≤ b i} := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · -- no option: the event is everything
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hK0
      have huniv : {ω | ∀ i, |m i ω - μ i| ≤ b i} = Set.univ :=
        Set.eq_univ_of_forall fun ω i ↦ isEmptyElim i
      rw [huniv, probReal_univ]
      linarith
    have hK' : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
    by_cases hδK : 2 * K ≤ δ
    · -- then `1 - δ < 0`
      have : 0 ≤ P.real {ω | ∀ i, |m i ω - μ i| ≤ b i} := measureReal_nonneg
      linarith
    push Not at hδK
    have hlog : 0 < log (2 * K / δ) := log_pos (by rw [lt_div_iff₀ hδ]; linarith)
    -- each option is wrong by more than its width with probability at most `δ / K`
    have hbad : ∀ i, P.real {ω | b i < |m i ω - μ i|} ≤ δ / K := by
      intro i
      have hni : (0 : ℝ) < n i := by exact_mod_cast hn i
      have hb0 : 0 ≤ b i := Real.sqrt_nonneg _
      have hhoef := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
        (hind i) (hmeas i) (hX i) hb0
      have hmean : (1 / n i : ℝ) * ∑ k, ∫ ω, X i k ω ∂P = μ i := by
        rw [hμ i]; field_simp
      have hexp : 2 * exp (-2 * (n i : ℝ) * b i ^ 2 / (1 - 0) ^ 2) = δ / K := by
        have hsq : b i ^ 2 = log (2 * K / δ) / (2 * n i) :=
          Real.sq_sqrt (div_nonneg hlog.le (by positivity))
        rw [hsq, sub_zero, one_pow, div_one]
        have : -2 * (n i : ℝ) * (log (2 * K / δ) / (2 * n i)) = -log (2 * K / δ) := by
          field_simp
        rw [this, exp_neg, exp_log (by positivity)]
        field_simp
      refine le_trans (measureReal_mono fun ω hω ↦ ?_) (hhoef.trans hexp.le)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hmean]
      exact hω.le
    have hunion : P.real (⋃ i, {ω | b i < |m i ω - μ i|}) ≤ δ := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ i, P.real {ω | b i < |m i ω - μ i|} ≤ ∑ _i : ι, δ / K :=
            Finset.sum_le_sum fun i _ ↦ hbad i
        _ = δ := by rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul]; field_simp
    have hcover : Set.univ ⊆ {ω | ∀ i, |m i ω - μ i| ≤ b i} ∪
        ⋃ i, {ω | b i < |m i ω - μ i|} := by
      intro ω _
      by_cases h : ∀ i, |m i ω - μ i| ≤ b i
      · exact Or.inl h
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
    have h1 := (measureReal_mono hcover (measure_ne_top P _)).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h1
    linarith
  refine ⟨hgood, fun J hJ ↦ hgood.trans (measureReal_mono fun ω hω ↦ ?_)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro i
  exact (choice_loss_bounds (fun k ↦ m k ω) μ b (i := i) (j := J ω)
    (by linarith [(abs_le.1 (hω (J ω))).2]) (by linarith [(abs_le.1 (hω i)).1])).1 (hJ ω)

/-! ### The greedy choice can fail -/

/-- **Averages in the coin example.** For $k \ge 0$ and $\omega \in \{0, 1\}^k$, there are a good
option and $k$ coins; the average of the good option is $3/4$ and the average of coin $c$ is
$\omega_c$.

Source: introduced here. -/
noncomputable def coinAverages {k : ℕ} (ω : Fin k → Bool) : Option (Fin k) → ℝ
  | none => 3 / 4
  | some c => if ω c then 1 else 0

/-- **Means in the coin example.** For $k \ge 0$, the mean of the good option is $3/4$ and the mean
of each of the $k$ coins is $1/2$.

Source: introduced here. -/
noncomputable def coinMeans {k : ℕ} : Option (Fin k) → ℝ
  | none => 3 / 4
  | some _ => 1 / 2

/-- **With $k \ge 0$ independent fair coins, each observed once, and a good option of mean $3/4$
whose scores are all $3/4$, every rule that picks a maximizer of the averages takes a coin, and
loses $1/4$ in mean, with probability exactly $1 - 2^{-k}$; and when the width of the coins exceeds
the width of the good option by more than $1/4$, every rule that picks a maximizer of the averages
minus the widths takes the good option.** Let $k \ge 0$ and let $\omega$ be uniform on $\{0, 1\}^k$,
that is, $k$ independent fair coins. The average of coin $c$ is $\omega_c$ and its mean is $1/2$;
the average and the mean of the good option are $3/4$, whatever its number of scores. Then:

1. for every map $J$ from $\{0, 1\}^k$ to the options such that $J(\omega)$ maximizes the averages
   at $\omega$, the probability that $J$ takes a coin is $1 - 2^{-k}$, and whenever it takes a coin
   its mean is $3/4 - 1/4$;
2. for widths $b_0$ of the good option and $b_1$ of the coins with $b_1 - b_0 > 1/4$, every map $J$
   such that $J(\omega)$ maximizes the averages minus the widths at $\omega$ takes the good option
   at every $\omega$.

Source: derived here. -/
theorem greedy_choice_can_fail (k : ℕ) :
    (∀ J : (Fin k → Bool) → Option (Fin k),
      (∀ ω o, coinAverages ω o ≤ coinAverages ω (J ω)) →
      (uniformOn (Set.univ : Set (Fin k → Bool))).real {ω | J ω ≠ none} = 1 - (1 / 2) ^ k ∧
      ∀ ω, J ω ≠ none → coinMeans (J ω) = coinMeans (none : Option (Fin k)) - 1 / 4) ∧
    ∀ b₀ b₁ : ℝ, 1 / 4 < b₁ - b₀ → ∀ J : (Fin k → Bool) → Option (Fin k),
      (∀ ω o, coinAverages ω o - (if o = none then b₀ else b₁) ≤
        coinAverages ω (J ω) - (if J ω = none then b₀ else b₁)) → ∀ ω, J ω = none := by
  refine ⟨fun J hJ ↦ ⟨?_, fun ω hω ↦ ?_⟩, fun b₀ b₁ hb J hJ ω ↦ ?_⟩
  · -- the greedy choice takes a coin exactly when some coin shows `1`
    have hset : {ω | J ω ≠ none} = {fun _ ↦ false}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro h h0
        apply h
        subst h0
        by_contra hne
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
        have := hJ (fun _ ↦ false) none
        rw [hc] at this
        simp [coinAverages] at this
        norm_num at this
      · intro h hnone
        obtain ⟨c, hc⟩ : ∃ c, ω c = true := by
          by_contra hall
          push Not at hall
          exact h (funext fun c ↦ by simpa using hall c)
        have := hJ ω (some c)
        rw [hnone] at this
        simp [coinAverages, hc] at this
        norm_num at this
    rw [hset, measureReal_compl (measurableSet_singleton _), probReal_univ,
      measureReal_def, uniformOn_univ, Measure.count_singleton]
    simp
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hω
    rw [hc]
    simp [coinMeans]
    norm_num
  · -- the pessimistic value of the good option exceeds that of every coin
    by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
    have := hJ ω none
    rw [hc] at this
    simp only [coinAverages, ite_true, reduceCtorEq, ite_false] at this
    split_ifs at this <;> linarith

end Cslib.MachineLearning.Bandit.ChoiceFromLogs
