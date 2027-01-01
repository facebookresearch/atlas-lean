/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.Basic
public import MathlibExt.Probability.Concentration.SimultaneousHoeffding
public import Mathlib.Data.Nat.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Nat.Nth

/-!
# Thresholding bandits

With $n$ samples in total, a learner decides for each of $K$ arms whether its mean is above a level
$\tau$. The rule samples distinct arms in the first $\min(K,n)$ rounds and thereafter samples an arm
that minimizes $\sqrt{N}\,(|m - \tau| + \varepsilon)$, where $N$ is its number of samples, $m$ the
mean of its samples and $\varepsilon$ a precision. It needs no knowledge of the gaps $\Delta_i =
|\mu_i - \tau| + \varepsilon$. For rewards in $[0, 1]$, independent along each arm, $n \ge 1$,
$\varepsilon \ge 0$ and every $\Delta_i > 0$, the outer probability that it misclassifies some arm
with $\mu_i \ge \tau + \varepsilon$ or $\mu_i < \tau - \varepsilon$ is at most
$2Kn\,e^{-n/(16H)}$, where $H = \sum_i \Delta_i^{-2}$.

## Statements

* `thresholding_bandit_error_le`: the bound on the probability of a misclassification.

## Proof

* **Good event.** By Hoeffding's inequality for several sequences and sample sizes at once, for
  every arm and every $1 \le s \le n$, the mean of the first $s$ samples is within
  $\sqrt{n/(32Hs)}$ of the arm's mean, except on an event of outer probability at most
  $2Kn\,e^{-n/(16H)}$.
* **Pigeonhole.** Suppose $n \ge 2K$. After the first $K$ rounds every arm has one sample. The $n -
  K \ge n/2$ other samples are at least $\sum_i n/(2H\Delta_i^2) = n/2$, so some arm $k$ has
  received at least $n/(2H\Delta_k^2)$ of them.
* **Comparison at the last sample of $k$.** At that round the index of $k$ is the smallest. On the
  good event this gives $N_i \Delta_i^2 \ge n/(8H)$ for every arm $i$, so at the end the mean of
  each arm is within $\Delta_i/2$ of its true mean. That classifies correctly every arm with
  $\mu_i \ge \tau + \varepsilon$ or $\mu_i < \tau - \varepsilon$.
* **Few samples.** For $n < 2K$, whenever a misclassification is possible, every gap is at most
  $2$ and the bound is at least $1$.

## Measurability

The run need not be measurable, so the event of a misclassification need not be measurable either.
The bound is on the outer probability of this event, which is its probability when the event is
measurable.

## References

* A. Locatelli, M. Gutzeit and A. Carpentier, *An Optimal Algorithm for the Thresholding Bandit
  Problem*, ICML 2016: the algorithm that samples the arm of least index
  $\sqrt{N}(|m - \tau| + \varepsilon)$, with an error bound exponential in $n / H$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {Ω : Type*} {K : ℕ}

/-! ### The run -/

/-- **Index of an arm against a level.** For real numbers $\tau$ and $\varepsilon$, rewards
$X_{i,0}, X_{i,1}, \dots$ of the arm $i$ and $N \in \mathbb{N}$, the index $\sqrt{N}\,
\bigl(|m_i(N) - \tau| + \varepsilon\bigr)$, where $m_i(N)$ is the mean of the first $N$ rewards,
read as $0$ for $N = 0$.

Source: A. Locatelli, M. Gutzeit and A. Carpentier, *An Optimal Algorithm for the Thresholding
Bandit Problem*, ICML 2016, for the index of their algorithm, which samples
the arm with the smallest index. -/
noncomputable def thresholdIndex (τ ε : ℝ) (X : Fin K → ℕ → Ω → ℝ) (i : Fin K) (N : ℕ)
    (ω : Ω) : ℝ :=
  √(N : ℝ) * (|UCB.empMean (fun s ↦ X i s ω) N - τ| + ε)

/-! ### Counting the samples -/

-- The counts of the arms before the round `n` add up to `n`.
private theorem sum_count (a : ℕ → Fin K) (n : ℕ) : ∑ i, Nat.count (fun u ↦ a u = i) n = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := a) (s := range n) (t := univ) fun _ _ ↦ by simp
  simp only [Nat.count_eq_card_filter_range]
  rw [← h, Finset.card_range]

-- For every `k` below the count of the arm `i` before `n` there is a round before `n` in which the
-- arm `i` is sampled after `k` samples.
private theorem exists_round (a : ℕ → Fin K) (i : Fin K) {n k : ℕ}
    (hk : k < Nat.count (fun u ↦ a u = i) n) :
    ∃ t < n, a t = i ∧ Nat.count (fun u ↦ a u = i) t = k :=
  ⟨Nat.nth (fun u ↦ a u = i) k, Nat.nth_lt_of_lt_count hk,
    Nat.nth_mem k fun hf ↦ hk.trans_le (Nat.count_le_card hf n),
    Nat.count_nth fun hf ↦ hk.trans_le (Nat.count_le_card hf n)⟩

-- If the first `K` rounds sample arms not sampled before, each arm is sampled once in them.
private theorem count_initial {n : ℕ} (hKn : K ≤ n) (a : ℕ → Fin K)
    (hinit : ∀ t < n, t < K → Nat.count (fun u ↦ a u = a t) t = 0) (i : Fin K) :
    Nat.count (fun u ↦ a u = i) K = 1 := by
  have hle : ∀ t ≤ K, ∀ j, Nat.count (fun u ↦ a u = j) t ≤ 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht j
      rw [Nat.count_succ]
      split_ifs with h
      · have := hinit t (by omega) (by omega)
        rw [h] at this
        omega
      · simpa using ih (by omega) j
  have hsum : ∑ j, (1 - Nat.count (fun u ↦ a u = j) K) = 0 := by
    have h1 : ∀ j, Nat.count (fun u ↦ a u = j) K + (1 - Nat.count (fun u ↦ a u = j) K) = 1 :=
      fun j ↦ by
        have := hle K le_rfl j
        omega
    have h2 := congrArg (fun g : Fin K → ℕ ↦ ∑ j, g j) (funext h1)
    simp only [Finset.sum_add_distrib, sum_count, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  have := (Finset.sum_eq_zero_iff.1 hsum) i (Finset.mem_univ i)
  have := hle K le_rfl i
  omega

-- The mean of values in `[0, 1]` lies in `[0, 1]`.
private theorem empMean_mem {x : ℕ → ℝ} (hx : ∀ s, x s ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    UCB.empMean x N ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ∑ s ∈ range N, x s := Finset.sum_nonneg fun s _ ↦ (hx s).1
  have h1 : ∑ s ∈ range N, x s ≤ N := by
    calc ∑ s ∈ range N, x s ≤ ∑ _s ∈ range N, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ (hx s).2
      _ = N := by simp
  exact ⟨div_nonneg h0 (Nat.cast_nonneg _), div_le_one_of_le₀ h1 (Nat.cast_nonneg _)⟩

/-! ### One outcome -/

-- One outcome: `a` is the sequence of arms and `m j s` the mean of the first `s` samples of the
-- arm `j`. If `√s |m j s - μ j| ≤ √(n / (32 H))` for every arm and every `1 ≤ s ≤ n`, with
-- `n ≥ 2K`, every arm is classified correctly.
private theorem classify_of_good {n : ℕ} (hKn : 2 * K ≤ n) {m : Fin K → ℕ → ℝ}
    {μ : Fin K → ℝ} {τ ε : ℝ} (hε : 0 ≤ ε) (hΔ : ∀ i, 0 < |μ i - τ| + ε) (a : ℕ → Fin K)
    (hinit : ∀ t < n, t < K → Nat.count (fun u ↦ a u = a t) t = 0)
    (hmin : ∀ t < n, K ≤ t → ∀ j,
      √(Nat.count (fun u ↦ a u = a t) t : ℝ) *
          (|m (a t) (Nat.count (fun u ↦ a u = a t) t) - τ| + ε) ≤
        √(Nat.count (fun u ↦ a u = j) t : ℝ) * (|m j (Nat.count (fun u ↦ a u = j) t) - τ| + ε))
    (hG : ∀ i, ∀ s ∈ Icc 1 n, √(s : ℝ) * |m i s - μ i| ≤
      √(n / (32 * ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹))) (i : Fin K) :
    (τ + ε ≤ μ i → τ ≤ m i (Nat.count (fun u ↦ a u = i) n)) ∧
      (μ i < τ - ε → m i (Nat.count (fun u ↦ a u = i) n) < τ) := by
  classical
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : Fin K → ℝ, ∀ j, Δ j = |μ j - τ| + ε := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ j, ((Δ j) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hHeq : ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹ = H := by simp only [hH, hΔdef]
  rw [hHeq] at hG
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = √(n / (32 * H)) := ⟨_, rfl⟩
  rw [← hL] at hG
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → Fin K → ℕ, ∀ t j, N t j = Nat.count (fun u ↦ a u = j) t :=
    ⟨_, fun _ _ ↦ rfl⟩
  replace hΔ : ∀ j, 0 < Δ j := fun j ↦ by rw [hΔdef]; exact hΔ j
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨i, Finset.mem_univ _⟩
  have hH0 : 0 < H := hH ▸ Finset.sum_pos (fun j _ ↦ inv_pos.2 (pow_pos (hΔ j) 2)) hne
  have hKn' : K ≤ n := by omega
  have hN1 : ∀ t, K ≤ t → ∀ j, 1 ≤ N t j := fun t ht j ↦ by
    rw [hNdef]
    exact (count_initial hKn' a hinit j).symm.le.trans (Nat.count_monotone _ ht)
  -- the pigeonhole on the numbers of samples
  have hsumN : ∑ j, ((N n j : ℝ) - 1) = n - K := by
    rw [Finset.sum_sub_distrib]
    have : ∑ j, (N n j : ℝ) = n := by
      simp only [hNdef]
      exact_mod_cast sum_count a n
    rw [this]
    simp
  have hsumg : ∑ j, n / (2 * H) * ((Δ j) ^ 2)⁻¹ = n / 2 := by
    rw [← Finset.mul_sum, ← hH]
    field_simp
  have hpig : ∑ j, n / (2 * H) * ((Δ j) ^ 2)⁻¹ ≤ ∑ j, ((N n j : ℝ) - 1) := by
    rw [hsumg, hsumN]
    have : (2 * K : ℝ) ≤ n := by exact_mod_cast hKn
    linarith
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le hne hpig
  have hk0 : 0 < n / (2 * H) * ((Δ k) ^ 2)⁻¹ := by
    have : (0 : ℝ) < n := by
      have : (2 * K : ℝ) ≤ n := by exact_mod_cast hKn
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Fin.pos i
      linarith
    have := hΔ k
    positivity
  have hk2 : 2 ≤ N n k := by
    have : (1 : ℝ) < N n k := by linarith
    exact_mod_cast this
  -- the last round of the arm `k`
  obtain ⟨t, ht, hAt, hNt⟩ := exists_round a k (n := n) (k := N n k - 1) (by
    rw [← hNdef]; omega)
  rw [← hNdef] at hNt
  have htK : K ≤ t := by
    by_contra h
    push Not at h
    have := hinit t ht h
    rw [hAt, ← hNdef] at this
    omega
  have hNkt : (n / (2 * H) * ((Δ k) ^ 2)⁻¹ : ℝ) ≤ N t k := by
    have e : (N t k : ℝ) = N n k - 1 := by
      rw [hNt, Nat.cast_sub (by omega)]
      simp
    rw [e]
    exact hk
  -- the deviations at the round `t` and at the end
  have hdev : ∀ s j, 1 ≤ s → s ≤ n → √(s : ℝ) * |m j s - μ j| ≤ L :=
    fun s j h1 h2 ↦ hG j s (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hNtn : ∀ j, N t j ≤ n := fun j ↦ by
    rw [hNdef]
    exact (Nat.count_le _).trans ht.le
  have hL0 : 0 ≤ L := hL ▸ Real.sqrt_nonneg _
  have hk4 : 4 * L ≤ √(N t k : ℝ) * Δ k := by
    have h1 : n / (2 * H) ≤ (N t k : ℝ) * (Δ k) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hNkt (sq_nonneg (Δ k))
      rwa [mul_assoc, inv_mul_cancel₀ (pow_pos (hΔ k) 2).ne', mul_one] at this
    have h2 : 4 * L = √(n / (2 * H)) := by
      rw [hL, show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
      congr 1
      field_simp
      ring
    have h3 : √(N t k : ℝ) * Δ k = √((N t k : ℝ) * (Δ k) ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hΔ k).le]
    rw [h2, h3]
    exact Real.sqrt_le_sqrt h1
  -- the comparison of the indices at the round `t`
  have hidx_le : ∀ j, √(N t j : ℝ) * (|m j (N t j) - τ| + ε) ≤ √(N t j : ℝ) * Δ j + L := by
    intro j
    have hd := hdev (N t j) j (hN1 t htK j) (hNtn j)
    have htri : |m j (N t j) - τ| ≤
        |μ j - τ| + |m j (N t j) - μ j| := by
        calc |m j (N t j) - τ|
            = |(μ j - τ) + (m j (N t j) - μ j)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
    have hs0 : 0 ≤ √(N t j : ℝ) := Real.sqrt_nonneg _
    simp only [hΔdef]
    nlinarith [mul_le_mul_of_nonneg_left htri hs0]
  have hidx_ge : √(N t k : ℝ) * Δ k - L ≤ √(N t k : ℝ) * (|m k (N t k) - τ| + ε) := by
    have hd := hdev (N t k) k (hN1 t htK k) (hNtn k)
    have htri : |μ k - τ| - |m k (N t k) - μ k| ≤
        |m k (N t k) - τ| := by
      have := abs_sub_abs_le_abs_sub (μ k - τ) (m k (N t k) - τ)
      rw [abs_sub_comm (m k (N t k)) (μ k)]
      calc |μ k - τ| - |μ k - m k (N t k)|
          ≤ |m k (N t k) - τ| := by
            have e : μ k - τ - (m k (N t k) - τ) =
              μ k - m k (N t k) := by ring
            rw [e] at this
            linarith
        _ = _ := rfl
    have hs0 : 0 ≤ √(N t k : ℝ) := Real.sqrt_nonneg _
    simp only [hΔdef]
    nlinarith [mul_le_mul_of_nonneg_left htri hs0]
  have hcmp := hmin t ht htK i
  rw [hAt, ← hNdef, ← hNdef] at hcmp
  have hi2 : 2 * L ≤ √(N t i : ℝ) * Δ i := by
    have := hidx_le i
    have := hidx_ge
    linarith
  -- at the end
  have hNni : N t i ≤ N n i := by
    rw [hNdef, hNdef]
    exact Nat.count_monotone _ ht.le
  have hend : |m i (N n i) - μ i| ≤ Δ i / 2 := by
    have hd := hdev (N n i) i (hN1 n hKn' i) (by
      rw [hNdef]
      exact Nat.count_le _)
    have hsq : √(N t i : ℝ) ≤ √(N n i : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hNni)
    have hpos : 0 < √(N n i : ℝ) := Real.sqrt_pos.2 (by
      have := hN1 n hKn' i
      exact_mod_cast this)
    have h2 : √(N n i : ℝ) * |m i (N n i) - μ i| ≤ √(N n i : ℝ) * (Δ i / 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hsq (hΔ i).le]
    exact le_of_mul_le_mul_left h2 hpos
  have hend' := abs_le.1 hend
  rw [hNdef, hΔdef] at hend'
  constructor
  · intro h
    have habs : |μ i - τ| = μ i - τ := abs_of_nonneg (by linarith)
    rw [habs] at hend'
    linarith [hend'.1]
  · intro h
    have habs : |μ i - τ| = τ - μ i := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [habs] at hend'
    linarith [hend'.2]

-- If an arm can be misclassified with means and empirical means in `[0, 1]`, then every gap is
-- at most `2`, and for `1 ≤ n < 2K` the bound is at least `1`.
private theorem one_le_bound {n : ℕ} (hn : 1 ≤ n) (hnK : n < 2 * K) {μ : Fin K → ℝ}
    (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) {τ ε : ℝ} (hε : 0 ≤ ε) (hΔ : ∀ i, 0 < |μ i - τ| + ε)
    {i : Fin K}
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (herr : (τ + ε ≤ μ i ∧ x < τ) ∨ (μ i < τ - ε ∧ τ ≤ x)) :
    1 ≤ 2 * K * n * Real.exp (-(n / (16 * ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹))) := by
  have hτ : 0 < τ ∧ τ ≤ 1 ∧ ε < 1 := by
    rcases herr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [hx.1], by linarith [(hμ i).2], by linarith [(hμ i).2, hx.1]⟩
    · refine ⟨by linarith [(hμ i).1], by linarith [hx.2], by linarith [(hμ i).1, hx.2]⟩
  have hεle : ε ≤ 1 := hτ.2.2.le
  have hΔ2 : ∀ j, |μ j - τ| + ε ≤ 2 := by
    intro j
    have : |μ j - τ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hμ j).1, (hμ j).2, hτ.1, hτ.2.1]
    linarith
  have hK : (0 : ℝ) < K := by exact_mod_cast Fin.pos i
  have hH : (K : ℝ) / 4 ≤ ∑ j, ((|μ j - τ| + ε) ^ 2)⁻¹ := by
    calc (K : ℝ) / 4 = ∑ _j : Fin K, (1 / 4 : ℝ) := by simp; ring
      _ ≤ ∑ j, ((|μ j - τ| + ε) ^ 2)⁻¹ := Finset.sum_le_sum fun j _ ↦ by
          rw [one_div]
          have h0 := hΔ j
          have h2 := hΔ2 j
          exact inv_anti₀ (by positivity) (by nlinarith)
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnK' : (n : ℝ) < 2 * K := by exact_mod_cast hnK
  have hexp : 1 / 2 ≤ Real.exp (-(n / (16 * ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹))) := by
    have hH0 : 0 < ∑ j, ((|μ j - τ| + ε) ^ 2)⁻¹ := lt_of_lt_of_le (by positivity) hH
    have h1 : n / (16 * ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := Real.add_one_le_exp (-(n / (16 * ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹)))
    linarith
  have hKn : (1 : ℝ) ≤ K * n := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast Fin.pos i
    nlinarith
  nlinarith

/-! ### The theorem -/

/-- **For rewards in $[0, 1]$, independent along each arm, $n \ge 1$, $\varepsilon \ge 0$ and
$\Delta_i = |\mu_i - \tau| + \varepsilon > 0$, playing different arms in the first $\min(K, n)$
rounds and then the arm of least index $\sqrt{N}(|m - \tau| + \varepsilon)$ misclassifies an arm
with $\mu_i \ge \tau + \varepsilon$ or $\mu_i < \tau - \varepsilon$ with probability at most
$2Kn\,e^{-n/(16H)}$, $H = \sum_i \Delta_i^{-2}$.** There are $K$ arms and $n \ge 1$ rounds. The
$s$-th sample of the arm $i$ ($s = 0, 1, 2, \dots$) is a reward $X_{i,s}$ with values in $[0, 1]$
and mean $\mu_i$, and the rewards of each arm are independent. A level $\tau$ and a precision
$\varepsilon \ge 0$ are given, with $\Delta_i = |\mu_i - \tau| + \varepsilon > 0$ for every arm, and
$H = \sum_i \Delta_i^{-2}$. With $N_i(t)$ the number of rounds before $t$ in which the arm $i$ is
sampled and $m_i(N)$ the mean of its first $N$ rewards ($0$ for $N = 0$), the first $\min(K, n)$
rounds play different arms, and at every later round $t < n$ the learner samples an arm that
minimizes $\sqrt{N_i(t)}\,\big(|m_i(N_i(t)) - \tau| + \varepsilon\big)$, with any rule for ties. At
the end the arm $i$ is declared above the level if $m_i(N_i(n)) \ge \tau$. Then the probability (the
outer probability, if this event is not measurable) that some arm with $\mu_i \ge \tau +
\varepsilon$ has $m_i(N_i(n)) < \tau$, or some arm with $\mu_i < \tau - \varepsilon$ has
$m_i(N_i(n)) \ge \tau$, is at most
$$2Kn\,e^{-n/(16H)}.$$

Source: the algorithm, which samples the arm of least index $\sqrt{N}(|m - \tau| + \varepsilon)$,
and an error bound that decreases exponentially in $n / H$ with $H = \sum_i \Delta_i^{-2}$ are
known: A. Locatelli, M. Gutzeit and A. Carpentier, *An Optimal Algorithm for the Thresholding Bandit
Problem*, ICML 2016. Derived here: the bound $2Kn\,e^{-n/(16H)}$ with its constants, the case $n <
2K$, and the outer probability for a run that need not be measurable, with their proofs. -/
theorem thresholding_bandit_error_le [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    (X : Fin K → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s)) (hind : ∀ i, iIndepFun (X i) P)
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (μ : Fin K → ℝ)
    (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (τ ε : ℝ) (hε : 0 ≤ ε)
    (hΔ : ∀ i, 0 < |μ i - τ| + ε) (A : ℕ → Ω → Fin K)
    (hinit : ∀ t < n, t < K → ∀ ω, Nat.count (fun u ↦ A u ω = A t ω) t = 0)
    (hmin : ∀ t < n, K ≤ t → ∀ ω, ∀ j,
      thresholdIndex τ ε X (A t ω) (Nat.count (fun u ↦ A u ω = A t ω) t) ω ≤
        thresholdIndex τ ε X j (Nat.count (fun u ↦ A u ω = j) t) ω) :
    P.real {ω | ∃ i,
        (τ + ε ≤ μ i ∧ UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ A u ω = i) n) < τ) ∨
        (μ i < τ - ε ∧ τ ≤ UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ A u ω = i) n))} ≤
      2 * K * n * Real.exp (-(n / (16 * ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹))) := by
  classical
  set E := {ω | ∃ i,
    (τ + ε ≤ μ i ∧ UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ A u ω = i) n) < τ) ∨
    (μ i < τ - ε ∧ τ ≤ UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ A u ω = i) n))} with hE
  set H := ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹ with hH
  have hbound0 : 0 ≤ 2 * K * n * Real.exp (-(n / (16 * H))) := by positivity
  -- no arm
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · subst hK0
    have : E = ∅ := by
      ext ω
      simp [hE]
    rw [this, measureReal_empty]
    exact hbound0
  have : IsProbabilityMeasure P := (hind ⟨0, hK⟩).isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the means lie in `[0, 1]`
  have hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hmean i 0 ▸
    Convex.integral_mem (convex_Icc (0 : ℝ) 1) isClosed_Icc (ae_of_all _ (hX01 i 0))
      (Integrable.of_mem_Icc 0 1 (hXm i 0).aemeasurable (ae_of_all _ (hX01 i 0)))
  -- few rounds
  by_cases hnK : n < 2 * K
  · by_cases hEe : E = ∅
    · rw [hEe, measureReal_empty]
      exact hbound0
    obtain ⟨ω, hω⟩ := Set.nonempty_iff_ne_empty.2 hEe
    obtain ⟨i, hi⟩ := hω
    exact (measureReal_le_one).trans
      (one_le_bound hn hnK hμ hε hΔ (empMean_mem (fun s ↦ hX01 i s ω) _) hi)
  push Not at hnK
  -- the bad event
  set L := √(n / (32 * H)) with hL
  set B : Set Ω := {ω | ∃ i, ∃ s ∈ Icc 1 n,
    L / √(s : ℝ) ≤ |(s : ℝ)⁻¹ * ∑ m ∈ range s, X i m ω - μ i|} with hB
  have hPB : P.real B ≤ 2 * K * n * Real.exp (-(n / (16 * H))) := by
    refine (MathlibExt.Probability.SimultaneousHoeffding.measureReal_exists_abs_avg_sub_ge_le
      hind (fun i s ↦ (hXm i s).aemeasurable) (fun i s ↦ ae_of_all _ (hX01 i s)) hmean
      (Icc 1 n) (c := fun s ↦ L / √(s : ℝ)) (fun s _ ↦ by positivity)).trans (le_of_eq ?_)
    have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ ↦ by positivity
    have hterm : ∀ s ∈ Icc 1 n, 2 * Real.exp (-2 * s * (L / √(s : ℝ)) ^ 2) =
        2 * Real.exp (-(n / (16 * H))) := by
      intro s hs
      have hs0 : (0 : ℝ) < s := by exact_mod_cast (Finset.mem_Icc.1 hs).1
      rw [div_pow, Real.sq_sqrt hs0.le, hL, Real.sq_sqrt (by positivity)]
      congr 2
      field_simp
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
      add_tsub_cancel_right, nsmul_eq_mul]
    ring
  -- every misclassification lies in the bad event
  have hEB : E ⊆ B := by
    intro ω hω
    by_contra hωB
    have hG : ∀ i, ∀ s ∈ Icc 1 n, √(s : ℝ) * |UCB.empMean (fun u ↦ X i u ω) s - μ i| ≤ L := by
      intro i s hs
      by_contra h
      push Not at h
      have hs0 : (0 : ℝ) < √(s : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast (Finset.mem_Icc.1 hs).1)
      refine hωB ⟨i, s, hs, ?_⟩
      rw [div_le_iff₀ hs0, mul_comm, ← div_eq_inv_mul]
      exact h.le
    obtain ⟨i, hi⟩ := hω
    have hc := classify_of_good hnK (m := fun i s ↦ UCB.empMean (fun u ↦ X i u ω) s) hε hΔ
      (fun t ↦ A t ω) (fun t ht htK ↦ hinit t ht htK ω)
      (fun t ht htK ↦ hmin t ht htK ω) hG i
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (hc.1 h1) (not_le.2 h2)
    · exact absurd (hc.2 h1) (not_lt.2 h2)
  exact (measureReal_mono hEB).trans hPB

end Cslib.MachineLearning.Bandit
