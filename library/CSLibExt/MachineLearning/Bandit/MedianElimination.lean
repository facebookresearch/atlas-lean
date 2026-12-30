/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Policy
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Median elimination

For $K \ge 1$ arms with independent $[0, 1]$-valued samples of fixed mean per arm,
$0 < \varepsilon \le 1$ and $0 < \delta \le 1/2$, median elimination finds, with probability at
least $1 - \delta$, an arm of a stochastic bandit whose mean is within $\varepsilon$ of the largest
mean, from $O((K / \varepsilon^2) \log (1/\delta))$ samples. In each round it samples every
remaining arm the same number of times and keeps the half of the arms with the largest empirical
means.

* `medianElimination`: the sets of arms $S_0 \supseteq S_1 \supseteq \dots$ of median elimination,
  as a function of a table of samples.
* `medianElimination_pac`: for $K \ge 1$ arms, $|S_\ell| = \lfloor K / 2^\ell \rfloor$ for
  $\ell \le \lfloor \log_2 K \rfloor$, and the last set is a single arm; for independent samples in
  $[0, 1]$, this arm is within $\varepsilon$ of the best with probability at least $1 - \delta$; and
  for $0 < \delta \le 1$ and $\varepsilon > 0$ the number of samples is at most
  $2K + (32K/\varepsilon^2)(9 \log(6/\delta) + 72 \log 2)$.

## Conventions

Rounds and samples are counted from $0$. The keep rule keeps exactly $\lfloor |S| / 2 \rfloor$ arms,
ties broken by the order of the arms, and the sets stay constant once at most one arm is left.

## References

* [E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
  Multi-Armed Bandit and Reinforcement Learning Problems*, Journal of Machine Learning Research 7,
  1079–1105, 2006][evendar2006action] (read: Sections 2.3 and 3.2).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit

variable {α : Type*} [LinearOrder α]

/-- **Median elimination.** Let $\alpha$ be a finite set of arms with a linear order, used to break
ties, let $\varepsilon$ and $\delta$ be real numbers, and let $x_{\ell, a, i}$ be a real number for
every round $\ell$, arm $a$ and index $i$: the sample number $i$ of arm $a$ drawn in round $\ell$,
all counted from $0$. Median elimination produces sets of arms $S_0 \supseteq S_1 \supseteq \dots$,
with $S_0 = \alpha$. Round $\ell$ uses $\varepsilon_\ell = (\varepsilon / 4)(3/4)^\ell$,
$\delta_\ell = \delta / 2^{\ell + 1}$, the number of samples
$n_\ell = \lceil (2 / \varepsilon_\ell^2) \log (3 / \delta_\ell) \rceil$, the least natural number
at least this value, and the empirical means
$\hat\mu_\ell(a) = \frac{1}{n_\ell} \sum_{i < n_\ell} x_{\ell, a, i}$, which are $0$ when
$n_\ell = 0$. If $|S_\ell| \ge 2$, then $S_{\ell + 1}$ is the set of the
$\lfloor |S_\ell| / 2 \rfloor$ arms of $S_\ell$ with the largest empirical means: an arm
$a \in S_\ell$ is kept when fewer than $\lfloor |S_\ell| / 2 \rfloor$ arms $b \in S_\ell$ rank
ahead of $a$, where $b$ ranks ahead of $a$ when $\hat\mu_\ell(a) < \hat\mu_\ell(b)$, or
$\hat\mu_\ell(a) = \hat\mu_\ell(b)$ and $b < a$. If $|S_\ell| \le 1$, then $S_{\ell + 1} = S_\ell$.
Round $\ell$ reads only the samples $x_{\ell, a, i}$ with $a \in S_\ell$ and $i < n_\ell$.

Source: [E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
Multi-Armed Bandit and Reinforcement Learning Problems* (§3.2, Algorithm 4,
p. 1088)][evendar2006action] (read). The source counts the rounds from $1$, samples
each arm $(4 / \varepsilon_\ell^2) \log (3 / \delta_\ell)$ times, twice as often, keeps the arms
whose empirical mean is at least the empirical median, and stops when one arm is left. Here the
number of samples is rounded up, exactly $\lfloor |S_\ell| / 2 \rfloor$ arms are kept, and ties
are broken by the order of the arms. -/
noncomputable def medianElimination [Fintype α] (ε δ : ℝ) (x : ℕ → α → ℕ → ℝ) : ℕ → Finset α
  | 0 => univ
  | ℓ + 1 =>
    let S := medianElimination ε δ x ℓ
    let n := ⌈2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1)))⌉₊
    let v : α → ℝ := fun a ↦ (∑ i ∈ range n, x ℓ a i) / n
    if 2 ≤ S.card then
      S.filter fun a ↦ (S.filter fun b ↦ v a < v b ∨ (v a = v b ∧ b < a)).card < S.card / 2
    else S

/-! ### The keep rule -/

/- The number of samples of each arm in round `ℓ`. -/
private noncomputable def nSamples (ε δ : ℝ) (ℓ : ℕ) : ℕ :=
  ⌈2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1)))⌉₊

/- The empirical means of round `ℓ` from `n` samples. -/
private noncomputable def empMean (x : ℕ → α → ℕ → ℝ) (ℓ n : ℕ) (a : α) : ℝ :=
  (∑ i ∈ range n, x ℓ a i) / n

/- The arms of `S` kept for the scores `v`. -/
private noncomputable def topHalf (S : Finset α) (v : α → ℝ) : Finset α :=
  S.filter fun a ↦ (S.filter fun b ↦ v a < v b ∨ (v a = v b ∧ b < a)).card < S.card / 2

/- One round of median elimination. -/
private noncomputable def step (S : Finset α) (v : α → ℝ) : Finset α :=
  if 2 ≤ S.card then topHalf S v else S

private theorem medianElimination_succ [Fintype α] (ε δ : ℝ) (x : ℕ → α → ℕ → ℝ) (ℓ : ℕ) :
    medianElimination ε δ x (ℓ + 1) =
      step (medianElimination ε δ x ℓ) (empMean x ℓ (nSamples ε δ ℓ)) := rfl

private theorem card_topHalf (S : Finset α) (v : α → ℝ) : (topHalf S v).card = S.card / 2 := by
  have hinj : Set.InjOn (fun a ↦ toLex (v a, OrderDual.toDual a)) S := fun a _ b _ h ↦ by
    simpa using congrArg (fun p ↦ OrderDual.ofDual (ofLex p).2) h
  rw [topHalf, SequentialHalving.card_filter_rank_lt (fun a ↦ toLex (v a, OrderDual.toDual a))
    (fun b a ↦ v a < v b ∨ (v a = v b ∧ b < a)) (fun a b ↦ by simp [Prod.Lex.toLex_lt_toLex])
    S hinj]
  exact min_eq_left (Nat.div_le_self _ _)

/- An arm of `S` that is not kept has an empirical mean at most that of every kept arm. -/
private theorem le_of_mem_topHalf {S : Finset α} {v : α → ℝ} {a b : α} (ha : a ∈ S)
    (ha' : a ∉ topHalf S v) (hb : b ∈ topHalf S v) : v a ≤ v b := by
  by_contra hlt
  have hlt := not_le.1 hlt
  rw [topHalf, mem_filter] at ha' hb
  have h1 : S.card / 2 ≤ (S.filter fun c ↦ v a < v c ∨ (v a = v c ∧ c < a)).card := by
    by_contra h
    exact ha' ⟨ha, by omega⟩
  have hsub : (S.filter fun c ↦ v a < v c ∨ (v a = v c ∧ c < a)) ⊂
      (S.filter fun c ↦ v b < v c ∨ (v b = v c ∧ c < b)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, mem_filter.2 ⟨ha, Or.inl hlt⟩, fun h ↦ ?_⟩
      rcases (mem_filter.1 h).2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    · intro c hc
      obtain ⟨hcS, hc⟩ := mem_filter.1 hc
      refine mem_filter.2 ⟨hcS, Or.inl ?_⟩
      rcases hc with h | ⟨h, _⟩ <;> linarith
  have := card_lt_card hsub
  omega

private theorem topHalf_congr_lt (S : Finset α) {w w' : α → ℝ}
    (h : ∀ a b, w a < w b ↔ w' a < w' b) : topHalf S w = topHalf S w' := by
  have he : ∀ (t : α → ℝ) (a b : α), t a = t b ↔ ¬ t a < t b ∧ ¬ t b < t a := fun t a b ↦ by
    rw [not_lt, not_lt]
    exact ⟨fun e ↦ ⟨e.ge, e.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  unfold topHalf
  refine filter_congr fun a _ ↦ ?_
  rw [show S.filter (fun b ↦ w a < w b ∨ (w a = w b ∧ b < a)) =
      S.filter (fun b ↦ w' a < w' b ∨ (w' a = w' b ∧ b < a)) from
    filter_congr fun b _ ↦ by rw [he w, he w', h a b, h b a]]

/- The set of scores on which a round returns a given set is measurable: the keep rule depends
only on the strict comparisons of the scores. -/
private theorem measurableSet_step_eq [Finite α] (V U : Finset α) :
    MeasurableSet {w : α → ℝ | step V w = U} := by
  by_cases hV : 2 ≤ V.card
  swap
  · simp only [step, hV, ↓reduceIte]
    exact MeasurableSet.const _
  simp only [step, hV, ↓reduceIte]
  let c : (α → ℝ) → (α × α → Bool) := fun w p ↦ decide (w p.1 < w p.2)
  have hc : Measurable c := by
    refine measurable_pi_iff.2 fun p ↦ measurable_to_countable' fun b ↦ ?_
    cases b
    · have : (fun w : α → ℝ ↦ c w p) ⁻¹' {false} = {w | w p.2 ≤ w p.1} := by
        ext w
        simp [c]
      rw [this]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · have : (fun w : α → ℝ ↦ c w p) ⁻¹' {true} = {w | w p.1 < w p.2} := by
        ext w
        simp [c]
      rw [this]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have key : {w : α → ℝ | topHalf V w = U} = c ⁻¹' (c '' {w | topHalf V w = U}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro w ⟨w', hw', hcw⟩
    have hk : topHalf V w = topHalf V w' := topHalf_congr_lt V fun a b ↦ by
      have := congrFun hcw (a, b)
      simpa [c] using this.symm
    exact hk.trans hw'
  rw [key]
  exact hc (Set.toFinite _).measurableSet

/-! ### The sets of arms -/

private theorem card_medianElimination [Fintype α] (ε δ : ℝ) (x : ℕ → α → ℕ → ℝ) {ℓ : ℕ}
    (hℓ : ℓ ≤ Nat.log 2 (Fintype.card α)) :
    (medianElimination ε δ x ℓ).card = Fintype.card α / 2 ^ ℓ := by
  induction ℓ with
  | zero => simp [medianElimination]
  | succ ℓ ih =>
    have ih := ih (by omega)
    have hK0 : Fintype.card α ≠ 0 := by
      intro h
      rw [h] at hℓ
      simp at hℓ
    have hK : 2 ^ (ℓ + 1) ≤ Fintype.card α :=
      (Nat.pow_le_pow_right two_pos hℓ).trans (Nat.pow_log_le_self 2 hK0)
    have h2 : 2 ≤ (medianElimination ε δ x ℓ).card := by
      rw [ih]
      exact (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [pow_succ] at hK; linarith)
    rw [medianElimination_succ]
    simp only [step, h2, ↓reduceIte]
    rw [card_topHalf, ih, Nat.div_div_eq_div_mul, ← pow_succ]

private theorem medianElimination_log_eq_singleton [Fintype α] [Nonempty α] (ε δ : ℝ)
    (x : ℕ → α → ℕ → ℝ) :
    ∃ a, medianElimination ε δ x (Nat.log 2 (Fintype.card α)) = {a} := by
  rw [← card_eq_one, card_medianElimination ε δ x le_rfl]
  have h0 : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Fintype.card α)
  have hp : 0 < 2 ^ Nat.log 2 (Fintype.card α) := by positivity
  apply le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hp).2 (show Fintype.card α < 2 * 2 ^ _ by
      rw [Nat.succ_eq_add_one, pow_succ] at h2
      linarith)
    omega
  · exact (Nat.le_div_iff_mul_le hp).2 (by simpa using h1)

/- If the last set has only arms more than `ε` below some arm, some round drops the best mean
of its set by more than `ε_ℓ`. -/
private theorem exists_round_of_bad [Fintype α] {ε : ℝ} (δ : ℝ) (hε : 0 ≤ ε)
    (x : ℕ → α → ℕ → ℝ) (μ : α → ℝ) (L : ℕ) {a₀ : α}
    (h : ∀ b ∈ medianElimination ε δ x L, μ b < μ a₀ - ε) :
    ∃ ℓ < L, ∃ a ∈ medianElimination ε δ x ℓ,
      ∀ b ∈ medianElimination ε δ x (ℓ + 1), μ b < μ a - ε / 4 * (3 / 4) ^ ℓ := by
  by_contra hno
  push Not at hno
  have key : ∀ ℓ ≤ L, ∃ b ∈ medianElimination ε δ x ℓ, μ a₀ - (ε - ε * (3 / 4) ^ ℓ) ≤ μ b := by
    intro ℓ hℓ
    induction ℓ with
    | zero => exact ⟨a₀, by simp [medianElimination], by simp⟩
    | succ ℓ ih =>
      obtain ⟨b, hb, hb'⟩ := ih (by omega)
      obtain ⟨c, hc, hc'⟩ := hno ℓ (by omega) b hb
      refine ⟨c, hc, ?_⟩
      have : ε * (3 / 4) ^ (ℓ + 1) = ε * (3 / 4) ^ ℓ - ε / 4 * (3 / 4) ^ ℓ := by ring
      linarith
  obtain ⟨b, hb, hb'⟩ := key L le_rfl
  have := h b hb
  have : 0 ≤ ε * (3 / 4) ^ L := by positivity
  linarith


/-! ### One round -/

section Round

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/- Hoeffding's inequality for the empirical mean of independent samples in `[0, 1]`: the upper
tail. -/
private theorem measureReal_le_empMean [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∀ i, ∫ ω, Y i ω ∂P = m)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | m + t ≤ (∑ i ∈ range n, Y i ω) / n} ≤ Real.exp (-2 * n * t ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - m) ((‖(1 - m) - (0 - m)‖₊ / 2) ^ 2) P := by
    intro i
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((hY i).sub_const m).aemeasurable
      ?_ ?_
    · filter_upwards [h01 i] with ω hω
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    · rw [integral_sub (Integrable.of_mem_Icc 0 1 (hY i).aemeasurable (h01 i))
        (integrable_const m), hm i]
      simp
  have hc : ((‖(1 - m) - (0 - m)‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
    rw [show (1 - m) - (0 - m) = (1 : ℝ) by ring, nnNorm_one]
    norm_num
  have hind' : iIndepFun (fun i ω ↦ Y i ω - m) P :=
    hind.comp (fun _ y ↦ y - m) (fun _ ↦ measurable_id.sub_const m)
  have H := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind' (n := n)
    (fun i _ ↦ hsub i) (ε := n * t) (by positivity)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (H.trans_eq ?_)
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [le_div_iff₀ hn'] at hω
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith
  · rw [hc]
    congr 1
    push_cast
    field_simp
    ring

/- Hoeffding's inequality for the empirical mean of independent samples in `[0, 1]`: the lower
tail. -/
private theorem measureReal_empMean_le [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∀ i, ∫ ω, Y i ω ∂P = m)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ i ∈ range n, Y i ω) / n ≤ m - t} ≤ Real.exp (-2 * n * t ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_le_empMean (fun i ω ↦ 1 - Y i ω)
    (fun i ↦ measurable_const.sub (hY i))
    (hind.comp (fun _ y ↦ 1 - y) (fun _ ↦ measurable_const.sub measurable_id)) (fun i ↦ ?_)
    (m := 1 - m) (fun i ↦ ?_) n ht)
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sub_div,
      div_self hn'.ne']
    linarith
  · filter_upwards [h01 i] with ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  · rw [integral_sub (integrable_const 1) (Integrable.of_mem_Icc 0 1 (hY i).aemeasurable (h01 i)),
      hm i]
    simp

/- One round with a fixed set `S` of at least two arms: the probability that every kept arm is
more than `η` below an arm `a₀` of largest mean in `S` is at most `β`. -/
private theorem measureReal_round_fail_le [IsProbabilityMeasure P] (Z : α → ℕ → Ω → ℝ)
    (hZ : ∀ a i, Measurable (Z a i)) (hind : ∀ a, iIndepFun (Z a) P)
    (h01 : ∀ a i, ∀ᵐ ω ∂P, Z a i ω ∈ Set.Icc (0 : ℝ) 1) (μ : α → ℝ)
    (hμ : ∀ a i, ∫ ω, Z a i ω ∂P = μ a) {S : Finset α} (hS : 2 ≤ S.card) {a₀ : α}
    (ha₀ : a₀ ∈ S) (hmax : ∀ a ∈ S, μ a ≤ μ a₀) {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) {n : ℕ}
    (hn : 2 / η ^ 2 * Real.log (3 / β) ≤ n) :
    P.real {ω | ∀ b ∈ topHalf S (fun a ↦ (∑ i ∈ range n, Z a i ω) / n), μ b < μ a₀ - η} ≤
      β := by
  classical
  let v : Ω → α → ℝ := fun ω a ↦ (∑ i ∈ range n, Z a i ω) / n
  change P.real {ω | ∀ b ∈ topHalf S (v ω), μ b < μ a₀ - η} ≤ β
  have hvm : ∀ a, Measurable fun ω ↦ v ω a := fun a ↦
    (Finset.measurable_sum _ fun i _ ↦ hZ a i).div_const _
  have hexp : Real.exp (-2 * n * (η / 2) ^ 2) ≤ β / 3 := by
    have h1 : Real.log (3 / β) ≤ n * η ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ η ^ 2 / 2)
      rw [show 2 / η ^ 2 * Real.log (3 / β) * (η ^ 2 / 2) = Real.log (3 / β) by
        field_simp] at this
      linarith
    calc Real.exp (-2 * n * (η / 2) ^ 2) ≤ Real.exp (-Real.log (3 / β)) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = β / 3 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  have hE1 : P.real {ω | v ω a₀ ≤ μ a₀ - η / 2} ≤ β / 3 :=
    (measureReal_empMean_le (Z a₀) (hZ a₀) (hind a₀) (h01 a₀) (hμ a₀) n
      (by positivity)).trans hexp
  let Bad := S.filter fun j ↦ μ j < μ a₀ - η
  let A : α → Set Ω := fun j ↦ {ω | μ a₀ - η / 2 ≤ v ω j}
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦ measurableSet_le measurable_const (hvm j)
  have hAj : ∀ j ∈ Bad, P.real (A j) ≤ β / 3 := by
    intro j hj
    have hj' := (mem_filter.1 hj).2
    refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_le_empMean (Z j) (hZ j)
      (hind j) (h01 j) (hμ j) n (t := η / 2) (by positivity)).trans hexp)
    have hω' : μ a₀ - η / 2 ≤ v ω j := hω
    change μ j + η / 2 ≤ v ω j
    linarith
  let N : Ω → ℝ := fun ω ↦ ∑ j ∈ Bad, (A j).indicator 1 ω
  have hint : ∀ j, Integrable ((A j).indicator (1 : Ω → ℝ)) P := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hA j)
  have hNint : Integrable N P := integrable_finsetSum _ fun j _ ↦ hint j
  have hk : 0 < S.card / 2 := by omega
  have hBad : Bad.card ≤ S.card - 1 := by
    have : Bad ⊆ S.erase a₀ := fun j hj ↦ mem_erase.2 ⟨fun h ↦ by
      subst h
      have := (mem_filter.1 hj).2
      linarith, (mem_filter.1 hj).1⟩
    simpa [card_erase_of_mem ha₀] using card_le_card this
  have hMarkov : P.real {ω | ((S.card / 2 : ℕ) : ℝ) ≤ N ω} ≤ 2 * β / 3 := by
    have h1 : ((S.card / 2 : ℕ) : ℝ) * P.real {ω | ((S.card / 2 : ℕ) : ℝ) ≤ N ω} ≤
        ∫ ω, N ω ∂P := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦
      sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hNint
      ((S.card / 2 : ℕ) : ℝ)
    have h2 : ∫ ω, N ω ∂P ≤ Bad.card * (β / 3) := by
      rw [integral_finsetSum _ fun j _ ↦ hint j]
      calc ∑ j ∈ Bad, ∫ ω, (A j).indicator 1 ω ∂P = ∑ j ∈ Bad, P.real (A j) :=
            sum_congr rfl fun j _ ↦ integral_indicator_one (hA j)
        _ ≤ ∑ j ∈ Bad, β / 3 := sum_le_sum hAj
        _ = Bad.card * (β / 3) := by rw [sum_const, nsmul_eq_mul]
    have h3 : (Bad.card : ℝ) ≤ 2 * ((S.card / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show Bad.card ≤ 2 * (S.card / 2) by omega)
    have hk' : (0 : ℝ) < (S.card / 2 : ℕ) := by exact_mod_cast hk
    have : ((S.card / 2 : ℕ) : ℝ) * P.real {ω | ((S.card / 2 : ℕ) : ℝ) ≤ N ω} ≤
        ((S.card / 2 : ℕ) : ℝ) * (2 * β / 3) := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ β / 3)
      linarith
    exact le_of_mul_le_mul_left this hk'
  have hincl : {ω | ∀ b ∈ topHalf S (v ω), μ b < μ a₀ - η} ⊆
      {ω | v ω a₀ ≤ μ a₀ - η / 2} ∪ {ω | ((S.card / 2 : ℕ) : ℝ) ≤ N ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases h1 : v ω a₀ ≤ μ a₀ - η / 2
    · exact Or.inl h1
    right
    have hout : a₀ ∉ topHalf S (v ω) := fun h ↦ by
      have := hω a₀ h
      linarith
    have hsub : topHalf S (v ω) ⊆ Bad.filter fun j ↦ ω ∈ A j := by
      intro b hb
      have hbS : b ∈ S := (mem_filter.1 hb).1
      have hle := le_of_mem_topHalf ha₀ hout hb
      refine mem_filter.2 ⟨mem_filter.2 ⟨hbS, hω b hb⟩, ?_⟩
      change μ a₀ - η / 2 ≤ v ω b
      linarith
    have hNω : N ω = ((Bad.filter fun j ↦ ω ∈ A j).card : ℝ) := by
      simp only [N, Set.indicator_apply, Pi.one_apply]
      rw [sum_boole]
    change ((S.card / 2 : ℕ) : ℝ) ≤ N ω
    rw [hNω, ← card_topHalf S (v ω)]
    exact_mod_cast card_le_card hsub
  calc P.real {ω | ∀ b ∈ topHalf S (v ω), μ b < μ a₀ - η}
      ≤ P.real ({ω | v ω a₀ ≤ μ a₀ - η / 2} ∪ {ω | ((S.card / 2 : ℕ) : ℝ) ≤ N ω}) :=
        measureReal_mono hincl
    _ ≤ β / 3 + 2 * β / 3 := (measureReal_union_le _ _).trans (add_le_add hE1 hMarkov)
    _ = β := by ring

end Round


/-! ### The algorithm -/

/-- **Median elimination finds an arm within $\varepsilon$ of the best.** Let $\alpha$ be a finite
nonempty set of $K$ arms with a linear order, let $\varepsilon > 0$ and $\delta > 0$, and let
$L = \lfloor \log_2 K \rfloor$. Let $S_0 \supseteq S_1 \supseteq \dots$ be the sets of arms of
median elimination with parameters $\varepsilon$ and $\delta$, which in round $\ell$ (counted from
$0$) draws $n_\ell = \lceil (2 / \varepsilon_\ell^2) \log (3 / \delta_\ell) \rceil$ samples of each
arm of $S_\ell$, where $\varepsilon_\ell = (\varepsilon / 4)(3/4)^\ell$ and
$\delta_\ell = \delta / 2^{\ell + 1}$.

1. For every table of samples, $|S_\ell| = \lfloor K / 2^\ell \rfloor$ for every $\ell \le L$.
2. For every table of samples, $S_L$ consists of a single arm, the output.
3. Let $X_{\ell, a, i}$, for all rounds $\ell$, arms $a$ and indices $i$, be independent real
   random variables on a probability space, each almost surely in $[0, 1]$, and let $\mu_a$ be the
   mean of $X_{\ell, a, i}$, the same for all $\ell$ and $i$. Run on the samples
   $X_{\ell, a, i}$, median elimination outputs an arm $a$ with $\mu_b - \varepsilon \le \mu_a$ for
   every arm $b$ with probability at least $1 - \delta$.
4. If $\delta \le 1$, then for every table of samples the number of samples drawn,
   $\sum_{\ell < L} |S_\ell|\, n_\ell$, is at most
   $2K + (32K / \varepsilon^2)\bigl(9 \log (6 / \delta) + 72 \log 2\bigr)$.

Source: [E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
Multi-Armed Bandit and Reinforcement Learning Problems* (§3.2: Theorem 10, Lemma 11 and Lemma 12 and
their proofs, pp. 1088–1089)][evendar2006action] (read), for identically distributed samples of each
arm and with twice as many samples. Theorem 10 is items 3 and 4 with the sample count $O((K /
\varepsilon^2) \log (1 / \delta))$; Lemma 11 bounds by $\delta_\ell$ the probability that round
$\ell$ lowers the largest mean of the remaining arms by more than $\varepsilon_\ell$, and the proof
of Theorem 10 adds these bounds over the rounds. Derived here: the explicit constant of item 4; the
proof of Lemma 11 adapted to the keep rule, by Markov's inequality for the number of bad arms with a
large empirical mean as in the source, but without conditioning on the empirical mean of the best
arm, with the threshold $\lfloor |S_\ell| / 2 \rfloor$ and with $|S_\ell| - 1 \le 2 \lfloor |S_\ell|
/ 2 \rfloor$; and the bound with the set $S_\ell$ random, through the independence of the samples of
round $\ell$ from those of the earlier rounds. -/
theorem medianElimination_pac [Fintype α] [Nonempty α] {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → α → ℕ → Ω → ℝ)
    (hX : ∀ ℓ a i, Measurable (X ℓ a i))
    (hind : iIndepFun (fun p : ℕ × α × ℕ ↦ X p.1 p.2.1 p.2.2) P)
    (h01 : ∀ ℓ a i, ∀ᵐ ω ∂P, X ℓ a i ω ∈ Set.Icc (0 : ℝ) 1) (μ : α → ℝ)
    (hμ : ∀ ℓ a i, ∫ ω, X ℓ a i ω ∂P = μ a) :
    (∀ (x : ℕ → α → ℕ → ℝ) ℓ, ℓ ≤ Nat.log 2 (Fintype.card α) →
      (medianElimination ε δ x ℓ).card = Fintype.card α / 2 ^ ℓ) ∧
    (∀ x : ℕ → α → ℕ → ℝ, ∃ a, medianElimination ε δ x (Nat.log 2 (Fintype.card α)) = {a}) ∧
    1 - δ ≤ P.real {ω | ∀ a ∈ medianElimination ε δ (fun ℓ b i ↦ X ℓ b i ω)
      (Nat.log 2 (Fintype.card α)), ∀ b, μ b - ε ≤ μ a} ∧
    (δ ≤ 1 → ∀ x : ℕ → α → ℕ → ℝ,
      ((∑ ℓ ∈ range (Nat.log 2 (Fintype.card α)), (medianElimination ε δ x ℓ).card *
      ⌈2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1)))⌉₊ : ℕ) : ℝ) ≤
      2 * Fintype.card α + 32 * Fintype.card α / ε ^ 2 *
        (9 * Real.log (6 / δ) + 72 * Real.log 2)) := by
  classical
  refine ⟨fun x ℓ hℓ ↦ card_medianElimination ε δ x hℓ,
    fun x ↦ medianElimination_log_eq_singleton ε δ x, ?_, ?_⟩
  · have := hind.isProbabilityMeasure
    let S : ℕ → Ω → Finset α := fun ℓ ω ↦ medianElimination ε δ (fun ℓ b i ↦ X ℓ b i ω) ℓ
    let mX : ℕ × α × ℕ → MeasurableSpace Ω := fun p ↦
      MeasurableSpace.comap (X p.1 p.2.1 p.2.2) inferInstance
    have hmX : ∀ p, mX p ≤ ‹MeasurableSpace Ω› := fun p ↦ (hX _ _ _).comap_le
    have hiInd : iIndep mX P := (iIndepFun_iff_iIndep _ _ _).1 hind
    let F : ℕ → MeasurableSpace Ω := fun ℓ ↦ ⨆ p ∈ {p : ℕ × α × ℕ | p.1 < ℓ}, mX p
    let G : ℕ → MeasurableSpace Ω := fun ℓ ↦ ⨆ p ∈ {p : ℕ × α × ℕ | p.1 = ℓ}, mX p
    have hFle : ∀ ℓ, F ℓ ≤ ‹MeasurableSpace Ω› := fun ℓ ↦ iSup₂_le fun p _ ↦ hmX p
    have hFG : ∀ ℓ, Indep (F ℓ) (G ℓ) P := fun ℓ ↦ indep_iSup_of_disjoint hmX hiInd (by
      rw [Set.disjoint_left]
      intro p hp hq
      simp only [Set.mem_ofPred_eq] at hp hq
      omega)
    have hFmono : ∀ ℓ, F ℓ ≤ F (ℓ + 1) := fun ℓ ↦
      biSup_mono fun p (hp : p.1 < ℓ) ↦ (show p.1 < ℓ + 1 by omega)
    have hGF : ∀ ℓ, G ℓ ≤ F (ℓ + 1) := fun ℓ ↦
      biSup_mono fun p (hp : p.1 = ℓ) ↦ (show p.1 < ℓ + 1 by omega)
    let v : ℕ → Ω → α → ℝ := fun ℓ ω ↦ empMean (fun ℓ b i ↦ X ℓ b i ω) ℓ (nSamples ε δ ℓ)
    have hv : ∀ ℓ, Measurable[G ℓ] (v ℓ) := by
      intro ℓ
      have hXi : ∀ a i, Measurable[G ℓ] (X ℓ a i) := fun a i ↦
        measurable_iff_comap_le.2 (le_iSup₂_of_le (f := fun p _ ↦ mX p) (ℓ, a, i) rfl le_rfl)
      let _ : MeasurableSpace Ω := G ℓ
      exact measurable_pi_iff.2 fun a ↦ (Finset.measurable_sum _ fun i _ ↦ hXi a i).div_const _
    have hSeq : ∀ ℓ U, MeasurableSet[F ℓ] {ω | S ℓ ω = U} := by
      intro ℓ
      induction ℓ with
      | zero =>
        intro U
        change MeasurableSet[F 0] {_ω : Ω | (univ : Finset α) = U}
        exact MeasurableSet.const _
      | succ ℓ ih =>
        intro U
        have : {ω | S (ℓ + 1) ω = U} =
            ⋃ V : Finset α, {ω | S ℓ ω = V} ∩ (v ℓ) ⁻¹' {w | step V w = U} := by
          ext ω
          simp only [S, medianElimination_succ, Set.mem_ofPred_eq, Set.mem_iUnion,
            Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨V, hV, h⟩ ↦ by rw [hV]; exact h⟩
        rw [this]
        exact MeasurableSet.iUnion fun V ↦
          (hFmono ℓ _ (ih V)).inter (hGF ℓ _ (hv ℓ (measurableSet_step_eq V U)))
    have hround : ∀ ℓ, P.real {ω | ∃ a ∈ S ℓ ω, ∀ b ∈ S (ℓ + 1) ω,
        μ b < μ a - ε / 4 * (3 / 4) ^ ℓ} ≤ δ / 2 ^ (ℓ + 1) := by
      intro ℓ
      have hη : 0 < ε / 4 * (3 / 4 : ℝ) ^ ℓ := by positivity
      have hβ : 0 < δ / 2 ^ (ℓ + 1) := by positivity
      let B : Finset α → Set Ω := fun V ↦
        {ω | ∃ a ∈ V, ∀ b ∈ step V (v ℓ ω), μ b < μ a - ε / 4 * (3 / 4) ^ ℓ}
      have hBm : ∀ V, MeasurableSet[G ℓ] (B V) := by
        intro V
        have : B V = (v ℓ) ⁻¹' ⋃ U : Finset α, {w | step V w = U} ∩
            {_w | ∃ a ∈ V, ∀ b ∈ U, μ b < μ a - ε / 4 * (3 / 4) ^ ℓ} := by
          ext ω
          simp [B]
        rw [this]
        exact hv ℓ (MeasurableSet.iUnion fun U ↦
          (measurableSet_step_eq V U).inter (MeasurableSet.const _))
      have hB : ∀ V, P.real (B V) ≤ δ / 2 ^ (ℓ + 1) := by
        intro V
        by_cases hV : 2 ≤ V.card
        · obtain ⟨a₀, ha₀, hmax⟩ := V.exists_max_image μ (card_pos.1 (by omega))
          refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_round_fail_le
            (fun a i ↦ X ℓ a i) (fun a i ↦ hX ℓ a i) (fun a ↦ ?_) (fun a i ↦ h01 ℓ a i) μ
            (fun a i ↦ hμ ℓ a i) hV ha₀ hmax hη hβ (Nat.le_ceil _))
          · obtain ⟨a, ha, hab⟩ := hω
            intro b hb
            have := hab b (by simp only [step, hV, ↓reduceIte]; exact hb)
            linarith [hmax a ha]
          · exact hind.precomp (g := fun i ↦ (ℓ, a, i)) (fun i j h ↦ by simpa using h)
        · have : B V = ∅ := by
            ext ω
            simp only [B, step, hV, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨a, ha, hab⟩
            have := hab a ha
            linarith
          rw [this, measureReal_empty]
          exact hβ.le
      calc P.real {ω | ∃ a ∈ S ℓ ω, ∀ b ∈ S (ℓ + 1) ω, μ b < μ a - ε / 4 * (3 / 4) ^ ℓ}
          ≤ P.real (⋃ V : Finset α, {ω | S ℓ ω = V} ∩ B V) :=
            measureReal_mono fun ω hω ↦ Set.mem_iUnion.2 ⟨S ℓ ω, rfl, hω⟩
        _ ≤ ∑ V : Finset α, P.real ({ω | S ℓ ω = V} ∩ B V) := measureReal_iUnion_fintype_le _
        _ = ∑ V : Finset α, P.real {ω | S ℓ ω = V} * P.real (B V) := by
            refine sum_congr rfl fun V _ ↦ ?_
            have := (Indep_iff _ _ _).1 (hFG ℓ) _ _ (hSeq ℓ V) (hBm V)
            simp only [measureReal_def, this, ENNReal.toReal_mul]
        _ ≤ ∑ V : Finset α, P.real {ω | S ℓ ω = V} * (δ / 2 ^ (ℓ + 1)) :=
            sum_le_sum fun V _ ↦ mul_le_mul_of_nonneg_left (hB V) measureReal_nonneg
        _ = δ / 2 ^ (ℓ + 1) := by
            rw [← sum_mul]
            have := sum_measureReal_preimage_singleton (μ := P) (univ : Finset (Finset α))
              (f := S ℓ) (fun U _ ↦ hFle ℓ _ (hSeq ℓ U))
            simp only [coe_univ, Set.preimage_univ, probReal_univ] at this
            rw [show (∑ V : Finset α, P.real {ω | S ℓ ω = V}) = 1 from this, one_mul]
    let good := {ω | ∀ a ∈ S (Nat.log 2 (Fintype.card α)) ω, ∀ b, μ b - ε ≤ μ a}
    have hbad : goodᶜ ⊆ ⋃ ℓ ∈ range (Nat.log 2 (Fintype.card α)),
        {ω | ∃ a ∈ S ℓ ω, ∀ b ∈ S (ℓ + 1) ω, μ b < μ a - ε / 4 * (3 / 4) ^ ℓ} := by
      intro ω hω
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨a, ha, b, hab⟩ := hω
      obtain ⟨c, hc⟩ := medianElimination_log_eq_singleton ε δ (fun ℓ b i ↦ X ℓ b i ω)
      have hall : ∀ a' ∈ medianElimination ε δ (fun ℓ b i ↦ X ℓ b i ω)
          (Nat.log 2 (Fintype.card α)), μ a' < μ b - ε := by
        intro a' ha'
        have ha2 : a ∈ medianElimination ε δ (fun ℓ b i ↦ X ℓ b i ω)
            (Nat.log 2 (Fintype.card α)) := ha
        rw [hc, mem_singleton] at ha' ha2
        rw [ha', ← ha2]
        linarith
      obtain ⟨ℓ, hℓ, a', ha', h⟩ := exists_round_of_bad δ hε.le _ μ _ hall
      exact Set.mem_biUnion (mem_range.2 hℓ) ⟨a', ha', h⟩
    have hsum : ∀ n : ℕ, ∑ ℓ ∈ range n, δ / 2 ^ (ℓ + 1) = δ - δ / 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        field_simp
        ring
    have h1 : P.real goodᶜ ≤ δ := by
      refine (measureReal_mono hbad (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun ℓ _ ↦ hround ℓ).trans ?_))
      rw [hsum]
      have : 0 ≤ δ / 2 ^ Nat.log 2 (Fintype.card α) := by positivity
      linarith
    have h2 : 1 ≤ P.real good + P.real goodᶜ := by
      have := measureReal_union_le (μ := P) good goodᶜ
      rwa [Set.union_compl_self, probReal_univ] at this
    change 1 - δ ≤ P.real good
    linarith
  · intro hδ1 x
    have hlog6 : 0 ≤ Real.log (6 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hterm : ∀ ℓ ∈ range (Nat.log 2 (Fintype.card α)),
        (((medianElimination ε δ x ℓ).card *
          ⌈2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1)))⌉₊ : ℕ) : ℝ) ≤
        Fintype.card α * (1 / 2) ^ ℓ + 32 * Fintype.card α / ε ^ 2 *
          (Real.log (6 / δ) * (8 / 9) ^ ℓ + Real.log 2 * (ℓ * (8 / 9) ^ ℓ)) := by
      intro ℓ hℓ
      rw [card_medianElimination ε δ x (le_of_lt (mem_range.1 hℓ))]
      have hlog : Real.log (3 / (δ / 2 ^ (ℓ + 1))) = Real.log (6 / δ) + ℓ * Real.log 2 := by
        rw [show 3 / (δ / 2 ^ (ℓ + 1)) = 6 / δ * 2 ^ ℓ by field_simp; ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hA0 : 0 ≤ 2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1))) := by
        rw [hlog]
        positivity
      have hceil := Nat.ceil_lt_add_one hA0
      have hdiv : ((Fintype.card α / 2 ^ ℓ : ℕ) : ℝ) ≤ Fintype.card α * (1 / 2) ^ ℓ := by
        calc ((Fintype.card α / 2 ^ ℓ : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) :=
              Nat.cast_div_le
          _ = Fintype.card α * (1 / 2) ^ ℓ := by
              push_cast
              rw [one_div_pow]
              ring
      have h89 : ((8 : ℝ) / 9) ^ ℓ = (1 / 2) ^ ℓ / ((3 / 4) ^ ℓ) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, ← div_pow]
        norm_num
      have hu : ((3 : ℝ) / 4) ^ ℓ ≠ 0 := by positivity
      have hident : (Fintype.card α : ℝ) * (1 / 2) ^ ℓ *
          (2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1)))) =
          32 * Fintype.card α / ε ^ 2 *
            (Real.log (6 / δ) * (8 / 9) ^ ℓ + Real.log 2 * (ℓ * (8 / 9) ^ ℓ)) := by
        rw [hlog, h89]
        field_simp
        ring
      push_cast
      calc ((Fintype.card α / 2 ^ ℓ : ℕ) : ℝ) *
            (⌈2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1)))⌉₊ : ℝ)
          ≤ Fintype.card α * (1 / 2) ^ ℓ *
            (2 / (ε / 4 * (3 / 4) ^ ℓ) ^ 2 * Real.log (3 / (δ / 2 ^ (ℓ + 1))) + 1) :=
            mul_le_mul hdiv hceil.le (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [mul_add, hident]; ring
    have hg2 := sum_geometric_two_le (Nat.log 2 (Fintype.card α))
    have hg9 : ∑ ℓ ∈ range (Nat.log 2 (Fintype.card α)), ((8 : ℝ) / 9) ^ ℓ ≤ 9 := by
      have := sum_le_hasSum (range (Nat.log 2 (Fintype.card α))) (fun i _ ↦ by positivity)
        (hasSum_geometric_of_lt_one (r := (8 : ℝ) / 9) (by norm_num) (by norm_num))
      norm_num at this ⊢
      linarith
    have hg72 : ∑ ℓ ∈ range (Nat.log 2 (Fintype.card α)), (ℓ : ℝ) * ((8 : ℝ) / 9) ^ ℓ ≤ 72 := by
      have := sum_le_hasSum (range (Nat.log 2 (Fintype.card α))) (fun i _ ↦ by positivity)
        (hasSum_coe_mul_geometric_of_norm_lt_one (r := (8 : ℝ) / 9)
          (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num))
      norm_num at this ⊢
      linarith
    have hK : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ 32 * Fintype.card α / ε ^ 2 := by positivity
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [Nat.cast_sum]
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left hg2 hK
    have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg9 hlog6)
      (mul_le_mul_of_nonneg_left hg72 hlog2)) hc
    linarith

end Cslib.MachineLearning.Bandit
