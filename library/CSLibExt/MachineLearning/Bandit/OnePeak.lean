/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Analysis
public import Mathlib.Data.Nat.Log

/-!
# Finding the best arm when the means have one peak

The arms are ordered, for instance doses, prices, sampling temperatures or lengths of reasoning, and
the mean reward rises up to a best arm and then falls. To find the best arm one does not need to try
them all: comparing two neighbours tells on which side the peak is.

Let the arms $0, \dots, K - 1$, with $K \ge 1$, have means that rise to an arm $p$ and then fall, by
at least $\Delta > 0$ between neighbours. Flat stretches, where neighbours have equal means, are not
covered. The bisection keeps an interval $[a, b]$ of arms, starting with $[0, K - 1]$. At each step,
if $a < b$, let $m = \lfloor (a + b)/2 \rfloor$, compare the arms $m$ and $m + 1$, and continue with
$[m + 1, b]$ when the arm $m + 1$ wins the comparison and with $[a, m]$ otherwise, ties included; if
$a = b$ the interval stays. After $\lceil \log_2 K \rceil$ steps it returns the left end $a$.

* **Without noise.** The arm $p$ is the only best arm, ahead of every other by at least $\Delta$,
  and bisection with the true means returns it after at most $\lceil \log_2 K \rceil$ comparisons.
* **With noise.** With $s \ge 1$ independent samples in $[0, 1]$ of each of the two arms at every
  comparison, bisection returns $p$ except with probability at most
  $\lceil \log_2 K \rceil e^{-s\Delta^2}$, and by its definition it reads at most
  $2s\lceil \log_2 K\rceil$ samples (not formalized).
* **Number of samples.** For $\delta > 0$, $s \ge \log(\lceil \log_2 K \rceil/\delta)/\Delta^2$
  (and $s \ge 1$) gives an error probability at most $\delta$. For fixed $\Delta$ and $\delta$ this
  is of the order of $\log K$ samples, up to a factor $\log \log K$, where a method that samples
  every arm needs at least $K$ samples (not formalized).
* **The shape is needed.** With two peaks, bisection can return a bad arm even without noise.

## Main statements

* `bisect_meanRight`: without noise.
* `measureReal_bisect_sampleRight_ne_le`: with noise.
* `measureReal_bisect_sampleRight_ne_le_of_le`: number of samples.
* `bisect_meanRight_two_peaks`: the shape is needed.

## Proof

The width $b - a$ of the interval at least halves at each step, so the interval is a single arm
after $\lceil \log_2 K \rceil$ steps; with the true means, the peak stays in the interval. With
samples, the run follows the run with the true means unless one of the at most
$\lceil \log_2 K \rceil$ comparisons made along that run, which are fixed in advance, goes the wrong
way; each of these compares two arms whose means differ by at least $\Delta$, with fresh samples,
and goes the wrong way with probability at most $e^{-s\Delta^2}$.

## References

* J. Y. Yu and S. Mannor, *Unimodal bandits*, International Conference on Machine Learning (ICML)
  2011 (not read; unverified).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit.OnePeak

-- One step of the bisection on the interval `[a, b]`: when `a < b`, with the midpoint
-- `m = ⌊(a + b) / 2⌋`, go to `[m + 1, b]` if `goRight m` holds and to `[a, m]` otherwise.
@[nolint docBlame]
def bisectStep (goRight : ℕ → Bool) (I : ℕ × ℕ) : ℕ × ℕ :=
  if I.1 < I.2 then
    (if goRight ((I.1 + I.2) / 2) then ((I.1 + I.2) / 2 + 1, I.2) else (I.1, (I.1 + I.2) / 2))
  else I

-- The interval after `t` steps of the bisection, started at `[0, K - 1]`, the step `t` using the
-- rule `goRight t`.
@[nolint docBlame]
def bisect (K : ℕ) (goRight : ℕ → ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0, K - 1)
  | t + 1 => bisectStep (goRight t) (bisect K goRight t)

variable {K : ℕ} [NeZero K]

-- The rule with the true means: go right when the mean of `m + 1` is larger than that of `m`.
@[nolint docBlame]
noncomputable def meanRight (μ : Fin K → ℝ) : ℕ → ℕ → Bool :=
  fun _ m ↦ decide (μ (Fin.ofNat K m) < μ (Fin.ofNat K (m + 1)))

-- The rule with samples: at step `t`, compare the averages of the samples `t s, …, t s + s - 1`
-- of the arms `m` and `m + 1` in the stacks `X`, and go right when the second is larger.
@[nolint docBlame]
noncomputable def sampleRight (X : ℕ → Fin K → ℝ) (s : ℕ) : ℕ → ℕ → Bool :=
  fun t m ↦ decide (UCB.empMean (fun u ↦ X (t * s + u) (Fin.ofNat K m)) s <
    UCB.empMean (fun u ↦ X (t * s + u) (Fin.ofNat K (m + 1))) s)

-- The means rise by at least `Δ` up to the arm `p` and fall by at least `Δ` after it.
@[nolint docBlame]
def HasPeak (μ : Fin K → ℝ) (p : Fin K) (Δ : ℝ) : Prop :=
  ∀ i : ℕ, i + 1 < K → ((i < p → μ (Fin.ofNat K i) + Δ ≤ μ (Fin.ofNat K (i + 1))) ∧
    (p ≤ i → μ (Fin.ofNat K (i + 1)) + Δ ≤ μ (Fin.ofNat K i)))

/-! ### The length of the interval -/

omit [NeZero K] in
-- The width `b - a` of the interval at least halves at each step, and the interval stays ordered.
private theorem bisectStep_width (goRight : ℕ → Bool) (I : ℕ × ℕ) (hI : I.1 ≤ I.2) :
    (bisectStep goRight I).1 ≤ (bisectStep goRight I).2 ∧
      (bisectStep goRight I).2 - (bisectStep goRight I).1 ≤ (I.2 - I.1) / 2 := by
  unfold bisectStep
  split_ifs with h1 h2
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega

omit [NeZero K] in
-- After `t` steps the width is at most `(K - 1) / 2 ^ t`.
private theorem bisect_width (goRight : ℕ → ℕ → Bool) (t : ℕ) :
    (bisect K goRight t).1 ≤ (bisect K goRight t).2 ∧
      (bisect K goRight t).2 - (bisect K goRight t).1 ≤ (K - 1) / 2 ^ t := by
  induction t with
  | zero => simp [bisect]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := bisectStep_width (goRight t) _ ih.1
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ih.2

omit [NeZero K] in
-- After `⌈log₂ K⌉` steps the interval is a single arm.
private theorem bisect_clog_fst_eq_snd (goRight : ℕ → ℕ → Bool) :
    (bisect K goRight (Nat.clog 2 K)).1 = (bisect K goRight (Nat.clog 2 K)).2 := by
  obtain ⟨h1, h2⟩ := bisect_width (K := K) goRight (Nat.clog 2 K)
  have hK : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by norm_num) K
  have hp : 0 < 2 ^ Nat.clog 2 K := by positivity
  have h0 : (K - 1) / 2 ^ Nat.clog 2 K = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-! ### The run with the true means -/

omit [NeZero K] in
-- A rule that goes right exactly when the midpoint is left of `p` keeps `p` in the interval.
private theorem bisect_mem (goRight : ℕ → ℕ → Bool) {p : ℕ} (hp : p < K)
    (hgo : ∀ t m, m + 1 < K → (goRight t m = true ↔ m < p)) (t : ℕ) :
    (bisect K goRight t).1 ≤ p ∧ p ≤ (bisect K goRight t).2 ∧ (bisect K goRight t).2 ≤ K - 1 := by
  induction t with
  | zero => simp only [bisect]; omega
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [bisect, bisectStep]
    split_ifs with hab hgr
    · have := (hgo t _ (by omega)).1 hgr
      simp only
      omega
    · have : ¬ ((bisect K goRight t).1 + (bisect K goRight t).2) / 2 < p := fun h ↦
        hgr ((hgo t _ (by omega)).2 h)
      simp only
      omega
    · exact ⟨h1, h2, h3⟩

-- The cast of an arm number below `K` is that arm.
private theorem val_ofNat_of_lt {m : ℕ} (hm : m < K) : (Fin.ofNat K m : ℕ) = m := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hm]

-- With a peak, the comparison of the true means of `m` and `m + 1` goes right exactly when `m`
-- is left of the peak.
private theorem meanRight_iff {μ : Fin K → ℝ} {p : Fin K} {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : HasPeak μ p Δ) (t : ℕ) {m : ℕ} (hm : m + 1 < K) :
    meanRight μ t m = true ↔ m < p := by
  simp only [meanRight, decide_eq_true_eq]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    linarith [(hμ m hm).2 hle]
  · intro h
    linarith [(hμ m hm).1 h]

-- The cast of the number of an arm is that arm.
private theorem ofNat_val (i : Fin K) : Fin.ofNat K (i : ℕ) = i :=
  Fin.ext (val_ofNat_of_lt i.isLt)

-- With a peak, every arm left of the peak has a mean at most that of the peak.
private theorem le_peak_of_le {μ : Fin K → ℝ} {p : Fin K} {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : HasPeak μ p Δ) : ∀ d j : ℕ, j + d = p → μ (Fin.ofNat K j) ≤ μ p := by
  intro d
  induction d with
  | zero =>
    intro j hj
    rw [add_zero] at hj
    rw [hj, ofNat_val]
  | succ d ih =>
    intro j hj
    have h1 := (hμ j (by have := p.isLt; omega)).1 (by omega)
    have h2 := ih (j + 1) (by omega)
    linarith

-- With a peak, every arm right of the peak has a mean at most that of the peak.
private theorem le_peak_of_ge {μ : Fin K → ℝ} {p : Fin K} {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : HasPeak μ p Δ) : ∀ d j : ℕ, j = p + d → j < K → μ (Fin.ofNat K j) ≤ μ p := by
  intro d
  induction d with
  | zero =>
    intro j hj _
    rw [add_zero] at hj
    rw [hj, ofNat_val]
  | succ d ih =>
    intro j hj hjK
    have h1 := (hμ (p + d) (by omega)).2 (by omega)
    have h2 := ih (p + d) rfl (by omega)
    rw [show p + d + 1 = j by omega] at h1
    linarith

omit [NeZero K] in
-- A step only reads the rule at the midpoint, and only when the interval has two arms or more.
private theorem bisectStep_congr {f f' : ℕ → Bool} {I : ℕ × ℕ}
    (h : I.1 < I.2 → f' ((I.1 + I.2) / 2) = f ((I.1 + I.2) / 2)) :
    bisectStep f' I = bisectStep f I := by
  unfold bisectStep
  split_ifs with h1 <;> simp_all

omit [NeZero K] in
-- Two rules that agree at the midpoints of the run of the first one give the same run.
private theorem bisect_congr (g g' : ℕ → ℕ → Bool) (T : ℕ)
    (h : ∀ t < T, (bisect K g t).1 < (bisect K g t).2 →
      g' t (((bisect K g t).1 + (bisect K g t).2) / 2) =
        g t (((bisect K g t).1 + (bisect K g t).2) / 2)) :
    ∀ t ≤ T, bisect K g' t = bisect K g t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    simp only [bisect]
    rw [ih (by omega)]
    exact bisectStep_congr (h t (by omega))

/-! ### The theorems -/

/-- **When the means of $K$ arms rise to one peak and then fall, by at least $\Delta > 0$ between
neighbours, the peak is the only best arm, and bisection on comparisons of neighbours returns it
after at most $\lceil \log_2 K \rceil$ comparisons of the true means.** Let $\Delta > 0$ and let the
arms $0, \dots, K - 1$, with $K \ge 1$, have means $\mu_0, \dots, \mu_{K-1}$ that rise to an arm $p$
and then fall, by at least $\Delta > 0$ between neighbours: $\mu_{i+1} \ge \mu_i + \Delta$ for
$i < p$ and $\mu_{i+1} \le \mu_i - \Delta$ for $p \le i$, whenever $i + 1 < K$. The bisection keeps
an interval $[a, b]$ of arms, starting with $[0, K - 1]$. At each step, if $a < b$, let
$m = \lfloor (a + b)/2 \rfloor$, compare the arms $m$ and $m + 1$, and continue with $[m + 1, b]$
when the arm $m + 1$ wins the comparison and with $[a, m]$ otherwise, ties included; if $a = b$ the
interval stays. After $\lceil \log_2 K \rceil$ steps it returns the left end $a$. With the true
means, the arm $m + 1$ wins when $\mu_{m+1} > \mu_m$. Then:

1. $\mu_i + \Delta \le \mu_p$ for every arm $i \ne p$;
2. after $\lceil \log_2 K \rceil$ steps the interval is $[p, p]$, so bisection returns $p$ after at
   most $\lceil \log_2 K \rceil$ comparisons.

Source: derived here. Background: J. Y. Yu and S. Mannor, *Unimodal bandits*, International
Conference on Machine Learning (ICML) 2011 (not read; unverified). -/
theorem bisect_meanRight (μ : Fin K → ℝ) (p : Fin K) {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : HasPeak μ p Δ) :
    (∀ i : Fin K, i ≠ p → μ i + Δ ≤ μ p) ∧
      bisect K (meanRight μ) (Nat.clog 2 K) = ((p : ℕ), (p : ℕ)) := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
    · have h1 := (hμ i (by omega)).1 h
      have h2 := le_peak_of_le hΔ hμ ((p : ℕ) - (i + 1)) (i + 1) (by omega)
      rw [ofNat_val] at h1
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = j + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have h1 := (hμ j (by omega)).2 (by omega)
      have h2 := le_peak_of_ge hΔ hμ (j - p) j (by omega) (by omega)
      rw [← hj, ofNat_val] at h1
      linarith
  · obtain ⟨h1, h2, -⟩ := bisect_mem (K := K) (meanRight μ) p.isLt
      (fun t m hm ↦ meanRight_iff hΔ hμ t hm) (Nat.clog 2 K)
    have h3 := bisect_clog_fst_eq_snd (K := K) (meanRight μ)
    ext <;> simp only <;> omega

/-- **For means that rise to one peak and then fall, by at least $\Delta > 0$ between neighbours,
bisection with $s \ge 1$ fresh samples in $[0, 1]$ of each arm compared returns the best arm except
with probability at most $\lceil \log_2 K \rceil e^{-s\Delta^2}$.** Let $\Delta > 0$ and let the
arms $0, \dots, K - 1$, with $K \ge 1$, have means $\mu_0, \dots, \mu_{K-1}$ that rise to an arm
$p$ and then fall, by at least $\Delta > 0$ between neighbours: $\mu_{i+1} \ge \mu_i + \Delta$ for
$i < p$ and $\mu_{i+1} \le \mu_i - \Delta$ for $p \le i$, whenever $i + 1 < K$. The bisection keeps
an interval $[a, b]$ of arms, starting with $[0, K - 1]$. At each step, if $a < b$, let
$m = \lfloor (a + b)/2 \rfloor$, compare the arms $m$ and $m + 1$, and continue with $[m + 1, b]$
when the arm $m + 1$ wins the comparison and with $[a, m]$ otherwise, ties included; if $a = b$ the
interval stays. After $\lceil \log_2 K \rceil$ steps it returns the left end $a$. At the step $t$,
counted from $0$, the comparison reads, for each of the two arms, its samples numbered
$ts, \dots, ts + s - 1$, and the arm $m + 1$ wins when the average of its $s$ samples is strictly
larger than that of the arm $m$. Every arm has a reward law on $[0, 1]$ with mean $\mu_i$, and all
the samples are independent, those of an arm following its law. Then, for every $s \ge 1$, the
probability that bisection does not return $p$ is at most $\lceil \log_2 K \rceil e^{-s\Delta^2}$.

Source: derived here. Background: J. Y. Yu and S. Mannor, *Unimodal bandits*, International
Conference on Machine Learning (ICML) 2011 (not read; unverified). -/
theorem measureReal_bisect_sampleRight_ne_le (ν : StochasticBandit K)
    (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1) (p : Fin K) {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : HasPeak ν.mean p Δ) {s : ℕ} (hs : 0 < s) :
    (UCB.stackLaw ν).real {X | (bisect K (sampleRight X s) (Nat.clog 2 K)).1 ≠ p} ≤
      Nat.clog 2 K * Real.exp (-(s : ℝ) * Δ ^ 2) := by
  set T := Nat.clog 2 K with hT
  set I : ℕ → ℕ × ℕ := fun t ↦ bisect K (meanRight ν.mean) t with hI
  -- the comparison of step `t` on the run with the true means is wrong
  set E : ℕ → Set (ℕ → Fin K → ℝ) := fun t ↦ {X | (I t).1 < (I t).2 ∧
    sampleRight X s t (((I t).1 + (I t).2) / 2) ≠ meanRight ν.mean t (((I t).1 + (I t).2) / 2)}
    with hE
  have hsub : {X | (bisect K (sampleRight X s) T).1 ≠ p} ⊆ ⋃ t ∈ range T, E t := by
    intro X hX
    by_contra hn
    simp only [Set.mem_iUnion, mem_range, hE, Set.mem_ofPred_eq, not_exists, not_and] at hn
    have hc := bisect_congr (K := K) (meanRight ν.mean) (sampleRight X s) T
      (fun t ht hlt ↦ by
        by_contra hne
        exact hn t ht hlt hne) T le_rfl
    simp only [Set.mem_ofPred_eq] at hX
    rw [hc, (bisect_meanRight ν.mean p hΔ hμ).2] at hX
    exact hX rfl
  have hbound : ∀ t, (UCB.stackLaw ν).real (E t) ≤ Real.exp (-(s : ℝ) * Δ ^ 2) := by
    intro t
    by_cases hlt : (I t).1 < (I t).2
    · set m := ((I t).1 + (I t).2) / 2 with hm_def
      have hmK : m + 1 < K := by
        have h3 : (I t).2 ≤ K - 1 := (bisect_mem (K := K) (meanRight ν.mean) p.isLt
          (fun t m hm ↦ meanRight_iff hΔ hμ t hm) t).2.2
        have := NeZero.pos K
        omega
      have hval : (Fin.ofNat K m : ℕ) ≠ Fin.ofNat K (m + 1) := by
        rw [val_ofNat_of_lt (by omega), val_ofNat_of_lt hmK]
        omega
      have hexp : ∀ d : ℝ, Δ ≤ d → Real.exp (-(s : ℝ) * d ^ 2) ≤ Real.exp (-(s : ℝ) * Δ ^ 2) := by
        intro d hd
        apply Real.exp_le_exp.2
        have : Δ ^ 2 ≤ d ^ 2 := by nlinarith
        have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        nlinarith
      by_cases hp : m < p
      · have htrue := (meanRight_iff hΔ hμ t hmK).2 hp
        have hsubset : E t ⊆ {X | UCB.empMean (fun u ↦ X (t * s + u) (Fin.ofNat K (m + 1))) s ≤
            UCB.empMean (fun u ↦ X (t * s + u) (Fin.ofNat K m)) s} := by
          intro X hX
          obtain ⟨-, hX⟩ := hX
          rw [← hm_def, htrue] at hX
          simp only [sampleRight, ne_eq, decide_eq_true_eq] at hX
          exact not_lt.1 hX
        refine (measureReal_mono hsubset (measure_ne_top _ _)).trans ?_
        have hd := (hμ m hmK).1 hp
        refine (SequentialHalving.measureReal_batchComparison_le hν (Fin.ne_of_val_ne hval)
          (by linarith) (t * s) s hs).trans (hexp _ (by linarith))
      · have hfalse : meanRight ν.mean t m = false := by
          rw [← Bool.not_eq_true, meanRight_iff hΔ hμ t hmK]
          exact hp
        have hsubset : E t ⊆ {X | UCB.empMean (fun u ↦ X (t * s + u) (Fin.ofNat K m)) s ≤
            UCB.empMean (fun u ↦ X (t * s + u) (Fin.ofNat K (m + 1))) s} := by
          intro X hX
          obtain ⟨-, hX⟩ := hX
          rw [← hm_def, hfalse] at hX
          simp only [sampleRight, ne_eq, decide_eq_false_iff_not, not_not] at hX
          exact hX.le
        refine (measureReal_mono hsubset (measure_ne_top _ _)).trans ?_
        have hd := (hμ m hmK).2 (by omega)
        refine (SequentialHalving.measureReal_batchComparison_le hν (Fin.ne_of_val_ne hval.symm)
          (by linarith) (t * s) s hs).trans (hexp _ (by linarith))
    · have : E t = ∅ := by
        ext X
        simp only [hE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h ↦ absurd h hlt
      rw [this, measureReal_empty]
      positivity
  calc (UCB.stackLaw ν).real {X | (bisect K (sampleRight X s) T).1 ≠ p}
      ≤ (UCB.stackLaw ν).real (⋃ t ∈ range T, E t) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ t ∈ range T, (UCB.stackLaw ν).real (E t) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ range T, Real.exp (-(s : ℝ) * Δ ^ 2) := Finset.sum_le_sum fun t _ ↦ hbound t
    _ = T * Real.exp (-(s : ℝ) * Δ ^ 2) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **For means that rise to one peak and then fall, by at least $\Delta > 0$ between neighbours,
and $\delta > 0$, bisection with at least $\log(\lceil \log_2 K \rceil/\delta)/\Delta^2$ fresh
samples in $[0, 1]$ (and at least one) of each arm compared returns the best arm except with
probability at most $\delta$.** Let $\Delta > 0$ and let the arms $0, \dots, K - 1$, with
$K \ge 1$, have means $\mu_0, \dots, \mu_{K-1}$ that rise to an arm $p$ and then fall, by at least
$\Delta > 0$ between neighbours: $\mu_{i+1} \ge \mu_i + \Delta$ for $i < p$ and
$\mu_{i+1} \le \mu_i - \Delta$ for $p \le i$, whenever $i + 1 < K$. The bisection keeps an interval
$[a, b]$ of arms, starting with $[0, K - 1]$. At each step, if $a < b$, let
$m = \lfloor (a + b)/2 \rfloor$, compare the arms $m$ and $m + 1$, and continue with $[m + 1, b]$
when the arm $m + 1$ wins the comparison and with $[a, m]$ otherwise, ties included; if $a = b$ the
interval stays. After $\lceil \log_2 K \rceil$ steps it returns the left end $a$. At the step $t$,
counted from $0$, the comparison reads, for each of the two arms, its samples numbered
$ts, \dots, ts + s - 1$, and the arm $m + 1$ wins when the average of its $s$ samples is strictly
larger than that of the arm $m$. Every arm has a reward law on $[0, 1]$ with mean $\mu_i$, and all
the samples are independent, those of an arm following its law. Let $\delta > 0$ and $s \ge 1$ with
$s \ge \log(\lceil \log_2 K \rceil/\delta)/\Delta^2$. Then the probability that bisection does not
return $p$ is at most $\delta$.

Source: derived here. Background: J. Y. Yu and S. Mannor, *Unimodal bandits*, International
Conference on Machine Learning (ICML) 2011 (not read; unverified). -/
theorem measureReal_bisect_sampleRight_ne_le_of_le (ν : StochasticBandit K)
    (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1) (p : Fin K) {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : HasPeak ν.mean p Δ) {s : ℕ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ)
    (hsδ : Real.log (Nat.clog 2 K / δ) / Δ ^ 2 ≤ s) :
    (UCB.stackLaw ν).real {X | (bisect K (sampleRight X s) (Nat.clog 2 K)).1 ≠ p} ≤ δ := by
  refine (measureReal_bisect_sampleRight_ne_le ν hν p hΔ hμ hs).trans ?_
  rcases Nat.eq_zero_or_pos (Nat.clog 2 K) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]
    exact hδ.le
  · have hT : (0 : ℝ) < Nat.clog 2 K := by exact_mod_cast hpos
    have hΔ2 : 0 < Δ ^ 2 := by positivity
    have hlog : Real.log (Nat.clog 2 K / δ) ≤ s * Δ ^ 2 := by
      rwa [div_le_iff₀ hΔ2] at hsδ
    have hle : (Nat.clog 2 K : ℝ) / δ ≤ Real.exp (s * Δ ^ 2) :=
      (Real.log_le_iff_le_exp (by positivity)).1 hlog
    rw [div_le_iff₀ hδ] at hle
    have hexp : Real.exp (-(s : ℝ) * Δ ^ 2) = (Real.exp (s * Δ ^ 2))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    rw [hexp, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith

/-- **With two peaks bisection can return a bad arm even without noise: for the means $1, 0, 1/2$ it
returns the third.** Let three arms $0, 1, 2$ have means $\mu_0 = 1$, $\mu_1 = 0$ and $\mu_2 = 1/2$.
The bisection keeps an interval $[a, b]$ of arms, starting with $[0, K - 1]$. At each step, if
$a < b$, let $m = \lfloor (a + b)/2 \rfloor$, compare the arms $m$ and $m + 1$, and continue with
$[m + 1, b]$ when the arm $m + 1$ wins the comparison and with $[a, m]$ otherwise, ties included; if
$a = b$ the interval stays. After $\lceil \log_2 K \rceil$ steps it returns the left end $a$. With
the true means, the arm $m + 1$ wins when $\mu_{m+1} > \mu_m$. Then:

1. after $\lceil \log_2 3 \rceil = 2$ steps the interval is $[2, 2]$, so bisection returns the arm
   $2$;
2. $\mu_2 < \mu_0$.

Source: derived here. Background: J. Y. Yu and S. Mannor, *Unimodal bandits*, International
Conference on Machine Learning (ICML) 2011 (not read; unverified). -/
theorem bisect_meanRight_two_peaks :
    bisect 3 (meanRight (![1, 0, 1 / 2] : Fin 3 → ℝ)) (Nat.clog 2 3) = (2, 2) ∧
      (![1, 0, 1 / 2] : Fin 3 → ℝ) 2 < (![1, 0, 1 / 2] : Fin 3 → ℝ) 0 := by
  have hc : Nat.clog 2 3 = 2 := by decide
  have hg : meanRight (![1, 0, 1 / 2] : Fin 3 → ℝ) 0 1 = true := by
    have e1 : Fin.ofNat 3 1 = (1 : Fin 3) := rfl
    have e2 : Fin.ofNat 3 (1 + 1) = (2 : Fin 3) := rfl
    simp only [meanRight, e1, e2, decide_eq_true_eq]
    norm_num
  refine ⟨?_, by norm_num⟩
  rw [hc]
  simp only [bisect, bisectStep]
  norm_num [hg]

end Cslib.MachineLearning.Bandit.OnePeak
