/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import MathlibExt.InformationTheory.DonskerVaradhan

/-!
# Positive relative-entropy budgets and heavy-tailed rewards

Let `P` be a probability measure and `U` a measurable real function, with no integrability assumed.
`klBudget_heavyTail_iff`: the expectation of `U` is unbounded above over every ball `{Q | KL(Q ‖ P)
≤ ε}`, `ε > 0`, exactly when it is unbounded above over one of them, exactly when `∫ exp (s U) dP =
∞` for every `s > 0`; and if `∫ exp (s U) dP < ∞` for some `s > 0`, then `∫ U dQ ≤ (ε + log ∫ exp (s
U) dP) / s` on every ball of radius `ε ≥ 0`. Expectations under `Q` are taken for measures `Q` under
which `U` is integrable.

The bound is the Donsker–Varadhan inequality
(`DonskerVaradhan.integral_sub_log_integral_exp_le_integral_llr`). For the converse, if every
exponential moment of positive order is infinite, then for each `s > 0` the tails satisfy `P(U > n)
≥ exp (-2 s n)` for arbitrarily large `n` (`exists_tail_ge`). The measure `Q` has density `(1 - δ) /
P(B)` on a set `B = {|U| ≤ m}` of probability close to `1`, `δ / P(C)` on a set `C = {n < U, |U| ≤
R}` and `0` elsewhere, with `δ = K / n` for a constant `K > 0` that depends on the bound to be
exceeded and on `m`. Its relative entropy is `(1 - δ) log ((1 - δ) / P(B)) + δ log (δ / P(C))`, and
`U` is bounded on `B ∪ C`.

## References

* T. Kwa, D. Thomas and A. Garriga-Alonso, *Catastrophic Goodhart: regularizing RLHF with KL
  divergence does not mitigate heavy-tailed reward misspecification*, Advances in Neural Information
  Processing Systems 37, 2024, Theorem 1 (not read; unverified).
* S. R. S. Varadhan, *Large Deviations*, lecture notes, New York University, Spring 2010, Section 3,
  Lemma 1.2 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Real Set InformationTheory
open scoped ENNReal NNReal

namespace MathlibExt.InformationTheory.KLBudgetHeavyTail

open MathlibExt.InformationTheory.DonskerVaradhan

variable {α : Type*} {mα : MeasurableSpace α}

/- If the exponential moment of order `s > 0` is infinite, then `P(U > n) ≥ exp (-(2 s n))` for
arbitrarily large natural numbers `n`: otherwise `exp (s U)` is bounded by `exp (s N)` plus a series
whose integral is bounded by a convergent geometric series. -/
private lemma exists_tail_ge (P : Measure α) [IsProbabilityMeasure P] {U : α → ℝ}
    (hU : Measurable U) {s : ℝ} (hs : 0 < s)
    (h : ∫⁻ x, ENNReal.ofReal (exp (s * U x)) ∂P = ∞) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ENNReal.ofReal (exp (-(2 * s * n))) ≤ P {x | (n : ℝ) < U x} := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  set r : ℝ≥0∞ := ENNReal.ofReal (exp (-s))
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
      ((exp_lt_exp.2 (neg_neg_of_pos hs)).trans_eq exp_zero)
  let A : ℕ → Set α := fun k ↦ {x | ((N + k : ℕ) : ℝ) < U x}
  have hA : ∀ k, MeasurableSet (A k) := fun k ↦ measurableSet_lt measurable_const hU
  let c : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (exp (s * (((N + k : ℕ) : ℝ) + 1)))
  have hpt : ∀ x, ENNReal.ofReal (exp (s * U x)) ≤
      ENNReal.ofReal (exp (s * N)) + ∑' k : ℕ, (A k).indicator (fun _ ↦ c k) x := by
    intro x
    by_cases hx : U x ≤ N
    · exact (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hs.le))).trans
        le_self_add
    rw [not_le] at hx
    have hUx0 : 0 ≤ U x := (Nat.cast_nonneg N).trans hx.le
    have hm1 : U x ≤ ⌈U x⌉₊ := Nat.le_ceil _
    have hm2 : (⌈U x⌉₊ : ℝ) < U x + 1 := Nat.ceil_lt_add_one hUx0
    have hNm : N < ⌈U x⌉₊ := by exact_mod_cast hx.trans_le hm1
    obtain ⟨k, hk⟩ : ∃ k, ⌈U x⌉₊ = N + k + 1 := ⟨⌈U x⌉₊ - N - 1, by omega⟩
    have hkm : ((N + k : ℕ) : ℝ) + 1 = ⌈U x⌉₊ := by rw [hk]; push_cast; ring
    have hxA : x ∈ A k := by
      change ((N + k : ℕ) : ℝ) < U x
      linarith
    refine le_trans ?_ ((le_tsum (fun k ↦ (A k).indicator (fun _ ↦ c k) x) k).trans le_add_self)
    rw [indicator_of_mem hxA]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    rw [hkm]
    exact mul_le_mul_of_nonneg_left hm1 hs.le
  have hterm : ∀ k, c k * P (A k) ≤ ENNReal.ofReal (exp s) * r ^ k := by
    intro k
    calc c k * P (A k) ≤ c k * ENNReal.ofReal (exp (-(2 * s * (N + k : ℕ)))) :=
          by gcongr; exact (hcon (N + k) (Nat.le_add_right N k)).le
      _ = ENNReal.ofReal (exp (s * (((N + k : ℕ) : ℝ) + 1)) * exp (-(2 * s * (N + k : ℕ)))) :=
          (ENNReal.ofReal_mul (exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (exp s * exp (-s) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← exp_nat_mul, ← exp_add, ← exp_add]
          refine exp_le_exp.2 ?_
          have hsN : 0 ≤ s * N := mul_nonneg hs.le (Nat.cast_nonneg N)
          push_cast
          nlinarith
      _ = ENNReal.ofReal (exp s) * r ^ k := by
          rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_pow (exp_pos _).le]
  have hle : ∫⁻ x, ENNReal.ofReal (exp (s * U x)) ∂P ≤
      ENNReal.ofReal (exp (s * N)) + ∑' k : ℕ, ENNReal.ofReal (exp s) * r ^ k := by
    calc ∫⁻ x, ENNReal.ofReal (exp (s * U x)) ∂P
        ≤ ∫⁻ x, (ENNReal.ofReal (exp (s * N)) + ∑' k : ℕ, (A k).indicator (fun _ ↦ c k) x) ∂P :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (exp (s * N)) + ∑' k : ℕ, c k * P (A k) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun k ↦ (measurable_const.indicator (hA k)).aemeasurable]
          congr 1
          exact tsum_congr fun k ↦ lintegral_indicator_const (hA k) _
      _ ≤ _ := add_le_add_right (tsum_le_tsum hterm) _
  have hfin : ENNReal.ofReal (exp (s * N)) + ∑' k : ℕ, ENNReal.ofReal (exp s) * r ^ k < ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr))⟩
  exact absurd h (hle.trans_lt hfin).ne

/- A set of measure above `r` keeps measure above `r` once `|U|` is bounded by a natural
number. -/
private lemma exists_lt_measure_inter_abs_le (P : Measure α) (U : α → ℝ) (S : Set α)
    {r : ℝ≥0∞} (hr : r < P S) : ∃ R : ℕ, r < P (S ∩ {x | |U x| ≤ R}) := by
  have hmono : Monotone fun R : ℕ ↦ S ∩ {x | |U x| ≤ (R : ℝ)} := fun i j hij x hx ↦
    ⟨hx.1, (show |U x| ≤ i from hx.2).trans (by exact_mod_cast hij)⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [← inter_iUnion, iUnion_eq_univ_iff.2 fun x ↦ ⟨⌈|U x|⌉₊, show |U x| ≤ _ from
    Nat.le_ceil _⟩, inter_univ] at ht
  exact (ht.eventually (lt_mem_nhds hr)).exists

/- For `0 ≤ t ≤ 1` and `p > 0`, `t log (t / p) ≤ -t log p`, since `t log t ≤ 0`. -/
private lemma mul_log_div_le {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 0 < p) :
    t * log (t / p) ≤ t * -log p := by
  rcases ht0.eq_or_lt with rfl | ht
  · simp
  rw [log_div ht.ne' hp.ne', mul_sub]
  linarith [mul_log_nonpos ht0 ht1]

/-- **A positive relative-entropy budget bounds the expectation of a measurable reward $U$ from
above exactly when $e^{sU}$ has a finite expectation for some $s > 0$.** Let $P$ be a probability
measure on a measurable space and let $U$ be a measurable real function. For a probability measure
$Q$ on the same space, let $\mathrm{KL}(Q \,\|\, P) \in [0, \infty]$ be the relative entropy of $Q$
with respect to $P$, in nats. Call a nonnegative real number $\varepsilon$ an unbounded budget for
$U$ if for every real $M$ there is a probability measure $Q$ with $\mathrm{KL}(Q \,\|\, P) \le
\varepsilon$, under which $U$ is integrable, with $\mathbb{E}_Q[U] \ge M$. Then:

1. the following are equivalent:
   (a) $\mathbb{E}_P[e^{sU}] = \infty$ for every $s > 0$, as the integral of a nonnegative function;
   (b) every $\varepsilon > 0$ is an unbounded budget for $U$;
   (c) some $\varepsilon > 0$ is an unbounded budget for $U$;
2. if $\mathbb{E}_P[e^{sU}] < \infty$ for some $s > 0$, then for every real $\varepsilon \ge 0$,
   every probability measure $Q$ with $\mathrm{KL}(Q \,\|\, P) \le \varepsilon$ under which $U$ is
   integrable satisfies $\mathbb{E}_Q[U] \le (\varepsilon + \log \mathbb{E}_P[e^{sU}]) / s$.

Source: that (a) implies (b), for a reward of finite mean with $\lim_{x \to \infty} e^{tx} P(U > x)
= \infty$ for every $t > 0$, is T. Kwa, D. Thomas and A. Garriga-Alonso, *Catastrophic Goodhart:
regularizing RLHF with KL divergence does not mitigate heavy-tailed reward misspecification*,
Advances in Neural Information Processing Systems 37, 2024, Theorem 1 (not read; unverified). Item 2
follows from the Donsker–Varadhan inequality: Varadhan, *Large Deviations*, NYU lecture notes, 2010,
Section 3, Lemma 1.2 (the inequality half of the variational formula) (not read; unverified).
Derived here: that (a) implies (b) without these two conditions, that (c) implies (a), and the
proofs. -/
theorem klBudget_heavyTail_iff (P : Measure α) [IsProbabilityMeasure P] {U : α → ℝ}
    (hU : Measurable U) :
    let heavy := ∀ s : ℝ, 0 < s → ∫⁻ x, ENNReal.ofReal (exp (s * U x)) ∂P = ∞
    let unbounded : ℝ → Prop := fun ε ↦ ∀ M : ℝ, ∃ Q : Measure α, IsProbabilityMeasure Q ∧
      klDiv Q P ≤ ENNReal.ofReal ε ∧ Integrable U Q ∧ M ≤ ∫ x, U x ∂Q
    (heavy ↔ ∀ ε : ℝ, 0 < ε → unbounded ε) ∧ (heavy ↔ ∃ ε : ℝ, 0 < ε ∧ unbounded ε) ∧
    ∀ s : ℝ, 0 < s → ∫⁻ x, ENNReal.ofReal (exp (s * U x)) ∂P ≠ ∞ → ∀ ε : ℝ, 0 ≤ ε →
      ∀ Q : Measure α, IsProbabilityMeasure Q → klDiv Q P ≤ ENNReal.ofReal ε →
        Integrable U Q → ∫ x, U x ∂Q ≤ (ε + log (∫ x, exp (s * U x) ∂P)) / s := by
  intro heavy unbounded
  -- The bound, from the Donsker–Varadhan inequality.
  have hbound : ∀ s : ℝ, 0 < s → ∫⁻ x, ENNReal.ofReal (exp (s * U x)) ∂P ≠ ∞ → ∀ ε : ℝ,
      0 ≤ ε → ∀ Q : Measure α, IsProbabilityMeasure Q → klDiv Q P ≤ ENNReal.ofReal ε →
        Integrable U Q → ∫ x, U x ∂Q ≤ (ε + log (∫ x, exp (s * U x) ∂P)) / s := by
    intro s hs hfin ε hε Q hQ hKL hUQ
    obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.1 (hKL.trans_lt ENNReal.ofReal_lt_top).ne
    have hexp : Integrable (fun x ↦ exp (s * U x)) P :=
      (lintegral_ofReal_ne_top_iff_integrable (hU.const_mul s).exp.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (exp_pos _).le)).1 hfin
    have hDV := integral_sub_log_integral_exp_le_integral_llr hQP hllr (hUQ.const_mul s) hexp
    rw [← toReal_klDiv_of_measure_eq hQP (by simp), integral_const_mul] at hDV
    have hle : (klDiv Q P).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε hKL
    rw [le_div_iff₀ hs]
    linarith
  -- From heavy tails to unbounded budgets.
  have h12 : heavy → ∀ ε : ℝ, 0 < ε → unbounded ε := by
    intro hh ε hε M
    have hint : ∀ {D : Set α} {L : ℝ}, MeasurableSet D → (∀ x ∈ D, |U x| ≤ L) →
        Integrable (D.indicator U) P := fun hD hL ↦ (integrable_indicator_iff hD).2
      (Measure.integrableOn_of_bounded (measure_ne_top _ _) hU.aestronglyMeasurable
        (ae_restrict_of_forall_mem hD fun x hx ↦ (Real.norm_eq_abs _).trans_le (hL x hx)))
    have habs : ∀ L : ℝ, MeasurableSet {x | |U x| ≤ L} :=
      fun L ↦ measurableSet_le (continuous_abs.measurable.comp hU) measurable_const
    -- `B = {|U| ≤ m}` with `P(B) > exp (-ε/4)`.
    obtain ⟨m, hm⟩ := exists_lt_measure_inter_abs_le P U univ
      (r := ENNReal.ofReal (exp (-(ε / 4)))) (by
        rw [measure_univ, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
          ((exp_lt_exp.2 (by linarith : -(ε / 4) < 0)).trans_eq exp_zero))
    set B := univ ∩ {x | |U x| ≤ (m : ℝ)}
    have hB : MeasurableSet B := MeasurableSet.univ.inter (habs m)
    set pB := P.real B
    have hpB : exp (-(ε / 4)) < pB :=
      (ENNReal.ofReal_lt_iff_lt_toReal (exp_pos _).le (measure_ne_top P B)).1 hm
    have hpB0 : 0 < pB := (exp_pos _).trans hpB
    have hlogB : -log pB ≤ ε / 4 := by
      linarith [log_exp (-(ε / 4)) ▸ log_le_log (exp_pos _) hpB.le]
    set K := |M| + m + 1
    have hK : 1 ≤ K := by linarith [abs_nonneg M, Nat.cast_nonneg (α := ℝ) m]
    set s := ε / (8 * K)
    have hs : 0 < s := div_pos hε (by linarith)
    obtain ⟨n, hnN, htail⟩ := exists_tail_ge P hU hs (hh s hs) (max m (max ⌈K⌉₊ ⌈4 * K / ε⌉₊))
    have hn2 : ⌈K⌉₊ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hnN)
    have hn3 : ⌈4 * K / ε⌉₊ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hnN)
    have hnm : (m : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hnN
    have hnK : K ≤ n := (Nat.le_ceil K).trans (by exact_mod_cast hn2)
    have hnε : 4 * K / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn3)
    have hn : (0 : ℝ) < n := by linarith
    -- `C = {n < U, |U| ≤ R}` with `P(C) > exp (-2 s n) / 2`, disjoint from `B`.
    obtain ⟨R, hR⟩ := exists_lt_measure_inter_abs_le P U {x | (n : ℝ) < U x}
      (r := ENNReal.ofReal (exp (-(2 * s * n)) / 2))
      (((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).2 (half_lt_self (exp_pos _))).trans_le htail)
    set C := {x | (n : ℝ) < U x} ∩ {x | |U x| ≤ (R : ℝ)}
    have hC : MeasurableSet C := (measurableSet_lt measurable_const hU).inter (habs R)
    set pC := P.real C
    have hpC : exp (-(2 * s * n)) / 2 < pC :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top P C)).1 hR
    have hpC0 : 0 < pC := (by positivity : (0 : ℝ) < exp (-(2 * s * n)) / 2).trans hpC
    have hlogC : -log pC ≤ 2 * s * n + log 2 := by
      have := log_le_log (by positivity) hpC.le
      rw [log_div (exp_pos _).ne' two_ne_zero, log_exp] at this
      linarith
    have hBC : ∀ x ∈ C, x ∉ B := fun x hxC hxB ↦ by
      linarith [show (n : ℝ) < U x from hxC.1, le_abs_self (U x), show |U x| ≤ m from hxB.2]
    -- `Q` has density `a = (1 - δ) / P(B)` on `B`, `b = δ / P(C)` on `C` and `0` elsewhere.
    set δ := K / n
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hn.le
    have hδ1 : δ ≤ 1 := (div_le_one hn).2 hnK
    have hδε : δ ≤ ε / 4 := by rw [div_le_iff₀ hε] at hnε; rw [div_le_iff₀ hn]; linarith
    set a := (1 - δ) / pB
    set b := δ / pC
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hδ1) hpB0.le
    have hb : 0 ≤ b := div_nonneg hδ0 hpC0.le
    -- A function of the three regions.
    have hcase : ∀ (f : ℝ → ℝ) (x : α), f (B.indicator (fun _ ↦ a) x + C.indicator (fun _ ↦ b) x) =
        f 0 + B.indicator (fun _ ↦ f a - f 0) x + C.indicator (fun _ ↦ f b - f 0) x := by
      intro f x
      by_cases hxC : x ∈ C
      · simp [indicator_of_mem hxC, indicator_of_notMem (hBC x hxC)]
      by_cases hxB : x ∈ B <;> simp [*]
    let g : α → ℝ := fun x ↦ B.indicator (fun _ ↦ a) x + C.indicator (fun _ ↦ b) x
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦
      add_nonneg (indicator_nonneg (fun _ _ ↦ ha) x) (indicator_nonneg (fun _ _ ↦ hb) x)
    have hgm : Measurable g := (measurable_const.indicator hB).add (measurable_const.indicator hC)
    have hgint : Integrable g P :=
      ((integrable_const a).indicator hB).add ((integrable_const b).indicator hC)
    let ρ : α → ℝ≥0 := fun x ↦ (g x).toNNReal
    have hρ : Measurable ρ := hgm.real_toNNReal
    have hρg : ∀ x, (ρ x : ℝ) = g x := fun x ↦ Real.coe_toNNReal _ (hg0 x)
    set Q := P.withDensity fun x ↦ (ρ x : ℝ≥0∞)
    have hQ : IsProbabilityMeasure Q := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      change ∫⁻ x, ENNReal.ofReal (g x) ∂P = 1
      rw [← ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hg0),
        integral_add ((integrable_const a).indicator hB) ((integrable_const b).indicator hC),
        integral_indicator_const _ hB, integral_indicator_const _ hC, smul_eq_mul, smul_eq_mul]
      change ENNReal.ofReal (pB * a + pC * b) = 1
      rw [show pB * a + pC * b = 1 by simp only [a, b]; field_simp; ring, ENNReal.ofReal_one]
    -- Its relative entropy is `(1 - δ) log a + δ log b ≤ ε`.
    let kf : α → ℝ := fun x ↦
      1 + B.indicator (fun _ ↦ klFun a - 1) x + C.indicator (fun _ ↦ klFun b - 1) x
    have hkf : ∀ x, klFun (g x) = kf x := fun x ↦ by simpa [klFun_zero] using hcase klFun x
    have hi1 : Integrable (fun x ↦ (1 : ℝ) + B.indicator (fun _ ↦ klFun a - 1) x) P :=
      (integrable_const _).add ((integrable_const _).indicator hB)
    have hkfint : Integrable kf P := hi1.add ((integrable_const _).indicator hC)
    have hkl : ∀ t p : ℝ, 0 < p → p * (klFun (t / p) - 1) = t * log (t / p) - t :=
      fun t p hp ↦ by rw [klFun_apply]; field_simp; ring
    have hla := mul_log_div_le (sub_nonneg.2 hδ1) (by linarith) hpB0
    have hlb := mul_log_div_le hδ0 hδ1 hpC0
    have hδs : δ * (2 * s * n) = ε / 4 := by simp only [δ, s]; field_simp; ring
    have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
    have hKL : klDiv Q P ≤ ENNReal.ofReal ε := by
      rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
      have hae : ∀ᵐ x ∂P, ENNReal.ofReal (klFun (Q.rnDeriv P x).toReal) =
          ENNReal.ofReal (kf x) := by
        filter_upwards [Measure.rnDeriv_withDensity P hρ.coe_nnreal_ennreal] with x hx
        rw [hx, ENNReal.coe_toReal, hρg, hkf]
      rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hkfint
        (ae_of_all _ fun x ↦ (hkf x) ▸ klFun_nonneg (hg0 x))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [kf]
      rw [integral_add hi1 ((integrable_const _).indicator hC),
        integral_add (integrable_const _) ((integrable_const _).indicator hB),
        integral_indicator_const _ hB, integral_indicator_const _ hC, integral_const,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul]
      change 1 + pB * (klFun a - 1) + pC * (klFun b - 1) ≤ ε
      rw [hkl _ _ hpB0, hkl _ _ hpC0]
      nlinarith [mul_le_mul_of_nonneg_left hlogB (sub_nonneg.2 hδ1),
        mul_le_mul_of_nonneg_left hlogC hδ0]
    -- `U` is integrable under `Q`, with expectation at least `-m + K > M`.
    have hBU := hint hB fun x hx ↦ hx.2
    have hCU := hint hC fun x hx ↦ hx.2
    have hgU : (fun x ↦ ρ x • U x) = fun x ↦ a * B.indicator U x + b * C.indicator U x := by
      funext x
      rw [NNReal.smul_def, smul_eq_mul, hρg]
      by_cases hxC : x ∈ C
      · simp [g, indicator_of_mem hxC, indicator_of_notMem (hBC x hxC)]
      by_cases hxB : x ∈ B <;> simp [g, *]
    have hUQ : Integrable U Q := by
      rw [integrable_withDensity_iff_integrable_smul hρ, hgU]
      exact (hBU.const_mul a).add (hCU.const_mul b)
    refine ⟨Q, hQ, hKL, hUQ, ?_⟩
    have hEQ : ∫ x, U x ∂Q = a * ∫ x in B, U x ∂P + b * ∫ x in C, U x ∂P := by
      rw [integral_withDensity_eq_integral_smul hρ, hgU,
        integral_add (hBU.const_mul a) (hCU.const_mul b), integral_const_mul,
        integral_const_mul, integral_indicator hB, integral_indicator hC]
    have hsB := setIntegral_ge_of_const_le hB (measure_ne_top _ _)
      (fun x hx ↦ neg_le_of_abs_le hx.2) ((integrable_indicator_iff hB).1 hBU)
    have hsC := setIntegral_ge_of_const_le hC (measure_ne_top _ _) (fun x hx ↦ hx.1.le)
      ((integrable_indicator_iff hC).1 hCU)
    rw [smul_eq_mul] at hsB hsC
    have e1 : a * (pB * -m) = -((1 - δ) * m) := by simp only [a]; field_simp
    have e2 : b * (pC * n) = K := by simp only [b, δ]; field_simp
    rw [hEQ]
    nlinarith [mul_le_mul_of_nonneg_left hsB ha, mul_le_mul_of_nonneg_left hsC hb,
      le_abs_self M, Nat.cast_nonneg (α := ℝ) m]
  -- From one unbounded budget back to heavy tails, by the bound.
  have h31 : (∃ ε : ℝ, 0 < ε ∧ unbounded ε) → heavy := by
    rintro ⟨ε, hε, hunb⟩ s hs
    by_contra hfin
    obtain ⟨Q, hQ, hKL, hUQ, hM⟩ := hunb ((ε + log (∫ x, exp (s * U x) ∂P)) / s + 1)
    have := hbound s hs hfin ε hε.le Q hQ hKL hUQ
    linarith
  exact ⟨⟨h12, fun h ↦ h31 ⟨1, one_pos, h 1 one_pos⟩⟩,
    ⟨fun hh ↦ ⟨1, one_pos, h12 hh 1 one_pos⟩, h31⟩, hbound⟩

end MathlibExt.InformationTheory.KLBudgetHeavyTail
