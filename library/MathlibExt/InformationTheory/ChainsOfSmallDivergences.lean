/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.InformationTheory.Pinsker
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.FiniteTransport

/-! # Chains of small divergences

A policy is updated many times, and each update stays within a Kullback–Leibler divergence
$\varepsilon$ of the policy before it. How far can the last policy be from the first one? The
divergence is not a distance: it has no triangle inequality.

On a finite set of answers write $\mathrm{KL}(p \| q) = \sum_y p(y) \log(p(y)/q(y))$, with the
natural logarithm, a term with $p(y) = 0$ being $0$. This sum is the Kullback–Leibler divergence
when $p$ charges no answer that $q$ does not charge; otherwise the divergence is infinite. The tilt
of weights $p_0 \ge 0$ of positive total by a score $r$ at the strength $s$ is the law
$p_s(y) = p_0(y) e^{s r(y)} / Z(s)$, with $Z(s) = \sum_y p_0(y) e^{s r(y)}$; all tilts charge the
same answers.

* `tilt`: the tilt of a law by a score.
* `klDiv_tilt_eq_sum`: for tilts at the strengths $s_0, \dots, s_T$, the divergence of the last from
  the first is a weighted sum over the steps. For equally spaced strengths it is
  $\sum_{i<T} [(i + 1)\, \mathrm{KL}(P_{i+1} \| P_i) + i\, \mathrm{KL}(P_i \| P_{i+1})]$, so it is
  at least $\varepsilon T(T + 1)/2$ if every step has divergence at least $\varepsilon$, and at most
  $\varepsilon T^2$ if both divergences of every step are at most $\varepsilon$.
* `exists_two_small_steps_far`: for every $\varepsilon > 0$ and every bound, some first law and two
  steps of divergence at most $\varepsilon$ end at a divergence above this bound.
* `tvDist_le_sum_sqrt_klDiv`: along laws none of which charges an answer that the law before it does
  not charge, the total variation distance adds up,
  $\mathrm{TV}(p_T, p_0) \le \sum_{i<T} \sqrt{\mathrm{KL}(p_{i+1} \| p_i)/2}$, and the mean of a
  score in $[0, H]$ moves by at most $H T \sqrt{\varepsilon/2}$ when every step has divergence at
  most $\varepsilon$.

**Reading.** A limit $\varepsilon > 0$ on the divergence of each update gives no limit on the
divergence from the first law that holds for all first laws, already for two updates. For tilts by
one score at equally spaced strengths, steps of divergence about $\varepsilon$ in both directions
add up to a divergence of order $\varepsilon T^2$, not $\varepsilon T$. For a fixed first law on a
finite set the divergence from it stays at most $\log(1/m)$, with $m$ its least positive
probability (not formalized), so such steps cannot go on for ever. What is controlled for all first
laws is the total variation distance, at most linear in the number of updates and always at most
$1$. Nothing is claimed on what usual updates do, on estimates from samples, on states, or on
infinite sets of answers.

## References

* A. Juditsky and A. Nemirovski, *First order methods for nonsmooth convex large-scale
  optimization, I: general purpose methods*, in S. Sra, S. Nowozin and S. J. Wright (eds.),
  *Optimization for Machine Learning*, MIT Press (2011) (not read; unverified)
* J. Schulman, S. Levine, P. Abbeel, M. Jordan and P. Moritz, *Trust Region Policy Optimization*,
  ICML 2015 (not read; unverified)
-/

@[expose] public section

open Finset
open Real (log exp sqrt exp_pos)
open MathlibExt.Probability.MarkovMixing (tvDist)

namespace MathlibExt.InformationTheory.ChainsOfSmallDivergences

variable {Y : Type*} [Fintype Y]

/-- **The tilt of a law by a score.** On a finite set $Y$, for weights $p_0 \ge 0$, a score
$r : Y \to \mathbb{R}$ and a strength $s \in \mathbb{R}$, the tilt is
$$p_s(y) = \frac{p_0(y)\, e^{s r(y)}}{\sum_z p_0(z)\, e^{s r(z)}}.$$
When the weights are not all $0$ it is a law that charges the same answers as $p_0$, and $p_0$ need
not have total mass $1$.

Source: introduced here. Background: J. Schulman, S. Levine, P. Abbeel, M. Jordan and P. Moritz,
*Trust Region Policy Optimization*, ICML 2015 (not read; unverified). -/
noncomputable def tilt (p₀ r : Y → ℝ) (s : ℝ) (y : Y) : ℝ :=
  p₀ y * exp (s * r y) / ∑ z, p₀ z * exp (s * r z)

/-! ### Tilted laws -/

section Tilt

variable {p₀ : Y → ℝ} (hp₀ : ∀ y, 0 ≤ p₀ y) (hZ : 0 < ∑ y, p₀ y) (r : Y → ℝ)
include hp₀ hZ

-- The normalizer of a tilt is positive.
private theorem normalizer_pos (s : ℝ) : 0 < ∑ z, p₀ z * exp (s * r z) := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ univ, 0 < p₀ y := by
    by_contra h
    push Not at h
    exact absurd (sum_nonpos h) (not_le.2 hZ)
  exact sum_pos' (fun z _ ↦ mul_nonneg (hp₀ z) (exp_pos _).le)
    ⟨y, mem_univ y, mul_pos hy (exp_pos _)⟩

-- A tilt is nonnegative.
private theorem tilt_nonneg (s : ℝ) (y : Y) : 0 ≤ tilt p₀ r s y :=
  div_nonneg (mul_nonneg (hp₀ y) (exp_pos _).le) (normalizer_pos hp₀ hZ r s).le

-- A tilt has total mass one.
private theorem sum_tilt (s : ℝ) : ∑ y, tilt p₀ r s y = 1 := by
  simp only [tilt, ← sum_div]
  exact div_self (normalizer_pos hp₀ hZ r s).ne'

-- A tilt vanishes exactly where the base weights vanish.
private theorem tilt_eq_zero_iff (s : ℝ) (y : Y) : tilt p₀ r s y = 0 ↔ p₀ y = 0 := by
  simp [tilt, (normalizer_pos hp₀ hZ r s).ne', (exp_pos _).ne']

-- The divergence between two tilts, through the mean score and the log-normalizer.
private theorem klDiv_tilt (a b : ℝ) :
    ∑ y, tilt p₀ r b y * log (tilt p₀ r b y / tilt p₀ r a y) =
      (b - a) * ∑ y, tilt p₀ r b y * r y -
        (log (∑ z, p₀ z * exp (b * r z)) - log (∑ z, p₀ z * exp (a * r z))) := by
  have hZa := normalizer_pos hp₀ hZ r a
  have hZb := normalizer_pos hp₀ hZ r b
  have hterm : ∀ y, tilt p₀ r b y * log (tilt p₀ r b y / tilt p₀ r a y) =
      tilt p₀ r b y * ((b - a) * r y -
        (log (∑ z, p₀ z * exp (b * r z)) - log (∑ z, p₀ z * exp (a * r z)))) := by
    intro y
    rcases (hp₀ y).eq_or_lt with hy | hy
    · rw [(tilt_eq_zero_iff hp₀ hZ r b y).2 hy.symm, zero_mul, zero_mul]
    · congr 1
      have hlog : ∀ c, 0 < ∑ z, p₀ z * exp (c * r z) →
          log (tilt p₀ r c y) = log (p₀ y) + c * r y - log (∑ z, p₀ z * exp (c * r z)) := by
        intro c hc
        rw [tilt, Real.log_div (mul_pos hy (exp_pos _)).ne' hc.ne',
          Real.log_mul hy.ne' (exp_pos _).ne', Real.log_exp]
      have hta : tilt p₀ r a y ≠ 0 := fun h ↦ hy.ne' ((tilt_eq_zero_iff hp₀ hZ r a y).1 h)
      have htb : tilt p₀ r b y ≠ 0 := fun h ↦ hy.ne' ((tilt_eq_zero_iff hp₀ hZ r b y).1 h)
      rw [Real.log_div htb hta, hlog b hZb, hlog a hZa]
      ring
  simp only [hterm, mul_sub, sum_sub_distrib, ← sum_mul, sum_tilt hp₀ hZ r, one_mul]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun y _ ↦ by ring

end Tilt

-- The sum of the first `T` positive integers.
private theorem sum_range_succ_cast (T : ℕ) : ∑ i ∈ range T, ((i : ℝ) + 1) = T * (T + 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

-- The sum of the first `T` odd integers.
private theorem sum_range_odd_cast (T : ℕ) : ∑ i ∈ range T, (2 * (i : ℝ) + 1) = T ^ 2 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **For the tilts $P_i$ of a law by a score at the strengths $s_0, \dots, s_T$, with
$d_i = \mathrm{KL}(P_{i+1} \| P_i)$ and $d_i' = \mathrm{KL}(P_i \| P_{i+1})$,
$\mathrm{KL}(P_T \| P_0) = \sum_{i<T} [d_i + \frac{s_i - s_0}{s_{i+1} - s_i} (d_i + d_i')]$; for
equally spaced strengths this is $\sum_{i<T} [(i + 1) d_i + i d_i']$, hence at least
$\varepsilon T(T + 1)/2$ if every step has divergence $d_i \ge \varepsilon$, and at most
$\varepsilon T^2$ if both divergences $d_i$ and $d_i'$ of every step are at most $\varepsilon$.** On
a finite set $Y$ write $\mathrm{KL}(p \| q) = \sum_y p(y) \log(p(y)/q(y))$, with the natural
logarithm, a term with $p(y) = 0$ being $0$. Let $p_0 \ge 0$ be weights on $Y$ of positive total,
$r$ a real score, $s_0, s_1, \dots$ real strengths, $P_i$ the tilt of $p_0$ by $r$ at the strength
$s_i$, and $d_i = \mathrm{KL}(P_{i+1} \| P_i)$, $d_i' = \mathrm{KL}(P_i \| P_{i+1})$. Then:

1. $\mathrm{KL}(P_T \| P_0) = \sum_{i<T} [d_i + \frac{s_i - s_0}{s_{i+1} - s_i} (d_i + d_i')]$;
2. if $s_{i+1} = s_i + h$ for every $i < T$, for a real number $h$, then
   $\mathrm{KL}(P_T \| P_0) = \sum_{i<T} [(i + 1) d_i + i d_i']$;
3. in that case, if $\varepsilon \le d_i$ for every $i < T$, then
   $\varepsilon\, T(T + 1)/2 \le \mathrm{KL}(P_T \| P_0)$;
4. in that case, if $d_i \le \varepsilon$ and $d_i' \le \varepsilon$ for every $i < T$, then
   $\mathrm{KL}(P_T \| P_0) \le \varepsilon T^2$.

When $s_{i+1} = s_i$ the coefficient is $0$, by the convention $u/0 = 0$; the two laws are then
equal and the whole term is $0$. The strengths need not increase.

Source: derived here, except that one term of the sum in item 1 is the three-point identity of
Bregman divergences, here for $\log Z$: A. Juditsky and A. Nemirovski, *First order methods for
nonsmooth convex large-scale optimization, I: general purpose methods*, in S. Sra, S. Nowozin and
S. J. Wright (eds.), *Optimization for Machine Learning*, MIT Press (2011), equation (5.12) (not
read; unverified). Background: J. Schulman, S. Levine, P. Abbeel, M. Jordan and P. Moritz, *Trust
Region Policy Optimization*, ICML 2015 (not read; unverified). -/
theorem klDiv_tilt_eq_sum {p₀ : Y → ℝ} (hp₀ : ∀ y, 0 ≤ p₀ y) (hZ : 0 < ∑ y, p₀ y)
    (r : Y → ℝ) (s : ℕ → ℝ) (T : ℕ) :
    let P : ℕ → Y → ℝ := fun i ↦ tilt p₀ r (s i)
    let D : (Y → ℝ) → (Y → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    D (P T) (P 0) = ∑ i ∈ range T, (D (P (i + 1)) (P i) +
      (s i - s 0) / (s (i + 1) - s i) * (D (P (i + 1)) (P i) + D (P i) (P (i + 1)))) ∧
    ∀ h : ℝ, (∀ i < T, s (i + 1) = s i + h) →
      D (P T) (P 0) = ∑ i ∈ range T, ((i + 1) * D (P (i + 1)) (P i) + i * D (P i) (P (i + 1))) ∧
      (∀ ε : ℝ, (∀ i < T, ε ≤ D (P (i + 1)) (P i)) → ε * (T * (T + 1) / 2) ≤ D (P T) (P 0)) ∧
      (∀ ε : ℝ, (∀ i < T, D (P (i + 1)) (P i) ≤ ε ∧ D (P i) (P (i + 1)) ≤ ε) →
        D (P T) (P 0) ≤ ε * T ^ 2) := by
  intro P D
  set A : ℝ → ℝ := fun c ↦ log (∑ z, p₀ z * exp (c * r z)) with hA
  set m : ℝ → ℝ := fun c ↦ ∑ y, tilt p₀ r c y * r y with hm
  have hstep : ∀ i j, D (P j) (P i) = (s j - s i) * m (s j) - (A (s j) - A (s i)) :=
    fun i j ↦ klDiv_tilt hp₀ hZ r (s i) (s j)
  -- Each summand is an increment of `g i = (s i - s 0) m (s i) - A (s i)`.
  set g : ℕ → ℝ := fun i ↦ (s i - s 0) * m (s i) - A (s i) with hg
  have hterm : ∀ i, D (P (i + 1)) (P i) + (s i - s 0) / (s (i + 1) - s i) *
      (D (P (i + 1)) (P i) + D (P i) (P (i + 1))) = g (i + 1) - g i := by
    intro i
    rw [hstep i (i + 1), hstep (i + 1) i]
    by_cases hΔ : s (i + 1) - s i = 0
    · have he : s (i + 1) = s i := by linarith
      simp only [hg, he, sub_self, div_zero, zero_mul, add_zero]
    · simp only [hg]
      field_simp
      ring
  have h1 : D (P T) (P 0) = ∑ i ∈ range T, (D (P (i + 1)) (P i) +
      (s i - s 0) / (s (i + 1) - s i) * (D (P (i + 1)) (P i) + D (P i) (P (i + 1)))) := by
    rw [sum_congr rfl fun i _ ↦ hterm i, sum_range_sub, hstep 0 T]
    simp only [hg, sub_self, zero_mul, zero_sub]
    ring
  refine ⟨h1, fun h hs ↦ ?_⟩
  -- With equal steps, `s i - s 0 = i h`.
  have hsi : ∀ i ≤ T, s i - s 0 = i * h := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih =>
      rw [hs k (by omega), Nat.cast_succ]
      linarith [ih (by omega)]
  -- The two divergences of a step add up to `h` times the change of the mean score.
  have hsum2 : ∀ i < T, D (P (i + 1)) (P i) + D (P i) (P (i + 1)) =
      h * (m (s (i + 1)) - m (s i)) := by
    intro i hi
    rw [hstep i (i + 1), hstep (i + 1) i, hs i hi]
    ring
  have h2 : D (P T) (P 0) =
      ∑ i ∈ range T, ((i + 1) * D (P (i + 1)) (P i) + i * D (P i) (P (i + 1))) := by
    rw [h1]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have hc : (s i - s 0) / (s (i + 1) - s i) *
        (D (P (i + 1)) (P i) + D (P i) (P (i + 1))) =
        i * (D (P (i + 1)) (P i) + D (P i) (P (i + 1))) := by
      rw [hsum2 i hi', hsi i hi'.le, hs i hi', add_sub_cancel_left]
      by_cases hh : h = 0
      · simp [hh]
      · field_simp
    rw [hc]
    ring
  -- Divergences between tilts are nonnegative.
  have hnn : ∀ i j, 0 ≤ D (P j) (P i) := by
    intro i j
    refine (Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ (tilt_nonneg hp₀ hZ r _)
      (tilt_nonneg hp₀ hZ r _) (fun y hy ↦ ?_) ?_).1
    · exact (tilt_eq_zero_iff hp₀ hZ r _ y).2 ((tilt_eq_zero_iff hp₀ hZ r _ y).1 hy)
    · rw [sum_tilt hp₀ hZ r, sum_tilt hp₀ hZ r]
  refine ⟨h2, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [h2, ← sum_range_succ_cast, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have hb := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (hnn (i + 1) i)
    nlinarith [mul_le_mul_of_nonneg_left (hε i hi') (by positivity : (0 : ℝ) ≤ i + 1)]
  · rw [h2, ← sum_range_odd_cast, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have h1' := mul_le_mul_of_nonneg_left (hε i hi').1 (by positivity : (0 : ℝ) ≤ i + 1)
    have h2' := mul_le_mul_of_nonneg_left (hε i hi').2 (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
    nlinarith

/-- **For every $\varepsilon > 0$ and every real number $M$ there are three positive laws
$p_0, p_1, p_2$ on two answers with $\mathrm{KL}(p_1 \| p_0) \le \varepsilon$,
$\mathrm{KL}(p_2 \| p_1) \le \varepsilon$ and $\mathrm{KL}(p_2 \| p_0) \ge M$.** Write
$\mathrm{KL}(p \| q) = \sum_y p(y) \log(p(y)/q(y))$, with the natural logarithm, a term with
$p(y) = 0$ being $0$. The three laws give every answer a positive probability and have total mass
$1$.

Source: derived here. Background: J. Schulman, S. Levine, P. Abbeel, M. Jordan and P. Moritz, *Trust
Region Policy Optimization*, ICML 2015 (not read; unverified). -/
theorem exists_two_small_steps_far {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    ∃ p₀ p₁ p₂ : Fin 2 → ℝ, (∀ y, 0 < p₀ y) ∧ (∀ y, 0 < p₁ y) ∧ (∀ y, 0 < p₂ y) ∧
      ∑ y, p₀ y = 1 ∧ ∑ y, p₁ y = 1 ∧ ∑ y, p₂ y = 1 ∧
      D p₁ p₀ ≤ ε ∧ D p₂ p₁ ≤ ε ∧ M ≤ D p₂ p₀ := by
  intro D
  -- The probabilities of the second answer: `δ < x < y`, with `e = min ε 1`.
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set K := max 2 (1 + M / e) with hK
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKM : 1 + M / e ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  set δ := e / K ^ 2 * exp (-K ^ 2) with hδ
  set x := e / K ^ 2 with hx
  set y := e / K with hy
  have hδ0 : 0 < δ := by positivity
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  have hδx : δ ≤ x := by
    rw [hδ]
    exact mul_le_of_le_one_right hx0.le (Real.exp_le_one_iff.2 (by nlinarith))
  have hxy : x ≤ y := by
    rw [hx, hy]
    exact div_le_div_of_nonneg_left he0.le hK0 (by nlinarith)
  have hy1 : y < 1 := by
    rw [hy, div_lt_one hK0]
    linarith
  -- Exact logarithms of the ratios.
  have hxδ : log (x / δ) = K ^ 2 := by
    have : x / δ = exp (K ^ 2) := by
      rw [hδ, Real.exp_neg]
      field_simp
    rw [this, Real.log_exp]
  have hyx : log (y / x) = log K := by
    congr 1
    rw [hx, hy]
    field_simp
  have hyδ : log (y / δ) = log K + K ^ 2 := by
    have : y / δ = K * exp (K ^ 2) := by
      rw [hδ, hy, hx, Real.exp_neg]
      field_simp
    rw [this, Real.log_mul hK0.ne' (exp_pos _).ne', Real.log_exp]
  have hD : ∀ u v : ℝ, D ![1 - u, u] ![1 - v, v] =
      (1 - u) * log ((1 - u) / (1 - v)) + u * log (u / v) := by
    intro u v
    simp [D, Fin.sum_univ_two]
  -- The first term of a divergence with `v ≤ u < 1` is at most `0`.
  have hfirst : ∀ u v : ℝ, v ≤ u → u < 1 → (1 - u) * log ((1 - u) / (1 - v)) ≤ 0 := by
    intro u v hvu hu
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos ?_ ?_)
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]
      linarith
  refine ⟨![1 - δ, δ], ![1 - x, x], ![1 - y, y], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · rw [hD, hxδ]
    have h1 := hfirst x δ hδx (by linarith)
    have h2 : x * K ^ 2 = e := by
      rw [hx]
      field_simp
    linarith
  · rw [hD, hyx]
    have h1 := hfirst y x hxy hy1
    have h2 : y * log K ≤ e := by
      rw [hy, div_mul_eq_mul_div, div_le_iff₀ hK0]
      have := Real.log_le_sub_one_of_pos hK0
      nlinarith
    linarith
  · rw [hD, hyδ]
    -- The first term is at least `δ - y`.
    have h1 : δ - y ≤ (1 - y) * log ((1 - y) / (1 - δ)) := by
      have hl := Real.one_sub_inv_le_log_of_pos
        (div_pos (by linarith : (0 : ℝ) < 1 - y) (by linarith : (0 : ℝ) < 1 - δ))
      rw [inv_div] at hl
      have := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 1 - y)
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - y ≠ 0)] at this
      linarith
    have hlogK : 0 ≤ log K := Real.log_nonneg (by linarith)
    have h2 : y * K ^ 2 - y ≥ e * (K - 1) := by
      rw [hy]
      have : e / K * K ^ 2 = e * K := by field_simp
      rw [this, ge_iff_le, mul_sub, mul_one, sub_le_sub_iff_left, div_le_iff₀ hK0]
      nlinarith
    have h3 : M ≤ e * (K - 1) := by
      have : M / e ≤ K - 1 := by linarith
      rw [div_le_iff₀ he0] at this
      linarith
    nlinarith [mul_nonneg hy0.le hlogK]

/-- **For laws $p_0, \dots, p_T$ such that no law charges an answer that the law before it does not
charge, $\mathrm{TV}(p_T, p_0) \le \sum_{i<T} \sqrt{\mathrm{KL}(p_{i+1} \| p_i)/2}$; and for a
score with values in $[0, H]$ and steps of divergence at most $\varepsilon$, its mean moves by at
most $H T \sqrt{\varepsilon/2}$.** On a finite set $Y$ write
$\mathrm{KL}(p \| q) = \sum_y p(y) \log(p(y)/q(y))$, with the natural logarithm, a term with
$p(y) = 0$ being $0$, and $\mathrm{TV}(p, q) = \frac12 \sum_y |p(y) - q(y)|$. Let $p_0, \dots, p_T$
be laws on $Y$ such that $p_{i+1}(y) = 0$ whenever $p_i(y) = 0$, for every $i < T$; this is the
condition under which the sums above are the Kullback–Leibler divergences, which are infinite
otherwise. Then:

1. $\mathrm{TV}(p_T, p_0) \le \sum_{i<T} \sqrt{\mathrm{KL}(p_{i+1} \| p_i)/2}$;
2. for a score $f$ with $0 \le f \le H$ and $\mathrm{KL}(p_{i+1} \| p_i) \le \varepsilon$ for every
   $i < T$, $|\sum_y p_T(y) f(y) - \sum_y p_0(y) f(y)| \le H T \sqrt{\varepsilon/2}$.

Source: derived here. Background: J. Schulman, S. Levine, P. Abbeel, M. Jordan and P. Moritz, *Trust
Region Policy Optimization*, ICML 2015 (not read; unverified). -/
theorem tvDist_le_sum_sqrt_klDiv (p : ℕ → Y → ℝ) (T : ℕ) (hp0 : ∀ i ≤ T, ∀ y, 0 ≤ p i y)
    (hp1 : ∀ i ≤ T, ∑ y, p i y = 1) (hsupp : ∀ i < T, ∀ y, p i y = 0 → p (i + 1) y = 0) :
    let D : (Y → ℝ) → (Y → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    tvDist (p T) (p 0) ≤ ∑ i ∈ range T, sqrt (D (p (i + 1)) (p i) / 2) ∧
    ∀ (f : Y → ℝ) (H ε : ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ H) → (∀ i < T, D (p (i + 1)) (p i) ≤ ε) →
      |∑ y, p T y * f y - ∑ y, p 0 y * f y| ≤ H * T * sqrt (ε / 2) := by
  intro D
  -- One step: Pinsker's inequality.
  have hstep : ∀ i < T, tvDist (p (i + 1)) (p i) ≤ sqrt (D (p (i + 1)) (p i) / 2) := by
    intro i hi
    have hP := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support
      (p (i + 1)) (p i) (hp0 (i + 1) hi) (hp0 i hi.le) (hp1 (i + 1) hi) (hp1 i hi.le)
      (hsupp i hi)
    have htv0 := MathlibExt.Probability.FiniteTransport.tvDist_nonneg (p (i + 1)) (p i)
    rw [← Real.sqrt_sq htv0]
    refine Real.sqrt_le_sqrt ?_
    rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
    change _ ≤ (∑ y, p (i + 1) y * log (p (i + 1) y / p i y)) / 2
    nlinarith [hP]
  -- The chain: the triangle inequality.
  have hchain : ∀ k ≤ T, tvDist (p k) (p 0) ≤ ∑ i ∈ range k, tvDist (p (i + 1)) (p i) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have := MathlibExt.Probability.FiniteTransport.tvDist_triangle (p (k + 1)) (p k) (p 0)
      linarith [ih (by omega)]
  have h1 : tvDist (p T) (p 0) ≤ ∑ i ∈ range T, sqrt (D (p (i + 1)) (p i) / 2) :=
    (hchain T le_rfl).trans (sum_le_sum fun i hi ↦ hstep i (mem_range.1 hi))
  refine ⟨h1, fun f H ε hf hε ↦ ?_⟩
  -- The score is bounded by `H`, which is nonnegative since some answer exists.
  have hne : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have := hp1 0 (Nat.zero_le T)
    simp [Finset.univ_eq_empty] at this
  have hH : 0 ≤ H := (hf (Classical.arbitrary Y)).1.trans (hf _).2
  -- The mean of the score moves by at most `H` times the total variation distance.
  have hmean : |∑ y, p T y * f y - ∑ y, p 0 y * f y| ≤ H * tvDist (p T) (p 0) := by
    have hb := MathlibExt.Probability.FiniteStatisticalDistance.abs_score_difference_le
      (p T) (p 0) (fun y ↦ f y - H / 2) (B := H / 2) fun y ↦ by
        rw [abs_le]
        constructor <;> linarith [(hf y).1, (hf y).2]
    have e : (∑ y, p T y * (f y - H / 2)) - ∑ y, p 0 y * (f y - H / 2) =
        (∑ y, p T y * f y) - ∑ y, p 0 y * f y := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1 T le_rfl, hp1 0 (Nat.zero_le T)]
      ring
    rw [e] at hb
    linarith
  have hsum : ∑ i ∈ range T, sqrt (D (p (i + 1)) (p i) / 2) ≤ T * sqrt (ε / 2) := by
    calc ∑ i ∈ range T, sqrt (D (p (i + 1)) (p i) / 2) ≤ ∑ _i ∈ range T, sqrt (ε / 2) :=
          sum_le_sum fun i hi ↦ Real.sqrt_le_sqrt (by linarith [hε i (mem_range.1 hi)])
      _ = T * sqrt (ε / 2) := by rw [sum_const, card_range, nsmul_eq_mul]
  calc |∑ y, p T y * f y - ∑ y, p 0 y * f y| ≤ H * tvDist (p T) (p 0) := hmean
    _ ≤ H * (T * sqrt (ε / 2)) := mul_le_mul_of_nonneg_left (h1.trans hsum) hH
    _ = H * T * sqrt (ε / 2) := by ring

end MathlibExt.InformationTheory.ChainsOfSmallDivergences
