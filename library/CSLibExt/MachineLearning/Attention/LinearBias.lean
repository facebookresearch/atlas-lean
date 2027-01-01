/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attention with linear biases gives exponentially little weight to distant keys

A query attends to $n \ge 1$ keys at the distances $d = 0, \dots, n - 1$. With linear biases of
slope $m > 0$, the weight of the key $d$ is proportional to $\exp(s_d - m d)$, where $s_d$ is its
content score. When the largest and smallest scores differ by at most $\Delta$, the keys at distance
at least $D \le n$ get at most
$$
\frac{e^\Delta (e^{-mD} - e^{-mn})}{(1 - e^{-mD}) + e^\Delta (e^{-mD} - e^{-mn})}
$$
of the attention, with equality exactly when every score at distance at least $D$ exceeds every
score at distance below $D$ by $\Delta$; hence at most $e^{\Delta - mD}$.

* `sum_softmax_linearBias_le`: for $n \ge 1$ keys, $D \le n$, $m > 0$ and scores whose largest and
  smallest values differ by at most $\Delta$, the share of the keys at distance at least $D$ is at
  most the quotient above, with equality exactly when every score at distance at least $D$ exceeds
  every score at distance below $D$ by $\Delta$; for $D = 0$ both sides are $1$, and for $D = n$
  both are $0$.
* `sum_softmax_linearBias_le_exp`: under the same hypotheses, this share is at most
  $e^{\Delta - mD}$.

**Reading.** For $m > 0$ and scores within $\Delta$ of each other, the attention beyond the distance
$D$ is at most $e^{\Delta - mD}$, whatever the number $n \ge D$ of keys: for $m = 1$, $\Delta = 10$
and $100$ keys, the keys at distance at least $20$ get at most $e^{-10}$ of the attention (test).

## References

* O. Press, N. A. Smith and M. Lewis, *Train short, test long: attention with linear biases enables
  input length extrapolation*, ICLR 2022.
-/

@[expose] public section

namespace Cslib.MachineLearning.Attention

open Real Finset

-- the sum over the keys at distance at least `D` of `r ^ d`, times `1 - r`
private lemma mul_sum_far (r : ℝ) {D : ℕ} : ∀ n, D ≤ n →
    (1 - r) * ∑ i ∈ range n, (if D ≤ i then r ^ i else 0) = r ^ D - r ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_eq_zero fun i hi => ite_eq_right_iff.2 fun h => absurd h (by simpa using hi)]
    ring
  | succ n hn ih =>
    rw [sum_range_succ, ite_eq_left_iff.2 fun h => absurd hn h, mul_add, ih]
    ring

/-- **For $n \ge 1$ keys, $D \le n$, attention weights proportional to $\exp(s_d - m d)$ with
$m > 0$ and scores whose largest and smallest values differ by at most $\Delta$, the keys at
distance at least $D$ get at most
$e^\Delta (e^{-mD} - e^{-mn}) / ((1 - e^{-mD}) + e^\Delta (e^{-mD} - e^{-mn}))$ of the attention,
with equality exactly when every score at distance at least $D$ exceeds every score at distance
below $D$ by $\Delta$.** Let $n \ge 1$ and $D \le n$ be natural numbers, $m > 0$, and let
$s_0, \dots, s_{n-1}$ be scores with $s_j - s_k \le \Delta$ for all $j, k$. Then the sum over the
keys $d \ge D$ of the softmax weights of $s_d - m d$ is at most the quotient above, and it equals
the quotient if and only if $s_j - s_k = \Delta$ for every $j \ge D$ and every $k < D$. For $D = 0$
both sides are $1$, for $D = n$ both are $0$, and the condition is then empty.

Source: the weights are those of the attention with linear biases of O. Press, N. A. Smith and M.
Lewis, *Train short, test long: attention with linear biases enables input length extrapolation*,
ICLR 2022, for one head of slope $m$. Derived here: the bound and its equality case. -/
theorem sum_softmax_linearBias_le {n D : ℕ} (hn : 0 < n) (hD : D ≤ n) {m Δ : ℝ} (hm : 0 < m)
    {s : Fin n → ℝ} (hs : ∀ j k, s j - s k ≤ Δ) :
    (∑ d ∈ univ.filter (fun d : Fin n => D ≤ (d : ℕ)), Real.softmax (fun d => s d - m * d) d ≤
        exp Δ * (exp (-(m * D)) - exp (-(m * n))) /
          (1 - exp (-(m * D)) + exp Δ * (exp (-(m * D)) - exp (-(m * n))))) ∧
      (∑ d ∈ univ.filter (fun d : Fin n => D ≤ (d : ℕ)), Real.softmax (fun d => s d - m * d) d =
          exp Δ * (exp (-(m * D)) - exp (-(m * n))) /
            (1 - exp (-(m * D)) + exp Δ * (exp (-(m * D)) - exp (-(m * n)))) ↔
        ∀ j k : Fin n, D ≤ (j : ℕ) → (k : ℕ) < D → s j - s k = Δ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hΔ : 0 ≤ Δ := by simpa using hs ⟨0, hn⟩ ⟨0, hn⟩
  set r := exp (-m) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := by rw [hr]; exact exp_lt_one_iff.2 (by linarith)
  have hpow : ∀ k : ℕ, exp (-(m * k)) = r ^ k := fun k => by
    rw [hr, ← exp_nat_mul]
    ring_nf
  set a : Fin n → ℝ := fun d => exp (-(m * d)) with ha
  have ha0 : ∀ d, 0 < a d := fun d => exp_pos _
  set F := univ.filter (fun d : Fin n => D ≤ (d : ℕ)) with hF
  set G := univ.filter (fun d : Fin n => ¬ D ≤ (d : ℕ)) with hG
  set P := ∑ d ∈ F, exp (s d) * a d with hP
  set Q := ∑ d ∈ G, exp (s d) * a d with hQ
  set A := ∑ d ∈ G, a d with hA
  set B := ∑ d ∈ F, a d with hB
  have hw : ∀ d : Fin n, exp (s d - m * d) = exp (s d) * a d := fun d => by
    rw [ha, ← exp_add]
    ring_nf
  have hZ : ∑ d, exp (s d - m * d) = P + Q := by
    rw [sum_congr rfl fun d _ => hw d,
      ← sum_filter_add_sum_filter_not univ (fun d : Fin n => D ≤ (d : ℕ))]
  have hshare : ∑ d ∈ F, Real.softmax (fun d => s d - m * d) d = P / (P + Q) := by
    simp only [Real.softmax]
    rw [← sum_div, hZ, sum_congr rfl fun d _ => hw d]
  have hPQ : 0 < P + Q := by rw [← hZ]; exact Real.sum_exp_pos _
  -- the sums of the biases in closed form
  have hT : (1 - r) * (A + B) = 1 - r ^ n := by
    have hsplit : A + B = ∑ d : Fin n, a d := by
      rw [add_comm, hA, hB, sum_filter_add_sum_filter_not]
    rw [hsplit, show ∑ d : Fin n, a d = ∑ i ∈ range n, r ^ i by
      rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun d _ => hpow d, mul_neg_geom_sum]
  have hBr : (1 - r) * B = r ^ D - r ^ n := by
    rw [hB, hF, sum_filter, show ∑ d : Fin n, (if D ≤ (d : ℕ) then a d else 0) =
        ∑ i ∈ range n, (if D ≤ i then r ^ i else 0) by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if D ≤ i then r ^ i else 0)]
      exact sum_congr rfl fun d _ => by rw [ha]; simp only [hpow]]
    exact mul_sum_far r n hD
  have hAr : (1 - r) * A = 1 - r ^ D := by linarith [hT, hBr, mul_add (1 - r) A B]
  have hA0 : 0 ≤ A := sum_nonneg fun d _ => (ha0 d).le
  have hB0 : 0 ≤ B := sum_nonneg fun d _ => (ha0 d).le
  have hAB : 0 < A + B := by
    rw [show A + B = ∑ d : Fin n, a d by rw [add_comm, hA, hB, sum_filter_add_sum_filter_not]]
    exact sum_pos (fun d _ => ha0 d) univ_nonempty
  have hden : 0 < A + exp Δ * B := by
    have : B ≤ exp Δ * B := le_mul_of_one_le_left hB0 (one_le_exp hΔ)
    linarith
  have hR : exp Δ * (exp (-(m * D)) - exp (-(m * n))) /
      (1 - exp (-(m * D)) + exp Δ * (exp (-(m * D)) - exp (-(m * n)))) =
        exp Δ * B / (A + exp Δ * B) := by
    rw [hpow, hpow, ← hBr, ← hAr]
    have h1r : 0 < 1 - r := by linarith
    rw [show exp Δ * ((1 - r) * B) = (1 - r) * (exp Δ * B) by ring,
      show (1 - r) * A + (1 - r) * (exp Δ * B) = (1 - r) * (A + exp Δ * B) by ring,
      mul_div_mul_left _ _ h1r.ne']
  -- the comparison of the two double sums, term by term
  have hterm : ∀ j ∈ F, ∀ k ∈ G,
      exp (s j) * a j * a k ≤ exp Δ * a j * (exp (s k) * a k) := fun j _ k _ => by
    have h : exp (s j) ≤ exp Δ * exp (s k) := by
      rw [← exp_add, exp_le_exp]
      linarith [hs j k]
    have := mul_pos (ha0 j) (ha0 k)
    nlinarith
  have hPA : P * A = ∑ j ∈ F, ∑ k ∈ G, exp (s j) * a j * a k := by rw [hP, hA, sum_mul_sum]
  have hBQ : exp Δ * B * Q = ∑ j ∈ F, ∑ k ∈ G, exp Δ * a j * (exp (s k) * a k) := by
    rw [hB, hQ, mul_assoc, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
  have hinner : ∀ j ∈ F, ∑ k ∈ G, exp (s j) * a j * a k ≤
      ∑ k ∈ G, exp Δ * a j * (exp (s k) * a k) := fun j hj => sum_le_sum fun k hk => hterm j hj k hk
  have hle : P * A ≤ exp Δ * B * Q := by
    rw [hPA, hBQ]
    exact sum_le_sum hinner
  have heq : P * A = exp Δ * B * Q ↔ ∀ j k : Fin n, D ≤ (j : ℕ) → (k : ℕ) < D → s j - s k = Δ := by
    rw [hPA, hBQ, sum_eq_sum_iff_of_le hinner]
    constructor
    · intro h j k hj hk
      have hjF : j ∈ F := by simp [hF, hj]
      have hkG : k ∈ G := by simp [hG, hk]
      have h2 := (sum_eq_sum_iff_of_le fun k hk => hterm j hjF k hk).1 (h j hjF) k hkG
      have hpos := mul_pos (ha0 j) (ha0 k)
      have h3 : exp (s j) = exp (Δ + s k) := by
        rw [exp_add]
        have : (exp (s j) - exp Δ * exp (s k)) * (a j * a k) = 0 := by linarith
        rcases mul_eq_zero.1 this with h4 | h4
        · linarith
        · exact absurd h4 hpos.ne'
      rw [exp_eq_exp] at h3
      linarith
    · intro h j hj
      refine (sum_eq_sum_iff_of_le fun k hk => hterm j hj k hk).2 fun k hk => ?_
      have hjD : D ≤ (j : ℕ) := (mem_filter.1 hj).2
      have hkD : (k : ℕ) < D := not_le.1 (mem_filter.1 hk).2
      have := h j k hjD hkD
      rw [show s j = Δ + s k by linarith, exp_add]
      ring
  rw [hshare, hR]
  constructor
  · rw [div_le_div_iff₀ hPQ hden]
    nlinarith
  · rw [div_eq_div_iff hPQ.ne' hden.ne', ← heq]
    constructor <;> intro h <;> nlinarith

/-- **For $n \ge 1$ keys, $D \le n$, attention weights proportional to $\exp(s_d - m d)$ with
$m > 0$ and scores whose largest and smallest values differ by at most $\Delta$, the keys at
distance at least $D$ get at most $e^{\Delta - mD}$ of the attention.** Let $n \ge 1$ and $D \le n$
be natural numbers, $m > 0$, and let $s_0, \dots, s_{n-1}$ be scores with $s_j - s_k \le \Delta$ for
all $j, k$. Then the sum over the keys $d \ge D$ of the softmax weights of $s_d - m d$ is at most
$e^{\Delta - mD}$.

Source: derived here, with its proof. -/
theorem sum_softmax_linearBias_le_exp {n D : ℕ} (hn : 0 < n) (hD : D ≤ n) {m Δ : ℝ} (hm : 0 < m)
    {s : Fin n → ℝ} (hs : ∀ j k, s j - s k ≤ Δ) :
    ∑ d ∈ univ.filter (fun d : Fin n => D ≤ (d : ℕ)), Real.softmax (fun d => s d - m * d) d ≤
      exp (Δ - m * D) := by
  refine (sum_softmax_linearBias_le hn hD hm hs).1.trans ?_
  have hΔ : 0 ≤ Δ := by simpa using hs ⟨0, hn⟩ ⟨0, hn⟩
  set x := exp (-(m * D))
  set y := exp (-(m * n))
  have hy0 : 0 < y := exp_pos _
  have hyx : y ≤ x := exp_le_exp.2 (by nlinarith [show (D : ℝ) ≤ n by exact_mod_cast hD])
  have hx1 : x ≤ 1 := exp_le_one_iff.2 (by nlinarith [show (0 : ℝ) ≤ D by positivity])
  have hy1 : y < 1 := exp_lt_one_iff.2 (by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith)
  have he : 1 ≤ exp Δ := one_le_exp hΔ
  have hden : 1 - y ≤ 1 - x + exp Δ * (x - y) := by nlinarith
  rw [show exp (Δ - m * D) = exp Δ * x by rw [sub_eq_add_neg, exp_add]]
  rw [div_le_iff₀ (by linarith)]
  have : exp Δ * (x - y) ≤ exp Δ * x * (1 - y) := by
    have : x - y ≤ x * (1 - y) := by nlinarith
    nlinarith
  nlinarith

end Cslib.MachineLearning.Attention
