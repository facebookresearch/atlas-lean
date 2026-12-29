/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
# The luck of the order of the data

Consider the score of a model trained on the same examples in a uniformly random order. If the
exchange of two examples never changes the score by much, how much can the score depend on the luck
of the order? Here $n$ examples are presented in an order drawn once and uniformly among the $n!$
orders: the example at the place $k$ is $\sigma(k)$, for a uniformly random permutation $\sigma$ of
$\{0, \dots, n - 1\}$, and a score $f(\sigma)$ depends on the order. The exchange of the examples at
the places $k$ and $l > k$ changes it by at most $c_k$. Means and shares are taken over the $n!$
orders.

* `orderMean`: the mean $\frac{1}{n!} \sum_\sigma f(\sigma)$ over all orders.
* `exchange_concentration`: for a score that changes by at most $c_k$ under the exchange of the
  places $k < l$, $E\,e^{\lambda(f - E f)} \le \exp(\lambda^2 \sum_{k < n - 1} c_k^2 / 8)$ for every
  real $\lambda$, and each tail at $t \ge 0$ holds at most a share
  $\exp(-2t^2/\sum_{k < n - 1} c_k^2)$ of the orders.
* `one_constant`: for a score that every exchange changes by at most $c$, each tail at $t \ge 0$
  holds at most a share $\exp(-2t^2/((n - 1)c^2))$ of the orders; for $n \ge 2$, $c > 0$ and
  $0 < \delta \le 1$, at most a share $\delta$ of the orders gives a score at distance at least
  $c\sqrt{(n - 1)\log(2/\delta)/2}$ from its mean.
* `decreasing_weights`: for values $x_i \in [a, b]$ and weights $w_0 \ge w_1 \ge \dots \ge w_{n-1}$,
  the weighted sum $\sum_k w_k x_{\sigma(k)}$ changes by at most $(w_k - w_{n-1})(b - a)$, has the
  mean $(\sum_k w_k)(\sum_i x_i)/n$, and each tail at $t \ge 0$ holds at most a share
  $\exp(-2t^2/((b - a)^2 \sum_{k < n - 1} (w_k - w_{n-1})^2))$.
* `first_places`: for values $x_i \in [a, b]$ and $m \le n$, the sum over the first $m$ places has
  the mean $(m/n) \sum_i x_i$, for $n \ge 2$ the variance
  $\frac{m(n - m)}{n(n - 1)} \sum_i (x_i - \bar x)^2$, and each tail at $t \ge 0$ holds at most a
  share $\exp(-2t^2/(m(b - a)^2))$ of the orders.
* `half_ones`: for $n = 2m$ values, $m \ge 1$ of them $1$ and the others $0$, every exchange changes
  the sum over the first $m$ places by at most $1$, and its variance is $m^2/(4(2m - 1)) \ge m/8$.
* `sampling_without_replacement`: for $m \le n$, every set of $m$ examples is put at the first $m$
  places by $m!\,(n - m)!$ of the $n!$ orders, and for values $x_i \in [a, b]$ each tail at
  $t \ge 0$ of the total of a set of $m$ examples around $(m/n) \sum_i x_i$ holds at most a share
  $\exp(-2t^2/(m(b - a)^2))$ of the $\binom{n}{m}$ sets.

**Reading.** For $n \ge 2$ examples in a uniformly random order and a score that every exchange of
two examples changes by at most $c > 0$, the score is within $c\sqrt{(n - 1)\log(2/\delta)/2}$ of
its mean over the orders for all but a share $\delta \in (0, 1]$ of the orders: a deviation of order
$c\sqrt{n}$, not $cn$. For $n = 2m$ examples, $m \ge 1$ of them with the value $1$ and the others
$0$, the sum over the first $m$ places changes by at most $1$ under an exchange, and its
root-mean-square deviation from its mean is at least $\sqrt{m/8}$, so the order $\sqrt{n}$ is
attained up to a constant for this score. Sampling $m$ of $n$ examples without replacement is the
set of the examples at the first $m$ places.

**Not claimed:** that training satisfies the condition on exchanges, a best order of the examples,
sampling with replacement, and sharp constants.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
  Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989, 148–188 (not read;
  unverified).
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
  Press, 2019, §2.2 (the bounded differences inequality) (not read; unverified).
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1 (not read;
  unverified).
* W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 and the comparison for sampling
  without replacement in §6 (not read; unverified).
* Penn State STAT 506 Sampling Theory and Methods, Lesson 1, Section 1.3 "Estimating Population Mean
  and Total under SRS" (not read; unverified).
* S. K. Thompson, *Sampling*, Wiley, Section 2.6 (not read; unverified).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
  (1968), §II.6 (not read; unverified).
* B. Maurey, *Construction de suites symétriques*, Comptes Rendus de l'Académie des Sciences 288
  (1979), 679–681 (not read; unverified).
-/

@[expose] public section

open Finset Equiv
open scoped Nat

namespace MathlibExt.Probability.RandomPermutation

/-- **The mean over all orders.** For a real function $f$ of the permutations $\sigma$ of
$\{0, \dots, n - 1\}$,
$$\bar f = \frac{1}{n!} \sum_\sigma f(\sigma),$$
the mean of $f(\sigma)$ for $\sigma$ drawn uniformly among the $n!$ permutations. Source: introduced
here. -/
noncomputable def orderMean (n : ℕ) (f : Perm (Fin n) → ℝ) : ℝ := (∑ σ, f σ) / n !

-- Sums over the permutations of `Fin (n + 1)` split by the image of `0`.
private lemma sum_decompose {n : ℕ} (F : Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, F σ = ∑ p, ∑ τ : Perm (Fin n), F (Perm.decomposeFin.symm (p, τ)) := by
  rw [← (Perm.decomposeFin (n := n)).symm.sum_comp, Fintype.sum_prod_type]

-- An exchange of two places of the rest is an exchange of two places of the whole order.
private lemma decompose_mul_swap {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) (k l : Fin n) :
    Perm.decomposeFin.symm (p, τ * swap k l) =
      Perm.decomposeFin.symm (p, τ) * swap k.succ l.succ := by
  refine Equiv.ext fun i => Fin.cases ?_ (fun i => ?_) i
  · simp [Perm.mul_apply, swap_apply_of_ne_of_ne (Fin.succ_ne_zero k).symm
      (Fin.succ_ne_zero l).symm]
  · simp only [Perm.mul_apply, Perm.decomposeFin_symm_apply_succ]
    rw [(Fin.succ_injective n).swap_apply, Perm.decomposeFin_symm_apply_succ]

-- The sum over the orders with `p` at the place `0`.
private lemma sum_at_zero {n : ℕ} (F : Perm (Fin (n + 1)) → ℝ) (p : Fin (n + 1)) :
    ∑ τ : Perm (Fin n), F (Perm.decomposeFin.symm (p, τ)) =
      ∑ σ, if σ 0 = p then F σ else 0 := by
  rw [sum_decompose, Finset.sum_eq_single p]
  · refine sum_congr rfl fun τ _ => ?_
    simp
  · intro b _ hb
    refine sum_eq_zero fun τ _ => ?_
    simp [hb]
  · simp

-- Exchanging the values `p` and `q` of an order with `p` at the place `0` changes the score by at
-- most `c₀`.
private lemma first_value_osc {n : ℕ} {f : Perm (Fin (n + 1)) → ℝ} {c0 : ℝ}
    (hf : ∀ σ (j : Fin (n + 1)), 0 < j → |f (σ * swap 0 j) - f σ| ≤ c0) {p q : Fin (n + 1)}
    (hpq : p ≠ q) :
    ∑ τ : Perm (Fin n), f (Perm.decomposeFin.symm (p, τ)) -
      ∑ τ : Perm (Fin n), f (Perm.decomposeFin.symm (q, τ)) ≤ n ! * c0 := by
  have hq : ∑ τ : Perm (Fin n), f (Perm.decomposeFin.symm (q, τ)) =
      ∑ τ : Perm (Fin n), f (swap p q * Perm.decomposeFin.symm (p, τ)) := by
    rw [sum_at_zero f q, sum_at_zero (fun σ => f (swap p q * σ)) p]
    refine (Fintype.sum_equiv (Equiv.mulLeft (swap p q)) _ _ fun σ => ?_).symm
    simp only [Equiv.coe_mulLeft, Perm.mul_apply]
    by_cases h : σ 0 = p
    · simp [h]
    · have h' : swap p q (σ 0) ≠ q := by
        intro h'
        apply h
        have h2 := congrArg (swap p q) h'
        rwa [swap_apply_self, swap_apply_right] at h2
      simp [h, h']
  rw [hq, ← sum_sub_distrib]
  calc ∑ τ : Perm (Fin n), (f (Perm.decomposeFin.symm (p, τ)) -
        f (swap p q * Perm.decomposeFin.symm (p, τ)))
      ≤ ∑ _τ : Perm (Fin n), c0 := by
        refine sum_le_sum fun τ _ => ?_
        set σ := Perm.decomposeFin.symm (p, τ)
        have h0 : σ 0 = p := by simp [σ]
        have hj : σ⁻¹ p = 0 := by rw [← h0, Perm.inv_def, Equiv.symm_apply_apply]
        have hj' : 0 < σ⁻¹ q := by
          rw [Fin.pos_iff_ne_zero]
          intro h
          apply hpq
          rw [← h0, ← h, Perm.inv_def, Equiv.apply_symm_apply]
        rw [swap_mul_eq_mul_swap, hj]
        have := hf σ _ hj'
        rw [abs_sub_comm] at this
        exact (le_abs_self _).trans this
    _ = n ! * c0 := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]


-- The mean over the orders of `Fin (n + 2)` is the average of the means given the first value.
private lemma orderMean_succ {n : ℕ} (f : Perm (Fin (n + 1)) → ℝ) :
    orderMean (n + 1) f =
      ∑ p, (1 / (n + 1 : ℝ)) * orderMean n (fun τ => f (Perm.decomposeFin.symm (p, τ))) := by
  simp only [orderMean, sum_decompose f, ← mul_sum, ← sum_div]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

-- The exponential moment, by induction on the number of places.
private lemma mgf_succ : ∀ (n : ℕ) (f : Perm (Fin (n + 1)) → ℝ) (c : ℕ → ℝ)
    (_hf : ∀ σ (k l : Fin (n + 1)), k < l → |f (σ * swap k l) - f σ| ≤ c k) (l : ℝ),
    ∑ σ, Real.exp (l * (f σ - orderMean (n + 1) f)) ≤
      (n + 1)! * Real.exp (l ^ 2 * (∑ k ∈ range n, c k ^ 2) / 8) := by
  intro n
  induction n with
  | zero =>
    intro f c _ l
    simp [orderMean]
  | succ n ih =>
    intro f c hf l
    set g : Fin (n + 2) → Perm (Fin (n + 1)) → ℝ := fun p τ => f (Perm.decomposeFin.symm (p, τ))
    have hg : ∀ p τ (k l : Fin (n + 1)), k < l →
        |g p (τ * swap k l) - g p τ| ≤ (fun j => c (j + 1)) k := by
      intro p τ k l hkl
      simp only [g, decompose_mul_swap]
      exact hf _ _ _ (Fin.succ_lt_succ_iff.2 hkl)
    set K : Fin (n + 2) → ℝ := fun p => orderMean (n + 1) (g p)
    have hM : orderMean (n + 2) f = ∑ p, (1 / (n + 2 : ℝ)) * K p := by
      rw [orderMean_succ]
      refine sum_congr rfl fun p _ => ?_
      simp only [K, g]
      push_cast
      ring
    have hc0 : 0 ≤ c 0 := by
      have := hf 1 0 1 (by simp)
      exact (abs_nonneg _).trans this
    have hosc : ∀ p q, K p - K q ≤ c 0 := by
      intro p q
      by_cases hpq : p = q
      · rw [hpq]; linarith
      have h := first_value_osc (f := f) (c0 := c 0)
        (fun σ j hj => by simpa using hf σ 0 j hj) hpq
      simp only [K, orderMean, g, div_sub_div_same]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hin : ∀ p, ∑ τ, Real.exp (l * (g p τ - K p)) ≤
        (n + 1)! * Real.exp (l ^ 2 * (∑ k ∈ range n, c (k + 1) ^ 2) / 8) :=
      fun p => ih (g p) _ (hg p) l
    have hout := finite_hoeffding (fun _ : Fin (n + 2) => 1 / (n + 2 : ℝ))
      (fun _ => by positivity) (by simp; field_simp) K (c 0)
      (fun a a' => abs_le.2 ⟨by linarith [hosc a' a], hosc a a'⟩) l
    rw [← hM] at hout
    rw [sum_decompose]
    calc ∑ p, ∑ τ, Real.exp (l * (f (Perm.decomposeFin.symm (p, τ)) - orderMean (n + 2) f))
        = ∑ p, Real.exp (l * (K p - orderMean (n + 2) f)) *
            ∑ τ, Real.exp (l * (g p τ - K p)) := by
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun τ _ => ?_
          rw [← Real.exp_add]
          congr 1
          simp only [g]
          ring
      _ ≤ ∑ p, Real.exp (l * (K p - orderMean (n + 2) f)) *
            ((n + 1)! * Real.exp (l ^ 2 * (∑ k ∈ range n, c (k + 1) ^ 2) / 8)) :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hin p) (Real.exp_pos _).le
      _ = (n + 2 : ℝ) * (∑ p, 1 / (n + 2 : ℝ) * Real.exp (l * (K p - orderMean (n + 2) f))) *
            ((n + 1)! * Real.exp (l ^ 2 * (∑ k ∈ range n, c (k + 1) ^ 2) / 8)) := by
          rw [← sum_mul, mul_sum, mul_sum]
          congr 1
          refine sum_congr rfl fun p _ => ?_
          field_simp
      _ ≤ (n + 2 : ℝ) * Real.exp (l ^ 2 * c 0 ^ 2 / 8) *
            ((n + 1)! * Real.exp (l ^ 2 * (∑ k ∈ range n, c (k + 1) ^ 2) / 8)) := by
          gcongr
      _ = (n + 2)! * Real.exp (l ^ 2 * (∑ k ∈ range (n + 1), c k ^ 2) / 8) := by
          rw [sum_range_succ', Nat.factorial_succ (n + 1)]
          push_cast
          rw [show l ^ 2 * (∑ k ∈ range n, c (k + 1) ^ 2 + c 0 ^ 2) / 8 =
            l ^ 2 * c 0 ^ 2 / 8 + l ^ 2 * (∑ k ∈ range n, c (k + 1) ^ 2) / 8 by ring,
            Real.exp_add]
          ring

-- The exponential moment for every number of places.
private lemma mgf_le {n : ℕ} {f : Perm (Fin n) → ℝ} {c : ℕ → ℝ}
    (hf : ∀ σ (k l : Fin n), k < l → |f (σ * swap k l) - f σ| ≤ c k) (l : ℝ) :
    ∑ σ, Real.exp (l * (f σ - orderMean n f)) ≤
      n ! * Real.exp (l ^ 2 * (∑ k ∈ range (n - 1), c k ^ 2) / 8) := by
  rcases n with _ | n
  · simp [orderMean]
  · simpa using mgf_succ n f c hf l

-- The count of a tail from the exponential moment.
private lemma card_tail_le {n : ℕ} {F : Perm (Fin n) → ℝ} {V t : ℝ} (hV : 0 ≤ V) (ht : 0 ≤ t)
    (hmgf : ∀ l : ℝ, ∑ σ, Real.exp (l * F σ) ≤ n ! * Real.exp (l ^ 2 * V / 8)) :
    (#{σ | t ≤ F σ} : ℝ) ≤ n ! * Real.exp (-2 * t ^ 2 / V) := by
  have hcard : (#{σ | t ≤ F σ} : ℝ) ≤ n ! := by
    have := card_filter_le (univ : Finset (Perm (Fin n))) (fun σ => t ≤ F σ)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at this
    exact_mod_cast this
  rcases hV.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, Real.exp_zero, mul_one]; exact hcard
  set l := 4 * t / V
  have hl : 0 ≤ l := div_nonneg (by linarith) hV
  have h1 : (#{σ | t ≤ F σ} : ℝ) * Real.exp (l * t) ≤ ∑ σ, Real.exp (l * F σ) := by
    calc (#{σ | t ≤ F σ} : ℝ) * Real.exp (l * t) = ∑ σ ∈ univ.filter (fun σ => t ≤ F σ),
          Real.exp (l * t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ univ.filter (fun σ => t ≤ F σ), Real.exp (l * F σ) :=
          sum_le_sum fun σ hσ => Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (mem_filter.1 hσ).2 hl)
      _ ≤ ∑ σ, Real.exp (l * F σ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ => (Real.exp_pos _).le
  have h2 := h1.trans (hmgf l)
  have h3 : Real.exp (l ^ 2 * V / 8) = Real.exp (-2 * t ^ 2 / V) * Real.exp (l * t) := by
    rw [← Real.exp_add]
    congr 1
    simp only [l]
    field_simp
    ring
  rw [h3, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (Real.exp_pos _)

-- Both tails with any bound `V ≥ ∑ c_k²` in place of `∑ c_k²`.
private lemma tails_le {n : ℕ} {f : Perm (Fin n) → ℝ} {c : ℕ → ℝ} {V : ℝ}
    (hf : ∀ σ (k l : Fin n), k < l → |f (σ * swap k l) - f σ| ≤ c k)
    (hV : ∑ k ∈ range (n - 1), c k ^ 2 ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    (#{σ | t ≤ f σ - orderMean n f} : ℝ) ≤ n ! * Real.exp (-2 * t ^ 2 / V) ∧
    (#{σ | t ≤ orderMean n f - f σ} : ℝ) ≤ n ! * Real.exp (-2 * t ^ 2 / V) := by
  have hV0 : 0 ≤ V := (sum_nonneg fun _ _ => sq_nonneg _).trans hV
  have hmono : ∀ l : ℝ, Real.exp (l ^ 2 * (∑ k ∈ range (n - 1), c k ^ 2) / 8) ≤
      Real.exp (l ^ 2 * V / 8) := fun l => Real.exp_le_exp.2 (by gcongr)
  have hn : (0 : ℝ) ≤ n ! := by positivity
  refine ⟨card_tail_le hV0 ht fun l => (mgf_le hf l).trans
    (mul_le_mul_of_nonneg_left (hmono l) hn), ?_⟩
  have hneg : ∀ σ (k l : Fin n), k < l →
      |(fun σ => -f σ) (σ * swap k l) - (fun σ => -f σ) σ| ≤ c k := fun σ k l hkl => by
    have := hf σ k l hkl
    rw [abs_sub_comm] at this
    simpa only [neg_sub_neg] using this
  have hm : orderMean n (fun σ => -f σ) = -orderMean n f := by
    simp [orderMean, neg_div]
  refine card_tail_le (F := fun σ => orderMean n f - f σ) hV0 ht fun l => ?_
  have := (mgf_le (f := fun σ => -f σ) hneg l).trans (mul_le_mul_of_nonneg_left (hmono l) hn)
  rw [hm] at this
  convert this using 3 with σ
  ring

/-- **For a uniformly random order $\sigma$ of $n$ examples and a score $f$ with $|f(\sigma \circ
(k\ l)) - f(\sigma)| \le c_k$ for all orders and places $k < l$, with $V = \sum_{k < n - 1} c_k^2$:
$E\,e^{\lambda(f - E f)} \le e^{\lambda^2 V/8}$ for every real $\lambda$, and for $t \ge 0$ at most
$n!\,e^{-2t^2/V}$ orders have $f - E f \ge t$, and the same upper bound holds for the number of
orders with $E f - f \ge t$.** Let $f$ be a real function of the permutations $\sigma$ of $\{0,
\dots, n - 1\}$ and $c_k$ real numbers with $|f(\sigma \circ (k\ l)) - f(\sigma)| \le c_k$ for every
$\sigma$ and all places $k < l$, where $\sigma \circ (k\ l)$ exchanges the examples at the places
$k$ and $l$. Let $E[g] = \frac{1}{n!} \sum_\sigma g(\sigma)$ and $V = \sum_{k=0}^{n-2} c_k^2$. Then:

1. $E[e^{\lambda (f - E f)}] \le \exp(\lambda^2 V / 8)$ for every real $\lambda$;
2. $\#\{\sigma : f(\sigma) - E f \ge t\} \le n!\,\exp(-2t^2/V)$ for every $t \ge 0$;
3. $\#\{\sigma : E f - f(\sigma) \ge t\} \le n!\,\exp(-2t^2/V)$ for every $t \ge 0$.

When $V = 0$ the bounds of items 2 and 3 read $n!$.

Source: derived here, except that when $n \ge 2$ and $c_k = 0$ for $1 \le k < n - 1$, for instance
for $n = 2$, $f$ depends only on the example $\sigma(0)$ at the place $0$, one value drawn
uniformly, which changes $f$ by at most $c_0$, and items 1 to 3 are the case of one coordinate of
McDiarmid's inequality: C. McDiarmid, *On the method of bounded differences*, Surveys in
Combinatorics 1989, London Mathematical Society Lecture Note Series 141, Cambridge University Press,
1989, 148–188 (not read; unverified); M. J. Wainwright, *High-Dimensional Statistics: A
Non-Asymptotic Viewpoint*, Cambridge University Press, 2019, §2.2 (the bounded differences
inequality) (not read; unverified). A concentration inequality of this kind, for functions of a
uniformly random permutation that change by a bounded amount under the exchange of two places, is
known: B. Maurey, *Construction de suites symétriques*, Comptes Rendus de l'Académie des Sciences
288 (1979), 679–681 (not read; unverified); derived here are the bounds $c_k$ that depend on the
place and the exponent $2t^2/V$, with their proofs. -/
theorem exchange_concentration {n : ℕ} {f : Perm (Fin n) → ℝ} {c : ℕ → ℝ}
    (hf : ∀ σ (k l : Fin n), k < l → |f (σ * swap k l) - f σ| ≤ c k) :
    (∀ l : ℝ, orderMean n (fun σ => Real.exp (l * (f σ - orderMean n f))) ≤
      Real.exp (l ^ 2 * (∑ k ∈ range (n - 1), c k ^ 2) / 8)) ∧
    (∀ t : ℝ, 0 ≤ t → (#{σ | t ≤ f σ - orderMean n f} : ℝ) ≤
      n ! * Real.exp (-2 * t ^ 2 / ∑ k ∈ range (n - 1), c k ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t → (#{σ | t ≤ orderMean n f - f σ} : ℝ) ≤
      n ! * Real.exp (-2 * t ^ 2 / ∑ k ∈ range (n - 1), c k ^ 2)) := by
  have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  refine ⟨fun l => ?_, fun t ht => (tails_le hf le_rfl ht).1, fun t ht => (tails_le hf le_rfl ht).2⟩
  rw [orderMean, div_le_iff₀ hn, mul_comm]; exact mgf_le hf l

/-- **For a uniformly random order of $n$ examples and a score $f$ that every exchange of two places
changes by at most $c$: for $t \ge 0$ at most $n!\,e^{-2t^2/((n - 1)c^2)}$ orders have $f - E f \ge
t$, the same upper bound holds for the number of orders with $E f - f \ge t$, and for $n \ge 2$,
$c > 0$ and $0 < \delta \le 1$ at most $\delta\,n!$ orders have $|f - E f| \ge c\sqrt{(n -
1)\log(2/\delta)/2}$.** Let $f$ be a real function of the permutations $\sigma$ of $\{0, \dots, n -
1\}$ and $c$ a real number with $|f(\sigma \circ (k\ l)) - f(\sigma)| \le c$ for every $\sigma$ and
all places $k < l$, and let $E f = \frac{1}{n!} \sum_\sigma f(\sigma)$. Then:

1. $\#\{\sigma : f(\sigma) - E f \ge t\} \le n!\,\exp(-2t^2/((n - 1)c^2))$ for every $t \ge 0$;
2. $\#\{\sigma : E f - f(\sigma) \ge t\} \le n!\,\exp(-2t^2/((n - 1)c^2))$ for every $t \ge 0$;
3. if $n \ge 2$ and $c > 0$, then for every $0 < \delta \le 1$,
   $\#\{\sigma : |f(\sigma) - E f| \ge c\sqrt{(n - 1)\log(2/\delta)/2}\} \le \delta\,n!$.

Here $n - 1$ is $0$ for $n = 0$; when $(n - 1)c^2 = 0$ the bounds of items 1 and 2 read $n!$.

Source: derived here, except that for $n = 2$, where the order is one fair choice between two
orders, items 1 and 2 are the case of one coordinate of McDiarmid's inequality: C. McDiarmid, *On
the method of bounded differences*, Surveys in Combinatorics 1989, London Mathematical Society
Lecture Note Series 141, Cambridge University Press, 1989, 148–188 (not read; unverified); M. J.
Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University Press,
2019, §2.2 (the bounded differences inequality) (not read; unverified). -/
theorem one_constant {n : ℕ} {f : Perm (Fin n) → ℝ} {c : ℝ}
    (hf : ∀ σ (k l : Fin n), k < l → |f (σ * swap k l) - f σ| ≤ c) :
    (∀ t : ℝ, 0 ≤ t → (#{σ | t ≤ f σ - orderMean n f} : ℝ) ≤
      n ! * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) * c ^ 2))) ∧
    (∀ t : ℝ, 0 ≤ t → (#{σ | t ≤ orderMean n f - f σ} : ℝ) ≤
      n ! * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) * c ^ 2))) ∧
    (2 ≤ n → 0 < c → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (#{σ | c * √((n - 1 : ℕ) * Real.log (2 / δ) / 2) ≤ |f σ - orderMean n f|} : ℝ) ≤
        δ * n !) := by
  have hV : ∑ k ∈ range (n - 1), (fun _ => c) k ^ 2 ≤ (n - 1 : ℕ) * c ^ 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
  have htails := fun t (ht : (0 : ℝ) ≤ t) => tails_le (c := fun _ => c) hf hV ht
  refine ⟨fun t ht => (htails t ht).1, fun t ht => (htails t ht).2, fun hn hc δ hδ hδ1 => ?_⟩
  set T := c * √((n - 1 : ℕ) * Real.log (2 / δ) / 2) with hT
  have hn1 : (1 : ℝ) ≤ (n - 1 : ℕ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hlog : 0 < Real.log (2 / δ) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have harg : 0 ≤ ((n - 1 : ℕ) : ℝ) * Real.log (2 / δ) / 2 := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hexp : Real.exp (-2 * T ^ 2 / ((n - 1 : ℕ) * c ^ 2)) = δ / 2 := by
    rw [hT, mul_pow, Real.sq_sqrt harg]
    rw [show -2 * (c ^ 2 * (((n - 1 : ℕ) : ℝ) * Real.log (2 / δ) / 2)) /
        (((n - 1 : ℕ) : ℝ) * c ^ 2) = -Real.log (2 / δ) by
      field_simp]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hsub : univ.filter (fun σ => T ≤ |f σ - orderMean n f|) ⊆
      univ.filter (fun σ => T ≤ f σ - orderMean n f) ∪
        univ.filter (fun σ => T ≤ orderMean n f - f σ) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, mem_union] at hσ ⊢
    rcases le_abs'.1 hσ with h | h
    · right; linarith
    · left; exact h
  calc (#{σ | T ≤ |f σ - orderMean n f|} : ℝ)
      ≤ (#{σ | T ≤ f σ - orderMean n f} : ℝ) + #{σ | T ≤ orderMean n f - f σ} := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ n ! * (δ / 2) + n ! * (δ / 2) := by
        rw [← hexp]; exact add_le_add (htails T hT0).1 (htails T hT0).2
    _ = δ * n ! := by ring

-- Each place holds each example equally often.
private lemma sum_perm_apply {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    ∑ σ : Perm (Fin n), y (σ k) = (n - 1)! * ∑ i, y i := by
  have hsame : ∀ k', ∑ σ : Perm (Fin n), y (σ k') = ∑ σ : Perm (Fin n), y (σ k) := by
    intro k'
    refine Fintype.sum_equiv (Equiv.mulRight (swap k k')) _ _ fun σ => ?_
    simp
  have htot : (n : ℝ) * ∑ σ : Perm (Fin n), y (σ k) = n ! * ∑ i, y i := by
    calc (n : ℝ) * ∑ σ : Perm (Fin n), y (σ k) = ∑ k' : Fin n, ∑ σ : Perm (Fin n), y (σ k') := by
          rw [Finset.sum_congr rfl fun k' _ => hsame k', sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ∑ σ : Perm (Fin n), ∑ i, y i := by
          rw [sum_comm]; exact sum_congr rfl fun σ _ => Equiv.sum_comp σ y
      _ = n ! * ∑ i, y i := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
  rw [Nat.factorial_succ] at htot
  push_cast at htot
  simp only [Nat.add_sub_cancel]
  have : (m + 1 : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linarith

-- Two places hold each ordered pair of distinct examples equally often.
private lemma sum_perm_apply_mul {n : ℕ} (y : Fin n → ℝ) {k k' : Fin n} (hkk : k ≠ k') :
    ∑ σ : Perm (Fin n), y (σ k) * y (σ k') = (n - 2)! * ((∑ i, y i) ^ 2 - ∑ i, y i ^ 2) := by
  have hsame : ∀ j, j ≠ k → ∑ σ : Perm (Fin n), y (σ k) * y (σ j) =
      ∑ σ : Perm (Fin n), y (σ k) * y (σ k') := by
    intro j hj
    refine Fintype.sum_equiv (Equiv.mulRight (swap j k')) _ _ fun σ => ?_
    simp [swap_apply_of_ne_of_ne (Ne.symm hj) hkk]
  have h1 : ∑ j, ∑ σ : Perm (Fin n), y (σ k) * y (σ j) = (n - 1)! * (∑ i, y i) ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum, Equiv.sum_comp]
    rw [← sum_mul, sum_perm_apply, sq, mul_assoc]
  have h2 : ∑ j, ∑ σ : Perm (Fin n), y (σ k) * y (σ j) =
      (n - 1)! * ∑ i, y i ^ 2 + (n - 1 : ℕ) * ∑ σ : Perm (Fin n), y (σ k) * y (σ k') := by
    rw [← add_sum_erase _ _ (mem_univ k)]
    congr 1
    · have := sum_perm_apply (fun i => y i ^ 2) k
      simp only [sq] at this ⊢
      exact this
    · rw [sum_congr rfl fun j hj => hsame j (ne_of_mem_erase hj), sum_const, card_erase_of_mem
        (mem_univ k), card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
    have := k.isLt; have := k'.isLt
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · exact k.elim0
      · exact absurd (Subsingleton.elim k k') hkk
    · omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at h1 h2 ⊢
  rw [Nat.factorial_succ] at h1 h2
  push_cast at h1 h2
  have : (m + 1 : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linear_combination h1 - h2


-- The second moment of a sum over a set of places of centred values.
private lemma sum_sq_places {n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin n)) (y : Fin n → ℝ)
    (hy : ∑ i, y i = 0) :
    ∑ σ : Perm (Fin n), (∑ k ∈ A, y (σ k)) ^ 2 =
      n ! * (#A * (n - #A)) / (n * (n - 1)) * ∑ i, y i ^ 2 := by
  have hpair : ∀ k ∈ A, ∀ k' ∈ A, ∑ σ : Perm (Fin n), y (σ k) * y (σ k') =
      if k = k' then (n - 1)! * ∑ i, y i ^ 2 else -((n - 2)! * ∑ i, y i ^ 2) := by
    intro k _ k' _
    split_ifs with h
    · subst h
      have := sum_perm_apply (fun i => y i ^ 2) k
      simp only [sq] at this ⊢
      exact this
    · rw [sum_perm_apply_mul y h, hy]; ring
  calc ∑ σ : Perm (Fin n), (∑ k ∈ A, y (σ k)) ^ 2
      = ∑ k ∈ A, ∑ k' ∈ A, ∑ σ : Perm (Fin n), y (σ k) * y (σ k') := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
    _ = ∑ k ∈ A, ((n - 1)! * ∑ i, y i ^ 2 - (#A - 1 : ℝ) * ((n - 2)! * ∑ i, y i ^ 2)) := by
        refine sum_congr rfl fun k hk => ?_
        rw [sum_congr rfl (hpair k hk)]
        have : ∑ k' ∈ A, (if k = k' then (n - 1)! * ∑ i, y i ^ 2 else
            -((n - 2)! * ∑ i, y i ^ 2)) = ((n - 1)! * ∑ i, y i ^ 2) +
            (#A - 1 : ℝ) * -((n - 2)! * ∑ i, y i ^ 2) := by
          have e1 : (if k = k then (n - 1)! * ∑ i, y i ^ 2 else -((n - 2)! * ∑ i, y i ^ 2)) =
              (n - 1)! * ∑ i, y i ^ 2 := by simp
          have e2 : ∀ j ∈ A.erase k, (if k = j then (n - 1)! * ∑ i, y i ^ 2 else
              -((n - 2)! * ∑ i, y i ^ 2)) = -((n - 2)! * ∑ i, y i ^ 2) := fun j hj => by
            simp [Ne.symm (ne_of_mem_erase hj)]
          rw [← add_sum_erase _ _ hk, e1, sum_congr rfl e2, sum_const,
            card_erase_of_mem hk, nsmul_eq_mul]
          have : 1 ≤ #A := card_pos.2 ⟨k, hk⟩
          push_cast [this]
          ring
        rw [this]; ring
    _ = n ! * (#A * (n - #A)) / (n * (n - 1)) * ∑ i, y i ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [sum_const, nsmul_eq_mul, show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
        have hden : ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) - 1) = (m + 2) * (m + 1) := by
          push_cast; ring
        have hfac : ((m + 2)! : ℝ) = (m + 2) * (m + 1) * m ! := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have hfac1 : ((m + 1)! : ℝ) = (m + 1) * m ! := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hden, hfac, hfac1]
        have hpos : ((m : ℝ) + 2) * (m + 1) ≠ 0 := by positivity
        rw [show ((m : ℝ) + 2) * (m + 1) * m ! * (#A * ((m + 2 : ℕ) - #A)) / ((m + 2) * (m + 1)) =
          m ! * (#A * ((m + 2 : ℕ) - #A)) by field_simp]
        push_cast
        ring

/-- **For values $x_i \in [a, b]$, weights $w_0 \ge w_1 \ge \dots \ge w_{n-1}$ and a uniformly
random order $\sigma$ of $n$ examples, the weighted sum $F = \sum_k w_k x_{\sigma(k)}$ changes by at
most $(w_k - w_{n-1})(b - a)$ under the exchange of the places $k < l$, its mean is $(\sum_k
w_k)(\sum_i x_i)/n$, and for $t \ge 0$ at most $n!\,\exp(-2t^2/((b - a)^2 \sum_{k < n - 1} (w_k -
w_{n-1})^2))$ orders have $F$ at least $t$ above its mean, and the same upper bound holds for the
number of orders with $F$ at least $t$ below its mean.** Let $x_0, \dots, x_{n-1}$ be real numbers
in $[a, b]$, let $w_k$ be real numbers with $w_l \le w_k$ for $k \le l < n$, let $F(\sigma) =
\sum_{k=0}^{n-1} w_k x_{\sigma(k)}$ for the permutations $\sigma$ of $\{0, \dots, n - 1\}$, $m_F =
(\sum_k w_k)(\sum_i x_i)/n$ and $V = (b - a)^2 \sum_{k=0}^{n-2} (w_k - w_{n-1})^2$. Then:

1. $|F(\sigma \circ (k\ l)) - F(\sigma)| \le (w_k - w_{n-1})(b - a)$ for every $\sigma$ and all
   places $k < l$;
2. $\frac{1}{n!} \sum_\sigma F(\sigma) = m_F$;
3. $\#\{\sigma : F(\sigma) - m_F \ge t\} \le n!\,\exp(-2t^2/V)$ for every $t \ge 0$;
4. $\#\{\sigma : m_F - F(\sigma) \ge t\} \le n!\,\exp(-2t^2/V)$ for every $t \ge 0$.

When $V = 0$ the bounds of items 3 and 4 read $n!$.

Source: For $n \ge 2$ and weights $w_0 \ge w_1 = \dots = w_{n-1}$, where $F - w_1 \sum_i x_i =
(w_0 - w_1) x_{\sigma(0)}$ is a multiple of one value drawn uniformly, items 3 and 4 are the case of
one variable of Hoeffding's inequality for averages: for the upper tail, F. Bach, *Learning Theory
from First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0,
1]$) and the first bullet after Corollary 1.1 (the range $[a, b]$) (not read; unverified); W.
Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified); for the lower tail,
W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2, applied to $-Z_i$ (not read;
unverified); F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1,
proof of Corollary 1.1 (not read; unverified). For the weights $1$ at the first $m$ places and $0$
at the others, $1 \le m \le n$, item 2 is a case, through the set of the examples at the first $m$
places, which is a uniformly random set of $m$ examples, of the mean of the sample mean under simple
random sampling without replacement: Penn State STAT 506 Sampling Theory and Methods, Lesson 1,
Section 1.3 "Estimating Population Mean and Total under SRS" (not read; unverified). More generally,
for $1 \le m < n$ and weights $u$ at the first $m$ places and $v < u$ elsewhere, $F = v\sum_i x_i +
(u-v)\sum_{k<m}x_{\sigma(k)}$. For $a < b$, items 3 and 4 in this case are Hoeffding’s bounds for
sampling without replacement, applied to the values and their negatives: W. Hoeffding, J. Amer.
Statist. Assoc. 58 (1963), Theorem 2 and the comparison for sampling without replacement in §6 (not
read; unverified). Derived here: the exchange estimate and the extension to general nonincreasing
weights. -/
theorem decreasing_weights {n : ℕ} {w : ℕ → ℝ} (hw : ∀ k l, k ≤ l → l < n → w l ≤ w k)
    {x : Fin n → ℝ} {a b : ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) :
    (∀ (σ : Perm (Fin n)) (k l : Fin n), k < l →
      |∑ j : Fin n, w j * x ((σ * swap k l) j) - ∑ j : Fin n, w j * x (σ j)| ≤
        (w k - w (n - 1)) * (b - a)) ∧
    orderMean n (fun σ => ∑ j : Fin n, w j * x (σ j)) = (∑ j : Fin n, w j) * (∑ i, x i) / n ∧
    (∀ t : ℝ, 0 ≤ t → (#{σ : Perm (Fin n) | t ≤ ∑ j : Fin n, w j * x (σ j) -
        (∑ j : Fin n, w j) * (∑ i, x i) / n} : ℝ) ≤
      n ! * Real.exp (-2 * t ^ 2 /
        ((b - a) ^ 2 * ∑ k ∈ range (n - 1), (w k - w (n - 1)) ^ 2))) ∧
    (∀ t : ℝ, 0 ≤ t → (#{σ : Perm (Fin n) | t ≤ (∑ j : Fin n, w j) * (∑ i, x i) / n -
        ∑ j : Fin n, w j * x (σ j)} : ℝ) ≤
      n ! * Real.exp (-2 * t ^ 2 /
        ((b - a) ^ 2 * ∑ k ∈ range (n - 1), (w k - w (n - 1)) ^ 2))) := by
  set f : Perm (Fin n) → ℝ := fun σ => ∑ j : Fin n, w j * x (σ j) with hfdef
  have hdiff : ∀ (σ : Perm (Fin n)) (k l : Fin n), k < l →
      |f (σ * swap k l) - f σ| ≤ (w k - w (n - 1)) * (b - a) := by
    intro σ k l hkl
    have hkl' : (k : ℕ) ≤ l := le_of_lt hkl
    have hab : 0 ≤ b - a := by have := hx k; linarith [this.1, this.2]
    have hreindex : f (σ * swap k l) = ∑ j : Fin n, w (swap k l j) * x (σ j) := by
      simp only [hfdef, Perm.mul_apply]
      exact (Fintype.sum_equiv (swap k l) _ _ fun j => by simp).trans rfl
    have heq : f (σ * swap k l) - f σ = (w k - w l) * (x (σ l) - x (σ k)) := by
      rw [hreindex, hfdef, ← sum_sub_distrib]
      rw [Finset.sum_eq_add k l (ne_of_lt hkl) (fun j _ hj => by
        rw [swap_apply_of_ne_of_ne hj.1 hj.2]; ring) (by simp) (by simp)]
      simp only [swap_apply_left, swap_apply_right]
      ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith [hw k l hkl' l.isLt])]
    have h1 : |x (σ l) - x (σ k)| ≤ b - a := by
      have := hx (σ l); have := hx (σ k)
      rw [abs_le]; constructor <;> linarith [(hx (σ l)).1, (hx (σ l)).2, (hx (σ k)).1,
        (hx (σ k)).2]
    have h2 : w k - w l ≤ w k - w (n - 1) := by
      linarith [hw l (n - 1) (by omega) (by omega)]
    calc (w k - w l) * |x (σ l) - x (σ k)| ≤ (w k - w l) * (b - a) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hw k l hkl' l.isLt])
      _ ≤ (w k - w (n - 1)) * (b - a) := mul_le_mul_of_nonneg_right h2 hab
  have hmean : orderMean n f = (∑ j : Fin n, w j) * (∑ i, x i) / n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp [orderMean, hfdef]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [orderMean, hfdef]
    rw [sum_comm]
    simp only [← mul_sum, sum_perm_apply]
    rw [← sum_mul, Nat.factorial_succ]
    push_cast
    field_simp
  have hV : ∑ k ∈ range (n - 1), ((fun k => (w k - w (n - 1)) * (b - a)) k) ^ 2 ≤
      (b - a) ^ 2 * ∑ k ∈ range (n - 1), (w k - w (n - 1)) ^ 2 := by
    rw [mul_sum]; exact le_of_eq (sum_congr rfl fun k _ => by ring)
  refine ⟨hdiff, hmean, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← hmean]; exact (tails_le (c := fun k => (w k - w (n - 1)) * (b - a)) hdiff hV ht).1
  · rw [← hmean]; exact (tails_le (c := fun k => (w k - w (n - 1)) * (b - a)) hdiff hV ht).2


-- The sum over the first `m` places as a weighted sum.
private lemma sum_first_eq {n m : ℕ} (x : Fin n → ℝ) (σ : Perm (Fin n)) :
    ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), x (σ j) =
      ∑ j : Fin n, (fun k : ℕ => if k < m then (1 : ℝ) else 0) j * x (σ j) := by
  rw [sum_filter]
  exact sum_congr rfl fun j _ => by simp only [ite_mul, one_mul, zero_mul]

/-- **For values $x_i \in [a, b]$, $m \le n$ and a uniformly random order $\sigma$ of $n$ examples,
the sum $S = \sum_{k < m} x_{\sigma(k)}$ over the first $m$ places changes by at most $b - a$ under
the exchange of the places $k < l$ when $k < m$, and not at all when $k \ge m$; its mean is $(m/n)
\sum_i x_i$; for $n \ge 2$ its variance is $\frac{m(n - m)}{n(n - 1)} \sum_i (x_i - \bar x)^2$; and
for $t \ge 0$ at most $n!\,e^{-2t^2/(m(b - a)^2)}$ orders have $S$ at least $t$ above its mean, and
the same upper bound holds for the number of orders with $S$ at least $t$ below its mean.** Let
$x_0, \dots, x_{n-1}$ be real numbers in $[a, b]$, $m \le n$, $S(\sigma) = \sum_{k=0}^{m-1}
x_{\sigma(k)}$ for the permutations $\sigma$ of $\{0, \dots, n - 1\}$, $\bar x = \frac1n \sum_i x_i$
and $m_S = (m/n) \sum_i x_i$. Then:

1. $|S(\sigma \circ (k\ l)) - S(\sigma)|$ is at most $b - a$ if $k < m$ and at most $0$ if
   $k \ge m$, for every $\sigma$ and all places $k < l$;
2. $\frac{1}{n!} \sum_\sigma S(\sigma) = m_S$;
3. if $n \ge 2$, then $\frac{1}{n!} \sum_\sigma (S(\sigma) - m_S)^2$ equals
   $\frac{m(n - m)}{n(n - 1)} \sum_i (x_i - \bar x)^2$;
4. $\#\{\sigma : S(\sigma) - m_S \ge t\} \le n!\,\exp(-2t^2/(m(b - a)^2))$ for every $t \ge 0$;
5. $\#\{\sigma : m_S - S(\sigma) \ge t\} \le n!\,\exp(-2t^2/(m(b - a)^2))$ for every $t \ge 0$.

When $m(b - a)^2 = 0$ the bounds of items 4 and 5 read $n!$.

Source: For $1 \le m \le n$, items 2 and 3 (for $n \ge 2$) are cases, through the set of the
examples at the first $m$ places, which is a uniformly random set of $m$ examples, of the mean and
the variance of the sample mean under simple random sampling without replacement: Penn State STAT
506 Sampling Theory and Methods, Lesson 1, Section 1.3 "Estimating Population Mean and Total under
SRS" (not read; unverified); S. K. Thompson, *Sampling*, Wiley, Section 2.6, for the variance proof
(not read; unverified); for values $x_i \in \{0, 1\}$, through the number $S$ of ones at the first
$m$ places, which has a hypergeometric law, also cases of the mean and the variance of the
hypergeometric law: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I,
3rd ed., Wiley (1968), §II.6 (not read; unverified). For $m = 1$, where $S = x_{\sigma(0)}$ is one
value drawn uniformly, items 4 and 5 are the case of one variable of Hoeffding's inequality for
averages: for the upper tail, F. Bach, *Learning Theory from First Principles*, MIT Press (2024),
Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$) and the first bullet after Corollary
1.1 (the range $[a, b]$) (not read; unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963),
Theorem 2 (not read; unverified); for the lower tail, W. Hoeffding, J. Amer. Statist. Assoc. 58
(1963), Theorem 2, applied to $-Z_i$ (not read; unverified); F. Bach, *Learning Theory from First
Principles*, MIT Press (2024), Section 1.2.1, proof of Corollary 1.1 (not read; unverified). For all
$1 \le m \le n$ and $a < b$, items 4 and 5 are Hoeffding’s bounds for sampling without replacement,
applied to the values and their negatives: W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem
2 and the comparison for sampling without replacement in §6 (not read; unverified). Derived here:
item 1 and the deduction of the tails from the exchange bound. -/
theorem first_places {n m : ℕ} (hm : m ≤ n) {x : Fin n → ℝ} {a b : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) :
    (∀ (σ : Perm (Fin n)) (k l : Fin n), k < l →
      |∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), x ((σ * swap k l) j) -
        ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), x (σ j)| ≤
        if (k : ℕ) < m then b - a else 0) ∧
    orderMean n (fun σ => ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), x (σ j)) =
      m / n * ∑ i, x i ∧
    (2 ≤ n → orderMean n (fun σ => (∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), x (σ j) -
      m / n * ∑ i, x i) ^ 2) = m * (n - m) / (n * (n - 1)) * ∑ i, (x i - (∑ j, x j) / n) ^ 2) ∧
    (∀ t : ℝ, 0 ≤ t → (#{σ : Perm (Fin n) |
        t ≤ ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), x (σ j) - m / n * ∑ i, x i} : ℝ) ≤
        n ! * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2))) ∧
    (∀ t : ℝ, 0 ≤ t → (#{σ : Perm (Fin n) | t ≤ m / n * ∑ i, x i -
        ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m), x (σ j)} : ℝ) ≤
        n ! * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2))) := by
  set A := univ.filter (fun j : Fin n => (j : ℕ) < m) with hA
  set w : ℕ → ℝ := fun k => if k < m then (1 : ℝ) else 0 with hwdef
  have hw : ∀ k l, k ≤ l → l < n → w l ≤ w k := by
    intro k l hkl _
    simp only [hwdef]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hcardA : #A = m := by rw [hA, Fin.card_filter_val_lt, min_eq_right hm]
  have hsumw : ∑ j : Fin n, w j = m := by
    simp only [hwdef]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcardA
  obtain ⟨hd, hmean, -, -⟩ := decreasing_weights hw hx
  have hf : ∀ (σ : Perm (Fin n)) (k l : Fin n), k < l →
      |∑ j ∈ A, x ((σ * swap k l) j) - ∑ j ∈ A, x (σ j)| ≤ if (k : ℕ) < m then b - a else 0 := by
    intro σ k l hkl
    rw [sum_first_eq, sum_first_eq]
    refine (hd σ k l hkl).trans ?_
    have hab : 0 ≤ b - a := by have := hx k; linarith [this.1, this.2]
    simp only [hwdef]
    split_ifs <;> linarith
  have hm' : orderMean n (fun σ => ∑ j ∈ A, x (σ j)) = m / n * ∑ i, x i := by
    rw [show (fun σ => ∑ j ∈ A, x (σ j)) = (fun σ => ∑ j : Fin n, w j * x (σ j)) from
      funext fun σ => sum_first_eq x σ, hmean, hsumw]
    ring
  have hV : ∑ k ∈ range (n - 1), (fun k : ℕ => if k < m then b - a else 0) k ^ 2 ≤
      m * (b - a) ^ 2 := by
    calc ∑ k ∈ range (n - 1), (fun k : ℕ => if k < m then b - a else 0) k ^ 2
        = ∑ k ∈ (range (n - 1)).filter (· < m), (b - a) ^ 2 := by
          rw [sum_filter]; exact sum_congr rfl fun k _ => by by_cases h : k < m <;> simp [h]
      _ ≤ ∑ k ∈ range m, (b - a) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun k hk => by simp at hk ⊢; omega)
            fun _ _ _ => sq_nonneg _
      _ = m * (b - a) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  refine ⟨hf, hm', fun hn => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · set y : Fin n → ℝ := fun i => x i - (∑ j, x j) / n with hy
    have hy0 : ∑ i, y i = 0 := by
      simp only [hy, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hrw : ∀ σ : Perm (Fin n), ∑ j ∈ A, x (σ j) - m / n * ∑ i, x i = ∑ k ∈ A, y (σ k) := by
      intro σ
      simp only [hy, sum_sub_distrib, sum_const, hcardA, nsmul_eq_mul]
      ring
    simp only [orderMean, hrw]
    rw [sum_sq_places hn A y hy0, hcardA]
    have hyy : ∑ i, y i ^ 2 = ∑ i, (x i - (∑ j, x j) / n) ^ 2 := rfl
    have : (n ! : ℝ) ≠ 0 := by positivity
    rw [hyy]
    field_simp
  · rw [← hm']; exact (tails_le hf hV ht).1
  · rw [← hm']; exact (tails_le hf hV ht).2

/-- **For $n = 2m$ examples, $m \ge 1$, the values $x_i = 1$ for $i < m$ and $x_i = 0$ otherwise,
and a uniformly random order $\sigma$, the sum $S = \sum_{k < m} x_{\sigma(k)}$ changes by at most
$1$ under the exchange of the places $k < l$ when $k < m$ and not at all otherwise, so
$\sum_{k < 2m - 1} c_k^2 = m$; its mean is $m/2$ and its variance is $m^2/(4(2m - 1))$, at least
$m/8$.** Let $m \ge 1$, $x_i = 1$ for $i < m$ and $x_i = 0$ for $m \le i < 2m$, and
$S(\sigma) = \sum_{k=0}^{m-1} x_{\sigma(k)}$ for the permutations $\sigma$ of
$\{0, \dots, 2m - 1\}$. Let $c_k = 1$ for $k < m$ and $c_k = 0$ otherwise. Then:

1. $|S(\sigma \circ (k\ l)) - S(\sigma)| \le c_k$ for every $\sigma$ and all places $k < l$;
2. $\sum_{k=0}^{2m-2} c_k^2 = m$;
3. $\frac{1}{(2m)!} \sum_\sigma S(\sigma) = m/2$;
4. $\frac{1}{(2m)!} \sum_\sigma (S(\sigma) - m/2)^2 = m^2/(4(2m - 1))$;
5. $m/8 \le m^2/(4(2m - 1))$.

So the root-mean-square deviation of $S$ is at least $\sqrt{m/8}$. For $t \ge 0$, the exchange bound
gives $\exp(-2t^2/m)$ as an upper bound on the share of orders in each tail at $t$.

Source: derived here, except that items 3 and 4 are cases, through the set of the examples at the
first $m$ places, which is a uniformly random set of $m$ of the $2m$ examples, of the mean and the
variance of the sample mean under simple random sampling without replacement: Penn State STAT 506
Sampling Theory and Methods, Lesson 1, Section 1.3 "Estimating Population Mean and Total under SRS"
(not read; unverified); S. K. Thompson, *Sampling*, Wiley, Section 2.6, for the variance proof (not
read; unverified); and, through the number $S$ of ones at the first $m$ places, which has the
hypergeometric law of $m$ draws from $2m$ items of which $m$ are marked, cases of the mean and the
variance of the hypergeometric law: W. Feller, *An Introduction to Probability Theory and Its
Applications*, Vol. I, 3rd ed., Wiley (1968), §II.6 (not read; unverified). -/
theorem half_ones {m : ℕ} (hm : 1 ≤ m) :
    let f : Perm (Fin (2 * m)) → ℝ := fun σ =>
      ∑ j ∈ univ.filter (fun j : Fin (2 * m) => (j : ℕ) < m),
        if ((σ j : Fin (2 * m)) : ℕ) < m then 1 else 0
    (∀ σ (k l : Fin (2 * m)), k < l →
      |f (σ * swap k l) - f σ| ≤ if (k : ℕ) < m then 1 else 0) ∧
    ∑ k ∈ range (2 * m - 1), (if k < m then (1 : ℝ) else 0) ^ 2 = m ∧
    orderMean (2 * m) f = m / 2 ∧
    orderMean (2 * m) (fun σ => (f σ - m / 2) ^ 2) = m ^ 2 / (4 * (2 * m - 1)) ∧
    (m : ℝ) / 8 ≤ m ^ 2 / (4 * (2 * m - 1)) := by
  intro f
  set x : Fin (2 * m) → ℝ := fun i => if (i : ℕ) < m then 1 else 0 with hxdef
  have hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    simp only [hxdef]; split_ifs <;> norm_num
  obtain ⟨h1, h2, h3, -, -⟩ := first_places (n := 2 * m) (m := m) (by omega) hx
  have hsumx : ∑ i, x i = m := by
    simp only [hxdef]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Fin.card_filter_val_lt,
      min_eq_right (by omega)]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2m : (2 * m - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmean : orderMean (2 * m) f = m / 2 := by
    change orderMean (2 * m) (fun σ => ∑ j ∈ _, x (σ j)) = _
    rw [h2, hsumx]; push_cast; field_simp
  refine ⟨fun σ k l hkl => by
    have := h1 σ k l hkl
    rw [show (1 : ℝ) - 0 = 1 by norm_num] at this
    exact this, ?_, hmean, ?_, ?_⟩
  · calc ∑ k ∈ range (2 * m - 1), (if k < m then (1 : ℝ) else 0) ^ 2
        = ∑ k ∈ (range (2 * m - 1)).filter (· < m), (1 : ℝ) := by
          rw [sum_filter]; exact sum_congr rfl fun k _ => by by_cases h : k < m <;> simp [h]
      _ = m := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          have : (range (2 * m - 1)).filter (· < m) = range m := by
            ext k; simp; omega
          rw [this, card_range]
  · have hv := h3 (by omega)
    have hsq : ∑ i, (x i - (∑ j, x j) / (2 * m : ℕ)) ^ 2 = m / 2 := by
      rw [hsumx]
      push_cast
      have : ∀ i, (x i - m / (2 * m)) ^ 2 = 1 / 4 := fun i => by
        simp only [hxdef]
        split_ifs <;> field_simp <;> ring
      rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    change orderMean (2 * m) (fun σ => (∑ j ∈ _, x (σ j) - m / 2) ^ 2) = _
    have hm2 : (m : ℝ) / 2 = m / (2 * m : ℕ) * ∑ i, x i := by
      rw [hsumx]; push_cast; field_simp
    rw [hm2, hv, hsq]
    push_cast
    field_simp
    ring
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith


-- Two sets of the same size are reached from a set of places by equally many orders.
private lemma card_fiber_eq {n m : ℕ} (A : Finset (Fin n)) {S S' : Finset (Fin n)} (hS : #S = m)
    (hS' : #S' = m) :
    #{σ : Perm (Fin n) | A.map σ.toEmbedding = S} =
      #{σ : Perm (Fin n) | A.map σ.toEmbedding = S'} := by
  have hpre := Set.powersetCard.isPretransitive (α := Fin n) (n := m)
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq (⟨S, hS⟩ : Set.powersetCard (Fin n) m) ⟨S', hS'⟩
  have hg' : S.image g = S' := by
    have := congrArg Subtype.val hg
    rw [Set.powersetCard.coe_smul] at this
    simpa [Finset.smul_finset_def, Perm.smul_def] using this
  refine Finset.card_nbij' (fun σ => g * σ) (fun σ => g⁻¹ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [← hg', ← hσ, map_eq_image, map_eq_image, image_image]
    rfl
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [map_eq_image] at hσ ⊢
    have h1 : ⇑(Equiv.toEmbedding (g⁻¹ * σ)) = ⇑g⁻¹ ∘ ⇑(Equiv.toEmbedding σ) := rfl
    rw [h1, ← image_image, hσ, ← hg', image_image]
    simp
  · intro σ _; simp
  · intro σ _; simp

-- Each set of `m` examples is the set at the first `m` places of `m! (n - m)!` orders.
private lemma card_first_places {n m : ℕ} (hm : m ≤ n) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    #{σ : Perm (Fin n) | P ((univ.filter (fun j : Fin n => (j : ℕ) < m)).map σ.toEmbedding)} =
      m ! * (n - m)! * #{S ∈ powersetCard m (univ : Finset (Fin n)) | P S} := by
  set A := univ.filter (fun j : Fin n => (j : ℕ) < m) with hA
  have hcardA : #A = m := by rw [hA, Fin.card_filter_val_lt, min_eq_right hm]
  have hmaps : ∀ σ : Perm (Fin n), A.map σ.toEmbedding ∈ powersetCard m (univ : Finset (Fin n)) :=
    fun σ => mem_powersetCard.2 ⟨subset_univ _, by rw [card_map, hcardA]⟩
  have hN : ∀ S ∈ powersetCard m (univ : Finset (Fin n)),
      #{σ : Perm (Fin n) | A.map σ.toEmbedding = S} =
        #{σ : Perm (Fin n) | A.map σ.toEmbedding = A} := fun S hS =>
    card_fiber_eq A (mem_powersetCard.1 hS).2 hcardA
  have htot : n ! = n.choose m * #{σ : Perm (Fin n) | A.map σ.toEmbedding = A} := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin n))))
      (t := powersetCard m (univ : Finset (Fin n))) (f := fun σ => A.map σ.toEmbedding)
      fun σ _ => hmaps σ
    rw [card_univ, Fintype.card_perm, Fintype.card_fin, sum_congr rfl hN, sum_const,
      card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hN0 : #{σ : Perm (Fin n) | A.map σ.toEmbedding = A} = m ! * (n - m)! := by
    have h2 := Nat.choose_mul_factorial_mul_factorial hm
    have hpos := Nat.choose_pos hm
    rw [mul_assoc] at h2
    exact Nat.eq_of_mul_eq_mul_left hpos (htot.symm.trans h2.symm)
  have h := card_eq_sum_card_fiberwise
    (s := univ.filter (fun σ : Perm (Fin n) => P (A.map σ.toEmbedding)))
    (t := (powersetCard m (univ : Finset (Fin n))).filter P) (f := fun σ => A.map σ.toEmbedding)
    fun σ hσ => mem_filter.2 ⟨hmaps σ, (mem_filter.1 hσ).2⟩
  rw [h]
  have hfib : ∀ S ∈ (powersetCard m (univ : Finset (Fin n))).filter P,
      #{σ ∈ univ.filter (fun σ : Perm (Fin n) => P (A.map σ.toEmbedding)) |
        A.map σ.toEmbedding = S} = m ! * (n - m)! := by
    intro S hS
    rw [← hN0, ← hN S (mem_filter.1 hS).1, filter_filter]
    congr 1
    refine filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hS).2, h⟩⟩
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

/-- **For values $x_i \in [a, b]$ and $m \le n$, every set of $m$ of the $n$ examples is put at the
first $m$ places by $m!\,(n - m)!$ of the $n!$ orders, and among the $\binom{n}{m}$ sets $T$ of $m$
examples, for $t \ge 0$ at most $\binom{n}{m} e^{-2t^2/(m(b - a)^2)}$ have $\sum_{i \in T} x_i -
(m/n) \sum_i x_i \ge t$, and the same upper bound holds for the number of sets with $(m/n) \sum_i
x_i - \sum_{i \in T} x_i \ge t$.** Let $x_0, \dots, x_{n-1}$ be real numbers in $[a, b]$, $m \le n$
and $t \ge 0$. Then:

1. for every set $T$ of $m$ examples, $\#\{\sigma : \{\sigma(0), \dots, \sigma(m - 1)\} = T\}$
   equals $m!\,(n - m)!$;
2. $\#\{T : |T| = m,\ \sum_{i \in T} x_i - (m/n) \sum_i x_i \ge t\}$ is at most
   $\binom{n}{m} \exp(-2t^2/(m(b - a)^2))$;
3. $\#\{T : |T| = m,\ (m/n) \sum_i x_i - \sum_{i \in T} x_i \ge t\}$ is at most
   $\binom{n}{m} \exp(-2t^2/(m(b - a)^2))$.

By item 1, the set of the examples at the first $m$ places of a uniformly random order is a
uniformly random set of $m$ examples. When $m(b - a)^2 = 0$ the bounds read $\binom{n}{m}$.

Source: For $m = 1$, where $T$ is one example drawn uniformly, items 2 and 3 are the case of one
variable of Hoeffding's inequality for averages: for the upper tail, F. Bach, *Learning Theory from
First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$)
and the first bullet after Corollary 1.1 (the range $[a, b]$) (not read; unverified); W. Hoeffding,
J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified); for the lower tail, W.
Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2, applied to $-Z_i$ (not read; unverified);
F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, proof of
Corollary 1.1 (not read; unverified). For all $1 \le m \le n$ and $a < b$, items 2 and 3 are the
count form of Hoeffding’s bounds for sampling without replacement, applied to the values and their
negatives: W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 and the comparison for
sampling without replacement in §6 (not read; unverified). Derived here: the count in item 1 and the
passage from counts of orders to counts of sets. -/
theorem sampling_without_replacement {n m : ℕ} (hm : m ≤ n) {x : Fin n → ℝ} {a b : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (∀ T ∈ powersetCard m (univ : Finset (Fin n)),
      #{σ : Perm (Fin n) | (univ.filter (fun j : Fin n => (j : ℕ) < m)).map σ.toEmbedding = T} =
        m ! * (n - m)!) ∧
    (#{S ∈ powersetCard m (univ : Finset (Fin n)) | t ≤ ∑ i ∈ S, x i - m / n * ∑ i, x i} : ℝ) ≤
      n.choose m * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2)) ∧
    (#{S ∈ powersetCard m (univ : Finset (Fin n)) | t ≤ m / n * ∑ i, x i - ∑ i ∈ S, x i} : ℝ) ≤
      n.choose m * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2)) := by
  obtain ⟨-, -, -, hup, hlo⟩ := first_places hm hx
  have hpos : (0 : ℝ) < m ! * (n - m)! := by positivity
  have hfac : (n ! : ℝ) = n.choose m * (m ! * (n - m)!) := by
    rw [← mul_assoc]; exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hm).symm
  have key : ∀ (P : Finset (Fin n) → Prop) [DecidablePred P],
      (#{σ : Perm (Fin n) | P ((univ.filter (fun j : Fin n => (j : ℕ) < m)).map
        σ.toEmbedding)} : ℝ) ≤ n ! * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2)) →
      (#{S ∈ powersetCard m (univ : Finset (Fin n)) | P S} : ℝ) ≤
        n.choose m * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2)) := by
    intro P _ h
    rw [card_first_places hm P, hfac] at h
    push_cast at h
    rw [show (n.choose m : ℝ) * (m ! * (n - m)!) * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2)) =
      (m ! * (n - m)!) * (n.choose m * Real.exp (-2 * t ^ 2 / (m * (b - a) ^ 2))) by ring] at h
    exact le_of_mul_le_mul_left h hpos
  refine ⟨fun T hT => ?_, key _ ?_, key _ ?_⟩
  · have h := card_first_places hm (fun S => S = T)
    rw [h, filter_eq' _ T]
    simp [hT]
  · simpa only [sum_map, Equiv.coe_toEmbedding] using hup t ht
  · simpa only [sum_map, Equiv.coe_toEmbedding] using hlo t ht

end MathlibExt.Probability.RandomPermutation
