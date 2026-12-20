/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Rudin–Shapiro polynomials

The Rudin–Shapiro polynomials are defined by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. We work with
their coefficient sequences `rsP s` and `rsQ s` and with the sums
$D^j P_s(z) = \sum_{k < 2^s} (ik)^j p_s(k) z^k$, which on the unit circle $z = e^{i\theta}$ are the
$j$-th derivatives of $\theta \mapsto P_s(e^{i\theta})$.

## Main results

* `rs_normSq`: $|P_s(z)|^2 + |Q_s(z)|^2 = 2^{s+1}$ on the unit circle.
* `rs_deriv_sq_le`: $|D^j P_s(z)|^2 + |D^j Q_s(z)|^2 \le (2^{js})^2 2^{s+1}$ on the unit circle
  (an elementary replacement for Bernstein's inequality).
* `rs_values_odd`: the values of $P_s$, $Q_s$ at $\pm 1$ for odd $s$.
* `rsSeq_partial_le`: Shapiro's bound $|\sum_{k < m} r_k z^k| \le 5 \sqrt m$ for the infinite
  Rudin–Shapiro sequence $r$.
* `rsSeq_block_one`, `rsSeq_block_two`: the coefficients of $r$ on $[2^{t+10}, 2^{t+10} + 2^t)$ and
  on $[2^{t+11}, 2^{t+11} + 2^t)$ are those of $P_t$.

## References

* P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, M. Tiba, *Flat Littlewood polynomials
  exist*, Ann. of Math. 192 (2020), Section 3.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Finset Complex

/-- **Rudin–Shapiro coefficients.** The pair $(p_s(k), q_s(k))$ of the coefficients of $z^k$ in the
Rudin–Shapiro polynomials $P_s$ and $Q_s$, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. Equivalently,
$p_0(k) = q_0(k) = [k = 0]$, $p_{s+1}(k) = q_{s+1}(k) = p_s(k)$ for $k < 2^s$, and
$p_{s+1}(k) = q_s(k - 2^s)$, $q_{s+1}(k) = -q_s(k - 2^s)$ for $k \ge 2^s$.

Source: a form of Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Definition 3.1, written for the coefficients. -/
def rsCoeff : ℕ → ℕ → ℤ × ℤ
  | 0, k => if k = 0 then (1, 1) else (0, 0)
  | s + 1, k =>
    if k < 2 ^ s then ((rsCoeff s k).1, (rsCoeff s k).1)
    else ((rsCoeff s (k - 2 ^ s)).2, -(rsCoeff s (k - 2 ^ s)).2)

/-- **Coefficients of $P_s$.** The coefficient $p_s(k)$ of $z^k$ in $P_s$, where $P_s$ and $Q_s$ are
the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.

Source: Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Definition 3.1 (the coefficients of $P_s$). -/
def rsP (s k : ℕ) : ℤ := (rsCoeff s k).1

/-- **Coefficients of $Q_s$.** The coefficient $q_s(k)$ of $z^k$ in $Q_s$, where $P_s$ and $Q_s$ are
the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.

Source: Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Definition 3.1 (the coefficients of $Q_s$). -/
def rsQ (s k : ℕ) : ℤ := (rsCoeff s k).2

/-- **First coefficients.** $p_0(0) = 1$. -/
private theorem rsP_zero_zero : rsP 0 0 = 1 := by simp [rsP, rsCoeff]

/-- **First coefficients.** $q_0(0) = 1$. -/
private theorem rsQ_zero_zero : rsQ 0 0 = 1 := by simp [rsQ, rsCoeff]

/-- **Recursion for $p$.** $p_{s+1}(k) = p_s(k)$ for $k < 2^s$ and $q_s(k - 2^s)$ otherwise. -/
private theorem rsP_succ (s k : ℕ) :
    rsP (s + 1) k = if k < 2 ^ s then rsP s k else rsQ s (k - 2 ^ s) := by
  simp only [rsP, rsQ, rsCoeff]
  split_ifs <;> rfl

/-- **Recursion for $q$.** $q_{s+1}(k) = p_s(k)$ for $k < 2^s$ and $-q_s(k - 2^s)$ otherwise. -/
private theorem rsQ_succ (s k : ℕ) :
    rsQ (s + 1) k = if k < 2 ^ s then rsP s k else -rsQ s (k - 2 ^ s) := by
  simp only [rsP, rsQ, rsCoeff]
  split_ifs <;> rfl

/-- **Low coefficients of $P_{s+1}$.** $p_{s+1}(k) = p_s(k)$ for $k < 2^s$. -/
private theorem rsP_succ_of_lt {s k : ℕ} (h : k < 2 ^ s) : rsP (s + 1) k = rsP s k := by
  rw [rsP_succ, ite_eq_left h]

/-- **Low coefficients of $Q_{s+1}$.** $q_{s+1}(k) = p_s(k)$ for $k < 2^s$. -/
private theorem rsQ_succ_of_lt {s k : ℕ} (h : k < 2 ^ s) : rsQ (s + 1) k = rsP s k := by
  rw [rsQ_succ, ite_eq_left h]

/-- **High coefficients of $P_{s+1}$.** $p_{s+1}(2^s + k) = q_s(k)$. -/
private theorem rsP_succ_add {s k : ℕ} : rsP (s + 1) (2 ^ s + k) = rsQ s k := by
  rw [rsP_succ, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- **High coefficients of $Q_{s+1}$.** $q_{s+1}(2^s + k) = -q_s(k)$. -/
private theorem rsQ_succ_add {s k : ℕ} : rsQ (s + 1) (2 ^ s + k) = -rsQ s k := by
  rw [rsQ_succ, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- **Littlewood coefficients.** For $k < 2^s$, $p_s(k), q_s(k) \in \{1, -1\}$, where $p_s(k)$ and
$q_s(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and $Q_s$, given by
$P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.
-/
theorem rs_pm_one (s : ℕ) : ∀ k < 2 ^ s,
    (rsP s k = 1 ∨ rsP s k = -1) ∧ (rsQ s k = 1 ∨ rsQ s k = -1) := by
  induction s with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    simp [rsP_zero_zero, rsQ_zero_zero]
  | succ s ih =>
    intro k hk
    by_cases h : k < 2 ^ s
    · rw [rsP_succ_of_lt h, rsQ_succ_of_lt h]
      exact ⟨(ih k h).1, (ih k h).1⟩
    · rw [rsP_succ, rsQ_succ, ite_eq_right h, ite_eq_right h]
      have hk' : k - 2 ^ s < 2 ^ s := by rw [pow_succ] at hk; omega
      rcases (ih _ hk').2 with h1 | h1 <;> simp [h1]

/-- **Stability.** For $s \le s'$ and $k < 2^s$, $p_{s'}(k) = p_s(k)$, where $p_s(k)$ is the
coefficient of $z^k$ in $P_s$, and $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials, given by
$P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.
-/
theorem rsP_eq_of_le {s s' k : ℕ} (h : k < 2 ^ s) (hs : s ≤ s') : rsP s' k = rsP s k := by
  induction s', hs using Nat.le_induction with
  | base => rfl
  | succ s' hs ih =>
    rw [rsP_succ_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos hs)), ih]

/-- **Rudin–Shapiro sequence.** The sequence $r_k = p_k(k)$, where $p_s(k)$ is the coefficient of
$z^k$ in $P_s$, and $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.

Source: Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Section 3, the polynomials $P_{<n}$ before Lemma 3.2 (their coefficients). -/
def rsSeq (k : ℕ) : ℤ := rsP k k

/-- **Rudin–Shapiro sequence and $P_s$.** $r_k = p_s(k)$ for $k < 2^s$, where $p_s(k)$ is the
coefficient of $z^k$ in $P_s$, $r_k = p_k(k)$, and $P_s$ and $Q_s$ are the Rudin–Shapiro
polynomials, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rsSeq_eq {s k : ℕ} (h : k < 2 ^ s) : rsSeq k = rsP s k := by
  rcases le_total s k with hsk | hks
  · exact rsP_eq_of_le h hsk
  · exact (rsP_eq_of_le k.lt_two_pow_self hks).symm

/-- **Littlewood sequence.** $r_k \in \{1, -1\}$ for every $k$, where $r_k$ is the coefficient of
$z^k$ in $P_s$ for any $s$ with $2^s > k$, and $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials,
given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rsSeq_pm_one (k : ℕ) : rsSeq k = 1 ∨ rsSeq k = -1 :=
  (rs_pm_one k k k.lt_two_pow_self).1

/-- **Derivative sums of $P_s$.** $D^j P_s(z) = \sum_{k < 2^s} (ik)^j p_s(k) z^k$ for complex $z$,
where $p_s(k)$ and $q_s(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and
$Q_s$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.

Source: defined here. -/
def rsDP (s j : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range (2 ^ s), ((k : ℂ) * I) ^ j * rsP s k * z ^ k

/-- **Derivative sums of $Q_s$.** $D^j Q_s(z) = \sum_{k < 2^s} (ik)^j q_s(k) z^k$ for complex $z$,
where $p_s(k)$ and $q_s(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and
$Q_s$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.

Source: defined here. -/
def rsDQ (s j : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range (2 ^ s), ((k : ℂ) * I) ^ j * rsQ s k * z ^ k

/-- **$P_s$ as a sum.** $D^0 P_s(z) = \sum_{k < 2^s} p_s(k) z^k$, where
$D^j P_s(z) = \sum_{k < 2^s} (ik)^j p_s(k) z^k$ and $D^j Q_s(z) = \sum_{k < 2^s} (ik)^j q_s(k) z^k$,
and $p_s(k)$ and $q_s(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and
$Q_s$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rsDP_zero_eq (s : ℕ) (z : ℂ) :
    rsDP s 0 z = ∑ k ∈ range (2 ^ s), (rsP s k : ℂ) * z ^ k := by
  simp [rsDP]

/-- **$Q_s$ as a sum.** $D^0 Q_s(z) = \sum_{k < 2^s} q_s(k) z^k$, where
$D^j P_s(z) = \sum_{k < 2^s} (ik)^j p_s(k) z^k$ and $D^j Q_s(z) = \sum_{k < 2^s} (ik)^j q_s(k) z^k$,
and $p_s(k)$ and $q_s(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and
$Q_s$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rsDQ_zero_eq (s : ℕ) (z : ℂ) :
    rsDQ s 0 z = ∑ k ∈ range (2 ^ s), (rsQ s k : ℂ) * z ^ k := by
  simp [rsDQ]

/-- Shifting a sum by $N$ and expanding $(i(N+k))^j$ binomially. -/
private theorem sum_shift_pow (N j : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    ∑ k ∈ range N, (((N + k : ℕ) : ℂ) * I) ^ j * c k * z ^ (N + k) =
      z ^ N * ∑ l ∈ range (j + 1), (j.choose l : ℂ) * ((N : ℂ) * I) ^ (j - l) *
        ∑ k ∈ range N, ((k : ℂ) * I) ^ l * c k * z ^ k := by
  have h : ∀ k : ℕ, (((N + k : ℕ) : ℂ) * I) ^ j =
      ∑ l ∈ range (j + 1), ((k : ℂ) * I) ^ l * ((N : ℂ) * I) ^ (j - l) * (j.choose l : ℂ) := by
    intro k
    rw [← add_pow]
    push_cast
    ring
  simp_rw [h, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add]
  ring

/-- **Recursion for the derivative sums of $P$.**
$D^j P_{s+1}(z) = D^j P_s(z) + z^{2^s} \sum_{l \le j} \binom{j}{l} (i 2^s)^{j-l} D^l Q_s(z)$. -/
private theorem rsDP_succ (s j : ℕ) (z : ℂ) :
    rsDP (s + 1) j z = rsDP s j z + z ^ 2 ^ s * ∑ l ∈ range (j + 1),
      (j.choose l : ℂ) * (((2 ^ s : ℕ) : ℂ) * I) ^ (j - l) * rsDQ s l z := by
  unfold rsDP rsDQ
  rw [pow_succ, mul_two, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [rsP_succ_of_lt (Finset.mem_range.1 hk)]
  · simp_rw [rsP_succ_add]
    exact sum_shift_pow (2 ^ s) j (fun k => (rsQ s k : ℂ)) z

/-- **Recursion for the derivative sums of $Q$.**
$D^j Q_{s+1}(z) = D^j P_s(z) - z^{2^s} \sum_{l \le j} \binom{j}{l} (i 2^s)^{j-l} D^l Q_s(z)$. -/
private theorem rsDQ_succ (s j : ℕ) (z : ℂ) :
    rsDQ (s + 1) j z = rsDP s j z - z ^ 2 ^ s * ∑ l ∈ range (j + 1),
      (j.choose l : ℂ) * (((2 ^ s : ℕ) : ℂ) * I) ^ (j - l) * rsDQ s l z := by
  unfold rsDP rsDQ
  rw [pow_succ, mul_two, Finset.sum_range_add, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [rsQ_succ_of_lt (Finset.mem_range.1 hk)]
  · simp_rw [rsQ_succ_add]
    rw [← sum_shift_pow (2 ^ s) j (fun k => (rsQ s k : ℂ)) z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

/-- **Recursion for $P$.** $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ for complex $z$, where
$P_s(z) = \sum_{k < 2^s} p_s(k) z^k$ and $Q_s(z) = \sum_{k < 2^s} q_s(k) z^k$, with the coefficients
given by $p_0(k) = q_0(k) = [k = 0]$, $p_{s+1}(k) = q_{s+1}(k) = p_s(k)$ for $k < 2^s$, and
$p_{s+1}(k) = q_s(k - 2^s)$, $q_{s+1}(k) = -q_s(k - 2^s)$ for $k \ge 2^s$. -/
theorem rsDP_zero_succ (s : ℕ) (z : ℂ) :
    rsDP (s + 1) 0 z = rsDP s 0 z + z ^ 2 ^ s * rsDQ s 0 z := by
  rw [rsDP_succ]
  simp

/-- **Recursion for $Q$.** $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$ for complex $z$, where
$P_s(z) = \sum_{k < 2^s} p_s(k) z^k$ and $Q_s(z) = \sum_{k < 2^s} q_s(k) z^k$, with the coefficients
given by $p_0(k) = q_0(k) = [k = 0]$, $p_{s+1}(k) = q_{s+1}(k) = p_s(k)$ for $k < 2^s$, and
$p_{s+1}(k) = q_s(k - 2^s)$, $q_{s+1}(k) = -q_s(k - 2^s)$ for $k \ge 2^s$. -/
theorem rsDQ_zero_succ (s : ℕ) (z : ℂ) :
    rsDQ (s + 1) 0 z = rsDP s 0 z - z ^ 2 ^ s * rsDQ s 0 z := by
  rw [rsDQ_succ]
  simp

/-- **$P_0 = 1$.** -/
private theorem rsDP_zero_zero (z : ℂ) : rsDP 0 0 z = 1 := by simp [rsDP, rsP_zero_zero]

/-- **$Q_0 = 1$.** -/
private theorem rsDQ_zero_zero (z : ℂ) : rsDQ 0 0 z = 1 := by simp [rsDQ, rsQ_zero_zero]

/-- **Rudin–Shapiro identity.** $|P_s(z)|^2 + |Q_s(z)|^2 = 2^{s+1}$ for complex $z$ with $|z| = 1$,
where $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rs_normSq (s : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rsDP s 0 z‖ ^ 2 + ‖rsDQ s 0 z‖ ^ 2 = 2 ^ (s + 1) := by
  induction s with
  | zero => simp [rsDP_zero_zero, rsDQ_zero_zero]; norm_num
  | succ s ih =>
    rw [rsDP_zero_succ, rsDQ_zero_succ, parallelogram_law_with_norm ℝ, norm_mul, norm_pow, hz,
      one_pow, one_mul, ih, pow_succ 2 (s + 1)]
    ring

/-- **Pointwise bound for $P_s$.** $|P_s(z)| \le \sqrt{2^{s+1}}$ for complex $z$ with $|z| = 1$,
where $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem norm_rsDP_le (s : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖rsDP s 0 z‖ ≤ √(2 ^ (s + 1)) := by
  rw [← rs_normSq s hz]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖rsDQ s 0 z‖])

/-- **Pointwise bound for $Q_s$.** $|Q_s(z)| \le \sqrt{2^{s+1}}$ for complex $z$ with $|z| = 1$,
where $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem norm_rsDQ_le (s : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖rsDQ s 0 z‖ ≤ √(2 ^ (s + 1)) := by
  rw [← rs_normSq s hz]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖rsDP s 0 z‖])

private theorem norm_rsDP_zero_le_one (j : ℕ) (z : ℂ) : ‖rsDP 0 j z‖ ≤ 1 := by
  rcases j with _ | j
  · simp [rsDP_zero_zero]
  · simp [rsDP]

private theorem norm_rsDQ_zero_le_one (j : ℕ) (z : ℂ) : ‖rsDQ 0 j z‖ ≤ 1 := by
  rcases j with _ | j
  · simp [rsDQ_zero_zero]
  · simp [rsDQ]

/-- **Derivative bound.** For complex $z$ with $|z| = 1$ and every natural number $j$,
$|D^j P_s(z)|^2 + |D^j Q_s(z)|^2 \le (2^{js})^2 \, 2^{s+1}$, where
$D^j P_s(z) = \sum_{k < 2^s} (ik)^j p_s(k) z^k$ and $D^j Q_s(z) = \sum_{k < 2^s} (ik)^j q_s(k) z^k$,
and $p_s(k)$ and $q_s(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and
$Q_s$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rs_deriv_sq_le (s : ℕ) : ∀ (j : ℕ) {z : ℂ}, ‖z‖ = 1 →
    ‖rsDP s j z‖ ^ 2 + ‖rsDQ s j z‖ ^ 2 ≤ ((2 : ℝ) ^ (j * s)) ^ 2 * 2 ^ (s + 1) := by
  induction s with
  | zero =>
    intro j z _
    have h1 := norm_rsDP_zero_le_one j z
    have h2 := norm_rsDQ_zero_le_one j z
    have h1' : ‖rsDP 0 j z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (rsDP 0 j z)]
    have h2' : ‖rsDQ 0 j z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (rsDQ 0 j z)]
    simp only [mul_zero, pow_zero, one_pow, one_mul, zero_add, pow_one]
    linarith
  | succ s ih =>
    intro j z hz
    set σ : ℝ := √((2 : ℝ) ^ (s + 1)) with hσ
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hσsq : σ ^ 2 = 2 ^ (s + 1) := Real.sq_sqrt (by positivity)
    have hQ : ∀ l, ‖rsDQ s l z‖ ≤ 2 ^ (l * s) * σ := fun l => by
      have h := ih l hz
      have h2 : ‖rsDQ s l z‖ ^ 2 ≤ ((2 : ℝ) ^ (l * s)) ^ 2 * 2 ^ (s + 1) := by
        nlinarith [sq_nonneg ‖rsDP s l z‖]
      calc ‖rsDQ s l z‖ = √(‖rsDQ s l z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(((2 : ℝ) ^ (l * s)) ^ 2 * 2 ^ (s + 1)) := Real.sqrt_le_sqrt h2
        _ = 2 ^ (l * s) * σ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    set M : ℝ := (2 : ℝ) ^ (j * s) * σ with hM
    have hM0 : 0 ≤ M := by positivity
    have hM2 : M ^ 2 = ((2 : ℝ) ^ (j * s)) ^ 2 * 2 ^ (s + 1) := by rw [hM, mul_pow, hσsq]
    set R : ℂ := ∑ l ∈ range j,
      (j.choose l : ℂ) * (((2 ^ s : ℕ) : ℂ) * I) ^ (j - l) * rsDQ s l z with hRdef
    have hS : ∑ l ∈ range (j + 1),
        (j.choose l : ℂ) * (((2 ^ s : ℕ) : ℂ) * I) ^ (j - l) * rsDQ s l z = R + rsDQ s j z := by
      simp only [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        one_mul, mul_one, hRdef]
    have hchoose : ∑ l ∈ range j, (j.choose l : ℝ) = 2 ^ j - 1 := by
      have h := Nat.sum_range_choose j
      rw [Finset.sum_range_succ, Nat.choose_self] at h
      have h' : ((∑ l ∈ range j, j.choose l : ℕ) : ℝ) + 1 = 2 ^ j := by exact_mod_cast h
      push_cast at h'
      linarith
    have hR : ‖R‖ ≤ (2 ^ j - 1) * M := by
      calc ‖R‖ ≤ ∑ l ∈ range j,
            ‖(j.choose l : ℂ) * (((2 ^ s : ℕ) : ℂ) * I) ^ (j - l) * rsDQ s l z‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ range j, (j.choose l : ℝ) * M := by
          apply Finset.sum_le_sum
          intro l hl
          have hl' : l ≤ j := (Finset.mem_range.1 hl).le
          rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_natCast, Complex.norm_natCast, mul_assoc]
          gcongr
          have hpow : ((2 ^ s : ℕ) : ℝ) ^ (j - l) * (2 ^ (l * s) * σ) = M := by
            rw [hM, ← mul_assoc]
            congr 1
            push_cast
            rw [← pow_mul, ← pow_add]
            congr 1
            rw [mul_comm s, ← add_mul, Nat.sub_add_cancel hl']
          rw [← hpow]
          gcongr
          exact hQ l
        _ = (2 ^ j - 1) * M := by rw [← Finset.sum_mul, hchoose]
    have hA := ih j hz
    rw [← hM2] at hA
    have hb := hQ j
    rw [← hM] at hb
    rw [rsDP_succ, rsDQ_succ, hS, parallelogram_law_with_norm ℝ, norm_mul, norm_pow, hz, one_pow,
      one_mul]
    have hBle : ‖R + rsDQ s j z‖ ≤ ‖R‖ + ‖rsDQ s j z‖ := norm_add_le _ _
    have hBsq : ‖R + rsDQ s j z‖ ^ 2 ≤ (‖R‖ + ‖rsDQ s j z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hBle 2
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hr0 : 0 ≤ ‖R‖ := norm_nonneg _
    have hb0 : 0 ≤ ‖rsDQ s j z‖ := norm_nonneg _
    have hrb : ‖R‖ * ‖rsDQ s j z‖ ≤ ((2 ^ j - 1) * M) * M :=
      mul_le_mul hR hb hb0 (by nlinarith)
    have hrr : ‖R‖ ^ 2 ≤ ((2 ^ j - 1) * M) ^ 2 := pow_le_pow_left₀ hr0 hR 2
    have htarget : ((2 : ℝ) ^ (j * (s + 1))) ^ 2 * 2 ^ (s + 1 + 1) = 2 * ((2 : ℝ) ^ j * M) ^ 2 := by
      rw [mul_pow, hM2, mul_add, mul_one, pow_add]
      ring
    rw [htarget]
    nlinarith

/-- **Derivative bound for $D^j P_s$.** $|D^j P_s(z)| \le 2^{js} \sqrt{2^{s+1}}$ for complex $z$
with $|z| = 1$, where $D^j P_s(z) = \sum_{k < 2^s} (ik)^j p_s(k) z^k$, and $p_s(k)$ and $q_s(k)$ are
the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and $Q_s$, given by
$P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.
-/
theorem norm_rsDP_le_pow (s j : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rsDP s j z‖ ≤ 2 ^ (j * s) * √(2 ^ (s + 1)) := by
  have h := rs_deriv_sq_le s j hz
  have h2 : ‖rsDP s j z‖ ^ 2 ≤ ((2 : ℝ) ^ (j * s)) ^ 2 * 2 ^ (s + 1) := by
    nlinarith [sq_nonneg ‖rsDQ s j z‖]
  calc ‖rsDP s j z‖ = √(‖rsDP s j z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(((2 : ℝ) ^ (j * s)) ^ 2 * 2 ^ (s + 1)) := Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **Derivative bound for $D^j Q_s$.** $|D^j Q_s(z)| \le 2^{js} \sqrt{2^{s+1}}$ for complex $z$
with $|z| = 1$, where $D^j Q_s(z) = \sum_{k < 2^s} (ik)^j q_s(k) z^k$, and $p_s(k)$ and $q_s(k)$ are
the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_s$ and $Q_s$, given by
$P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.
-/
theorem norm_rsDQ_le_pow (s j : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rsDQ s j z‖ ≤ 2 ^ (j * s) * √(2 ^ (s + 1)) := by
  have h := rs_deriv_sq_le s j hz
  have h2 : ‖rsDQ s j z‖ ^ 2 ≤ ((2 : ℝ) ^ (j * s)) ^ 2 * 2 ^ (s + 1) := by
    nlinarith [sq_nonneg ‖rsDP s j z‖]
  calc ‖rsDQ s j z‖ = √(‖rsDQ s j z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(((2 : ℝ) ^ (j * s)) ^ 2 * 2 ^ (s + 1)) := Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private theorem neg_one_pow_two_pow {s : ℕ} (hs : s ≠ 0) : (-1 : ℂ) ^ 2 ^ s = 1 :=
  Even.neg_one_pow ((Nat.even_pow' hs).2 even_two)

/-- **Values at $\pm 1$ for odd index.** For $s = 2u + 1$: $P_s(1) = Q_s(-1) = 2^{u+1}$ and
$Q_s(1) = P_s(-1) = 0$, where $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials, given by
$P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.
-/
theorem rs_values_odd (u : ℕ) :
    rsDP (2 * u + 1) 0 1 = 2 ^ (u + 1) ∧ rsDQ (2 * u + 1) 0 1 = 0 ∧
      rsDP (2 * u + 1) 0 (-1) = 0 ∧ rsDQ (2 * u + 1) 0 (-1) = 2 ^ (u + 1) := by
  induction u with
  | zero =>
    simp only [mul_zero, zero_add, rsDP_zero_succ, rsDQ_zero_succ, rsDP_zero_zero,
      rsDQ_zero_zero]
    norm_num
  | succ u ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e : 2 * (u + 1) + 1 = 2 * u + 1 + 1 + 1 := by ring
    have hs1 : 2 * u + 1 + 1 ≠ 0 := by omega
    have hs0 : 2 * u + 1 ≠ 0 := by omega
    rw [e]
    simp only [rsDP_zero_succ, rsDQ_zero_succ, one_pow, one_mul, neg_one_pow_two_pow hs1,
      neg_one_pow_two_pow hs0, h1, h2, h3, h4]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Truncations of $P_s$.** The sum of the first $m$ terms of $P_s$. -/
private def rsTP (s m : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range m, (rsP s k : ℂ) * z ^ k

/-- **Truncations of $Q_s$.** The sum of the first $m$ terms of $Q_s$. -/
private def rsTQ (s m : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range m, (rsQ s k : ℂ) * z ^ k

private theorem sqrt_step {N r : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N) :
    √(2 * N) + 5 * √r ≤ 5 * √(N + r) := by
  have hN : 0 ≤ N := hr.trans hrN
  have ha := Real.sq_sqrt hr
  have hb := Real.sq_sqrt hN
  have hc := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * N)
  have hab : √r ≤ √N := Real.sqrt_le_sqrt hrN
  have hcb : √(2 * N) ≤ 3 / 2 * √N := by
    rw [show (3 / 2 : ℝ) * √N = √((3 / 2) ^ 2 * N) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h0a := Real.sqrt_nonneg r
  have h0b := Real.sqrt_nonneg N
  have h0c := Real.sqrt_nonneg (2 * N)
  have key : (√(2 * N) + 5 * √r) / 5 ≤ √(N + r) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [mul_le_mul hcb hab h0a (by positivity)]
  linarith

/-- **Shapiro's bound for truncations.** For $m \le 2^s$ and $|z| = 1$, the sums of the first
$m$ terms of $P_s$ and of $Q_s$ have modulus at most $5\sqrt m$. -/
private theorem rs_trunc_le (s : ℕ) : ∀ m ≤ 2 ^ s, ∀ {z : ℂ}, ‖z‖ = 1 →
    ‖rsTP s m z‖ ≤ 5 * √m ∧ ‖rsTQ s m z‖ ≤ 5 * √m := by
  induction s with
  | zero =>
    intro m hm z _
    have hm1 : m ≤ 1 := by simpa using hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm1 with rfl | rfl
    · simp [rsTP, rsTQ]
    · simp only [rsTP, rsTQ, Finset.sum_range_one, rsP_zero_zero, rsQ_zero_zero]
      norm_num
  | succ s ih =>
    intro m hm z hz
    by_cases hms : m ≤ 2 ^ s
    · have e1 : rsTP (s + 1) m z = rsTP s m z := Finset.sum_congr rfl fun k hk => by
        rw [rsP_succ_of_lt (lt_of_lt_of_le (Finset.mem_range.1 hk) hms)]
      have e2 : rsTQ (s + 1) m z = rsTP s m z := Finset.sum_congr rfl fun k hk => by
        rw [rsQ_succ_of_lt (lt_of_lt_of_le (Finset.mem_range.1 hk) hms)]
      rw [e1, e2]
      exact ⟨(ih m hms hz).1, (ih m hms hz).1⟩
    · push Not at hms
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 ^ s + r := ⟨m - 2 ^ s, by omega⟩
      have hr : r ≤ 2 ^ s := by rw [pow_succ] at hm; omega
      have hP : ∑ k ∈ range (2 ^ s), (rsP (s + 1) k : ℂ) * z ^ k = rsDP s 0 z := by
        rw [rsDP_zero_eq]
        exact Finset.sum_congr rfl fun k hk => by rw [rsP_succ_of_lt (Finset.mem_range.1 hk)]
      have hQ : ∑ k ∈ range (2 ^ s), (rsQ (s + 1) k : ℂ) * z ^ k = rsDP s 0 z := by
        rw [rsDP_zero_eq]
        exact Finset.sum_congr rfl fun k hk => by rw [rsQ_succ_of_lt (Finset.mem_range.1 hk)]
      have e1 : rsTP (s + 1) (2 ^ s + r) z = rsDP s 0 z + z ^ 2 ^ s * rsTQ s r z := by
        rw [rsTP, Finset.sum_range_add, hP, rsTQ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [rsP_succ_add, pow_add]
        ring
      have e2 : rsTQ (s + 1) (2 ^ s + r) z = rsDP s 0 z - z ^ 2 ^ s * rsTQ s r z := by
        rw [rsTQ, Finset.sum_range_add, hQ, rsTQ, Finset.mul_sum, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [rsQ_succ_add, pow_add]
        push_cast
        ring
      have hTQ := (ih r hr hz).2
      have hPs := norm_rsDP_le s hz
      have hstep : √(2 ^ (s + 1)) + 5 * √(r : ℝ) ≤ 5 * √((2 ^ s + r : ℕ) : ℝ) := by
        have := sqrt_step (N := (2 : ℝ) ^ s) (r := r) (by positivity) (by exact_mod_cast hr)
        push_cast
        rwa [pow_succ, mul_comm]
      have hzp : ‖z ^ 2 ^ s‖ = 1 := by rw [norm_pow, hz, one_pow]
      constructor
      · rw [e1]
        calc ‖rsDP s 0 z + z ^ 2 ^ s * rsTQ s r z‖ ≤ ‖rsDP s 0 z‖ + ‖z ^ 2 ^ s * rsTQ s r z‖ :=
              norm_add_le _ _
          _ ≤ √(2 ^ (s + 1)) + 5 * √(r : ℝ) := by rw [norm_mul, hzp, one_mul]; linarith
          _ ≤ _ := hstep
      · rw [e2]
        calc ‖rsDP s 0 z - z ^ 2 ^ s * rsTQ s r z‖ ≤ ‖rsDP s 0 z‖ + ‖z ^ 2 ^ s * rsTQ s r z‖ :=
              norm_sub_le _ _
          _ ≤ √(2 ^ (s + 1)) + 5 * √(r : ℝ) := by rw [norm_mul, hzp, one_mul]; linarith
          _ ≤ _ := hstep

/-- **Shapiro's bound (Balister et al., Lemma 3.2).** For every $m$ and complex $z$ with $|z| = 1$,
$|\sum_{k < m} r_k z^k| \le 5 \sqrt m$, where $r_k$ is the coefficient of $z^k$ in $P_s$ for any $s$
with $2^s > k$, and $P_s$ and $Q_s$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rsSeq_partial_le (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ k ∈ range m, (rsSeq k : ℂ) * z ^ k‖ ≤ 5 * √m := by
  have hm : m ≤ 2 ^ m := m.lt_two_pow_self.le
  have e : ∑ k ∈ range m, (rsSeq k : ℂ) * z ^ k = rsTP m m z :=
    Finset.sum_congr rfl fun k hk => by
      rw [rsSeq_eq (lt_of_lt_of_le (Finset.mem_range.1 hk) hm)]
  rw [e]
  exact (rs_trunc_le m m hm hz).1

/-- **First block.** For $j < 2^t$, $r_{2^{t+10} + j} = p_t(j)$, where $p_t(j)$ is the coefficient
of $z^j$ in $P_t$, $r_k$ is the coefficient of $z^k$ in $P_s$ for any $s$ with $2^s > k$, and $P_s$
and $Q_s$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rsSeq_block_one {t j : ℕ} (hj : j < 2 ^ t) : rsSeq (2 ^ (t + 10) + j) = rsP t j := by
  have h1 : 2 ^ (t + 10) + j < 2 ^ (t + 10 + 1) := by
    have : 2 ^ t ≤ 2 ^ (t + 10) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ 2 (t + 10)]; omega
  have h2 : j < 2 ^ (t + 9) := lt_of_lt_of_le hj (Nat.pow_le_pow_right two_pos (by omega))
  rw [rsSeq_eq h1, rsP_succ_add, show t + 10 = t + 9 + 1 from rfl, rsQ_succ_of_lt h2,
    rsP_eq_of_le hj (by omega)]

/-- **Second block.** For $j < 2^t$, $r_{2^{t+11} + j} = p_t(j)$, where $p_t(j)$ is the coefficient
of $z^j$ in $P_t$, $r_k$ is the coefficient of $z^k$ in $P_s$ for any $s$ with $2^s > k$, and $P_s$
and $Q_s$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem rsSeq_block_two {t j : ℕ} (hj : j < 2 ^ t) : rsSeq (2 ^ (t + 11) + j) = rsP t j := by
  have h1 : 2 ^ (t + 11) + j < 2 ^ (t + 11 + 1) := by
    have : 2 ^ t ≤ 2 ^ (t + 11) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ 2 (t + 11)]; omega
  have h2 : j < 2 ^ (t + 10) := lt_of_lt_of_le hj (Nat.pow_le_pow_right two_pos (by omega))
  rw [rsSeq_eq h1, rsP_succ_add, show t + 11 = t + 10 + 1 from rfl, rsQ_succ_of_lt h2,
    rsP_eq_of_le hj (by omega)]

end MathlibExt.Analysis.FlatLittlewood
