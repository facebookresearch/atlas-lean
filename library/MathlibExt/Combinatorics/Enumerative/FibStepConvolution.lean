/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Convolutions of Fibonacci step sequences

The recurrence for the Fibonacci `m`-step numbers gives the denominator of their generating
function. For two consecutive orders, the coefficient at `n + m` of their difference
in the appropriate order gives the convolution at `n`. A related calculation expresses
both sides of the convolution for three consecutive orders as coefficients of the same
product of three generating functions. The six-step convolution with the Fibonacci numbers
follows by combining the two denominator identities.

The shared coefficient proof generalizes the original Lean arguments for `sum_fib_mul_trib`
and `sum_trib_mul_tetra` (in `FibStepConvolutionTribonacciTetranacci`).

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, pp. 4–5, Theorem 1 and
  Corollary 2, <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
  The consecutive-order convolution is Theorem 1, obtained by extracting the
  coefficient of the shifted product of generating functions.
  The exchange identity is Theorem 10 of the same paper; the proof below uses its
  generating-function argument via the consecutive-order coefficient identity.
  Theorem 24 supplies the two generating-function differences for the general triple product.
  The window identity is Lemma 39 of the same paper. The proof compares two
  successive recurrence windows and groups the sum into blocks of length m.
* Robert Frontczak, *Some Fibonacci-Lucas-Tribonacci-Lucas Identities*, The Fibonacci Quarterly
  56 (2018), pp. 263–274, Theorem 2.1, credited by Frontczak and Gryszka for the
  Fibonacci–tribonacci case of Corollary 2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- **Initial segments of the Fibonacci $m$-step sequence.** For natural numbers $m$ and $n$,
this is the list of integers $[F_0, F_1, \dots, F_n]$, built recursively: the list for $n = 0$
is $[0]$, the list for $n = 1$ is $[0, 1]$, and for $n \ge 2$ the list for $n$ is the list for
$n - 1$ followed by $F_n = \sum_{j=1}^{m} F_{n-j}$, where $F_i = 0$ for $i < 0$. -/
def fibStepSeq (m : ℕ) : ℕ → List ℤ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 =>
      let prev := fibStepSeq m (n + 1)
      prev ++ [∑ j ∈ Finset.Icc 1 m, prev.getD (n + 2 - j) 0]

/-- **Fibonacci $m$-step numbers.** For natural numbers $m$ and $n$, the integer $F^{(m)}_n$ is
defined by $F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$ and $F^{(m)}_n = \sum_{j=1}^{m} F^{(m)}_{n-j}$ for
$n \ge 2$, where $F^{(m)}_i = 0$ for $i < 0$. -/
def fibStep (m n : ℕ) : ℤ := (fibStepSeq m n).getD n 0

/-- **Generating function of the Fibonacci $m$-step numbers.** For a natural number $m$,
$F^{(m)}(X)$ is the formal power series $\sum_{n \ge 0} F^{(m)}_n X^n$ with rational
coefficients, where $F^{(m)}_n$ is the $n$-th Fibonacci $m$-step number. -/
noncomputable def fibStepGF (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (fibStep m n : ℚ)

private lemma length_fibStepSeq (m n : ℕ) : (fibStepSeq m n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp [fibStepSeq, ih]

private lemma getD_fibStepSeq (m n k : ℕ) (hk : k ≤ n) :
    (fibStepSeq m n).getD k 0 = fibStep m k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    obtain h | rfl := lt_or_eq_of_le hk
    · cases n with
      | zero =>
        obtain rfl : k = 0 := by omega
        rfl
      | succ n =>
        rw [fibStepSeq, List.getD_append _ _ _ _ (by simpa [length_fibStepSeq] using h)]
        exact ih (by omega)
    · rfl

public lemma fibStep_add_two (m n : ℕ) :
    fibStep m (n + 2) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 - j) := by
  rw [fibStep, fibStepSeq, List.getD_append_right _ _ _ _ (by simp [length_fibStepSeq])]
  simp only [length_fibStepSeq, Nat.sub_self, List.getD_cons_zero]
  exact Finset.sum_congr rfl fun j hj =>
    getD_fibStepSeq m (n + 1) _ (by have := (Finset.mem_Icc.mp hj).1; omega)

public lemma fibStep_two_add_two (n : ℕ) :
    fibStep 2 (n + 2) = fibStep 2 (n + 1) + fibStep 2 n := by
  rw [fibStep_add_two]
  norm_num [Finset.sum_Icc_succ_top]

private lemma penta_rec (n : ℕ) :
    fibStep 5 (n + 5) = fibStep 5 (n + 4) + fibStep 5 (n + 3) + fibStep 5 (n + 2) +
      fibStep 5 (n + 1) + fibStep 5 n := by
  rw [fibStep_add_two 5 (n + 3)]
  norm_num [Finset.sum_Icc_succ_top]

public lemma fibStep_five_add_four (n : ℕ) :
    fibStep 5 (n + 4) = fibStep 5 (n + 3) + fibStep 5 (n + 2) + fibStep 5 (n + 1) +
      fibStep 5 n + fibStep 5 (n - 1) := by
  cases n with
  | zero => decide
  | succ n => exact penta_rec n

private lemma fibStep_eq_sum_prev (m n : ℕ) (hm : 2 ≤ m) :
    fibStep m (n + m) = ∑ k ∈ Finset.range m, fibStep m (n + k) := by
  have hr := fibStep_add_two m (n + m - 2)
  rw [show n + m - 2 + 2 = n + m by omega] at hr
  rw [hr]
  refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj h
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ⟨m - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    congr 1
    omega

-- Subtraction truncates at zero, where the extra summand vanishes.
private lemma prefix_sub_succ (f : ℕ → ℤ) (hf : f 0 = 0) (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1 - k), f j) =
      (∑ j ∈ Finset.range (n - k), f j) + f (n - k) := by
  by_cases hk : k ≤ n
  · rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ]
  · rw [show n + 1 - k = 0 by omega, show n - k = 0 by omega]
    simp [hf]

/-- **Double partial sums of Fibonacci step numbers.** For natural numbers $p$ and $n$ with
$1 \le p \le n$, the Fibonacci $(p+1)$-step numbers $F^{(p+1)}_j$ satisfy
$$F^{(p+1)}_n - 1 = \sum_{k=0}^{p-1} \sum_{j=0}^{n-2-k} F^{(p+1)}_j,$$
where an inner sum whose upper limit is $-1$ is empty.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 7. -/
theorem fibStep_sub_one_eq_sum_sum (p n : ℕ)
    (hp : 1 ≤ p) (hn : p ≤ n) :
    fibStep (p + 1) n - 1 =
      ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (n - 1 - k),
        fibStep (p + 1) j := by
  let f := fibStep (p + 1)
  have h0 : f 0 = 0 := rfl
  have h1 : f 1 = 1 := rfl
  have hd (a : ℕ) : f (a + 2) = f (a + 1) + ∑ k ∈ Finset.range p, f (a - k) := by
    calc
      _ = ∑ j ∈ Finset.Icc 1 (p + 1), f (a + 2 - j) := fibStep_add_two _ _
      _ = ∑ k ∈ Finset.range (p + 1), f (a + 2 - (k + 1)) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_Icc.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro i hi j hj h
          have := Finset.mem_Icc.mp hi
          have := Finset.mem_Icc.mp hj
          omega
        · intro k hk
          have := Finset.mem_range.mp hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have := Finset.mem_Icc.mp hj
          congr 1
          omega
      _ = _ := by
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_add, show a + 2 - 1 = a + 1 by omega]
        have h : (∑ k ∈ Finset.range p, f (a + 2 - (k + 1 + 1))) =
            ∑ k ∈ Finset.range p, f (a - k) := by
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          omega
        rw [h, add_comm]
  have hsum (a : ℕ) : f (a + 1) - 1 =
      ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (a - k), f j := by
    induction a with
    | zero => simp [h1]
    | succ a ih =>
      change f (a + 2) - 1 = ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (a + 1 - k), f j
      simp only [prefix_sub_succ f h0, Finset.sum_add_distrib]
      rw [← ih, hd]
      ring
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using hsum a

-- Each term of a prefix added after d appears once in each longer prefix.
private lemma sum_prefixes (f : ℕ → ℤ) (d q : ℕ) :
    (∑ k ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (d + k), f j) =
      (q + 1 : ℕ) * (∑ j ∈ Finset.range d, f j) +
        ∑ j ∈ Finset.range q, ((q - j : ℕ) : ℤ) * f (d + j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_add f d (q + 1),
      Finset.sum_range_succ (fun j ↦ f (d + j)),
      Finset.sum_range_succ (fun j ↦ ((q + 1 - j : ℕ) : ℤ) * f (d + j))]
    have h : (∑ j ∈ Finset.range q, ((q + 1 - j : ℕ) : ℤ) * f (d + j)) =
        (∑ j ∈ Finset.range q, ((q - j : ℕ) : ℤ) * f (d + j)) +
          ∑ j ∈ Finset.range q, f (d + j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [show q + 1 - j = q - j + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    rw [h]
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul, Nat.cast_add]
    ring

/-- **Partial sums of the Fibonacci $m$-step numbers.** For natural numbers $m \ge 2$ and $n$,
the Fibonacci $m$-step numbers $F^{(m)}_k$ satisfy
$$(m-1) \sum_{k=0}^{n} F^{(m)}_k =
F^{(m)}_{n+m} - \sum_{k=1}^{m-2} (m-1-k) F^{(m)}_{n+k} - 1.$$

The source prints this identity divided by $m - 1$ and with coefficients $k$ in place of
$m-1-k$; its proof gives $m-1-k$, and the printed form already fails at $m = 4$, $n = 1$, where
it gives $2/3$ instead of $1$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 8. -/
theorem mul_sum_fibStep (m n : ℕ) (hm : 2 ≤ m) :
    ((m : ℤ) - 1) * ∑ k ∈ Finset.range (n + 1), fibStep m k =
      fibStep m (n + m) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          ((m - 1 - k : ℕ) : ℤ) * fibStep m (n + k) - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
  let f := fibStep (q + 2)
  have hd := fibStep_sub_one_eq_sum_sum (q + 1) (n + (q + 2)) (by omega) (by omega)
  change f (n + (q + 2)) - 1 =
    ∑ k ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (n + (q + 2) - 1 - k), f j at hd
  have hrev : (∑ k ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (n + (q + 2) - 1 - k), f j) =
      ∑ k ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (n + 1 + k), f j := by
    calc
      _ = ∑ k ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (n + 1 + (q - k)), f j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := Finset.mem_range.mp hk
        rw [show n + (q + 2) - 1 - k = n + 1 + (q - k) by omega]
      _ = _ := Finset.sum_flip (n := q) (fun k ↦ ∑ j ∈ Finset.range (n + 1 + k), f j)
  have hw : (∑ j ∈ Finset.range q, ((q - j : ℕ) : ℤ) * f (n + 1 + j)) =
      ∑ k ∈ Finset.Icc 1 ((q + 2) - 2), ((q + 2 - 1 - k : ℕ) : ℤ) * f (n + k) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ h
      omega
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [show q + 2 - 1 - (j + 1) = q - j by omega,
        show n + (j + 1) = n + 1 + j by omega]
  rw [hrev, sum_prefixes, hw] at hd
  change (((q + 2 : ℕ) : ℤ) - 1) * (∑ j ∈ Finset.range (n + 1), f j) = _
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hd ⊢
  linear_combination -hd

/-- **Sum of $2m + 2$ consecutive Fibonacci $m$-step numbers.** Write $F^{(m)}_n$ for the
Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later term is the sum of
the $m$ terms before it, terms at negative indices being $0$). For every natural number $m \ge 2$
and every natural number $n$,
$$\sum_{k=0}^{2m+1} F^{(m)}_{n+k} = 4 F^{(m)}_{n+2m}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Lemma 39. -/
theorem sum_fibStep_window (m n : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range (2 * m + 2), fibStep m (n + k) =
      4 * fibStep m (n + 2 * m) := by
  have hfirst := fibStep_eq_sum_prev m n hm
  have hsecond := fibStep_eq_sum_prev m (n + m) hm
  have hshift : (∑ k ∈ Finset.range m, fibStep m (n + m + (k + 1))) =
      fibStep m (n + m + 1 + m) := by
    rw [fibStep_eq_sum_prev m (n + m + 1) hm]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  -- The two decompositions of the same window give the one-step difference.
  let f (k : ℕ) := fibStep m (n + m + k)
  have hdiff := (Finset.sum_range_succ f m).symm.trans (Finset.sum_range_succ' f m)
  change (∑ k ∈ Finset.range m, fibStep m (n + m + k)) + fibStep m (n + m + m) =
    (∑ k ∈ Finset.range m, fibStep m (n + m + (k + 1))) + fibStep m (n + m) at hdiff
  rw [← hsecond, hshift] at hdiff
  have hwindow : (∑ k ∈ Finset.range (m + m), fibStep m (n + k)) =
      fibStep m (n + m) + fibStep m (n + m + m) := by
    rw [Finset.sum_range_add, ← hfirst]
    congr 1
    simpa only [Nat.add_assoc] using hsecond.symm
  rw [show 2 * m + 2 = m + m + 1 + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, hwindow]
  rw [show n + (m + m) = n + m + m by omega, show n + (m + m + 1) = n + m + 1 + m by omega,
    show n + 2 * m = n + m + m by omega]
  omega

/-- **Alternating sum of the tribonacci numbers.** Write $T_n$ for the tribonacci numbers (the
Fibonacci $3$-step numbers $F^{(3)}_n$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} (-1)^j T_j = (-1)^n (T_{n+1} - T_{n-1}) - 1$, where $T_{n-1}$ is read as
$T_0 = 0$ when $n = 0$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 18. -/
theorem two_mul_sum_neg_one_pow_trib (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * fibStep 3 j =
      (-1 : ℤ) ^ n * (fibStep 3 (n + 1) - fibStep 3 (n - 1)) - 1 := by
  induction n with
  | zero =>
    simp [show fibStep 3 0 = 0 from rfl, show fibStep 3 1 = 1 from rfl]
  | succ n ih =>
    -- At n = 0, the last index saturates to 0 and the extra term is zero.
    have hrec : fibStep 3 (n + 2) = fibStep 3 (n + 1) + fibStep 3 n + fibStep 3 (n - 1) := by
      rw [fibStep_add_two 3 n, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
      congr 1
    -- The change in the signed boundary term is twice the new summand.
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ, Nat.add_sub_cancel, hrec]
    ring

open PowerSeries

/-- **Coefficient of a shifted Fibonacci step generating function.** For natural numbers
`m`, `j` and `n`, the coefficient of $X^n$ in $X^j F^{(m)}(X)$ is the Fibonacci $m$-step
number at index `n - j`, viewed in $\mathbb{Q}$. When `n < j`, this is zero. -/
lemma coeff_X_pow_mul_fibStepGF (m j n : ℕ) :
    coeff n (X ^ j * fibStepGF m) = (fibStep m (n - j) : ℚ) := by
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · exact coeff_mk ..
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    rfl

/-- **Coefficients of the Fibonacci step generating function.** The coefficient of degree
$n$ in the $m$-step generating function is the $n$-th Fibonacci $m$-step number. -/
lemma coeff_fibStepGF (m n : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) := by
  simpa only [pow_zero, one_mul, Nat.sub_zero] using coeff_X_pow_mul_fibStepGF m 0 n

/-- **Coefficients of a product of Fibonacci step generating functions.** The degree-`t`
coefficient of the product for orders `m` and `q` is their convolution at `t`. -/
lemma coeff_fibStepGF_mul (m q t : ℕ) :
    coeff t (fibStepGF m * fibStepGF q) =
      ∑ j ∈ Finset.range (t + 1), (fibStep m j : ℚ) * (fibStep q (t - j) : ℚ) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_fibStepGF]

/-- **Clearing the Fibonacci step generating-function denominator.** For every natural number `m`,
multiplying the Fibonacci $m$-step generating function by $1 - \sum_{j=1}^m X^j$ gives $X$. -/
lemma one_sub_sum_X_pow_mul_fibStepGF (m : ℕ) :
    (1 - ∑ j ∈ Finset.Icc 1 m, X ^ j) * fibStepGF m = X := by
  ext n
  simp only [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_X_pow_mul_fibStepGF, coeff_X]
  rw [fibStepGF, coeff_mk]
  have h0 : fibStep m 0 = 0 := rfl
  match n with
  | 0 => simp [h0]
  | 1 =>
    have hz (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : (fibStep m (1 - j) : ℚ) = 0 := by
      simp [Nat.sub_eq_zero_of_le (Finset.mem_Icc.mp hj).1, h0]
    simp [Finset.sum_eq_zero hz, show fibStep m 1 = 1 from rfl]
  | n + 2 => simp [fibStep_add_two m n]

public lemma fibStepGF_sub_succ (m : ℕ) :
    fibStepGF m - fibStepGF (m + 1) =
      -(X ^ m) * fibStepGF m * fibStepGF (m + 1) := by
  have hm := one_sub_sum_X_pow_mul_fibStepGF m
  have hs := one_sub_sum_X_pow_mul_fibStepGF (m + 1)
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), pow_succ] at hs
  apply X_mul_cancel
  linear_combination fibStepGF (m + 1) * hm - fibStepGF m * hs

/-- **Geometric sum times $1 - X$.** For every natural number $m$, $(1 - X) \sum_{j=1}^{m} X^j =
X - X^{m+1}$ in $\mathbb{Q}[[X]]$. -/
private lemma fibStepGF_mul_geometric (m : ℕ) :
    (1 - (X : PowerSeries ℚ)) * ∑ j ∈ Finset.Icc 1 m, X ^ j = X - X ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih, pow_succ (X : PowerSeries ℚ)]
    ring

/-- **Difference of Fibonacci step generating functions.** For natural numbers $m$ and $p$, with
$F^{(k)}$ the generating function of the Fibonacci $k$-step numbers,
$(1 - X)(F^{(m+p)} - F^{(m)}) = X^m (1 - X^p) F^{(m)} F^{(m+p)}$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 24 (proof). -/
lemma fibStepGF_sub_scaled (m p : ℕ) :
    (1 - X) * (fibStepGF (m + p) - fibStepGF m) =
      X ^ m * (1 - X ^ p) * fibStepGF m * fibStepGF (m + p) := by
  have hdenom (k : ℕ) :
      (1 - X) * (1 - ∑ j ∈ Finset.Icc 1 k, (X : PowerSeries ℚ) ^ j) =
        1 - 2 * X + X ^ (k + 1) := by
    rw [mul_sub, mul_one, fibStepGF_mul_geometric]
    ring
  have hshift :
      (1 - X) * ((1 - ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℚ) ^ j) -
          (1 - ∑ j ∈ Finset.Icc 1 (m + p), X ^ j)) = X ^ (m + 1) * (1 - X ^ p) := by
    rw [mul_sub, hdenom, hdenom, show m + p + 1 = (m + 1) + p by omega, pow_add]
    ring
  apply X_mul_cancel
  calc
    _ = ((1 - X) * ((1 - ∑ j ∈ Finset.Icc 1 m, X ^ j) -
          (1 - ∑ j ∈ Finset.Icc 1 (m + p), X ^ j))) * fibStepGF m * fibStepGF (m + p) := by
      linear_combination -((1 - X) * fibStepGF (m + p)) * one_sub_sum_X_pow_mul_fibStepGF m +
        (1 - X) * fibStepGF m * one_sub_sum_X_pow_mul_fibStepGF (m + p)
    _ = _ := by rw [hshift, pow_succ]; ring

public lemma fibStepGF_add_two_sub (m : ℕ) :
    fibStepGF (m + 2) - fibStepGF m =
      X ^ m * (1 + X) * (fibStepGF m * fibStepGF (m + 2)) := by
  apply (IsUnit.of_mul_eq_one_right _ (mk_one_mul_one_sub_eq_one ℚ)).mul_left_cancel
  linear_combination fibStepGF_sub_scaled m 2

public lemma fibStep_convolution_succ_add (m t : ℕ) {a b : ℕ}
    (h : fibStepGF m * fibStepGF (m + 2) = fibStepGF a * fibStepGF b) :
    ∑ j ∈ Finset.range (t + 2), fibStep a j * fibStep b (t + 1 - j) +
        ∑ j ∈ Finset.range (t + 1), fibStep a j * fibStep b (t - j) =
      fibStep (m + 2) (t + 1 + m) - fibStep m (t + 1 + m) := by
  have hc := congrArg (coeff (t + 1 + m) (R := ℚ)) (fibStepGF_add_two_sub m)
  rw [h, mul_assoc, coeff_X_pow_mul, add_mul, one_mul, map_add, coeff_succ_X_mul] at hc
  simp only [map_sub, coeff_fibStepGF, coeff_fibStepGF_mul] at hc
  exact_mod_cast hc.symm

/-- **A product identity for Fibonacci step generating functions of orders $m$, $m+p$,
$m+p+q$.** Let $m, p, q$ be natural numbers. For each $k$, let
$F^{(k)} = \sum_{n \ge 0} F^{(k)}_n X^n$ in $\mathbb{Q}[[X]]$ be the ordinary generating function
of the Fibonacci $k$-step numbers $F^{(k)}_n$. Then
$$X^{2m+p} (1-X^p)(1-X^q) F^{(m)} F^{(m+p)} F^{(m+p+q)} =
X^m (1-X)(1-X^p) F^{(m)} F^{(m+p+q)} - (1-X)^2 \left(F^{(m+p)} - F^{(m)}\right).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 24. -/
theorem fibStepGF_triple_identity (m p q : ℕ) :
    PowerSeries.X ^ (2 * m + p) *
        (1 - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) *
        fibStepGF m * fibStepGF (m + p) * fibStepGF (m + p + q) =
      PowerSeries.X ^ m * (1 - PowerSeries.X) *
          (1 - PowerSeries.X ^ p) * fibStepGF m *
          fibStepGF (m + p + q) -
        (1 - PowerSeries.X) ^ 2 *
          (fibStepGF (m + p) - fibStepGF m) := by
  rw [show 2 * m + p = m + (m + p) by omega, pow_add]
  linear_combination (1 - X) * fibStepGF_sub_scaled m p -
    X ^ m * (1 - X ^ p) * fibStepGF m * fibStepGF_sub_scaled (m + p) q

-- Extracting degree `n + m` removes the shift and leaves the product coefficient at `n`.
private lemma sum_fibStep_mul_succ_eq_sub (m n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fibStep m j * fibStep (m + 1) (n - j) =
      fibStep (m + 1) (n + m) - fibStep m (n + m) := by
  have h : X ^ m * (fibStepGF m * fibStepGF (m + 1)) = fibStepGF (m + 1) - fibStepGF m := by
    linear_combination fibStepGF_sub_succ m
  have hc := congrArg (coeff (n + m) (R := ℚ)) h
  rw [coeff_X_pow_mul] at hc
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub,
    fibStepGF, coeff_mk] at hc
  exact_mod_cast hc

/-- **Truncated convolution of the $m$-step and $(m+1)$-step Fibonacci numbers.** Write
$F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later
term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all natural
numbers $m \ge 1$ and $n \ge m$,
$$\sum_{j=0}^{n-m} F^{(m)}_j F^{(m+1)}_{n-m-j} = F^{(m+1)}_n - F^{(m)}_n.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 1. -/
theorem sum_fibStep_mul_succ (m n : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n) :
    ∑ j ∈ Finset.range (n - m + 1),
        fibStep m j * fibStep (m + 1) (n - m - j) =
      fibStep (m + 1) n - fibStep m n := by
  cases m with
  | zero => omega
  | succ m =>
      simpa only [Nat.sub_add_cancel hn] using sum_fibStep_mul_succ_eq_sub (m + 1) (n - (m + 1))

/-- **A product identity for three consecutive Fibonacci step generating functions.** Let
$m \ge 1$ be a natural number. For each $k$, let $F^{(k)} = \sum_{n \ge 0} F^{(k)}_n X^n$ in
$\mathbb{Q}[[X]]$ be the ordinary generating function of the Fibonacci $k$-step numbers
$F^{(k)}_n$. Then
$$X^{2m+1} F^{(m)} F^{(m+1)} F^{(m+2)} = X^m F^{(m)} F^{(m+2)} - F^{(m+1)} + F^{(m)}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 24. -/
theorem fibStepGF_triple_consecutive (m : ℕ)
    (hm : 1 ≤ m) :
    PowerSeries.X ^ (2 * m + 1) * fibStepGF m * fibStepGF (m + 1) *
        fibStepGF (m + 2) =
      PowerSeries.X ^ m * fibStepGF m * fibStepGF (m + 2) -
        fibStepGF (m + 1) + fibStepGF m := by
  by_cases h : m = 0
  · subst m
    exact (Nat.not_succ_le_zero 0 hm).elim
  symm
  calc
    _ = X ^ m * fibStepGF m * fibStepGF (m + 2) +
        (fibStepGF m - fibStepGF (m + 1)) := by ring
    _ = X ^ m * fibStepGF m * (fibStepGF (m + 2) - fibStepGF (m + 1)) := by
      rw [fibStepGF_sub_succ m]
      ring
    _ = _ := by
      rw [← neg_sub (fibStepGF (m + 1)) (fibStepGF (m + 2)), fibStepGF_sub_succ (m + 1),
        show 2 * m + 1 = m + (m + 1) by omega, pow_add]
      ring

/-- **A product identity for four consecutive Fibonacci step generating functions.** Let
$m \ge 1$ be a natural number. For each $k$, let $F^{(k)} = \sum_{n \ge 0} F^{(k)}_n X^n$ in
$\mathbb{Q}[[X]]$ be the ordinary generating function of the Fibonacci $k$-step numbers
$F^{(k)}_n$. Then
$$X^{2m+1} F^{(m)} F^{(m+1)} F^{(m+2)} F^{(m+3)} =
X^m F^{(m)} F^{(m+2)} F^{(m+3)} - F^{(m+1)} F^{(m+3)} + F^{(m)} F^{(m+3)}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 31. -/
theorem fibStepGF_quadruple_consecutive (m : ℕ)
    (hm : 1 ≤ m) :
    PowerSeries.X ^ (2 * m + 1) * fibStepGF m * fibStepGF (m + 1) *
        fibStepGF (m + 2) * fibStepGF (m + 3) =
      PowerSeries.X ^ m * fibStepGF m * fibStepGF (m + 2) *
          fibStepGF (m + 3) -
        fibStepGF (m + 1) * fibStepGF (m + 3) +
        fibStepGF m * fibStepGF (m + 3) := by
  by_cases h : m = 0
  · subst m
    exact (Nat.not_succ_le_zero 0 hm).elim
  rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add]
  -- Multiply the two consecutive differences by the remaining factors and cancel.
  linear_combination
    -(fibStepGF (m + 3)) * fibStepGF_sub_succ m +
      X ^ m * fibStepGF m * fibStepGF (m + 3) * fibStepGF_sub_succ (m + 1)

/-- **Convolution of the Fibonacci and tribonacci numbers.** Write $F_n$ and $T_n$ for the
Fibonacci and tribonacci numbers, that is, the Fibonacci $m$-step numbers $F^{(m)}_n$ for
$m = 2, 3$ ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms
before it, terms at negative indices being $0$). For every natural number $n$,
$$\sum_{j=0}^{n} F_j T_{n-j} = T_{n+2} - F_{n+2}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 2. -/
theorem sum_fib_mul_trib (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fibStep 2 j * fibStep 3 (n - j) =
      fibStep 3 (n + 2) - fibStep 2 (n + 2) :=
  sum_fibStep_mul_succ_eq_sub 2 n

/-- **Difference of the Fibonacci 3-step and 2-step numbers as a convolution.** Let $F_j$ and
$T_j$ be the Fibonacci $2$-step and $3$-step numbers, where the Fibonacci $k$-step numbers start
$0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative index being
$0$). For every natural number $n \ge 1$,

$$T_{n+1} - F_{n+1} = \sum_{j=0}^{n-1} T_j \, F_{n-1-j}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 11. -/
theorem trib_sub_fib_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    fibStep 3 (n + 1) - fibStep 2 (n + 1) =
      ∑ j ∈ Finset.range n, fibStep 3 j * fibStep 2 (n - 1 - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← sum_fib_mul_trib k, ← Finset.sum_flip (fun j => fibStep 2 j * fibStep 3 (k - j))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  exact mul_comm _ _

private lemma sum_consecutive_mul_sub_eq (m n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), fibStep m j *
        (fibStep (m + 1) (n - j) - fibStep (m + 2) (n - j)) =
      ∑ j ∈ Finset.range n,
        (fibStep m j - fibStep (m + 1) j) * fibStep (m + 2) (n - 1 - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h : fibStepGF m * (fibStepGF (m + 1) - fibStepGF (m + 2)) =
      X * ((fibStepGF m - fibStepGF (m + 1)) * fibStepGF (m + 2)) := by
    rw [fibStepGF_sub_succ (m + 1), fibStepGF_sub_succ m, pow_succ X m]
    ring
  have hc := congrArg (coeff (k + 1) (R := ℚ)) h
  rw [coeff_succ_X_mul] at hc
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub,
    fibStepGF, coeff_mk] at hc
  exact_mod_cast hc

/-- **Exchange identity for convolutions of $(m-2)$-, $(m-1)$- and $m$-step Fibonacci numbers.**
Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each
later term is the sum of the $m$ terms before it, terms at negative indices being $0$). For all
natural numbers $m \ge 3$ and $n \ge 1$,
$$\sum_{j=0}^{n} F^{(m-2)}_j \bigl(F^{(m)}_{n-j} - F^{(m-1)}_{n-j}\bigr) =
\sum_{j=0}^{n-1} F^{(m)}_j \bigl(F^{(m-1)}_{n-1-j} - F^{(m-2)}_{n-1-j}\bigr).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 10. -/
theorem sum_fibStep_sub_eq (m n : ℕ) (hm : 3 ≤ m)
    (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), fibStep (m - 2) j *
        (fibStep m (n - j) - fibStep (m - 1) (n - j)) =
      ∑ j ∈ Finset.range n, fibStep m j *
        (fibStep (m - 1) (n - 1 - j) - fibStep (m - 2) (n - 1 - j)) := by
  have h := sum_consecutive_mul_sub_eq (m - 2) n hn
  rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega] at h
  calc
    _ = -(∑ j ∈ Finset.range (n + 1), fibStep (m - 2) j *
        (fibStep (m - 1) (n - j) - fibStep m (n - j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = -(∑ j ∈ Finset.range n, (fibStep (m - 2) j - fibStep (m - 1) j) *
        fibStep m (n - 1 - j)) := congrArg (fun z : ℤ => -z) h
    _ = _ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [show k.succ - 1 = k by omega]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_flip (fun j =>
        -((fibStep (m - 2) j - fibStep (m - 1) j) * fibStep m (k - j)))]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      ring

/-- **Convolution of the Fibonacci numbers with tribonacci minus tetranacci.** Write $F_n$, $T_n$
and $Q_n$ for the Fibonacci, tribonacci and tetranacci numbers, that is, the Fibonacci $m$-step
numbers $F^{(m)}_n$ for $m = 2, 3, 4$ ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later term is the
sum of the $m$ terms before it, terms at negative indices being $0$). For every natural number
$n \ge 1$,
$$\sum_{j=0}^{n} F_j (T_{n-j} - Q_{n-j}) = \sum_{j=0}^{n-1} (F_j - T_j) Q_{n-1-j}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 11. -/
theorem sum_fib_mul_sub_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), fibStep 2 j *
        (fibStep 3 (n - j) - fibStep 4 (n - j)) =
      ∑ j ∈ Finset.range n,
        (fibStep 2 j - fibStep 3 j) * fibStep 4 (n - 1 - j) :=
  sum_consecutive_mul_sub_eq 2 n hn

/-- **Convolution of the Fibonacci 3-step numbers with differences of 4- and 5-step numbers.**
Let $T_j$, $Q_j$ and $P_j$ be the Fibonacci $3$-, $4$- and $5$-step numbers, where the Fibonacci
$k$-step numbers start $0, 1$ and each later term is the sum of the $k$ terms before it (terms of
negative index being $0$). For every natural number $n \ge 1$,

$$\sum_{j=0}^{n} T_j \bigl(Q_{n-j} - P_{n-j}\bigr) =
\sum_{j=0}^{n-1} \bigl(T_j - Q_j\bigr) P_{n-1-j}.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 11. -/
theorem sum_trib_mul_sub_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), fibStep 3 j *
        (fibStep 4 (n - j) - fibStep 5 (n - j)) =
      ∑ j ∈ Finset.range n,
        (fibStep 3 j - fibStep 4 j) * fibStep 5 (n - 1 - j) :=
  sum_consecutive_mul_sub_eq 3 n hn

private lemma fibStepGF_six_mul_two :
    5 * (X ^ 3 * (fibStepGF 6 * fibStepGF 2)) =
      fibStepGF 6 + X ^ 2 * fibStepGF 6 - X ^ 3 * fibStepGF 6 +
        3 * (X ^ 4 * fibStepGF 6) + X ^ 6 * fibStepGF 6 -
        fibStepGF 2 - X ^ 2 * fibStepGF 2 := by
  have h₂ := one_sub_sum_X_pow_mul_fibStepGF 2
  have h₆ := one_sub_sum_X_pow_mul_fibStepGF 6
  norm_num [Finset.sum_Icc_succ_top] at h₂ h₆
  apply X_mul_cancel
  linear_combination
    (1 + X ^ 2 - X ^ 3 + 3 * X ^ 4 + X ^ 6) * fibStepGF 6 * h₂ -
    (1 + X ^ 2) * fibStepGF 2 * h₆

/-- **Convolution of the Fibonacci $6$-step numbers with the Fibonacci numbers.** Write
$s_n = F^{(6)}_n$ for the Fibonacci $6$-step numbers and $F_n = F^{(2)}_n$ for the Fibonacci
numbers. For every natural number $n \ge 3$,
$$5 \sum_{j=0}^{n} s_j F_{n-j} =
s_{n+3} + s_{n+1} - s_n + 3 s_{n-1} + s_{n-3} - F_{n+3} - F_{n+1}.$$

The source prints this identity divided by $5$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 41. -/
theorem five_mul_sum_fibStep6_mul_fib (n : ℕ)
    (hn : 3 ≤ n) :
    5 * ∑ j ∈ Finset.range (n + 1),
        fibStep 6 j * fibStep 2 (n - j) =
      fibStep 6 (n + 3) + fibStep 6 (n + 1) - fibStep 6 n +
        3 * fibStep 6 (n - 1) + fibStep 6 (n - 3) -
        fibStep 2 (n + 3) - fibStep 2 (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (k + 3 + 3) (R := ℚ)) fibStepGF_six_mul_two
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul, coeff_X_pow_mul_fibStepGF] at h
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fibStepGF, coeff_mk] at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  exact h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
