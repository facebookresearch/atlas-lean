/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Broder's expansion formula for r-Stirling numbers of the first kind.

Source: A. Z. Broder, "The r-Stirling numbers",
Stanford Computer Science Report STAN-CS-82-949 (December 1982),
PDF page 16 / printed page 13, Equation (43);
later published in Discrete Mathematics 49 (1984), 241-259,
DOI 10.1016/0012-365X(84)90161-4.

Equation (24) (PDF page 12 / printed page 9):
  ∑ k, [n,k]_r z^k = z^r (z+r)(z+r+1)...(z+n-1), n ≥ r > 0.
Equation (43): (-1)^r [n,m]_r = ∑ k, [n,m-r+k] {k-1,r-1} (-1)^k, n ≥ r ≥ 1.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Unsigned r-Stirling numbers of the first kind.** For natural numbers $n$, $m$ and $r$, the
unsigned $r$-Stirling number of the first kind $[n, m]_r$ is the coefficient of $x^m$ in the
polynomial with natural-number coefficients
$$x^r \prod_{r \le k < n} (x + k).$$
For $n \ge r$ this is Broder's characterization
$\sum_m [n, m]_r \, x^m = x^r (x+r)(x+r+1) \cdots (x+n-1)$. For $n < r$ the product is empty, so
the polynomial is $x^r$.

Source: A. Z. Broder, "The r-Stirling numbers", Stanford Computer Science Report STAN-CS-82-949
(December 1982), PDF page 12 / printed page 9, Equation (24);
journal version: Discrete Mathematics 49 (1984), 241-259,
DOI 10.1016/0012-365X(84)90161-4. -/
noncomputable def rStirlingFirst (n m r : ℕ) : ℕ :=
  ((Polynomial.X : Polynomial ℕ) ^ r *
      Finset.prod (Finset.Ico r n)
        (fun k => (Polynomial.X : Polynomial ℕ) + Polynomial.C k)).coeff m

/-- **Initial row of the r-Stirling numbers of the first kind.** For all natural numbers $m$ and
$r$, the unsigned $r$-Stirling number of the first kind $[r, m]_r$ equals $1$ if $m = r$ and $0$
otherwise: when the first index equals $r$, the product in the definition is empty, so the
polynomial is $x^r$. -/
theorem rStirlingFirst_self (m r : ℕ) :
    rStirlingFirst r m r = if m = r then 1 else 0 := by
  unfold rStirlingFirst
  rw [Finset.Ico_self, Finset.prod_empty, mul_one]
  exact Polynomial.coeff_X_pow r m

/-- **Vanishing of the r-Stirling numbers of the first kind with second index zero.** For all
natural numbers $N$ and $r$ with $r \ge 1$, the unsigned $r$-Stirling number of the first kind
$[N, 0]_r$ is $0$: the defining polynomial is divisible by $x$, so its constant coefficient
vanishes. -/
theorem rStirlingFirst_zero_of_pos (N r : ℕ) (hr : 1 ≤ r) :
    rStirlingFirst N 0 r = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  unfold rStirlingFirst
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

/-- **Recurrence for the r-Stirling numbers of the first kind.** For natural numbers $n$, $m$ and
$r$ with $1 \le r \le n$, the unsigned $r$-Stirling numbers of the first kind $[n, m]_r$ satisfy
$[n+1, m]_r = [n, m-1]_r + n \, [n, m]_r$, where for $m = 0$ the term $[n, m-1]_r$ is read as
$[n, 0]_r$. -/
theorem rStirlingFirst_succ (n m r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    rStirlingFirst (n + 1) m r =
      rStirlingFirst n (m - 1) r + n * rStirlingFirst n m r := by
  cases m with
  | zero => simp [rStirlingFirst_zero_of_pos _ r hr]
  | succ m =>
    unfold rStirlingFirst
    rw [Finset.prod_Ico_succ_top hrn, ← mul_assoc, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Nat.add_sub_cancel, mul_comm _ n]

/-- For natural numbers $n$, $m$ and $r$ with $1 \le r \le n$ and $n < m$, the unsigned $r$-Stirling
number of the first kind $[n, m]_r$ vanishes. -/
private theorem rStirlingFirst_eq_zero_of_lt (n m r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) (hnm : n < m) :
    rStirlingFirst n m r = 0 := by
  induction n, hrn using Nat.le_induction generalizing m with
  | base => simp [rStirlingFirst_self, hnm.ne']
  | succ n hrn ih =>
    simp [rStirlingFirst_succ n m r hr hrn, ih m (by omega), ih (m - 1) (by omega)]

/-- For natural numbers $n$ and $m$ with $n \ge 1$, the unsigned $1$-Stirling number of the first
kind $[n, m]_1$ is the unsigned Stirling number of the first kind $[n, m]$. -/
private theorem rStirlingFirst_one (n m : ℕ) (hn : 1 ≤ n) :
    rStirlingFirst n m 1 = Nat.stirlingFirst n m := by
  induction n, hn using Nat.le_induction generalizing m with
  | base => rcases m with _ | _ | m <;> simp [rStirlingFirst_self, Nat.stirlingFirst]
  | succ n hn ih =>
    cases m with
    | zero => rw [rStirlingFirst_zero_of_pos _ 1 le_rfl, Nat.stirlingFirst_succ_zero]
    | succ m =>
      rw [rStirlingFirst_succ n _ 1 le_rfl hn, ih, ih, Nat.stirlingFirst_succ_succ,
        Nat.add_sub_cancel, add_comm]

/-- For natural numbers $n$, $m$ and $r$ with $r < n$, the unsigned $r$-Stirling numbers of the
first kind satisfy $[n, m]_r = [n, m]_{r+1} + r \, [n, m+1]_{r+1}$. -/
private theorem rStirlingFirst_eq_add_succ (n m r : ℕ) (hrn : r < n) :
    rStirlingFirst n m r =
      rStirlingFirst n m (r + 1) + r * rStirlingFirst n (m + 1) (r + 1) := by
  unfold rStirlingFirst
  rw [Finset.prod_eq_prod_Ico_succ_bot hrn, pow_succ, mul_right_comm _ Polynomial.X,
    Polynomial.coeff_mul_X, mul_left_comm, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    mul_comm Polynomial.X]

/-- For natural numbers $n$, $r$, $M$ and $m$ with $r < n$ and $n < m + M$,
$$[n, m]_{r+1} = \sum_{t=0}^{M-1} [n, m+t] \, \lbrace t+r, r \rbrace \, (-1)^t$$
in the integers, where $[n, m]_{r+1}$ is the unsigned $(r+1)$-Stirling number of the first kind,
$[a, b]$ the unsigned Stirling number of the first kind and $\lbrace a, b \rbrace$ the Stirling
number of the second kind. The proof is by induction on $r$ and then on $M$: both sides satisfy the
recurrence of `rStirlingFirst_eq_add_succ`. -/
private theorem rStirlingFirst_succ_eq_sum_range (n r M m : ℕ) (hrn : r < n) (hM : n < m + M) :
    (rStirlingFirst n m (r + 1) : ℤ) = ∑ t ∈ Finset.range M,
      (Nat.stirlingFirst n (m + t) : ℤ) * (Nat.stirlingSecond (t + r) r : ℤ) * (-1) ^ t := by
  induction r generalizing m M with
  | zero =>
    rw [rStirlingFirst_one n m hrn]
    cases M with
    | zero => simpa using Nat.stirlingFirst_eq_zero_of_lt hM
    | succ M => simp [Finset.sum_range_succ']
  | succ r ihr =>
    induction M generalizing m with
    | zero => simp [rStirlingFirst_eq_zero_of_lt n m (r + 2) (by omega) hrn hM]
    | succ M ihM =>
      have h := ihr (M + 1) m (by omega) hM
      rw [rStirlingFirst_eq_add_succ n m (r + 1) hrn, Nat.cast_add, Nat.cast_mul,
        ihM (m + 1) (by omega)] at h
      rw [eq_sub_of_add_eq h, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum,
        add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [← add_assoc (t + 1) r 1, Nat.stirlingSecond_succ_succ,
          show m + 1 + t = m + (t + 1) by omega, show t + (r + 1) = t + 1 + r by omega]
        push_cast
        ring
      · simp [Nat.stirlingSecond_self]

/-- **Broder's alternating expansion of the r-Stirling numbers of the first kind.** Let $n$, $m$
and $r$ be natural numbers with $1 \le r \le n$. Write $[n, m]_r$ for the unsigned $r$-Stirling
number of the first kind, $[a, b]$ for the unsigned Stirling number of the first kind and
$\lbrace a, b \rbrace$ for the Stirling number of the second kind. Then, in the integers,
$$(-1)^r [n, m]_r = \sum_{k=r}^{n+r-m} [n, m+k-r] \, \lbrace k-1, r-1 \rbrace \, (-1)^k.$$

Broder's Equation (43) sums over all $k$; every term outside the range above vanishes, since
$\lbrace k-1, r-1 \rbrace$ vanishes for $k < r$ and $[n, m+k-r]$ vanishes for $k > n + r - m$.

Proves `Wanted` entry `rStirlingFirst_eq_alternating_sum`.

Source: A. Z. Broder, "The r-Stirling numbers",
Stanford Computer Science Report STAN-CS-82-949 (December 1982),
PDF page 16 / printed page 13, Equation (43);
journal version: Discrete Mathematics 49 (1984), 241-259,
DOI 10.1016/0012-365X(84)90161-4. -/
theorem rStirlingFirst_eq_alternating_sum (n m r : ℕ) (hr : 0 < r)
    (hrn : r ≤ n) :
    (-1 : Int) ^ r * (rStirlingFirst n m r : Int) =
      Finset.sum (Finset.Icc r (n + r - m)) (fun k =>
        (Nat.stirlingFirst n (m + (k - r)) : Int) *
          (Nat.stirlingSecond (k - 1) (r - 1) : Int) * (-1 : Int) ^ k) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  -- Reindex by `k = q + 1 + t`.
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    rStirlingFirst_succ_eq_sum_range n q (n + (q + 1) - m + 1 - (q + 1)) m hrn (by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Nat.add_sub_cancel_left, Nat.succ_add_sub_one, Nat.succ_sub_one, pow_add, add_comm q]
  ring

end MetaMathlibExt
