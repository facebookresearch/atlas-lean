/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# P-recursive sequences over a field

A sequence `a : ℕ → K` over a field `K` is P-recursive (polynomially recursive, or holonomic) of
order at most `d` when there are polynomials `P 0, …, P d` over `K`, not all zero, with
`P d (n) a (n + d) + ⋯ + P 0 (n) a n = 0` for every natural number `n`
(`MetaMathlibExt.IsPRecursiveOfOrder`), and P-recursive when it is so for some `d`
(`MetaMathlibExt.IsPRecursive`).

## Main definitions

* `MetaMathlibExt.IsPRecursiveOfOrder a d`: `a` satisfies a recurrence of order at most `d`.
* `MetaMathlibExt.IsPRecursive a`: `a` satisfies such a recurrence of some order.

## Main results

* `MetaMathlibExt.isPRecursiveOfOrder_iff_exists_le`: discarding vanishing leading coefficients
  turns a recurrence of order at most `d` into one of order `e ≤ d` with nonzero leading
  coefficient.
* `MetaMathlibExt.isPRecursiveOfOrder_of_constant` and
  `MetaMathlibExt.isPRecursiveOfOrder_of_isSolution`: a sequence satisfying a recurrence with
  constant coefficients, such as a solution of a Mathlib `LinearRecurrence`, is P-recursive.
* `MetaMathlibExt.isPRecursiveOfOrder_of_forall_ge_eq` and `MetaMathlibExt.isPRecursive_congr`:
  changing finitely many terms of a sequence does not change whether it is P-recursive.
* `MetaMathlibExt.isPRecursiveOfOrder_zero_of_charP`: over a field of prime characteristic every
  sequence is P-recursive.

## Implementation notes

The definitions and results hold over any field. Stanley works over `ℂ`; in prime
characteristic `p` the notion is trivial, as `isPRecursiveOfOrder_zero_of_charP` shows, since
the polynomial `X ^ p - X` vanishes at every natural number. Stanley's Definition 1.3 asks the
leading polynomial `P d` to be nonzero; here the polynomials are only asked to be not all zero,
and `isPRecursiveOfOrder_iff_exists_le` shows that a recurrence of order at most `d` in this
sense gives one of some order `e ≤ d` with nonzero leading coefficient, and conversely. The
integer-valued `MetaMathlibExt.IsPRecursiveSequence` is stated for a given recurrence, written
backwards from `u n` for `n ≥ r`, and `MetaMathlibExt.IsCFiniteSequence` is about sequences of
integer polynomials.

## References

* R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188,
  Definition 1.3 and Theorem 1.4 with its proof (p. 176).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial Filter

namespace MetaMathlibExt

variable {K : Type*} [Field K]

/-- **P-recursive sequences of order at most `d`.** For a field `K`, a sequence `a : ℕ → K` and a
natural number `d`, there are polynomials `P 0, …, P d` over `K`, not all zero, such that
`P d (n) a (n + d) + ⋯ + P 1 (n) a (n + 1) + P 0 (n) a n = 0` for every natural number `n`,
where `P i (n)` is the value of `P i` at `n`.

Source: introduced here, for the polynomially recursive functions of R. P. Stanley,
"Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188, Definition 1.3
(p. 176), which is stated there for functions `ℕ → ℂ`. -/
def IsPRecursiveOfOrder (a : ℕ → K) (d : ℕ) : Prop :=
  ∃ P : ℕ → K[X], (∃ i ≤ d, P i ≠ 0) ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range (d + 1), (P i).eval (n : K) * a (n + i) = 0

/-- **P-recursive sequences.** For a field `K`, a sequence `a : ℕ → K` is P-recursive if it is
P-recursive of order at most `d` for some natural number `d`: some recurrence
`P d (n) a (n + d) + ⋯ + P 0 (n) a n = 0`, for every natural number `n`, holds with polynomials
`P 0, …, P d` over `K`, not all zero.

Source: introduced here, for the polynomially recursive functions of R. P. Stanley,
"Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188, Definition 1.3
(p. 176), which is stated there for functions `ℕ → ℂ`. -/
def IsPRecursive (a : ℕ → K) : Prop :=
  ∃ d, IsPRecursiveOfOrder a d

-- Lowering the order past vanishing leading coefficients.
private theorem exists_le_leading_ne_zero {a : ℕ → K} :
    ∀ (d : ℕ) (P : ℕ → K[X]), (∃ i ≤ d, P i ≠ 0) →
      (∀ n : ℕ, ∑ i ∈ Finset.range (d + 1), (P i).eval (n : K) * a (n + i) = 0) →
        ∃ e ≤ d, ∃ Q : ℕ → K[X], Q e ≠ 0 ∧
          ∀ n : ℕ, ∑ i ∈ Finset.range (e + 1), (Q i).eval (n : K) * a (n + i) = 0
  | 0, P, ⟨i, hi, hPi⟩, h => by
    obtain rfl : i = 0 := by omega
    exact ⟨0, le_rfl, P, hPi, h⟩
  | d + 1, P, ⟨i, hi, hPi⟩, h => by
    by_cases hPd : P (d + 1) = 0
    · have h' : ∀ n : ℕ, ∑ i ∈ Finset.range (d + 1), (P i).eval (n : K) * a (n + i) = 0 := by
        intro n
        have := h n
        rwa [Finset.sum_range_succ, hPd, eval_zero, zero_mul, add_zero] at this
      have hi' : i ≤ d := by
        rcases Nat.lt_or_ge i (d + 1) with hlt | hge
        · omega
        · exact absurd (show i = d + 1 by omega ▸ hPi) (by simpa using hPd)
      obtain ⟨e, he, Q, hQ⟩ := exists_le_leading_ne_zero d P ⟨i, hi', hPi⟩ h'
      exact ⟨e, by omega, Q, hQ⟩
    · exact ⟨d + 1, le_rfl, P, hPd, h⟩

/-- **A nonzero leading coefficient for a P-recursive sequence.** Let $K$ be a field, let
$a:\mathbb N\to K$, and let $d\in\mathbb N$. The sequence $a$ is P-recursive of order at most $d$
if and only if some $e\le d$ admits polynomials $P_0,\ldots,P_e\in K[x]$ with $P_e\ne0$ such
that $\sum_{i=0}^{e}P_i(n)a_{n+i}=0$ for every $n\in\mathbb N$.

Source's version: Stanley states recurrences in this form, with $P_e$ not identically zero, for
functions $\mathbb N\to\mathbb C$.

Source: R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188,
Definition 1.3 (p. 176), for the recurrences (3) whose leading polynomial is not identically
zero; derived here: their equivalence with recurrences whose polynomials are not all zero. -/
theorem isPRecursiveOfOrder_iff_exists_le (a : ℕ → K) (d : ℕ) :
    IsPRecursiveOfOrder a d ↔ ∃ e ≤ d, ∃ P : ℕ → K[X], P e ≠ 0 ∧
      ∀ n : ℕ, ∑ i ∈ Finset.range (e + 1), (P i).eval (n : K) * a (n + i) = 0 := by
  constructor
  · rintro ⟨P, hP, h⟩
    exact exists_le_leading_ne_zero d P hP h
  · rintro ⟨e, he, P, hPe, h⟩
    refine ⟨fun i => if i ≤ e then P i else 0, ⟨e, he, by simpa using hPe⟩, fun n => ?_⟩
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : e + 1 ≤ d + 1))]
    · rw [← h n]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hie : i ≤ e := by
        rw [Finset.mem_range] at hi
        omega
      simp [hie]
    · intro i _ hi
      have hie : ¬i ≤ e := by
        rw [Finset.mem_range] at hi
        omega
      simp [hie]

/-- **C-finite sequences are P-recursive.** Let $K$ be a field, let $a:\mathbb N\to K$, and let
$d\in\mathbb N$. If constants $c_0,\ldots,c_d\in K$, not all zero, satisfy
$\sum_{i=0}^{d}c_i a_{n+i}=0$ for every $n\in\mathbb N$, then $a$ is P-recursive of order at
most $d$.

Source: derived here. -/
theorem isPRecursiveOfOrder_of_constant {a : ℕ → K} {d : ℕ} (c : ℕ → K)
    (hc : ∃ i ≤ d, c i ≠ 0) (h : ∀ n : ℕ, ∑ i ∈ Finset.range (d + 1), c i * a (n + i) = 0) :
    IsPRecursiveOfOrder a d := by
  obtain ⟨i, hi, hci⟩ := hc
  exact ⟨fun i => C (c i), ⟨i, hi, C_ne_zero.2 hci⟩, fun n => by simpa using h n⟩

/-- **Solutions of constant-coefficient linear recurrences are P-recursive.** Let $K$ be a field.
Every solution $u:\mathbb N\to K$ of a constant-coefficient linear recurrence of order $d$ over
$K$ is P-recursive of order at most $d$.

Source: derived here. -/
theorem isPRecursiveOfOrder_of_isSolution {E : LinearRecurrence K} {u : ℕ → K}
    (h : E.IsSolution u) : IsPRecursiveOfOrder u E.order := by
  refine isPRecursiveOfOrder_of_constant
    (fun i => if hi : i < E.order then -E.coeffs ⟨i, hi⟩ else 1)
    ⟨E.order, le_rfl, by simp⟩ fun n => ?_
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range
    (fun i => (if hi : i < E.order then -E.coeffs ⟨i, hi⟩ else 1) * u (n + i)) E.order]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, lt_irrefl, one_mul, neg_mul, Finset.sum_neg_distrib]
  rw [h n, neg_add_cancel]

/-- **Finite changes preserve a P-recursive order bound.** Let $K$ be a field and let
$a,b:\mathbb N\to K$ agree at every index $n\ge N$, for some $N\in\mathbb N$. If $a$ is
P-recursive of order at most $d$, then $b$ is P-recursive of order at most $d$.

Source's version: Stanley states, for functions $\mathbb N\to\mathbb C$, that two functions that
agree for all large $n$ are both P-recursive or neither (Theorem 1.4); his proof multiplies a
recurrence by $n(n-1)\cdots(n-n_0)$.

Source: R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980)
175–188, proof of Theorem 1.4 (p. 176). -/
theorem isPRecursiveOfOrder_of_forall_ge_eq {a b : ℕ → K} {d N : ℕ}
    (ha : IsPRecursiveOfOrder a d) (hab : ∀ n ≥ N, b n = a n) : IsPRecursiveOfOrder b d := by
  obtain ⟨P, ⟨i, hi, hPi⟩, hP⟩ := ha
  set Q : K[X] := ∏ k ∈ Finset.range N, (X - C (k : K)) with hQ
  have hQ0 : Q ≠ 0 :=
    (monic_prod_of_monic (Finset.range N) (fun k : ℕ => X - C (k : K))
      fun k _ => monic_X_sub_C (k : K)).ne_zero
  refine ⟨fun i => Q * P i, ⟨i, hi, mul_ne_zero hQ0 hPi⟩, fun n => ?_⟩
  simp only [eval_mul]
  rcases Nat.lt_or_ge n N with hn | hn
  · have hQn : Q.eval (n : K) = 0 := by
      rw [hQ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp)
    simp [hQn]
  · calc ∑ i ∈ Finset.range (d + 1), Q.eval (n : K) * (P i).eval (n : K) * b (n + i)
        = Q.eval (n : K) * ∑ i ∈ Finset.range (d + 1), (P i).eval (n : K) * a (n + i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hab (n + i) (by omega)]
          ring
      _ = 0 := by rw [hP n, mul_zero]

/-- **P-recursiveness depends only on the tail.** Let $K$ be a field and let $a,b:\mathbb N\to K$.
If $a_n=b_n$ for all sufficiently large $n$, then $a$ is P-recursive if and only if $b$ is.

Source's version: Stanley states this for functions $\mathbb N\to\mathbb C$.

Source: R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980)
175–188, Theorem 1.4 (p. 176). -/
theorem isPRecursive_congr {a b : ℕ → K} (h : a =ᶠ[atTop] b) :
    IsPRecursive a ↔ IsPRecursive b := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, isPRecursiveOfOrder_of_forall_ge_eq hd fun n hn => (hN n hn).symm⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, isPRecursiveOfOrder_of_forall_ge_eq hd fun n hn => hN n hn⟩

/-- **P-recursiveness in prime characteristic.** Let $p$ be prime and let $K$ be a field of
characteristic $p$. Every sequence $a:\mathbb N\to K$ is P-recursive of order at most zero.

Source: derived here. -/
theorem isPRecursiveOfOrder_zero_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (a : ℕ → K) : IsPRecursiveOfOrder a 0 := by
  refine ⟨fun _ => X ^ p - X, ⟨0, le_rfl, X_pow_sub_X_ne_zero hp.out.one_lt⟩, fun n => ?_⟩
  have hn : (n : K) ^ p = n := by
    have h := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card (n : ZMod p))
    rwa [map_pow, map_natCast] at h
  simp [hn]

end MetaMathlibExt
