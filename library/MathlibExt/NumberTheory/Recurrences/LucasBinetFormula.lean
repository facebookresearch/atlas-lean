/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

section
/-- The initial values and common recurrence determine both Lucas sequences after casting. -/
private theorem lucas_eq_of_recurrence {K : Type*} [R : Ring K]
    (params : LucasSequenceParams) (u v : ℕ → K)
    (h0 : u 0 = 0 ∧ v 0 = 2) (h1 : u 1 = 1 ∧ v 1 = params.p)
    (step : ∀ n, u (n + 2) = params.p * u (n + 1) - params.q * u n ∧
      v (n + 2) = params.p * v (n + 1) - params.q * v n) (n : ℕ) :
    (lucasU params n : K) = u n ∧ (lucasV params n : K) = v n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU_zero, lucasV_zero, h0]
  | one => simp [lucasU_one, lucasV_one, h1]
  | more n ih0 ih1 =>
    rw [lucasU_add_two, lucasV_add_two]
    push_cast
    rw [ih0.1, ih0.2, ih1.1, ih1.2]
    exact ⟨(step n).1.symm, (step n).2.symm⟩

/-- **Binet formulas for Lucas sequences over any field.** Let $P$ and $Q$ be integers with
$Q \ne 0$, let $U_n = U_n(P, Q)$ and $V_n = V_n(P, Q)$ be the associated Lucas sequences, and let
$\alpha$ and $\beta$ be elements of a field $K$ with $\alpha + \beta = P$ and $\alpha \beta = Q$
in $K$. If $\alpha \ne \beta$, then for every natural number $n$,
$U_n = (\alpha^n - \beta^n) / (\alpha - \beta)$ and $V_n = \alpha^n + \beta^n$ in $K$. If
$\beta = \alpha$, then for every natural number $n$, $U_n = n \alpha^{n-1}$ and $V_n = 2 \alpha^n$
in $K$, where $\alpha^{n-1}$ is read as $1$ when $n = 0$. Here the integers $U_n$, $V_n$, $P$, $Q$
and $n$ are mapped into $K$.

No assumption on the characteristic of $K$ is made; for example $K$ may be $\mathbb{Z}/p\mathbb{Z}$
for a prime $p$, where the coefficient $n$ of the double-root formula is read modulo $p$. -/
theorem lucas_binet_formulas_of_field
    {K : Type*} [Field K]
    (params : LucasSequenceParams) (alpha beta : K)
    (hsum : alpha + beta = (params.p : K))
    (hprod : alpha * beta = (params.q : K)) :
    (alpha ≠ beta → ∀ n : ℕ,
      (lucasU params n : K) = (alpha ^ n - beta ^ n) / (alpha - beta) ∧
      (lucasV params n : K) = alpha ^ n + beta ^ n) ∧
    (beta = alpha → ∀ n : ℕ,
      (lucasU params n : K) = (n : K) * alpha ^ (n - 1) ∧
      (lucasV params n : K) = 2 * alpha ^ n) := by
  constructor
  · intro hne
    have hsub := sub_ne_zero.mpr hne
    refine lucas_eq_of_recurrence params (fun n => (alpha ^ n - beta ^ n) / (alpha - beta))
      (fun n => alpha ^ n + beta ^ n) ?_ ?_ ?_
    · simp [one_add_one_eq_two]
    · simp [div_self hsub, hsum]
    · intro n
      rw [← hsum, ← hprod]
      constructor
      · field_simp
        ring
      · ring
  · intro hbeta
    subst beta
    refine lucas_eq_of_recurrence params (fun n => (n : K) * alpha ^ (n - 1))
      (fun n => 2 * alpha ^ n) ?_ ?_ ?_
    · simp
    · simp [two_mul, hsum]
    · intro n
      rw [← hsum, ← hprod]
      constructor
      · rw [show n + 2 - 1 = n + 1 from rfl, Nat.add_sub_cancel]
        cases n <;> simp <;> ring
      · ring

/-- **Binet formulas for Lucas sequences.** Let $P$ and $Q$ be integers with $Q \ne 0$, let
$U_n = U_n(P, Q)$ and $V_n = V_n(P, Q)$ be the associated Lucas sequences, and let $\alpha$ and
$\beta$ be elements of a field $K$ of characteristic zero with $\alpha + \beta = P$ and
$\alpha \beta = Q$ in $K$. If $\alpha \ne \beta$, then for every natural number $n$,
$U_n = (\alpha^n - \beta^n) / (\alpha - \beta)$ and $V_n = \alpha^n + \beta^n$ in $K$. If
$\beta = \alpha$, then for every natural number $n$, $U_n = n \alpha^{n-1}$ and $V_n = 2 \alpha^n$
in $K$, where $\alpha^{n-1}$ is read as $1$ when $n = 0$. Here the integers $U_n$, $V_n$, $P$, $Q$
and $n$ are mapped into $K$.

In the double-root case the hypotheses give $P = 2 \alpha$ and $Q = \alpha^2$.

Proves `Wanted` entry `lucas_binet_formulas`.

Source: Christian Ballot, "A Further Generalization of a Congruence of
Wolstenholme", Journal of Integer Sequences 15 (2012), Article 12.8.6,
sequence definitions and formulas at lines 274–289,
https://cs.uwaterloo.ca/journals/JIS/VOL15/Ballot/ballot4.tex
complete-source SHA-256
`b96be332c67702b765cf4d73089ecb09c1e544c95afec737b8ff1445e4bffa17`;
normalized lines 274–289 SHA-256
`a1f6755e5072c434c537d1e8c874715fad642cdc2f3ecae191f676022d222a5e`;
normalized formula lines 283–289 SHA-256
`955c225b2d2be3f81e25044e2179816a66f1923c22b4b40bf21c9cdef276e0c9`.
-/
theorem lucas_binet_formulas
    {K : Type*} [Field K] [CharZero K]
    (params : LucasSequenceParams) (alpha beta : K)
    (hsum : alpha + beta = (params.p : K))
    (hprod : alpha * beta = (params.q : K)) :
    (alpha ≠ beta → ∀ n : ℕ,
      (lucasU params n : K) = (alpha ^ n - beta ^ n) / (alpha - beta) ∧
      (lucasV params n : K) = alpha ^ n + beta ^ n) ∧
    (beta = alpha → ∀ n : ℕ,
      (lucasU params n : K) = (n : K) * alpha ^ (n - 1) ∧
      (lucasV params n : K) = 2 * alpha ^ n) :=
  lucas_binet_formulas_of_field params alpha beta hsum hprod

end

end MetaMathlibExt
