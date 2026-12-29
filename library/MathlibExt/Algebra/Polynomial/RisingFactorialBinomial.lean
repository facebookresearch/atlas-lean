/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

/--
**Binomial theorem for rising factorials.** For every natural number $n$ and all real numbers
$a$ and $b$, writing $x^{\overline{m}} = x(x+1)\cdots(x+m-1)$ for the rising factorial,
$$(a+b)^{\overline{n}} = \sum_{k=0}^{n} \binom{n}{k}\, a^{\overline{k}}\, b^{\overline{n-k}}.$$

Proves `Wanted` entry `ascPochhammer_eval_add`.

Source: Paul Eloe and Catherine Kublik,
"When Numerical Analysis Crosses Paths with Catalan and Generalized Motzkin Numbers,"
Journal of Integer Sequences 21 (2018), Article 18.8.4,
Theorem (label binomthm_risingpoly), equation (label `binomial theorem`),
lines 156–161,
https://cs.uwaterloo.ca/journals/JIS/VOL21/Kublik/kublik2.tex
-/
theorem ascPochhammer_eval_add (n : ℕ) (a b : ℝ) :
    (ascPochhammer ℝ n).eval (a + b) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (ascPochhammer ℝ k).eval a *
        (ascPochhammer ℝ (n - k)).eval b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hP : ∀ (m : ℕ) (x : ℝ),
        (ascPochhammer ℝ (m + 1)).eval x =
          (ascPochhammer ℝ m).eval x * (x + (m : ℝ)) :=
      fun m x => ascPochhammer_succ_eval m x
    rw [hP n (a + b), ih, Finset.sum_mul]
    -- Step B: each term splits into an A-part and a B-part
    have eAB : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (ascPochhammer ℝ k).eval a *
          (ascPochhammer ℝ (n - k)).eval b * (a + b + (n : ℝ)))
        = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (ascPochhammer ℝ k).eval a *
          (ascPochhammer ℝ (n + 1 - k)).eval b)
        + (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (ascPochhammer ℝ (k + 1)).eval a *
          (ascPochhammer ℝ (n - k)).eval b) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_le : k ≤ n := by
        have := Finset.mem_range.mp hk
        omega
      have hkn : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hk_le
      have hPb : (ascPochhammer ℝ (n + 1 - k)).eval b
          = (ascPochhammer ℝ (n - k)).eval b * (b + ((n - k : ℕ) : ℝ)) := by
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub]
        exact ascPochhammer_succ_eval (n - k) b
      have hPa : (ascPochhammer ℝ (k + 1)).eval a
          = (ascPochhammer ℝ k).eval a * (a + (k : ℝ)) :=
        ascPochhammer_succ_eval k a
      have hs : a + b + (n : ℝ)
          = (b + ((n - k : ℕ) : ℝ)) + (a + (k : ℝ)) := by
        rw [← hkn]; ring
      rw [hPb, hPa, hs]; ring
    rw [eAB]
    -- Step C: recombine via the Pascal recurrence
    simpa only [mul_assoc] using (Finset.sum_choose_succ_mul
      (fun i j => (ascPochhammer ℝ i).eval a * (ascPochhammer ℝ j).eval b) n).symm

end MetaMathlibExt
