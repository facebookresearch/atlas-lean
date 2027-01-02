/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import MathlibExt.Algebra.Polynomial.RisingFactorialBinomial

@[expose] public section

namespace MetaMathlibExt

private theorem riseFact_vandermonde (d : ℕ) (x y : ℝ) :
    (∏ j ∈ Finset.range d, (x + y + (j : ℝ))) / (d.factorial : ℝ) =
    ∑ k ∈ Finset.range (d + 1),
      (((∏ j ∈ Finset.range k, (x + (j : ℝ))) / (k.factorial : ℝ)) *
      ((∏ j ∈ Finset.range (d - k), (y + (j : ℝ))) / ((d - k).factorial : ℝ))) := by
  have hP : ∀ (z : ℝ) (t : ℕ),
      ∏ j ∈ Finset.range t, (z + (j : ℝ)) = (ascPochhammer ℝ t).eval z := by
    intro z t
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval]
  simp only [hP]
  rw [ascPochhammer_eval_add, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (d.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkd).ne'
  rw [← Nat.choose_mul_factorial_mul_factorial hkd]
  push_cast
  field_simp

/-- A natural number $m < b^N$ is the positional sum of its $N$ lowest base-$b$ digits. -/
private theorem digit_recon (b N m : ℕ) (hm : m < b ^ N) :
    ∑ i : Fin N, m / b ^ i.val % b * b ^ i.val = m := by
  simpa only [finFunctionFinEquiv_apply, finFunctionFinEquiv_symm_apply_val] using
    congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨m, hm⟩ : Fin (b ^ N)))

/-- If $t_j < b$ for every $j < N$, then the $i$-th base-$b$ digit of $\sum_{j<N} t_j b^j$ is $t_i$
for every $i < N$. -/
private theorem digit_ofSum (b N : ℕ) (t : Fin N → ℕ) (ht : ∀ i, t i < b) (i : Fin N) :
    (∑ j, t j * b ^ j.val) / b ^ i.val % b = t i := by
  simpa only [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_apply] using
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply fun j => ⟨t j, ht j⟩) i)

/-- **Base-$b$ generalized digital binomial theorem.** Let $b \ge 2$, let $N$ and $n$ be natural
numbers with $n < b^N$, and let $x$ and $y$ be real numbers. For a natural number $m$ write
$m_i = \lfloor m / b^i \rfloor \bmod b$ for its $i$-th base-$b$ digit, and write
$z^{\overline{j}} = z(z+1)\cdots(z+j-1)$ for the rising factorial. Then
$$\prod_{i=0}^{N-1} \frac{(x+y)^{\overline{n_i}}}{n_i!} = \sum_{m} \left(\prod_{i=0}^{N-1}
\frac{x^{\overline{m_i}}}{m_i!}\right) \left(\prod_{i=0}^{N-1}
\frac{y^{\overline{(n-m)_i}}}{(n-m)_i!}\right),$$
where the sum runs over the natural numbers $m \le n$ with $m_i \le n_i$ for every $i < N$.

Proves `Wanted` entry `base_b_generalized_digital_binomial_theorem`.

Source: Hieu D. Nguyen, "A Generalization of the Digital Binomial
Theorem," Journal of Integer Sequences 18 (2015), Article 15.5.7,
Theorem (label th:digital-binomial-theorem-non-binary),
equation (eq:digital-binomial-theorem-non-binary), lines 122–127,
https://cs.uwaterloo.ca/journals/JIS/VOL18/Nguyen/nguyen6.tex
-/
theorem base_b_generalized_digital_binomial_theorem
    (b N n : ℕ) (x y : ℝ) (hb : 2 ≤ b) (hn : n < b ^ N) :
    (∏ i ∈ Finset.range N,
      ((∏ j ∈ Finset.range (n / b ^ i % b), (x + y + (j : ℝ))) /
        ((n / b ^ i % b).factorial : ℝ)) =
      ∑ m ∈ Finset.filter
        (fun m => ∀ i ∈ Finset.range N, m / b ^ i % b ≤ n / b ^ i % b)
        (Finset.range (n + 1)),
        ((∏ i ∈ Finset.range N,
          ((∏ j ∈ Finset.range (m / b ^ i % b), (x + (j : ℝ))) /
            ((m / b ^ i % b).factorial : ℝ))) *
          (∏ i ∈ Finset.range N,
            ((∏ j ∈ Finset.range ((n - m) / b ^ i % b), (y + (j : ℝ))) /
              (((n - m) / b ^ i % b).factorial : ℝ))))) := by
  have hdig_lt (i : ℕ) : n / b ^ i % b < b := Nat.mod_lt _ (by omega)
  -- If each `t i` is at most the `i`-th digit of `n`, subtracting `∑ i, t i * b ^ i` from `n`
  -- needs no borrowing.
  have hsub (t : Fin N → ℕ) (ht : ∀ i, t i ≤ n / b ^ i.val % b) :
      ∑ i, t i * b ^ i.val ≤ n ∧ ∀ i : Fin N,
        (n - ∑ j, t j * b ^ j.val) / b ^ i.val % b = n / b ^ i.val % b - t i := by
    have hadd : ∑ i : Fin N, (n / b ^ i.val % b - t i) * b ^ i.val + ∑ i, t i * b ^ i.val = n := by
      rw [← Finset.sum_add_distrib, ← digit_recon b N n hn]
      simp only [← add_mul, Nat.sub_add_cancel (ht _), digit_recon b N n hn]
    refine ⟨by omega, fun i => ?_⟩
    rw [Nat.sub_eq_of_eq_add hadd.symm]
    exact digit_ofSum b N _ (fun j => (Nat.sub_le _ _).trans_lt (hdig_lt j)) i
  rw [Finset.prod_range]
  simp only [riseFact_vandermonde]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun t => ∑ i, t i * b ^ i.val) (fun m i => m / b ^ i.val % b)
    ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  · intro t ht
    refine ⟨(hsub t ht).1, fun i hi => ?_⟩
    rw [digit_ofSum b N t (fun j => (ht j).trans_lt (hdig_lt j)) ⟨i, hi⟩]
    exact ht ⟨i, hi⟩
  · exact fun m hm i => hm.2 i i.isLt
  · exact fun t ht => funext (digit_ofSum b N t fun j => (ht j).trans_lt (hdig_lt j))
  · exact fun m hm => digit_recon b N m (hm.1.trans_lt hn)
  · intro t ht
    rw [Finset.prod_range, Finset.prod_range, ← Finset.prod_mul_distrib]
    simp only [digit_ofSum b N t fun j => (ht j).trans_lt (hdig_lt j), (hsub t ht).2]

end MetaMathlibExt
