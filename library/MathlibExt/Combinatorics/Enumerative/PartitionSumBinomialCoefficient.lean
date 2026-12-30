/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

open Finset Polynomial

/-- For `a : ℕ → ℕ` and natural numbers `L`, `m`, `n`, `l` with `l ≤ L`, the coefficient of `X ^ l`
in `(1 + ∑ j : Fin m, a j * X ^ (j + 1)) ^ n` is the sum, over all `s : Fin m → Fin (L + 1)` with
`∑ k, (k + 1) * s k = l`, of the product over `k : Fin m` of
`(n - ∑ i with k < i, s i).choose (s k) * a k ^ s k`, with truncated subtraction. The proof is by
induction on `m`: split off the last summand and expand with the binomial theorem `add_pow`. -/
private lemma coeff_one_add_sum_pow (a : ℕ → ℕ) (L m n l : ℕ) (hl : l ≤ L) :
    ((1 + ∑ j : Fin m, C (a j) * X ^ ((j : ℕ) + 1) : ℕ[X]) ^ n).coeff l =
      ∑ s : Fin m → Fin (L + 1),
        if ∑ k : Fin m, ((k : ℕ) + 1) * (s k : ℕ) = l then
          ∏ k : Fin m, (n - ∑ i : Fin m, if k < i then (s i : ℕ) else 0).choose (s k : ℕ) *
            a k ^ (s k : ℕ)
        else 0 := by
  induction m generalizing n l with
  | zero => simp [coeff_one, eq_comm]
  | succ m ih =>
    trans ∑ t ∈ range (L + 1), if (m + 1) * t ≤ l then
        ((1 + ∑ j : Fin m, C (a j) * X ^ ((j : ℕ) + 1) : ℕ[X]) ^ (n - t)).coeff (l - (m + 1) * t) *
          (n.choose t * a m ^ t) else 0
    · have h (t : ℕ) (p : ℕ[X]) : ((C (a m) * X ^ (m + 1)) ^ t * p * (n.choose t : ℕ[X])).coeff l =
          if (m + 1) * t ≤ l then p.coeff (l - (m + 1) * t) * (n.choose t * a m ^ t) else 0 := by
        rw [← coeff_mul_C, ← coeff_mul_X_pow', C_mul, C_pow, ← C_eq_natCast, Nat.cast_id]
        exact congrArg (fun q : ℕ[X] => q.coeff l) (by ring)
      rw [Fin.sum_univ_castSucc, ← add_assoc, add_comm, add_pow, finsetSum_coeff]
      simp only [Fin.val_last, Fin.val_castSucc, h]
      refine sum_congr_of_eq_on_inter (fun t _ ht => ite_eq_right ?_) (fun t _ ht => ?_)
        fun _ _ _ => rfl
      · rw [mem_range] at ht
        nlinarith
      · rw [mem_range, not_lt] at ht
        simp [Nat.choose_eq_zero_of_lt ht]
    · rw [← (Fin.snocEquiv fun _ => Fin (L + 1)).sum_comp, Fintype.sum_prod_type,
        ← Fin.sum_univ_eq_sum_range (n := L + 1)
          (fun t => if (m + 1) * t ≤ l then _ * (n.choose t * a m ^ t) else 0)]
      refine sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · rw [ih _ _ ((l.sub_le _).trans hl), sum_mul]
        simp only [ite_mul, zero_mul, Fin.snocEquiv_apply, Fin.sum_univ_castSucc,
          Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
          Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, (Fin.le_last _).not_gt, ↓reduceIte,
          sum_const_zero, add_zero, tsub_zero, Nat.sub_sub, add_comm (t : ℕ),
          eq_tsub_iff_add_eq_of_le ht]
      · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
        simp only [Fin.snocEquiv_apply, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last]
        omega

/--
**Partition-sum expansion of $\binom{nm}{l}$, unconditional form.** For all natural numbers $n$,
$m$ and $l$, let $P$ be the set of tuples $s = (s_1, \dots, s_m)$ of natural numbers with
$\sum_{j=1}^{m} j\,s_j = l$, and for $s \in P$ write $T_j(s) = s_{j+1} + \dots + s_m$. Then
$$\binom{nm}{l} = \sum_{s \in P} \prod_{j=1}^{m} \binom{n - T_j(s)}{s_j} \binom{m}{j}^{s_j},$$
where $n - T_j(s)$ is read as $0$ when $T_j(s) > n$. No positivity or range conditions on $n$,
$m$ and $l$ are needed.
-/
theorem choose_mul_eq_partition_sum_unconditional
    (n m l : ℕ) :
    Nat.choose (n * m) l =
      ∑ s : {s : Fin m → Fin (l + 1) //
          ∑ k : Fin m, ((k : ℕ) + 1) * (s k : ℕ) = l},
        ∏ k : Fin m,
          Nat.choose
              (n - ∑ i : Fin m, if k < i then (s.1 i : ℕ) else 0)
              (s.1 k : ℕ) *
            Nat.choose m ((k : ℕ) + 1) ^ (s.1 k : ℕ) := by
  have hm : (1 + X : ℕ[X]) ^ m =
      1 + ∑ j : Fin m, C (m.choose ((j : ℕ) + 1)) * X ^ ((j : ℕ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (m.choose (j + 1)) * X ^ (j + 1) : ℕ → ℕ[X]),
      add_comm, add_pow, sum_range_succ', add_comm]
    simp [mul_comm]
  rw [← Nat.cast_id (Nat.choose _ _), ← coeff_one_add_X_pow, mul_comm, pow_mul, hm,
    coeff_one_add_sum_pow (fun j => m.choose (j + 1)) l m n l le_rfl, ← sum_filter]
  exact sum_subtype _ (by simp) _

/--
**Partition-sum expansion of $\binom{nm}{l}$.** Let $n$ and $m$ be positive natural numbers and
let $l$ be a natural number with $1 \le l \le nm$. Let $P$ be the set of tuples
$s = (s_1, \dots, s_m)$ of natural numbers with $\sum_{j=1}^{m} j\,s_j = l$, and for $s \in P$
write $T_j(s) = s_{j+1} + \dots + s_m$. Then
$$\binom{nm}{l} = \sum_{s \in P} \prod_{j=1}^{m} \binom{n - T_j(s)}{s_j} \binom{m}{j}^{s_j},$$
where $n - T_j(s)$ is read as $0$ when $T_j(s) > n$.

The five bounds (`_hn`, `_hm`, `_hl`, `_hl_lower`, `_hl_upper`) are retained to match the source
statement; `choose_mul_eq_partition_sum_unconditional` proves the same identity without them.

Proves `Wanted` entry `choose_mul_eq_partition_sum`.

Source: Jocelyn Quaintance and Harris Kwong, "Permutations and Combinations of Colored Multisets,"
Journal of Integer Sequences 13 (2010), Article 10.2.6,
Theorem (label thm:1.2), lines 329–336.
`https://cs.uwaterloo.ca/journals/JIS/VOL13/Kwong/kwong6.tex`
-/
theorem choose_mul_eq_partition_sum
    (n m l : ℕ) (_hn : 0 < n) (_hm : 0 < m) (_hl : 0 < l)
    (_hl_lower : 1 ≤ l) (_hl_upper : l ≤ n * m) :
    Nat.choose (n * m) l =
      ∑ s : {s : Fin m → Fin (l + 1) //
          ∑ k : Fin m, ((k : ℕ) + 1) * (s k : ℕ) = l},
        ∏ k : Fin m,
          Nat.choose
              (n - ∑ i : Fin m, if k < i then (s.1 i : ℕ) else 0)
              (s.1 k : ℕ) *
            Nat.choose m ((k : ℕ) + 1) ^ (s.1 k : ℕ) := by
  exact choose_mul_eq_partition_sum_unconditional n m l

end MetaMathlibExt
