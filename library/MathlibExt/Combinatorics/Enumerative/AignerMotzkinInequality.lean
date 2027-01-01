/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import MathlibExt.Combinatorics.Enumerative.MotzkinNumber
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Order.SuccPred.Nat
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt
section
open scoped BigOperators

/-- The term `catalan k * C(r, 2 * k)` of the sum for the Motzkin number `M r`, in `ℚ`. -/
private noncomputable def t : ℕ → ℕ → ℚ := fun r k => (catalan k : ℚ) *
    ((Nat.choose r (2 * k) : ℕ) : ℚ)

/-- The telescoping certificate for the Motzkin recurrence: `H n 0 = 0` and
`H n (k + 1) = -4 * (n - 2 * k) * t n k`. -/
private noncomputable def H : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, (k + 1) => -4 * (((n : ℚ)) - 2 * ((k : ℚ))) * t n k

private lemma H_succ (n k : ℕ) : H n (k + 1) = -4 * (((n : ℚ)) - 2 * ((k : ℚ))) * t n k := rfl

private lemma t_eq_zero_of_lt {r k : ℕ} (h : r < 2 * k) : t r k = 0 := by
  unfold t
  have hz : Nat.choose r (2 * k) = 0 := Nat.choose_eq_zero_of_lt h
  rw [hz]
  simp

/-- For natural numbers `r` and `N` with `r / 2 < N`, the Motzkin number `M r` is the sum of the
terms `t r k` over `k < N`. -/
private lemma motzkinNumber_cast_eq_sum (r N : ℕ) (h : r / 2 < N) :
    (motzkinNumber r : ℚ) = ∑ k ∈ Finset.range N, t r k := by
  rw [motzkinNumber_eq_sum_range_half, Nat.cast_sum]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    (Finset.sum_subset (Finset.range_mono h) fun k _ hk => t_eq_zero_of_lt ?_)
  · rw [t, Nat.cast_mul, mul_comm]
  · simp only [Finset.mem_range, not_lt] at hk
    omega

/-- For all natural numbers `n` and `k`, `C(n, k) * (n - k)` may be computed with the subtraction
in `ℚ`: both sides vanish when `n < k`. -/
private lemma choose_mul_cast_sub (n k : ℕ) :
    (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) = n.choose k * ((n : ℚ) - k) := by
  rcases le_or_gt k n with h | h
  · rw [Nat.cast_sub h]
  · simp [Nat.choose_eq_zero_of_lt h]

/-- For all natural numbers `n` and `k`, `(n + 1) * t n k = (n + 1 - 2 * k) * t (n + 1) k`. -/
private lemma t_mul_succ (n k : ℕ) :
    ((n : ℚ) + 1) * t n k = ((n : ℚ) + 1 - 2 * k) * t (n + 1) k := by
  have h : ((n.choose (2 * k) * (n + 1) : ℕ) : ℚ) =
      ((n + 1).choose (2 * k) * (n + 1 - 2 * k) : ℕ) :=
    congrArg Nat.cast (Nat.choose_mul_succ_eq n (2 * k))
  rw [Nat.cast_mul, Nat.cast_mul, choose_mul_cast_sub] at h
  push_cast at h
  unfold t
  linear_combination (catalan k : ℚ) * h

/-- The Catalan recurrence `(k + 2) * C (k + 1) = 2 * (2 * k + 1) * C k` in `ℚ`, for every natural
number `k`. -/
private lemma catalan_succ_Q (k : ℕ) :
    ((k : ℚ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have hQ := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at hQ
  refine mul_left_cancel₀ (by positivity : (k : ℚ) + 1 ≠ 0) ?_
  linear_combination hQ

/-- For all natural numbers `n` and `k`, `(n + 1) * H n k = -4 * k * (k + 1) * t (n + 1) k`. -/
private lemma H_mul_succ (n k : ℕ) :
    ((n : ℚ) + 1) * H n k = -4 * k * (k + 1) * t (n + 1) k := by
  rcases k with _ | k
  · simp [H]
  have h1 := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq n (2 * k + 1))
  have h2 := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n (2 * k))
  rw [Nat.cast_mul, Nat.cast_mul, choose_mul_cast_sub] at h2
  push_cast at h1 h2
  rw [H_succ, t, t, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  push_cast
  linear_combination 4 * ((n : ℚ) + 1) * catalan k * h2 - 4 * (2 * (k : ℚ) + 1) * catalan k * h1
    + 4 * ((k : ℚ) + 1) * (n + 1).choose (2 * k + 1 + 1) * catalan_succ_Q k

/-- The Motzkin recurrence holds term by term up to a telescoping difference: for all natural
numbers `m` and `k`, `(m + 4) * t (m + 2) k - (2 * m + 5) * t (m + 1) k - 3 * (m + 1) * t m k`
equals `H (m + 1) (k + 1) - H (m + 1) k`. -/
private lemma per_k (m k : ℕ) :
    ((m : ℚ) + 4) * t (m + 2) k - (2 * m + 5) * t (m + 1) k - 3 * (m + 1) * t m k
      = H (m + 1) (k + 1) - H (m + 1) k := by
  have h0 := t_mul_succ m k
  have h1 := t_mul_succ (m + 1) k
  have hH := H_mul_succ (m + 1) k
  rw [H_succ]
  push_cast at h1 hH ⊢
  refine mul_left_cancel₀ (by positivity : (m : ℚ) + 2 ≠ 0) ?_
  linear_combination (-(m : ℚ) - 4 - 2 * k) * h1 - 3 * ((m : ℚ) + 2) * h0 + hH

/-- **The three-term recurrence for Motzkin numbers**, for every natural number `m`:
`(m + 4) * M (m + 2) = (2 * m + 5) * M (m + 1) + 3 * (m + 1) * M m`. -/
private lemma mot_recurrence (m : ℕ) :
    ((m : ℚ) + 4) * motzkinNumber (m + 2)
      = (2 * m + 5) * motzkinNumber (m + 1) + 3 * (m + 1) * motzkinNumber m := by
  have h := Finset.sum_range_sub (H (m + 1)) (m + 3)
  simp only [← per_k, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [← motzkinNumber_cast_eq_sum _ _ (by omega), ← motzkinNumber_cast_eq_sum _ _ (by omega),
    ← motzkinNumber_cast_eq_sum _ _ (by omega), H_succ, t_eq_zero_of_lt (by omega), H] at h
  linear_combination h

/-- Every Motzkin number is positive, stated in `ℚ`. -/
private lemma mot_pos (r : ℕ) : (0 : ℚ) < motzkinNumber r :=
  Nat.cast_pos.2 (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩)

/-- The Motzkin number `M 3` is `4`, stated in `ℚ`. -/
private lemma mot_three : (motzkinNumber 3 : ℚ) = 4 := by
  have h := mot_recurrence 1
  norm_num [motzkinNumber_one, motzkinNumber_two] at h
  linarith

/-- For every natural number `n ≥ 2`, the ratio `M (n + 1) / M n` lies between
`6 * (n + 1) / (2 * n + 5)` and `3 * (2 * n + 3) / (2 * (n + 3))`; both bounds are stated with
the denominators cleared. -/
private lemma bounds (n : ℕ) (hn : 2 ≤ n) :
    6 * ((n : ℚ) + 1) * motzkinNumber n ≤ (2 * n + 5) * motzkinNumber (n + 1) ∧
      2 * ((n : ℚ) + 3) * motzkinNumber (n + 1) ≤ 3 * (2 * n + 3) * motzkinNumber n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [motzkinNumber_two, mot_three]
  | succ n hn ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have h := mot_recurrence n
    have hpos := mot_pos n
    push_cast
    constructor
    · refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 2 * (n + 3) * (n + 4))
      linear_combination (2 * (n : ℚ) ^ 2 + 12 * n + 13) * hhi + 9 * (2 * (n : ℚ) + 1) * hpos
        - 2 * ((n : ℚ) + 3) * (2 * n + 7) * h
    · linear_combination hlo + 2 * h

/-- Motzkin numbers are log-convex: `M (m + 1) ^ 2 ≤ M m * M (m + 2)` for every natural
number `m`. -/
private lemma log_convex (m : ℕ) :
    (motzkinNumber (m + 1) : ℚ) ^ 2 ≤ motzkinNumber m * motzkinNumber (m + 2) := by
  obtain rfl | rfl | hm : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  · norm_num [motzkinNumber_zero, motzkinNumber_one, motzkinNumber_two]
  · norm_num [motzkinNumber_one, motzkinNumber_two, mot_three]
  · have hhi := (bounds m hm).2
    have hlo := (bounds (m + 1) (by omega)).1
    have h0 := mot_pos m
    have h1 := mot_pos (m + 1)
    have h2 := mot_pos (m + 2)
    push_cast at hlo
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 12 * (m + 2) * (m + 3))
    have h := mul_le_mul hhi hlo (by positivity) (by positivity)
    linear_combination h + 9 * mul_pos h0 h2

/-- `M (m + 1) < M (m + 2)` for every natural number `m`, stated as a positive difference
in `ℚ`. -/
private lemma diff_pos (m : ℕ) :
    (0 : ℚ) < (motzkinNumber (m + 2) : ℚ) - motzkinNumber (m + 1) := by
  have h0 := mot_pos m
  have h1 := mot_pos (m + 1)
  have h : ((m : ℚ) + 4) * (motzkinNumber (m + 2) - motzkinNumber (m + 1)) =
      (m + 1) * (motzkinNumber (m + 1) + 3 * motzkinNumber m) := by
    linear_combination mot_recurrence m
  exact pos_of_mul_pos_right (h ▸ by positivity) (by positivity : (0 : ℚ) ≤ m + 4)

/-- For every natural number `r`, the explicit sum in `aigner_motzkin_ratio_inequality` is the
Motzkin number `motzkinNumber r`. -/
private lemma motzkinNumber_eq_explicit_sum (r : ℕ) :
    motzkinNumber r = ∑ k ∈ Finset.range (r / 2 + 1),
      (Nat.choose (2 * k) k / (k + 1)) * Nat.choose r (2 * k) := by
  rw [motzkinNumber_eq_sum_range_half]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, mul_comm]

/-- **Aigner's ratio inequality for Motzkin numbers, explicit sum form.** For $r \ge 0$ let
$M_r = \sum_{k=0}^{\lfloor r/2 \rfloor} \frac{1}{k+1}\binom{2k}{k}\binom{r}{2k}$, where each
factor $\frac{1}{k+1}\binom{2k}{k}$ is the $k$-th Catalan number, an integer. Then for every
$n \ge 1$, in the rational numbers,
$$
\frac{M_n - M_{n-1}}{M_{n+1} - M_n} \le \frac{M_n}{M_{n+1}}.
$$

Source: Takashi Agoh and Horst Alzer, "Mean Value Inequalities for Motzkin Numbers",
Journal of Integer Sequences 24 (2021), Article 21.6.8: Motzkin-number definition, lines
89--107, span SHA-256 `25821864e9da743abcc457fc8eb6b4552118fe71e96860b9dcfccafd67265509`;
Aigner ratio inequality, lines 373--386, equation (11), span SHA-256
`c1aac7efaa47a655d6ec5700396a2da6d327480cb691be23c5438f68f4c54292`; source file SHA-256
`b4e1a1ea2e4c22d7d5ee39e09ccac420b7f09db9eeacc83d0023e1deacb051d6`. Stable identifiers: queue
item `jis_grounded_4ec4cac48d863b8ffa953aa1`, record
`jis_grounded_4ec4cac48d863b8ffa953aa1__aigner_motzkin_ratio_inequality`, named
dependency/concept `jis_dep_ed005189a28461a49aaf0092`. The same inequality for the canonical
`MetaMathlibExt.motzkinNumber` is `motzkinNumber_ratio_inequality`.

Proves `Wanted` entry `aigner_motzkin_ratio_inequality`.

Source: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Alzer/alzer8.tex>.
-/
theorem aigner_motzkin_ratio_inequality (n : ℕ) (hn : 1 ≤ n) :
    let M : ℕ → ℕ := fun r =>
      ∑ k ∈ Finset.range (r / 2 + 1),
        (Nat.choose (2 * k) k / (k + 1)) * Nat.choose r (2 * k)
    (((M n : ℚ) - (M (n - 1) : ℚ)) /
        ((M (n + 1) : ℚ) - (M n : ℚ))) ≤
      (M n : ℚ) / (M (n + 1) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [← motzkinNumber_eq_explicit_sum, Nat.add_sub_cancel]
  rw [div_le_div_iff₀ (diff_pos m) (mot_pos (m + 2))]
  linear_combination log_convex m

/-- **Aigner's ratio inequality for Motzkin numbers.** Let $M_n$ denote the $n$-th Motzkin
number. For every $n \ge 1$,
$$
\frac{M_n - M_{n-1}}{M_{n+1} - M_n} \le \frac{M_n}{M_{n+1}}.
$$

Source: Takashi Agoh and Horst Alzer, *Mean Value Inequalities for Motzkin Numbers*,
Journal of Integer Sequences 24 (2021), Article 21.6.8, equation (11). -/
theorem motzkinNumber_ratio_inequality (n : ℕ) (hn : 1 ≤ n) :
    ((motzkinNumber n : ℚ) - motzkinNumber (n - 1)) /
        ((motzkinNumber (n + 1) : ℚ) - motzkinNumber n) ≤
      (motzkinNumber n : ℚ) / motzkinNumber (n + 1) := by
  simp only [motzkinNumber_eq_explicit_sum]
  exact aigner_motzkin_ratio_inequality n hn

end
end MetaMathlibExt
