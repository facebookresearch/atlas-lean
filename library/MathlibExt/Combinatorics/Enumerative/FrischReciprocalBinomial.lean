/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

section

open scoped BigOperators

private theorem frisch_sum_succ (n b c : ℕ) :
    ∑ k ∈ Finset.range (n + 1 + 1),
      (-1 : ℚ) ^ k * (Nat.choose (n + 1) k : ℚ) * (Nat.choose (b + k) c : ℚ)⁻¹ =
    (∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (Nat.choose n k : ℚ) * (Nat.choose (b + k) c : ℚ)⁻¹) -
    (∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (Nat.choose n k : ℚ) * (Nat.choose (b + 1 + k) c : ℚ)⁻¹) := by
  simpa only [← Nat.add_assoc, Nat.add_right_comm b, pow_succ, mul_one, neg_mul, mul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg, mul_assoc, mul_left_comm] using
    Finset.sum_choose_succ_mul (fun k _ => (-1 : ℚ) ^ k * (Nat.choose (b + k) c : ℚ)⁻¹) n

private theorem frisch_step (m d : ℕ) (hd : d ≤ m) :
    (Nat.choose m d : ℚ)⁻¹ - (Nat.choose (m + 1) (d + 1) : ℚ)⁻¹ =
    ((m - d : ℕ) : ℚ) / (((m - d : ℕ) : ℚ) + 1) * (Nat.choose (m + 1) d : ℚ)⁻¹ := by
  rw [Nat.cast_choose ℚ hd, Nat.cast_choose ℚ (Nat.succ_le_succ hd),
    Nat.cast_choose ℚ (Nat.le_succ_of_le hd), Nat.succ_sub_succ, Nat.succ_sub hd]
  simp only [inv_div, Nat.succ_eq_add_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp
  rw [Nat.cast_sub hd]
  ring

/-- **Frisch's alternating reciprocal-binomial identity.** For natural numbers $n$, $b$ and $c$
with $0 < c \le b$, the rational numbers
$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \binom{b+k}{c}^{-1}$ and
$\frac{c}{n+c} \binom{n+b}{b-c}^{-1}$ are equal.

Source: H. W. Gould and Jocelyn Quaintance, "On the Binomial Identities of Frisch and
Klamkin," Journal of Integer Sequences 19 (2016), who attribute the identity to Ragnar Frisch,
"Sur les semi-invariants et moments employés dans l'étude des distributions statistiques"
(1926); lines 92–95 of <https://cs.uwaterloo.ca/journals/JIS/VOL19/Gould/gould8.tex> (file
SHA-256 `b38bfe08323efbec75bc33f6da717129832836c79d90d8e431401ac89cdbdca8`, span SHA-256
`691e02314c5d82e730769faea9e6ec288c4c72eea77ffc63d27318a55e1bdded`). The inverse Frisch
identity, Abel's infinite variant and the Klamkin identities are not included. Proves the
former `WantedExt` entry `frisch_alternating_reciprocal_binomial`.
-/
theorem frisch_alternating_reciprocal_binomial
    (n b c : ℕ) (hc : 0 < c) (hcb : c ≤ b) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (Nat.choose n k : ℚ) * (Nat.choose (b + k) c : ℚ)⁻¹ =
      (c : ℚ) / (n + c) * (Nat.choose (n + b) (b - c) : ℚ)⁻¹ := by
  induction n generalizing b with
  | zero =>
    simp only [Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one,
      Nat.add_zero, one_mul, Nat.cast_zero, zero_add]
    have hcs : Nat.choose b (b - c) = Nat.choose b c := Nat.choose_symm hcb
    rw [hcs]
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [div_self hcQ, one_mul]
  | succ n ih =>
    rw [frisch_sum_succ n b c, ih b hcb, ih (b + 1) (by omega)]
    have e1 : n + (b + 1) = (n + b) + 1 := by omega
    have e2 : (b + 1) - c = (b - c) + 1 := by omega
    have e3 : n + 1 + b = (n + b) + 1 := by omega
    rw [e1, e2, e3]
    have hstep := frisch_step (n + b) (b - c) (by omega)
    have e4 : (n + b) - (b - c) = n + c := by omega
    rw [e4] at hstep
    have e4Q : ((((n + c : ℕ))) : ℚ) = ((n : ℚ) + (c : ℚ)) := by push_cast; ring
    rw [e4Q] at hstep
    have e5Q : (((n + 1 : ℕ)) : ℚ) + ((c : ℕ) : ℚ) =
        ((((n : ℕ)) : ℚ) + (((c : ℕ)) : ℚ)) + 1 := by push_cast; ring
    rw [e5Q]
    have hncQ : ((n : ℚ) + (c : ℚ)) ≠ 0 := by
      have h : n + c ≠ 0 := by omega
      exact_mod_cast h
    have hu1 : (((n : ℚ) + (c : ℚ)) + 1) ≠ 0 := ne_of_gt (by positivity)
    rw [← mul_sub, hstep]
    field_simp

end

end MetaMathlibExt
