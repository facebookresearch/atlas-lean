/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Three-dissection of the Euler quotient $f_2 / (f_1 f_4)$

The denominator-cleared three-dissection of the integer Euler products follows, for complex $q$
with $|q| < 1$, by applying `eulerFunction_one_div_two_sq_eq` at the negated argument. The Euler
factors are nonzero there by `euler_ne`. The lemmas `represents_euler` and `Represents.eq_of_eval`
of `MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection` transfer the
identity, used only for $q \ne 0$ with $|q| < 1$, to integer power series.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999),
Lemma 7 (`jis-2024-24.4.7-lem-7`).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

private theorem analytic_dissection (q : ℂ) (hq : ‖q‖ < 1)
    (h1 : eulerFunction q ≠ 0) (h2 : eulerFunction (q ^ 2) ≠ 0)
    (h3 : eulerFunction (q ^ 3) ≠ 0) (h4 : eulerFunction (q ^ 4) ≠ 0)
    (h6 : eulerFunction (q ^ 6) ≠ 0) (h9 : eulerFunction (q ^ 9) ≠ 0)
    (h12 : eulerFunction (q ^ 12) ≠ 0) (h18 : eulerFunction (q ^ 18) ≠ 0)
    (h36 : eulerFunction (q ^ 36) ≠ 0) :
    let f : ℕ → ℂ := fun k => eulerFunction (q ^ k)
    f 2 * f 3 ^ 4 * f 9 ^ 3 * f 12 ^ 4 * f 18 ^ 3 * f 36 ^ 3 =
      f 1 * f 3 ^ 2 * f 4 * f 12 ^ 2 * f 18 ^ 12 +
        q * f 1 * f 3 * f 4 * f 6 ^ 2 * f 9 ^ 3 * f 12 * f 18 ^ 6 * f 36 ^ 3 +
        q ^ 2 * f 1 * f 4 * f 6 ^ 4 * f 9 ^ 6 * f 36 ^ 6 := by
  let f : ℕ → ℂ := fun k => eulerFunction (q ^ k)
  have hk (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have diag (k : ℕ) (hk0 : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) = f k :=
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hk k hk0)
  have negDiag (k : ℕ) (hk0 : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (-q ^ k) (-q ^ k) =
        f (2 * k) ^ 3 / (f k * f (4 * k)) := by
    have hs := QPochhammer.qPochhammerInfRaw_split (-q ^ k) (-q ^ k)
      (by simpa only [norm_neg] using hk k hk0) 2
    rw [Fin.prod_univ_two] at hs
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      ← pow_two, neg_sq] at hs
    rw [hs, (ramanujan_psi_f_chi_eq_qPochhammer (q ^ k) (hk k hk0)).2.2.1]
    simp only [← pow_mul, mul_comm k 2, mul_comm k 4, diag k hk0,
      diag (2 * k) (by omega), diag (4 * k) (by omega)]
    ring
  have hn1 := negDiag 1 one_ne_zero
  have hn3 := negDiag 3 (by decide)
  have hn9 := negDiag 9 (by decide)
  have hi := eulerFunction_one_div_two_sq_eq (-q) (by simpa only [norm_neg] using hq)
  norm_num only [QPochhammer.qPochhammerInf] at hi
  simp only [dite_false] at hi
  simp only [(by decide : Even (2 : ℕ)).neg_pow, (by decide : Even (6 : ℕ)).neg_pow,
    (by decide : Even (18 : ℕ)).neg_pow, (by decide : Odd (3 : ℕ)).neg_pow,
    (by decide : Odd (9 : ℕ)).neg_pow, pow_one, hn3, hn9, diag 2 (by decide),
    diag 6 (by decide), diag 18 (by decide)] at hi
  simp only [pow_one] at hn1
  rw [hn1] at hi
  have hquot : f 2 / (f 1 * f 4) =
      f 18 ^ 9 / (f 3 ^ 2 * f 9 ^ 3 * f 12 ^ 2 * f 36 ^ 3) +
        q * f 6 ^ 2 * f 18 ^ 3 / (f 3 ^ 3 * f 12 ^ 3) +
        q ^ 2 * f 6 ^ 4 * f 9 ^ 3 * f 36 ^ 3 / (f 3 ^ 4 * f 12 ^ 4 * f 18 ^ 3) := by
    convert hi using 1 <;> dsimp only [f]
    all_goals field_simp [h1, h2, h3, h4, h6, h9, h12, h18, h36]
    ring
  dsimp only
  have hc := congrArg (fun t : ℂ =>
    t * (f 1 * f 3 ^ 4 * f 4 * f 9 ^ 3 * f 12 ^ 4 * f 18 ^ 3 * f 36 ^ 3)) hquot
  dsimp only [f] at hc ⊢
  field_simp [h1, h2, h3, h4, h6, h9, h12, h18, h36] at hc
  simp only [pow_one]
  linear_combination hc

local notation "𝔣" => qEulerProduct

open one_div_f1_pow_four_eight_twelve_two_dissection in
/-- **3-dissection of $f_2 / (f_1 f_4)$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2 f_3^4 f_9^3 f_{12}^4 f_{18}^3 f_{36}^3 = f_1 f_3^2 f_4 f_{12}^2 f_{18}^{12} +
q f_1 f_3 f_4 f_6^2 f_9^3 f_{12} f_{18}^6 f_{36}^3 + q^2 f_1 f_4 f_6^4 f_9^6 f_{36}^6$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3^4 f_4 f_9^3 f_{12}^4 f_{18}^3 f_{36}^3$ shows that this is equivalent to
$f_2 / (f_1 f_4) = f_{18}^9 / (f_3^2 f_9^3 f_{12}^2 f_{36}^3) +
q f_6^2 f_{18}^3 / (f_3^3 f_{12}^3) + q^2 f_6^4 f_9^3 f_{36}^3 / (f_3^4 f_{12}^4 f_{18}^3)$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 7 (`jis-2024-24.4.7-lem-7`). -/
public theorem f2_div_f1_f4_dissection :
    𝔣 2 * 𝔣 3 ^ 4 * 𝔣 9 ^ 3 * 𝔣 12 ^ 4 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3 =
      𝔣 1 * 𝔣 3 ^ 2 * 𝔣 4 * 𝔣 12 ^ 2 * 𝔣 18 ^ 12
      + X * 𝔣 1 * 𝔣 3 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 12 * 𝔣 18 ^ 6 * 𝔣 36 ^ 3
      + X ^ 2 * 𝔣 1 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 9 ^ 6 * 𝔣 36 ^ 6
    := by
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have hleft := (((f 2).mul ((f 3).pow 4)).mul ((f 9).pow 3)).mul ((f 12).pow 4)
  have hleft := (hleft.mul ((f 18).pow 3)).mul ((f 36).pow 3)
  have h0 := (((f 1).mul ((f 3).pow 2)).mul (f 4)).mul ((f 12).pow 2)
  have h0 := h0.mul ((f 18).pow 12)
  have h1 := (((represents_X.mul (f 1)).mul (f 3)).mul (f 4)).mul ((f 6).pow 2)
  have h1 := (((h1.mul ((f 9).pow 3)).mul (f 12)).mul ((f 18).pow 6)).mul ((f 36).pow 3)
  have h2 := (((represents_X.pow 2).mul (f 1)).mul (f 4)).mul ((f 6).pow 4)
  have h2 := (h2.mul ((f 9).pow 6)).mul ((f 36).pow 6)
  refine hleft.eq_of_eval ((h0.add h1).add h2) fun q _ hq ↦ ?_
  have hne (k : ℕ) (hk : k ≠ 0 := by decide) : eulerFunction (q ^ k) ≠ 0 :=
    euler_ne (by simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq hk)
  exact analytic_dissection q hq (euler_ne hq) (hne 2) (hne 3) (hne 4) (hne 6) (hne 9) (hne 12)
    (hne 18) (hne 36)

end

end MetaMathlibExt
