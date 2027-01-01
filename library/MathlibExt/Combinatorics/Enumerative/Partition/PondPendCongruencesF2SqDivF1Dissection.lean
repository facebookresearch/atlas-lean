/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection

/-!
# The 3-dissection of `f₂² / f₁`

For complex `q` with `‖q‖ < 1`, `ramanujanPsi_three_dissection` gives the analytic
three-dissection. After clearing its Euler-product denominators, the transfer lemmas
`represents_euler` and `Represents.eq_of_eval` of `ReciprocalEulerDissection` carry it
over to integer power series.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999), Lemma 10
(`jis-2024-24.4.7-lem-10`).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

open one_div_f1_pow_four_eight_twelve_two_dissection

private lemma analytic_identity (q : ℂ) (hq : ‖q‖ < 1) :
    eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 3) * eulerFunction (q ^ 9) *
        eulerFunction (q ^ 18) =
      eulerFunction q * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 +
        q * eulerFunction q * eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3 := by
  have hp (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have hd := ramanujanPsi_three_dissection q hq
  simp only [QPochhammer.qPochhammerInfRaw_eq_eulerFunction hq,
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 2 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 3 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 6 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 9 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 18 (by decide))] at hd
  field_simp [euler_ne hq, euler_ne (hp 3 (by decide)), euler_ne (hp 9 (by decide)),
    euler_ne (hp 18 (by decide))] at hd
  linear_combination hd

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **3-dissection of $f_2^2 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2^2 f_3 f_9 f_{18} = f_1 f_6 f_9^3 + q f_1 f_3 f_{18}^3$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3 f_9 f_{18}$ shows that this is equivalent to
$f_2^2 / f_1 = f_6 f_9^2 / (f_3 f_{18}) + q f_{18}^2 / f_9$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 10 (`jis-2024-24.4.7-lem-10`). -/
public theorem f2_sq_div_f1_dissection :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 =
      𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3
      + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3
    := by
  have h1 := represents_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h2 := represents_euler 2 two_ne_zero
  have h3 := represents_euler 3 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h18 := represents_euler 18 (by decide)
  have hleft := (((h2.pow 2).mul h3).mul h9).mul h18
  have hmain := (h1.mul h6).mul (h9.pow 3)
  have hcorr := ((represents_X.mul h1).mul h3).mul (h18.pow 3)
  exact hleft.eq_of_eval (hmain.add hcorr) fun q _ ↦ analytic_identity q

end

end MetaMathlibExt
