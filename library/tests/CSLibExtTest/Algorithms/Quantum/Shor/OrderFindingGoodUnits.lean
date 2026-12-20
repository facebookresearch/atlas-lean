/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/RingTheory/ZMod/OrderFinding.lean` (Axiomatic-AI/AxQM, branch `independent`,
commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portion is the statement of `orderFinding_good_units_card_ge`, which AxQM states,
without proof, as `ZMod.orderFinding_good_units_card_ge`: here it is the statement of the private
theorem `orderFinding_good_units_card_ge_nat`, with `open Finset` from its context. Changes made:
the theorem is renamed and has a new docstring; its proof and the examples are new. The
attribution notices of AxQM's NOTICE file that pertain to this statement are reproduced in
`WantedExt/Sources/AxQM.md`.
-/

module

public import CSLibExt.Algorithms.Quantum.Shor.OrderToFactorProbability

import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the order-finding bound on good units in natural numbers

`Cslib.Shor.card_units_good_for_factoring_ge` bounds below the number of good units of an odd `n`,
those whose order `r` is even and satisfies `x ^ (r / 2) ≠ -1`, by
`(1 - 1 / 2 ^ (k - 1)) * card (ZMod n)ˣ` in the real numbers, where `k` is the number of distinct
prime factors of `n`. Multiplied by `2 ^ (k - 1)`, this is the natural-number form
`(2 ^ (k - 1) - 1) * φ(N) ≤ 2 ^ (k - 1) * #{good units}`, which AxQM states for odd `N > 1` as
`ZMod.orderFinding_good_units_card_ge`, the corrected Nielsen and Chuang Theorem 5.3
(= Theorem A4.13), and which `WantedExt/Sources/AxQM.md` records as retired against the
real-number theorem. `orderFinding_good_units_card_ge_nat` derives it here, with AxQM's statement
and hypotheses. The examples apply it at `15 = 3 * 5`, where `φ(15) = 8` and at least half of the
units are good, and at `315 = 3 ^ 2 * 5 * 7`, which has a repeated prime factor, where at least
three quarters are good. For `N = 1` the conclusion holds with both sides `0`, though AxQM's
statement asks for `1 < N`.

The bound is the corrected one. Nielsen and Chuang's errata list (October 7, 2004) amends the
lower bound in Eq. (5.60) of Theorem 5.3 to `1 - 1/2^(m-1)` (entry "pp 203"), and says that in
Theorem A4.13 the probability in Eq. (A4.32) "should be bounded below by" `1 - 1/2^(m-1)`, "not"
`1 - 1/2^m` (entry "pp 634"); archived copy:
<https://web.archive.org/web/20260420184248/https://www.michaelnielsen.org/qcqi/errata/errata.pdf>.
-/

open Finset

-- AxQM's statement assumes `1 < N`, which the derivation does not use.
set_option linter.unusedVariables false in
/-- The natural-number form of the bound on good units, with AxQM's statement and hypotheses:
`Cslib.Shor.card_units_good_for_factoring_ge` multiplied by `2 ^ (N.primeFactors.card - 1)`. -/
private theorem orderFinding_good_units_card_ge_nat
    {N : ℕ} [NeZero N] (hN : Odd N) (hN1 : 1 < N) :
    (2 ^ (N.primeFactors.card - 1) - 1) * N.totient ≤
      2 ^ (N.primeFactors.card - 1) *
        #{x : (ZMod N)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  have h := Cslib.Shor.card_units_good_for_factoring_ge hN
  rw [ZMod.card_units_eq_totient] at h
  -- Multiply the real bound `(1 - 1 / 2 ^ (m - 1)) * φ(N) ≤ #{good units}` by `2 ^ (m - 1)`.
  have hpos : (0 : ℝ) < 2 ^ (N.primeFactors.card - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hpos.le
  rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel hpos.ne'] at hmul
  have hone : 1 ≤ 2 ^ (N.primeFactors.card - 1) := Nat.one_le_two_pow
  exact_mod_cast (show (((2 ^ (N.primeFactors.card - 1) - 1) * N.totient : ℕ) : ℝ) ≤
      ((2 ^ (N.primeFactors.card - 1) *
        #{x : (ZMod N)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} : ℕ) : ℝ) by
    push_cast [Nat.cast_sub hone]
    exact hmul)

/-- For `15 = 3 * 5`, at least half of the `8` units are good. -/
example : 8 ≤ 2 * #{x : (ZMod 15)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  have hcard : (15 : ℕ).primeFactors.card = 2 := by
    change ((3 * 5 : ℕ)).primeFactors.card = 2
    rw [(show Nat.Coprime 3 5 by decide).primeFactors_mul,
      (show Nat.Prime 3 by decide).primeFactors, (show Nat.Prime 5 by decide).primeFactors]
    decide
  have htot : (15 : ℕ).totient = 8 := by decide
  simpa [hcard, htot] using orderFinding_good_units_card_ge_nat (N := 15) (by decide) (by decide)

/-- For `315 = 3 ^ 2 * 5 * 7`, at least three quarters of the `144` units are good. -/
example : 3 * 144 ≤ 4 * #{x : (ZMod 315)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  have hcard : (315 : ℕ).primeFactors.card = 3 := by
    change ((3 ^ 2 * 5 * 7 : ℕ)).primeFactors.card = 3
    rw [(show Nat.Coprime (3 ^ 2 * 5) 7 by decide).primeFactors_mul,
      (show Nat.Coprime (3 ^ 2) 5 by decide).primeFactors_mul,
      Nat.primeFactors_prime_pow (by decide) (show Nat.Prime 3 by decide),
      (show Nat.Prime 5 by decide).primeFactors, (show Nat.Prime 7 by decide).primeFactors]
    decide
  have htot : (315 : ℕ).totient = 144 := by
    change (3 ^ 2 * 5 * 7 : ℕ).totient = 144
    rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_prime_pow (by decide) (by decide), Nat.totient_prime (by decide),
      Nat.totient_prime (by decide)]
    rfl
  simpa [hcard, htot] using orderFinding_good_units_card_ge_nat (N := 315) (by decide) (by decide)

/-- For `N = 1` both sides are `0`: `1` has no prime factor, and `2 ^ (0 - 1) - 1 = 0` in natural
numbers. -/
example : (2 ^ ((1 : ℕ).primeFactors.card - 1) - 1) * (1 : ℕ).totient ≤
    2 ^ ((1 : ℕ).primeFactors.card - 1) *
      #{x : (ZMod 1)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  simp
