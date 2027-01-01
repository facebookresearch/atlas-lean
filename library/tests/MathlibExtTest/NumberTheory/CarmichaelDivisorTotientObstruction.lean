/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelDivisorTotientObstruction
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The divisor clause at `561 = 3 · 11 · 17`: the unit divisor `1` and the divisor `33`, with
-- `φ(33) = 20`.
example : Nat.Coprime 1 (Nat.totient 1) ∧ Nat.Coprime 33 (Nat.totient 33) :=
  ⟨(carmichael_divisor_totient_obstruction Nat.isCarmichael_561).1 1 (one_dvd _),
    (carmichael_divisor_totient_obstruction Nat.isCarmichael_561).1 33 (by norm_num)⟩

example : Nat.totient 33 = 20 := by decide

-- The final clause, used directly.
example {n : ℕ} (h : n.IsCarmichael) : ¬21 ∣ n :=
  (carmichael_divisor_totient_obstruction h).2.2
