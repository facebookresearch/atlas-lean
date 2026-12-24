/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.DDHCompositeOrder

/-! # Regression checks for the order test against DDH

In the unit group of `ZMod 7`, of order `6`, with the generator `3`: the order test with `ℓ = 2`
accepts the Diffie–Hellman triple `(3, 3, 3)` and rejects `(3, 3, 3 ^ 2)`, whose third entry is a
quadratic residue. Every unit group of a prime field is cyclic, so the theorems' hypotheses are
satisfiable: at `q = 6` the advantage is `14/27` for `ℓ = 3` and `1/2` for `ℓ = 2`, and for every
odd prime the order test with `ℓ = 2` has advantage `1/2`.
-/

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.DDHCompositeOrderTests

open Cslib.Crypto.PublicKey.ElGamal Cslib.Crypto.PublicKey.DDHCompositeOrder

private instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The unit `3` of `ZMod 7`. -/
private def three : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by norm_num)

-- The order test accepts the Diffie–Hellman triple for the exponents `1, 1`.
example : orderTest 6 2 three three three () = true := by decide

-- It rejects `(3, 3, 3 ^ 2)`: its third entry is a quadratic residue, its first two are not.
example : orderTest 6 2 three three (three ^ 2) () = false := by decide

-- With `ℓ = 3` and `q = 6`, a generator gives advantage `14/27`, above `1/3 - 1/9 = 2/9`.
example : ∃ g : (ZMod 7)ˣ, ddhAdvantage 6 g (orderTest 6 3) = 14 / 27 ∧
    (2 : ℝ) / 9 ≤ ddhAdvantage 6 g (orderTest 6 3) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 7)ˣ)
  obtain ⟨-, -, hadv, hlow, -⟩ := ddhAdvantage_orderTest hg (ZMod.card_units 7)
    Nat.prime_three (by norm_num : 3 ∣ 6)
  refine ⟨g, ?_, ?_⟩
  · rw [hadv]
    norm_num
  · refine le_trans (le_of_eq ?_) hlow
    norm_num

-- In `(ZMod 7)ˣ` a generator is not a square, its square is, and the advantage is `1/2`.
example : ∃ g : (ZMod 7)ˣ, ¬ IsSquare g ∧ IsSquare (g ^ 2) ∧
    ddhAdvantage 6 g (orderTest 6 2) = 1 / 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 7)ˣ)
  obtain ⟨hev, -, -, -, hadv⟩ := ddhAdvantage_orderTest_units_zmod (p := 7) (q := 6)
    (by norm_num) rfl hg
  refine ⟨g, ?_, ?_, hadv⟩
  · rw [← pow_one g, hev]
    decide
  · rw [hev]
    decide

-- For every odd prime `p`, some generator of `(ZMod p)ˣ` gives the order test advantage `1/2`.
example (p q : ℕ) [Fact p.Prime] [NeZero q] (hp : p ≠ 2) (hq : q = p - 1) :
    ∃ g : (ZMod p)ˣ, ddhAdvantage q g (orderTest q 2) = 1 / 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨g, (ddhAdvantage_orderTest_units_zmod hp hq hg).2.2.2.2⟩

end Cslib.Crypto.PublicKey.DDHCompositeOrderTests
