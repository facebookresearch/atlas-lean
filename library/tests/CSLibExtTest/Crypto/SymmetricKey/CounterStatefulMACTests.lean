/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.CounterStatefulMAC

/-!
# Tests for `CSLibExt.Crypto.SymmetricKey.CounterStatefulMAC`

* Answered at the successive counter values, two signing queries carry the nonces `0` and `1`, and
  the reduction turns a forgery `(m, (i, t))` into `((m, i), t)`.
* The theorem applies to a forger that asks no query, with every forger admissible and `ε = 1`.
-/

set_option autoImplicit false

namespace Cslib.Crypto.CounterStatefulMACTests

open Cslib.Crypto.Framework Cslib.Crypto.CounterStatefulMAC

/-- Two signing queries of the message `m`, then the forgery of `m` with the first answer. -/
private def twoQueries (m : ℕ) : OracleComp ℕ (ℕ × Bool) (ℕ × (ℕ × Bool)) :=
  .liftBind m fun a => .liftBind m fun _ => .pure (m, a)

-- The two queries are asked at the nonces `0` and `1`, and the forgery keeps the first answer.
example (m : ℕ) : counterQueries 0 (twoQueries m) =
    .liftBind (m, 0) fun t => .liftBind (m, 1) fun _ => .pure (m, (0, t)) := rfl

/-- A forger that asks no query and forges `m` with the counter value `i` and the tag `t`. -/
private noncomputable def noQueryForger (m i : ℕ) (t : Bool) : MACForger ℕ (ℕ × Bool) Unit where
  coins := PMF.pure ()
  forge _ := .pure (m, (i, t))

-- Its reduction forges the message `m` at the nonce `i` with the tag `t`.
example (m i : ℕ) (t : Bool) :
    (counterReduction (noQueryForger m i t)).forge () = .pure ((m, i), t) := rfl

-- The theorem with every forger admissible and `ε = 1`, for any nonce-based MAC.
example {K : Type} (S : MACScheme (ℕ × ℕ) K Bool) (m i : ℕ) (t : Bool) :
    winProb (counterGame S (noQueryForger m i t)) ≤ 1 :=
  counterStatefulMAC_secure S 0 1 (fun _ => True) (fun _ _ _ _ => winProb_le_one _)
    (noQueryForger m i t) trivial fun _ => trivial

end Cslib.Crypto.CounterStatefulMACTests
