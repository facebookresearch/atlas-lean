/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.NonceCTR

/-! # Regression tests for nonce-based counter mode -/

namespace Cslib.Crypto.NonceCTRTests

open Cslib.Crypto.Framework Cslib.Crypto.Modes

/- A toy keyed function on two-block messages over `ZMod 5`: key `k`, nonce `n`, block `j`. -/
private def toyF (k : ZMod 5) (p : ZMod 3 × Fin 2) : ZMod 5 := k + (p.1.val : ZMod 5) + p.2.val

/- The pads under one nonce list the function's values at the counters `0, …, ℓ - 1`. -/
example : nonceCtrPad (toyF 1) (2 : ZMod 3) = [3, 4] := by decide

/- Encryption adds the pads block by block; a shorter message uses only the first pads. -/
example : nonceCtrEncrypt (toyF 1) [1, 1] (2 : ZMod 3) = [4, 0] := by decide

example : nonceCtrEncrypt (toyF 1) [1] (2 : ZMod 3) = [4] := by decide

example : nonceCtrEncrypt (toyF 1) [] (2 : ZMod 3) = [] := by decide

/- For the toy function `toyF 1`, the nonces `0` and `1` give different pads, so the same message
gets different ciphertexts. Distinct nonces give distinct PRF inputs, not necessarily distinct
pads. -/
example : nonceCtrEncrypt (toyF 1) [1, 1] (0 : ZMod 3) ≠
    nonceCtrEncrypt (toyF 1) [1, 1] (1 : ZMod 3) := by decide

/- Decryption subtracts the pads, and rejects a list longer than `ℓ` blocks. -/
example : (nonceCtrDecrypt (toyF 1) [4, 0] (2 : ZMod 3)).map Subtype.val = some [1, 1] := by
  decide

example : nonceCtrDecrypt (ℓ := 2) (toyF 1) [4, 0, 0] (2 : ZMod 3) = none := by decide

/- The scheme is correct for every keyed function. -/
example : (nonceCtrScheme toyF).Correct := nonceCtrScheme_correct toyF

example (k : ZMod 5) (m : NonceCtrMsg 2 (ZMod 5)) (n : ZMod 3) :
    (nonceCtrScheme toyF).dec k ((nonceCtrScheme toyF).enc k m n) n = some m :=
  (NonceEncScheme.correct_iff _).1 (nonceCtrScheme_correct toyF) k (by simp [nonceCtrScheme]) m n

/- With `ℓ = 0` the only message is the empty list, and its ciphertext is empty. -/
example (m : NonceCtrMsg 0 (ZMod 5)) : m.1 = [] := List.eq_nil_of_length_eq_zero (by omega)

/- The pad query asks `(n, 0), …, (n, ℓ - 1)` and returns the oracle's answers. -/
example : (nonceCtrPadQ (ℓ := 2) (Y := ZMod 5) (2 : ZMod 3)).run (toyF 1) = [3, 4] := by
  decide

private abbrev Len := fun m : NonceCtrMsg 2 (ZMod 5) => m.1.length

private def q (l r : List (ZMod 5)) (n : ZMod 3) (hl : l.length ≤ 2 := by decide)
    (hr : r.length ≤ 2 := by decide) (h : l.length = r.length := by decide) :
    NonceCPAQuery Len (ZMod 3) :=
  ⟨⟨l, hl⟩, ⟨r, hr⟩, h, n⟩

/- One query with nonce `0`; guess `true` exactly when the first ciphertext block is `0`. -/
private def oneQuery : OracleComp (NonceCPAQuery Len (ZMod 3)) (List (ZMod 5)) Bool :=
  .liftBind (q [0] [4] 0) fun c => .pure (c.head? == some 0)

/- Two queries with the same nonce `0`; guess `true`. -/
private def repeatQuery : OracleComp (NonceCPAQuery Len (ZMod 3)) (List (ZMod 5)) Bool :=
  .liftBind (q [0] [4] 0) fun _ => .liftBind (q [1] [1] 0) fun _ => .pure true

/- With the real function `toyF 1`, the pad at `(0, 0)` is `1`: world `false` encrypts `[0]` to
`[1]` and world `true` encrypts `[4]` to `[0]`, so the guess is right in both worlds. -/
example : (nonceCtrSim false [] oneQuery).run (toyF 1) = true := by decide

example : (nonceCtrSim true [] oneQuery).run (toyF 1) = true := by decide

/- A repeated nonce stops the simulation, which then outputs whether the bit is `false`. -/
example : (nonceCtrSim false [] repeatQuery).run (toyF 1) = true := by decide

example : (nonceCtrSim true [] repeatQuery).run (toyF 1) = false := by decide

private noncomputable def adversary : NonceCPAAdversary Len (ZMod 3) (List (ZMod 5)) Unit where
  coins := PMF.pure ()
  run _ := oneQuery

example : (nonceCtrReduction adversary (true, ())).run (toyF 1) = true := by decide

end Cslib.Crypto.NonceCTRTests
