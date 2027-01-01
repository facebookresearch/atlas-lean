/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.LinearChecksumStream

/-! # Regression tests for stream encryption with a linear checksum -/

namespace Cslib.Crypto.ModesTests

open Cslib.Crypto.Framework Cslib.Crypto.Modes Cslib.Crypto.HMAC

/- The identity checksum on two-bit messages is linear. -/
private theorem isXorLinear_id : IsXorLinear (fun v : List.Vector Bool 2 => v) :=
  fun _ _ => rfl

/- A toy keystream for one-bit keys and IVs of length zero. -/
private def toyKs (k : Bool) (_ : List.Vector Bool 0) (ℓ : ℕ) : List.Vector Bool ℓ :=
  List.Vector.replicate ℓ k

private def m₀ : List.Vector Bool 2 := ⟨[false, false], rfl⟩

private def Δ₀ : List.Vector Bool 2 := ⟨[true, false], rfl⟩

example : xorBlock m₀ Δ₀ = Δ₀ := rfl

example : xorBlock m₀ Δ₀ ≠ m₀ := by decide

/- Honest ciphertexts decrypt to their message. -/
example (k : Bool) (iv : List.Vector Bool 0) :
    (checksumStream 0 2 2 (PMF.pure true) toyKs (fun v => v)).dec k
      (ivStreamEnc toyKs k iv (m₀.toList ++ m₀.toList)) = some m₀ :=
  dec_checksumStream_ivStreamEnc _ _ _ k iv m₀

/- The forged ciphertext decrypts to `m₀ ⊕ Δ₀`. -/
example (k : Bool) (iv : List.Vector Bool 0) :
    (checksumStream 0 2 2 (PMF.pure true) toyKs (fun v => v)).dec k
      (maskBody 0 (ivStreamEnc toyKs k iv (m₀.toList ++ m₀.toList),
        Δ₀.toList ++ Δ₀.toList)) = some Δ₀ :=
  dec_checksumStream_maskBody _ _ _ isXorLinear_id k iv m₀ Δ₀

/- The forger wins both integrity experiments with probability one. -/
example : ctxtGame (checksumStream 0 2 2 (PMF.pure true) toyKs (fun v => v))
    (checksumForger 0 (fun v => v) m₀ Δ₀ (PMF.pure ())) = PMF.pure true :=
  ctxtGame_checksumForger _ _ _ isXorLinear_id (by decide) _

example : ptxtGame (checksumStream 0 2 2 (PMF.pure true) toyKs (fun v => v))
    (checksumForger 0 (fun v => v) m₀ Δ₀ (PMF.pure ())) = PMF.pure true :=
  ptxtGame_checksumForger _ _ _ isXorLinear_id (by decide) _

end Cslib.Crypto.ModesTests
