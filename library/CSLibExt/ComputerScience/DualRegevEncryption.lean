/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.PublicKey.MLKEM.Compression
public import Mathlib.Data.Matrix.Mul

/-!
# Dual-Regev public-key encryption

We construct the three algorithms as a `PKEScheme` over a power-of-two modulus.
The error vector and scalar error are sampled together, so their coordinates may be correlated.
-/

public section

namespace Cslib.Crypto.PublicKey.DualRegev

open Cslib.Crypto.Framework
open Cslib.Crypto.PublicKey.MLKEM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix

-- Positivity and bounded support restrict the stated parameter regime, but the three
-- algorithms are defined without these hypotheses. In particular, no correctness bound is needed.
/-- **Dual-Regev public-key encryption, with bounded integer errors.** For `q = 2^w`,
`w ≥ 1` and positive dimensions `n, m`, independently sample a uniform matrix `A` and a
uniform binary secret `e`. Publish `(A, eᵀ A)` and retain `e`. Encryption of a bit samples
uniform `s` independently of `(x, x₀)` from the supplied joint integer error law, then
returns `(A s + x, ⟨u, s⟩ + x₀ + μ 2^(w-1))`, reducing integer errors modulo `q`.
Decryption applies the existing one-bit coefficient compression to `c₀ - ⟨e, b⟩` and
returns its Boolean value; rounding ties go toward positive infinity.

The page leaves the small-error law unspecified. This bounded-error instance exposes
both its joint law and the support bound `η`; it assumes no particular distribution or
independence among error coordinates. No correctness or security guarantee is asserted.
The syndrome map is the public map underlying the GPV connection: trapdoor Gaussian
preimage sampling for lattice maps motivates identity-based encryption and signatures.
That connection does not assert Gaussian sampling from the binary-secret domain here.

Sources: C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
Cryptographic Constructions*, STOC 2008; C. Peikert, *A Decade of Lattice Cryptography*,
Foundations and Trends in Theoretical Computer Science 10(4) (2016). -/
@[nolint unusedArguments]
theorem exists_scheme (w n m η : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (errors : PMF ((Fin m → ℤ) × ℤ))
    (herrors : ∀ z ∈ errors.support, (∀ i, |z.1 i| ≤ (η : ℤ)) ∧ |z.2| ≤ (η : ℤ)) :
    ∃ S : PKEScheme Bool
        (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w)))
        (Fin m → Bool) ((Fin m → ZMod (2 ^ w)) × ZMod (2 ^ w)),
      S.gen = (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind
        (fun A => (uniformOfFintype (Fin m → Bool)).map
          (fun e => ((A, (fun i => (e i).toNat : Fin m → ZMod (2 ^ w)) ᵥ* A), e))) ∧
      (∀ pk μ, S.enc pk μ = (uniformOfFintype (Fin n → ZMod (2 ^ w))).bind
        (fun s => errors.map (fun z =>
          (pk.1 *ᵥ s + (fun i => (z.1 i : ZMod (2 ^ w))),
           dotProduct pk.2 s + (z.2 : ZMod (2 ^ w)) +
             ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)))))) ∧
      (∀ e c, S.dec e c = some
        (decide ((coefficientCompression (2 ^ w) 1).1
          (c.2 - dotProduct (fun i => ((e i).toNat : ZMod (2 ^ w))) c.1) = 1))) := by
  clear hw hn hm herrors
  -- The equations specify each field of the witness by definition.
  exact ⟨⟨_, _, _⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Cslib.Crypto.PublicKey.DualRegev
