/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.ElGamal.HashedSemanticSecurity
import CSLibExtTest.Crypto.PublicKey.ElGamal.HomomorphismTests

/-!
# Tests for the semantic security of hashed ElGamal

* A KDF distinguisher that ignores its input has advantage `0`, and the distinguisher that reads
  the first key bit has advantage `1/2` against a constant key-derivation function: the KDF
  advantage detects a derived key that is not uniform.
* The hypotheses of `semanticallySecure` hold for the cyclic group `C₅ = Multiplicative (ZMod 5)`
  of order `5` with `q = 5` and its generator `g₅ = ofAdd 1`, the fixture of
  `CSLibExtTest.Crypto.PublicKey.ElGamal.HomomorphismTests`, and the one-time pad `xorDEM ℓ` on
  `ℓ`-bit strings, whose key generation is uniform and whose encryption uses no coins; the
  concrete bound then applies to every adversary with uniform coins.
-/

namespace Cslib.Crypto.PublicKey.ElGamal.HashedTests

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.ElGamal.Hashed HomomorphismTests
open Cslib.Probability.PMF (uniformOfFintype)

/-! ### The KDF advantage -/

/-- A distinguisher that ignores its input has KDF advantage `0`. -/
example {G : Type} [Group G] {q : ℕ} [NeZero q] (g : G) {ℓ : ℕ} (H : G → (Fin ℓ → Bool))
    (μ : PMF Bool) : groupKDFAdvantage q g H (fun _ => μ) = 0 := by
  simp [groupKDFAdvantage, PMF.bind_const]

/-- The distinguisher that outputs the first bit of its key has advantage `1/2` against the
constant key-derivation function with value the all-true string. -/
example {G : Type} [Group G] {q : ℕ} [NeZero q] (g : G) :
    groupKDFAdvantage q g (fun _ => fun _ : Fin 1 => true) (fun p => PMF.pure (p.2 0)) = 1 / 2 := by
  have h : ((uniformOfFintype (Fin 1 → Bool)).bind fun k => PMF.pure (k 0)) =
      (uniformOfFintype (Fin 1 → Bool)).map fun k => k 0 := PMF.bind_pure_comp _ _
  have hcard : (Finset.univ.filter fun k : Fin 1 → Bool => k 0 = true).card = 1 := by decide
  rw [groupKDFAdvantage, PMF.bind_const, h, advantage, winProb_map_uniform, hcard]
  simp [winProb]
  norm_num

/-! ### A cyclic group of order 5 and the one-time pad -/

/-- The one-time pad on `ℓ`-bit strings: a uniform key `k`, and `m` is encrypted and `c`
decrypted by bitwise exclusive or with `k`. -/
noncomputable def xorDEM (ℓ : ℕ) : SymmEncScheme (Fin ℓ → Bool) (Fin ℓ → Bool) (Fin ℓ → Bool) where
  gen := uniformOfFintype _
  enc k m := PMF.pure fun i => xor (k i) (m i)
  dec k c := some fun i => xor (k i) (c i)

/-- The hypotheses of `semanticallySecure` hold for `C₅`, any key-derivation functions and the
one-time pad, so its concrete bound applies to every adversary with uniform coins. -/
example (ℓ : ℕ → ℕ) (H : (n : ℕ) → C₅ → (Fin (ℓ n) → Bool)) {R : ℕ → Type} [∀ n, Fintype (R n)]
    [∀ n, Nonempty (R n)] (n : ℕ)
    (A : PubCPAAdversary (Fin (ℓ n) → Bool) C₅ (C₅ × (Fin (ℓ n) → Bool)) (R n))
    (hA : A.coins = uniformOfFintype (R n)) :
    ∃ b b' : Bool,
      advantage (pubCpaExp (KEM.hybrid (KEM.dhKEM 5 g₅ (H n)) (xorDEM (ℓ n))) A true)
          (pubCpaExp (KEM.hybrid (KEM.dhKEM 5 g₅ (H n)) (xorDEM (ℓ n))) A false) ≤
        2 * ddhAdvantage 5 g₅ (DHSecurity.kdfDist (H n)
            (KEM.kemReduction (fun k m (_ : Unit) => fun i => xor (k i) (m i))
              (uniformOfFintype Unit) A b).guess) +
          2 * groupKDFAdvantage 5 g₅ (H n) (kdfDistinguisher 5 g₅
            (KEM.kemReduction (fun k m (_ : Unit) => fun i => xor (k i) (m i))
              (uniformOfFintype Unit) A b').guess) +
          advantage (cpaExp (xorDEM (ℓ n)) (KEM.demReduction (KEM.dhKEM 5 g₅ (H n)) A) true)
            (cpaExp (xorDEM (ℓ n)) (KEM.demReduction (KEM.dhKEM 5 g₅ (H n)) A) false) :=
  (semanticallySecure (G := fun _ => C₅) (q := fun _ => 5) (g := fun _ => g₅) (fun _ => g₅_pow) H
    (M := fun n => Fin (ℓ n) → Bool) (Rho := fun _ => Unit) (D := fun n => xorDEM (ℓ n))
    (fun _ => rfl) (fun _ _ _ => (PMF.map_const _ _).symm)).1 n A hA |>.2

end Cslib.Crypto.PublicKey.ElGamal.HashedTests
