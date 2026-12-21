/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.RSA.FermatFactoringClosePrimes
import Mathlib.Tactic.NormNum

/-! # Tests for `fermat_factoring_close_primes`

Positive nonzero evaluation of de Weger's close-prime Fermat factoring theorem on the RSA key
$p = 5, q = 7, N = 35$ (verifying gap bounds, $A = \lceil\sqrt{35}\rceil = 6$,
`fermatFactor 35 = (5, 7)`, probability-1 `factorGame` win, and polynomial-time TM2 witness),
plus a genuine negative boundary test on odd primes $p = 3, q = 11, N = 33$ dropping only
$|p - q| < 2 N^{1/4}$ (where `fermatFactor 33 = (5, 7) ≠ (3, 11)`).
-/

namespace Cslib.Crypto.PublicKey.RSA.FermatFactoringWanted.Test

open Cslib.Crypto.PublicKey.Assumptions Cslib.Crypto.PublicKey.RSA

/-- Positive nonzero test: for the close odd primes $p = 5, q = 7$ ($N = 35$, $|p - q| = 2 <
2 \cdot 35^{1/4}$), `fermat_factoring_close_primes` gives the positive gap,
`fermatFactor 35 = (5, 7)`, a probability-1 `factorGame` win on the point-mass key generator,
and a polynomial-time TM2 witness. -/
example :
    let key : Key := ⟨5, 7, by decide, by decide, by decide, 5, 5, by decide, by decide⟩
    0 < ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) ∧
    fermatFactor key.n = (5, 7) ∧
    factorGame (PMF.pure key) (fun N (_ : Unit) => fermatFactor N) = PMF.pure true ∧
    Nonempty (Turing.TM2ComputableInPolyTime Computability.encodeNat
      (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode fermatFactor) := by
  intro key
  obtain ⟨hgap, hdet, hgame, htm⟩ := fermat_factoring_close_primes
  have hp : Odd key.p := ⟨2, by decide⟩
  have hq : Odd key.q := ⟨3, by decide⟩
  have hclose : |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1 : ℝ) < (35 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hkey : ((key.p : ℝ) - key.q) = -2 := by norm_num [key]
    have hkn : (key.n : ℝ) = 35 := by norm_num [key, Key.n]
    rw [hkey, hkn]
    norm_num
    linarith
  have hdetk := hdet key hp hq hclose
  have hgamek := hgame Unit (PMF.pure key) (by
    intro k hk
    rw [PMF.support_pure, Set.mem_singleton_iff] at hk
    subst hk
    exact ⟨hp, hq, hclose⟩)
  exact ⟨(hgap key).1, by simpa [key] using hdetk.2.2, hgamek, htm⟩

/-- Negative boundary test: for odd primes $p = 3, q = 11$ ($N = 33$), all hypotheses except
$|p - q| < 2 N^{1/4}$ hold, yet `fermatFactor 33 = (5, 7) ≠ (3, 11) = (min 3 11, max 3 11)`,
showing the closeness hypothesis is genuinely necessary. -/
example :
    let key : Key := ⟨3, 11, by decide, by decide, by decide, 3, 7, by decide, by decide⟩
    Odd key.p ∧ Odd key.q ∧
    fermatFactor key.n ≠ (min key.p key.q, max key.p key.q) := by
  intro key
  refine ⟨⟨1, by decide⟩, ⟨5, by decide⟩, ?_⟩
  have hsqrt33 : Nat.sqrt 33 = 5 := by
    have h1 := Nat.sqrt_le 33
    have h2 := Nat.lt_succ_sqrt 33
    nlinarith
  have hsqrt3 : Nat.sqrt 3 = 1 := by
    have h1 := Nat.sqrt_le 3
    have h2 := Nat.lt_succ_sqrt 3
    nlinarith
  have hn : key.n = 33 := by simp [key, Key.n]
  rw [hn]
  simp [key, fermatFactor, hsqrt33, hsqrt3]

end Cslib.Crypto.PublicKey.RSA.FermatFactoringWanted.Test
