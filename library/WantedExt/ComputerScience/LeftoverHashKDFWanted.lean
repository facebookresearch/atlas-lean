/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.PublicKey.SecureKDF
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

namespace Cslib.Crypto.KDF

open Cslib.Crypto.Framework (NegligibleAdv)
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Cslib.Probability.PMF

/-- **Matrix hashing with a public seed is an unconditionally secure KDF.**
For each natural security parameter $n$, let $G_n$ be a finite group of order $q_n$ and let
$w_n, \ell_n$ be natural numbers. Fix an injective encoding $e_n$ of $G_n$ into $w_n$ bits.
Draw a uniform public $\ell_n \times w_n$ binary matrix $S$ independently of a uniform
$X \in G_n$. Set $H_S(x) = S e_n(x)$ over the field of two elements, reading $1$ as true.

For every $n$, the statistical distance (half the sum of absolute mass differences) between
$(S,H_S(X))$ and $(S,U)$, with $U$ an independent uniform string of $\ell_n$ bits, is at most
$\tfrac12\sqrt{2^{\ell_n}/q_n}$.

If $2^{\ell_n}/q_n$ is negligible and $g_n$ generates $G_n$ for each $n$, then these hashes
satisfy `IsSecureGroupKDF` for **all** randomized distinguishers, with no computational bound.
In this case the sampler draws $X = g_n^\gamma$ using a uniform exponent modulo the positive
order $q_n$, independently of $S$. For each distinguisher family and each natural $c$, the
absolute difference in acceptance probabilities is eventually at most $1/n^c$. The hypothesis
`NegligibleAdv` means that a rational sequence with these eventual bounds dominates the ratio
pointwise.

Source: ATLAS roadmap, *Matrix hashing with a public seed is an unconditionally secure KDF*
(leftover-hash-kdf.md, statement), with the sampling convention of *Secure key derivation for
a group family with a public seed* (is-secure-group-kdf.md, definition). -/
theorem_wanted matrixHash_isSecureGroupKDF {G : ℕ → Type*}
    [instGroup : ∀ n, Group (G n)] [instFintype : ∀ n, Fintype (G n)]
    (w ℓ : ℕ → ℕ) (enc : (n : ℕ) → G n ↪ (Fin (w n) → ZMod 2)) :
    let q (n : ℕ) := Fintype.card (G n)
    let Seed (n : ℕ) := Matrix (Fin (ℓ n)) (Fin (w n)) (ZMod 2)
    let seed (n : ℕ) := uniformOfFintype (Seed n)
    let H (n : ℕ) (S : Seed n) (x : G n) (i : Fin (ℓ n)) :=
      decide (S.mulVec (enc n x) i = 1)
    let ratio (n : ℕ) := (2 : ℝ) ^ ℓ n / q n
    (∀ n, dist ((seed n).bind fun S => (uniformOfFintype (G n)).map fun x => (S, H n S x))
        (uniformOfFintype (Seed n × (Fin (ℓ n) → Bool))) ≤ Real.sqrt (ratio n) / 2) ∧
      (NegligibleAdv ratio → ∀ g : (n : ℕ) → G n,
        (∀ n, ∀ x : G n, x ∈ Subgroup.zpowers (g n)) →
          IsSecureGroupKDF q ℓ g seed H (fun _ => True))

end Cslib.Crypto.KDF
