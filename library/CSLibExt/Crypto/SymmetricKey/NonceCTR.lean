/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.NonceCPA
public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.Framework.RandomOracle

/-!
# Nonce-based counter mode

Nonce-based counter mode turns a keyed function `F : K → N × Fin ℓ → Y` into a nonce-based
cipher (`NonceEncScheme`) on messages of at most `ℓ` blocks of `Y`, an additive group. A message
`m₀, …, m_{v-1}` with `v ≤ ℓ` is encrypted under the key `k` and the nonce `n` block by block as
`cⱼ = mⱼ + F k (n, j)`, and decrypted by subtracting the same pads. The key is uniform on `K`.

* `nonceCtrScheme F` is the cipher and `nonceCtrScheme_correct` its correctness.
* `nonceCtrReduction A` is a PRF distinguisher built from a nonce CPA adversary `A`: it picks a
  uniform bit `b`, runs `A` in world `b`, computes each ciphertext from pads that it queries from
  its oracle, and outputs whether `A`'s guess equals `b`. If `A` asks for a nonce a second time,
  it stops and outputs whether `b` is `false`.

The source's PRF is defined on `{0, …, N - 1}` with `ℓ` dividing `N`; it takes the nonce space
`{0, …, N/ℓ - 1}` and the PRF input `n ℓ + j` for block `j` under the nonce `n`. The map
`(n, j) ↦ n ℓ + j` is a bijection from `{0, …, N/ℓ - 1} × {0, …, ℓ - 1}` onto `{0, …, N - 1}`, so
this file takes the pair `(n, j)` itself as the PRF input. The source's blocks are bit strings
under XOR; here they lie in any additive group.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
  (§5.4.2, p. 189: counter mode on messages of at most `ℓ` blocks; §5.5.2, pp. 203–204: its
  nonce-based form and Theorem 5.6)][boneh2023cryptography]
-/

@[expose] public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework

variable {K N Y R : Type*} {ℓ : ℕ}

/-- **Messages of nonce-based counter mode.** Lists of at most `ℓ` blocks of `Y`. The length of
a message is its number of blocks.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§5.4.2, p. 189)][boneh2023cryptography]. -/
abbrev NonceCtrMsg (ℓ : ℕ) (Y : Type*) := {m : List Y // m.length ≤ ℓ}

/-- **The pads of nonce-based counter mode under one nonce.** For a function
`f : N × Fin ℓ → Y` and a nonce `n`, the list `f (n, 0), …, f (n, ℓ - 1)`. -/
def nonceCtrPad (f : N × Fin ℓ → Y) (n : N) : List Y := List.ofFn fun j : Fin ℓ => f (n, j)

/-- **Nonce-based counter-mode encryption with a fixed function.** For `f : N × Fin ℓ → Y`, a
list `m` of blocks and a nonce `n`, the ciphertext has block `mⱼ + f (n, j)` for each `j` less
than both the length of `m` and `ℓ`. A list of more than `ℓ` blocks, which the source does not
encrypt, loses its blocks past `ℓ`; that case is this definition's convention.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§5.4.2, p. 189, and §5.5.2, p. 203)][boneh2023cryptography]. -/
def nonceCtrEncrypt [Add Y] (f : N × Fin ℓ → Y) (m : List Y) (n : N) : List Y :=
  List.zipWith (· + ·) m (nonceCtrPad f n)

/-- **Nonce-based counter-mode decryption with a fixed function.** A list `c` of at most `ℓ`
blocks decrypts under the nonce `n` to the message with block `cⱼ - f (n, j)` for each index `j`
of `c`; a longer list is rejected (`none`). The rejection of longer lists is this definition's
choice.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§5.4.2, p. 189, and §5.5.2, p. 203)][boneh2023cryptography]. -/
def nonceCtrDecrypt [Sub Y] (f : N × Fin ℓ → Y) (c : List Y) (n : N) :
    Option (NonceCtrMsg ℓ Y) :=
  if h : c.length ≤ ℓ then
    some ⟨List.zipWith (· - ·) c (nonceCtrPad f n), by
      rw [List.length_zipWith]
      exact le_trans (min_le_left _ _) h⟩
  else none

/-- **Nonce-based counter mode.** For a keyed function
`F : K → N × Fin ℓ → Y` on a finite nonempty key set `K` and an additive group `Y`, the
nonce-based cipher with uniform keys on `K`, messages of at most `ℓ` blocks of `Y`, nonces in `N`
and ciphertexts in `List Y`. Under the key `k` and the nonce `n`, a message `m₀, …, m_{v-1}`
encrypts to `m₀ + F k (n, 0), …, m_{v-1} + F k (n, v - 1)`. A ciphertext of at most `ℓ` blocks
decrypts by subtracting the same pads, and a longer one is rejected. For `ℓ = 0` the only message
is the empty list. The pair `(n, j)` stands for the source's PRF input `n ℓ + j`, and blocks in an
additive group for its bit strings under XOR; both are this definition's conventions.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§5.4.2, p. 189, and §5.5.2, p. 203)][boneh2023cryptography]. -/
noncomputable def nonceCtrScheme [Fintype K] [Nonempty K] [AddGroup Y]
    (F : K → N × Fin ℓ → Y) : NonceEncScheme (NonceCtrMsg ℓ Y) K N (List Y) where
  gen := Cslib.Probability.PMF.uniformOfFintype K
  enc k m n := nonceCtrEncrypt (F k) m.1 n
  dec k c n := nonceCtrDecrypt (F k) c n

private theorem zipWith_sub_zipWith_add [AddGroup Y] :
    ∀ m p : List Y, m.length ≤ p.length →
      List.zipWith (· - ·) (List.zipWith (· + ·) m p) p = m
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: m, b :: p, h => by
    simp only [List.zipWith_cons_cons, add_sub_cancel_right, List.cons.injEq, true_and]
    exact zipWith_sub_zipWith_add m p (by simpa using h)

/-- **Correctness of nonce-based counter mode.** For every key, message and nonce, decrypting
the ciphertext with the same key and nonce recovers the message. -/
theorem nonceCtrScheme_correct [Fintype K] [Nonempty K] [AddGroup Y] (F : K → N × Fin ℓ → Y) :
    (nonceCtrScheme F).Correct := by
  rw [NonceEncScheme.correct_iff]
  intro k _ m n
  have hpad : (nonceCtrPad (F k) n).length = ℓ := by simp [nonceCtrPad]
  have hlen : (nonceCtrEncrypt (F k) m.1 n).length ≤ ℓ := by
    rw [nonceCtrEncrypt, List.length_zipWith]
    exact le_trans (min_le_left _ _) m.2
  simp only [nonceCtrScheme, nonceCtrDecrypt, hlen, dite_true, Option.some.injEq]
  exact Subtype.ext (zipWith_sub_zipWith_add _ _ (hpad.symm ▸ m.2))

/-- **Querying the pads under one nonce.** Query the points `(n, 0), …, (n, ℓ - 1)` in order
and return the answers as a list. -/
def nonceCtrPadQ (n : N) : OracleComp (N × Fin ℓ) Y (List Y) :=
  PFunctor.FreeM.bind (RandomOracle.queryVec ℓ fun j => (n, j)) fun ys => .pure (List.ofFn ys)

/-- **Simulating the nonce CPA experiment of nonce-based counter mode.** Run a nonce CPA
computation in world `b`, with `used` the list of nonces asked so far. Each query is answered with
the encryption of its selected message (`pick` of the query's pair at `b`) under its nonce, from
pads queried from the oracle. If the computation stops with the guess `g`, output whether `g`
equals `b`. If a query repeats a nonce of `used`, stop and output whether `b` is `false`. -/
def nonceCtrSim [AddGroup Y] [DecidableEq N] (b : Bool) :
    List N → OracleComp (NonceCPAQuery (fun m : NonceCtrMsg ℓ Y => m.1.length) N) (List Y) Bool →
      OracleComp (N × Fin ℓ) Y Bool
  | _, .pure g => .pure (g == b)
  | used, .liftBind q k =>
    if q.nonce ∈ used then .pure (false == b)
    else
      PFunctor.FreeM.bind (nonceCtrPadQ q.nonce) fun pad =>
        nonceCtrSim b (q.nonce :: used)
          (k (List.zipWith (· + ·) (pick (q.left, q.right) b).1 pad))

/-- **The PRF distinguisher built from a nonce CPA adversary against nonce-based counter mode.**
Its coins are a bit `b` and coins `r` of the adversary `A`. With oracle `f : N × Fin ℓ → Y`, it
runs `A` with coins `r` in world `b` of the nonce CPA experiment, answering each query
`(m₀, m₁, n)` with the blocks `(m_b)ⱼ + f (n, j)` computed from queried pads, and outputs whether
`A`'s guess equals `b`. If `A` repeats a nonce, it stops and outputs whether `b` is `false`.
The source asks for an elementary wrapper around the adversary without describing one; this
wrapper is this definition's choice.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§5.5.2, Theorem 5.6, pp. 203–204)][boneh2023cryptography]. -/
def nonceCtrReduction [AddGroup Y] [DecidableEq N]
    (A : NonceCPAAdversary (fun m : NonceCtrMsg ℓ Y => m.1.length) N (List Y) R)
    (s : Bool × R) : OracleComp (N × Fin ℓ) Y Bool :=
  nonceCtrSim s.1 [] (A.run s.2)

end Cslib.Crypto.Modes
