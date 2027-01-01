/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.BlockCipherUniformFamily

/-!
# Strong pseudorandom permutations

A block cipher is a strong pseudorandom permutation when every efficient distinguisher with oracle
access to both the keyed permutation $E(k, \cdot)$ and its inverse $D(k, \cdot)$, for a uniform key
$k$, has negligible advantage in telling them apart from a uniform permutation $\pi$ and its
inverse $\pi^{-1}$.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
  (not read; unverified)
* M. Luby and C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*, SIAM Journal on Computing 17(2), 1988 (not read; unverified)
-/

public section

namespace Cslib.Crypto.BlockCipher

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Crypto.Framework
open Cslib.Crypto.PRF (OracleComp)

/-- **The two-sided oracle of a permutation.** For a permutation $\pi$ of $X$, a query
$\mathrm{inl}\,x$ asks the forward direction and is answered by $\pi(x)$, and a query
$\mathrm{inr}\,y$ asks the inverse direction and is answered by $\pi^{-1}(y)$.

Source: introduced here, as the oracle access to both $E(k, \cdot)$ and $D(k, \cdot)$, of
[D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
(not read; unverified). -/
def twoSidedOracle {X : Type*} (π : Equiv.Perm X) : X ⊕ X → X
  | .inl x => π x
  | .inr y => π.symm y

/-- **The real world of the strong-PRP experiment.** For a keyed permutation $F$ with keys in a
finite nonempty type $K$ and a distinguisher $D$ with coins in a finite nonempty type $S$, the key
$k$ and the coins $s$ are drawn uniformly and independently, and the experiment outputs the bit
that $D(s)$ returns with oracle access to $F_k$ and $F_k^{-1}$ (`twoSidedOracle`).

Sources:
- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
  (not read; unverified)
- M. Luby and C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*, SIAM Journal on Computing 17(2), 1988 (not read; unverified) -/
noncomputable def sprpReal {K X S : Type*} [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    (F : K → Equiv.Perm X) (D : S → OracleComp (X ⊕ X) X Bool) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype (K × S)).map fun ω =>
    (D ω.2).run (twoSidedOracle (F ω.1))

/-- **The random world of the strong-PRP experiment.** For a distinguisher $D$ with coins in a
finite nonempty type $S$ and queries on a finite type $X$, a permutation $\pi$ of $X$ and the coins
$s$ are drawn uniformly and independently, and the experiment outputs the bit that $D(s)$ returns
with oracle access to $\pi$ and $\pi^{-1}$ (`twoSidedOracle`).

Sources:
- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
  (not read; unverified)
- M. Luby and C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*, SIAM Journal on Computing 17(2), 1988 (not read; unverified) -/
noncomputable def sprpRand {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    (D : S → OracleComp (X ⊕ X) X Bool) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm X × S)).map fun ω =>
    (D ω.2).run (twoSidedOracle ω.1)

/-- **The strong-PRP advantage.** The advantage of a two-sided distinguisher $D$ against a keyed
permutation $F$ is

$$\left|\Pr[D^{F_k, F_k^{-1}} = 1] - \Pr[D^{\pi, \pi^{-1}} = 1]\right|,$$

the distance between the acceptance probabilities in the real world (`sprpReal`) and in the random
world (`sprpRand`).

Sources:
- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
  (not read; unverified)
- M. Luby and C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*, SIAM Journal on Computing 17(2), 1988 (not read; unverified) -/
noncomputable def sprpAdvantage {K X S : Type*} [Fintype K] [Nonempty K] [Fintype X]
    [DecidableEq X] [Fintype S] [Nonempty S] (F : K → Equiv.Perm X)
    (D : S → OracleComp (X ⊕ X) X Bool) : ℝ :=
  advantage (sprpReal F D) (sprpRand D)

/-- **Reading a two-sided query.** A bitstring $q$ encodes a query on $m$-bit blocks: its first bit
gives the direction, `false` (also for the empty string) for the forward oracle and `true` for the
inverse oracle, and its remaining bits, padded with `false` and cut to $m$ bits, give the block.

Source: introduced here, as the direction-bit encoding of a forward or inverse query, for the
efficient distinguishers of [D. Boneh and V. Shoup, *A Graduate Course in Applied
Cryptography*][boneh2023graduate] (not read; unverified). -/
def decodeTwoSidedQuery (m : ℕ) (q : List Bool) : (Fin m → Bool) ⊕ (Fin m → Bool) :=
  if q.headD false then .inr fun i => q.tail.getD i.val false
  else .inl fun i => q.tail.getD i.val false

/-- **Efficient two-sided distinguishers.** A family of randomized adaptive distinguishers $A$,
where $A_n$ has $c(n)$ uniform coin bits and queries the forward or the inverse oracle on
$b(n)$-bit blocks, is efficient when one pair of polynomial-time transcript functions, a next-query
function and a decision function, computes it at every parameter $n$, for all coins and for every
oracle, within a polynomial number of rounds. The input is the security parameter $1^n$ with the
coins. Each query is a bitstring read by `decodeTwoSidedQuery`: a direction bit followed by the
block, padded with `false` bits when short; a query longer than $b(n) + 1$ bits halts the run as
in `evalOracle`.

Source: introduced here, with the direction-bit query encoding, for the efficient adversaries with
access to both $E(k, \cdot)$ and $D(k, \cdot)$ of [D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
def PPTTwoSided (b : ℕ → ℕ) (coins : Polynomial ℕ)
    (A : (n : ℕ) → (Fin (coins.eval n) → Bool) →
      OracleComp ((Fin (b n) → Bool) ⊕ (Fin (b n) → Bool)) (Fin (b n) → Bool) Bool) : Prop :=
  ∃ rounds : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × List Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × List Bool) → Bool,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
        ∀ n r (O : (Fin (b n) → Bool) ⊕ (Fin (b n) → Bool) → (Fin (b n) → Bool)),
          (A n r).run O =
            Cslib.Complexity.Classes.evalOracle (b n + 1) nextQ final
              (fun query => List.ofFn (O (decodeTwoSidedQuery (b n) query)))
              (bitEncode (List.replicate n true, List.ofFn r)) (rounds.eval n) []

/-- **Strong pseudorandom permutation.** A family $F$ of keyed permutations of $b(n)$-bit blocks
with $\kappa(n)$-bit keys is a strong pseudorandom permutation when it is a block cipher
(`IsUniformBlockCipher`: efficient lengths, encryption $E$ and decryption $D = E^{-1}$) and, for
every polynomial coin bound $c$, every efficient family of two-sided distinguishers with $c(n)$
coin bits (`PPTTwoSided`) has negligible strong-PRP advantage (`sprpAdvantage`): with oracle
access to both $E(k, \cdot)$ and $D(k, \cdot)$ for a uniform key $k$, it distinguishes them from
a uniform permutation $\pi$ and its inverse $\pi^{-1}$ with only negligible advantage.

Sources:
- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
  (not read; unverified)
- M. Luby and C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*, SIAM Journal on Computing 17(2), 1988 (not read; unverified) -/
def IsStrongPRP (κ b : ℕ → ℕ) (F : CipherFamily κ b) : Prop :=
  IsUniformBlockCipher κ b F ∧
    ∀ coins : Polynomial ℕ,
      AsymptoticallySecure
        (Adv := fun n => (Fin (coins.eval n) → Bool) →
          OracleComp ((Fin (b n) → Bool) ⊕ (Fin (b n) → Bool)) (Fin (b n) → Bool) Bool)
        (fun n D => sprpAdvantage (F n) D) (PPTTwoSided b coins)

end Cslib.Crypto.BlockCipher
