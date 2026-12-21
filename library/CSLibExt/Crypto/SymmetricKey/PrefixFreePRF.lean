/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRF
public import MathlibExt.InformationTheory.PrefixFree
public import Mathlib.Data.Set.Finite.List

/-!
# Extendable prefix-free pseudorandom functions

This module defines prefix-free PRF security on bounded block sequences and the predicate
requiring both this security and extendability.

## Implementation note

The declarations retain their names from the wanted module so their graph pages stay linked.
-/

@[expose] public section

namespace Cslib.Crypto.PRF

/-- Sequences of at most `ℓ` blocks, including the empty sequence. -/
abbrev BoundedInput (X : Type*) (ℓ : ℕ) := {x : List X // x.length ≤ ℓ}

noncomputable instance boundedInputFintype (X : Type*) [Fintype X] (ℓ : ℕ) :
    Fintype (BoundedInput X ℓ) :=
  (List.finite_length_le X ℓ).fintype

/-- A distinguisher is prefix-free when every execution, for every coin value and function
oracle, has no query that is a proper prefix of another. The code's symbols are distinct query
values, so repeated identical queries are allowed. -/
def PrefixFreeDistinguisher {X Y S : Type*} {ℓ : ℕ}
    (D : S → OracleComp (BoundedInput X ℓ) Y Bool) : Prop :=
  ∀ (s : S) (O : BoundedInput X ℓ → Y),
    MathlibExt.InformationTheory.IsPrefixFree
      (fun q : {q : BoundedInput X ℓ // q ∈ (D s).queries O} => q.val.val)

/-- Prefix-free PRF security relative to the supplied class `Efficient` of distinguisher
families: every efficient family whose executions are prefix-free has negligible
`prfAdvantage`. The existing experiments sample an independent uniform key and coins in the
real world, and an independent uniform function on the entire bounded domain and coins in the
random world. `Efficient` must encode the intended polynomial-time restriction; a polynomial
query bound alone does not suffice. As with `PRFSecure`, evaluation efficiency of `F` is not
imposed by this relative security predicate. -/
def PrefixFreePRFSecure {K X Y S : ℕ → Type*} {ℓ : ℕ → ℕ}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (F : (n : ℕ) → K n → BoundedInput (X n) (ℓ n) → Y n)
    (Efficient : ((n : ℕ) → S n → OracleComp (BoundedInput (X n) (ℓ n)) (Y n) Bool) → Prop) :
    Prop :=
  PRFSecure F (fun D => Efficient D ∧ ∀ n, PrefixFreeDistinguisher (D n))

/-- Append one common block when the resulting sequence remains within the bound. -/
def appendBlock {X : Type*} {ℓ : ℕ} (x : BoundedInput X ℓ) (a : X)
    (hx : x.val.length < ℓ) : BoundedInput X ℓ :=
  ⟨x.val ++ [a], by simpa using Nat.succ_le_of_lt hx⟩

/-- Extendability is deterministic: equal outputs under the same key remain equal after
appending the same block to both inputs, whenever both extensions are in the domain.
The strict length bounds leave no valid extension when `ℓ = 0`. -/
def Extendable {K X Y : Type*} {ℓ : ℕ} (F : K → BoundedInput X ℓ → Y) : Prop :=
  ∀ (k : K) (x y : BoundedInput X ℓ) (a : X)
    (hx : x.val.length < ℓ) (hy : y.val.length < ℓ),
    F k x = F k y → F k (appendBlock x a hx) = F k (appendBlock y a hy)

/-- **Extendable prefix-free pseudorandom function.** The wanted predicate classifies exactly
those families `F n : K n → X n^{≤ ℓ n} → Y n` that are prefix-free PRFs and, separately,
extendable for every security parameter and key. Prefix-free security quantifies over the
supplied efficient distinguisher class and prohibits proper prefixes, while allowing repeated
queries. Extendability preserves equality of outputs after a common valid one-block extension.

Finite block, key, output and coin types, with nonempty keys, outputs and coins, make the
uniform experiments well-defined. The bounded input domain includes the empty sequence.
The efficiency class is explicit because the oracle framework does not model polynomial
running time; the predicate records security relative to that class, without imposing an
algorithm for evaluating `F`.

Sources: M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade
Construction and its Concrete Security*, FOCS 1996, Sections 3–4; M. Bellare, J. Kilian and
P. Rogaway, *The Security of the Cipher Block Chaining Message Authentication Code*, JCSS
61(3), 2000; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, Definition 6.4 (extendability). -/
def extendablePrefixFreePRF {K X Y S : ℕ → Type*} (ℓ : ℕ → ℕ)
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (Efficient : ((n : ℕ) → S n → OracleComp (BoundedInput (X n) (ℓ n)) (Y n) Bool) → Prop) :
    {P : ((n : ℕ) → K n → BoundedInput (X n) (ℓ n) → Y n) → Prop //
      ∀ F, P F ↔ PrefixFreePRFSecure F Efficient ∧ ∀ n, Extendable (F n)} :=
  ⟨fun F => PrefixFreePRFSecure F Efficient ∧ ∀ n, Extendable (F n), fun _ => Iff.rfl⟩

end Cslib.Crypto.PRF

end
