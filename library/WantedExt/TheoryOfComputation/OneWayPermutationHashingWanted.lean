/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Crypto.Framework.HashFunction

/-!
# Universal one-way hashing from one-way permutations
-/

namespace Cslib.Crypto.Framework

open Cslib.Complexity.Classes (IsOneWayPermutation)
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- **Universal one-way hashing.** The following claim is attributed to M. Naor and M. Yung,
*Universal One-Way Hash Functions and their Cryptographic Applications*, STOC 1989
(not read; unverified).

Given a one-way permutation family on the $n$-bit strings, there is a keyed hash family on
all finite bit strings. At security parameter $n$, key generation draws $p(n)$ independent
fair bits for a fixed polynomial $p$. A single polynomial-time algorithm evaluates the hash
on the unary parameter, key and message. The digest length depends only on $n$.

For every polynomial $q$, consider any two uniform polynomial-time algorithms sharing the
unary parameter and a tape of $q(n)$ independent fair bits. The first commits to a message
before seeing the key. The second, given also the independent uniform key, returns a distinct
message with the same digest only with negligible probability in $n$. -/
theorem_wanted exists_targetCollisionResistant_of_isOneWayPermutation
    {f : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool)} :
    IsOneWayPermutation f →
    ∃ (p : Polynomial ℕ) (eval : List Bool × List Bool × List Bool → List Bool),
      IsPolyTime eval ∧
      (∀ n, ∃ d : ℕ, ∀ (k : Fin (p.eval n) → Bool) (x : List Bool),
        (eval (List.replicate n true, List.ofFn k, x)).length = d) ∧
      ∀ q : Polynomial ℕ, TargetCollisionResistant
        (K := fun n => Fin (p.eval n) → Bool) (X := fun _ => List Bool) (Y := fun _ => List Bool)
        (fun n => { gen := uniformOfFintype _
                    hash := fun k x => eval (List.replicate n true, List.ofFn k, x) })
        (fun n => Fin (q.eval n) → Bool)
        (fun A => ∃ (commit : List Bool × List Bool → List Bool)
            (finish : List Bool × List Bool × List Bool → List Bool),
          IsPolyTime commit ∧ IsPolyTime finish ∧ ∀ n, A n =
            { coins := uniformOfFintype _
              commit := fun r => commit (List.replicate n true, List.ofFn r)
              find := fun k r => finish (List.replicate n true, List.ofFn k, List.ofFn r) })

end Cslib.Crypto.Framework
